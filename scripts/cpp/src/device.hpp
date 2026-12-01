// Port of the simulated block device, `ExtCC/Device.lean`.
//
// A stream of n records is stored flat; its blocks are implicit: block i holds records
// [i·B, min((i+1)·B, n)). This is the layout the Lean device's `WellFormed` invariant
// describes (proved there for every operation), so block sizes and block counts are the
// same as Lean's arrays of blocks.
//
// `Device` holds the counters (`DevStats`). As in Lean, only `readBlock`, the writer's
// `push`/`close`, `writeBlock` and `hold`/`release` change them, and each operation below
// follows its Lean loop step for step: the same block reads, the same writes, and the same
// hold/release points (so `peak` matches). Algorithm code (cc.hpp) reaches the device only
// through these operations; `ofList`/`toList` are uncharged, for the harness and tests.
#pragma once

#include <algorithm>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "cost.hpp"

namespace extcc {

struct DevStats {
  u64 reads = 0, writes = 0, held = 0, peak = 0, skips = 0;
  bool operator==(const DevStats&) const = default;
};

// A failed bookkeeping check (Lean's `DevError.overRelease`).
struct DevError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

template <class T>
struct DevStream {
  std::vector<T> data;
  u64 length() const { return data.size(); }
};

class Device {
 public:
  explicit Device(Machine P) : P(P) {}
  Machine P;
  DevStats st;

  // The interface cc.hpp is written against (Lean: `instExtMemDevice`).
  template <class T>
  using S = DevStream<T>;
  u64 memSize() const { return P.M; }
  template <class T>
  static u64 length(const DevStream<T>& s) { return s.length(); }

  u64 numBlocks(u64 n) const { return ceilDiv(n, P.B); }

  // ---- counting helpers (Lean: hold, release, readRaw, writeBlock, Writer) ----

  void hold(u64 n) {
    st.held += n;
    st.peak = std::max(st.peak, st.held);
  }
  void release(u64 n) {
    if (n > st.held)
      throw DevError("overRelease held=" + std::to_string(st.held) + " released=" + std::to_string(n));
    st.held -= n;
  }
  // `readRaw`: one read; the block's records are held until the caller releases them.
  // Returns the block as [first, last) indices into `data`.
  std::pair<u64, u64> readBlock(u64 base, u64 len, u64 i) {
    st.reads += 1;
    u64 a = base + i * P.B, b = base + std::min((i + 1) * P.B, len);
    hold(b - a);
    return {a, b};
  }
  void writeBlock() { st.writes += 1; }

  // `Writer`: records go straight to `out`; `buf` counts those in the current block.
  template <class T>
  struct Writer {
    std::vector<T> out;
    u64 buf = 0;
    u64 count() const { return out.size(); }
  };
  template <class T>
  void push(Writer<T>& w, T a) {
    hold(1);
    w.out.push_back(std::move(a));
    w.buf += 1;
    if (w.buf >= P.B) {  // Lean: `if buf.size < B then keep else write and release`
      writeBlock();
      release(w.buf);
      w.buf = 0;
    }
  }
  template <class T>
  std::vector<T> close(Writer<T>& w) {
    if (w.buf != 0) {
      writeBlock();
      release(w.buf);
      w.buf = 0;
    }
    return std::move(w.out);
  }

  // ---- operations ----

  // `filterMapBlocks`: per input block, read, push the kept records, release.
  template <class U, class T, class F>
  DevStream<U> filterMap(F f, const DevStream<T>& s) {
    Writer<U> w;
    w.out.reserve(s.length());
    for (u64 i = 0; i < numBlocks(s.length()); ++i) {
      auto [a, b] = readBlock(0, s.length(), i);
      for (u64 j = a; j < b; ++j)
        if (std::optional<U> r = f(s.data[j])) push(w, std::move(*r));
      release(b - a);
    }
    return {close(w)};
  }

  // `splitBlocks`: the first ⌊n/2⌋ records to one writer, the rest to another.
  template <class T>
  std::pair<DevStream<T>, DevStream<T>> split(const DevStream<T>& s) {
    u64 half = s.length() / 2;
    Writer<T> w1, w2;
    w1.out.reserve(half);
    w2.out.reserve(s.length() - half);
    for (u64 i = 0; i < numBlocks(s.length()); ++i) {
      auto [a, b] = readBlock(0, s.length(), i);
      for (u64 j = a; j < b; ++j) {
        if (w1.count() < half) push(w1, s.data[j]);
        else push(w2, s.data[j]);
      }
      release(b - a);
    }
    auto b1 = close(w1);
    auto b2 = close(w2);
    return {{std::move(b1)}, {std::move(b2)}};
  }

  // `appendBlocks`: every block of s, then every block of t, through one writer.
  template <class T>
  DevStream<T> append(const DevStream<T>& s, const DevStream<T>& t) {
    Writer<T> w;
    w.out.reserve(s.length() + t.length());
    for (const DevStream<T>* x : {&s, &t})
      for (u64 i = 0; i < numBlocks(x->length()); ++i) {
        auto [a, b] = readBlock(0, x->length(), i);
        for (u64 j = a; j < b; ++j) push(w, x->data[j]);
        release(b - a);
      }
    return {close(w)};
  }

  // `storeBlocks`.
  template <class T>
  DevStream<T> store(const std::vector<T>& l) {
    Writer<T> w;
    w.out.reserve(l.size());
    for (const T& a : l) push(w, a);
    return {close(w)};
  }

  // `loadBlocks`: read, copy, release, block by block. (Lean's `load` requires n ≤ M.)
  template <class T>
  std::vector<T> load(const DevStream<T>& s) {
    std::vector<T> acc;
    acc.reserve(s.length());
    for (u64 i = 0; i < numBlocks(s.length()); ++i) {
      auto [a, b] = readBlock(0, s.length(), i);
      acc.insert(acc.end(), s.data.begin() + a, s.data.begin() + b);
      release(b - a);
    }
    return acc;
  }

  // ---- external merge sort (`sortBlocks`) ----

  // A run: `len` records starting at `start` of a flat array; its blocks are relative to
  // `start` (block j = [start + j·B, start + min((j+1)·B, len))).
  struct Run {
    u64 start, len;
  };

  // `RunReader`: a run, the next block to read, and the current block [blk, blkEnd) with
  // the position of its next record. An exhausted reader has an empty block.
  struct Reader {
    Run run;
    u64 next = 0;
    u64 blk = 0, blkEnd = 0, pos = 0;
    bool hasHead() const { return pos < blkEnd; }
  };

  // `RunReader.advance`: past the head; when the block is used up, release it and read the
  // run's next block.
  void advance(Reader& r) {
    r.pos += 1;
    if (r.pos < r.blkEnd) return;
    release(r.blkEnd - r.blk);
    if (r.next < numBlocks(r.run.len)) {
      auto [a, b] = readBlock(r.run.start, r.run.len, r.next);
      r.next += 1;
      r.blk = a; r.blkEnd = b; r.pos = a;
    } else {
      r.blk = r.blkEnd = r.pos = 0;
    }
  }

  template <class T, class K>
  DevStream<T> sortBy(K key, const DevStream<T>& s) {
    const u64 n = s.length();
    // `formRuns`: read blocks into a buffer (held); when it holds ≥ M records, sort it
    // (stable) and write it as a run (`writeRun`: ⌈size/B⌉ writes, then release the buffer).
    std::vector<T> cur(s.data);
    std::vector<Run> runs;
    u64 bufStart = 0, bufLen = 0;
    auto writeRun = [&] {
      std::stable_sort(cur.begin() + bufStart, cur.begin() + bufStart + bufLen,
                       [&](const T& a, const T& b) { return key(a) < key(b); });
      for (u64 j = 0; j < ceilDiv(bufLen, P.B); ++j) writeBlock();
      release(bufLen);
      runs.push_back({bufStart, bufLen});
    };
    for (u64 i = 0; i < numBlocks(n); ++i) {
      auto [a, b] = readBlock(0, n, i);
      bufLen += b - a;
      if (P.M <= bufLen) {
        writeRun();
        bufStart += bufLen;
        bufLen = 0;
      }
    }
    if (bufLen != 0) writeRun();

    // Merge passes while more than one run is left (Lean: `for _ in [0:runs.size]`).
    std::vector<T> nxt(n);
    const u64 initialRuns = runs.size();
    for (u64 pass = 0; pass < initialRuns; ++pass) {
      if (runs.size() <= 1) continue;
      std::vector<Run> out;
      u64 outPos = 0;
      for (u64 g = 0; g < ceilDiv(runs.size(), P.k); ++g) {
        u64 lo = g * P.k, hi = std::min<u64>((g + 1) * P.k, runs.size());
        Run r = mergeGroup(key, cur, nxt, outPos, runs, lo, hi);
        out.push_back(r);
        outPos += r.len;
      }
      runs = std::move(out);
      std::swap(cur, nxt);
    }
    return {std::move(cur)};
  }

  // `mergeGroup`: merge runs [lo, hi) of `src` into one run written to `dst` at `outPos`.
  // Reads the first block of every run, then repeatedly pushes the head with the smallest
  // key (ties: the earliest run; `bestReader`) and advances its reader.
  template <class T, class K>
  Run mergeGroup(K key, const std::vector<T>& src, std::vector<T>& dst, u64 outPos,
                 const std::vector<Run>& runs, u64 lo, u64 hi) {
    std::vector<Reader> rs;
    u64 total = 0;
    for (u64 g = lo; g < hi; ++g) {
      const Run& run = runs[g];
      total += run.len;
      Reader r{run};
      if (run.len > 0) {
        auto [a, b] = readBlock(run.start, run.len, 0);
        r.next = 1; r.blk = a; r.blkEnd = b; r.pos = a;
      }
      rs.push_back(r);
    }
    // The writer's records go to dst[outPos ..]; counting as `Writer.push`/`close`.
    u64 buf = 0, written = 0;
    for (u64 t = 0; t < total; ++t) {
      // `bestReader`: strict < keeps the earliest reader on equal keys.
      std::size_t best = rs.size();
      u64 kb = 0;
      for (std::size_t j = 0; j < rs.size(); ++j)
        if (rs[j].hasHead()) {
          u64 ka = key(src[rs[j].pos]);
          if (best == rs.size() || ka < kb) { best = j; kb = ka; }
        }
      if (best == rs.size()) continue;  // unreachable: `total` records remain in the readers
      hold(1);
      dst[outPos + written] = src[rs[best].pos];
      written += 1;
      buf += 1;
      if (buf >= P.B) { writeBlock(); release(buf); buf = 0; }
      advance(rs[best]);
    }
    if (buf != 0) { writeBlock(); release(buf); }
    return {outPos, written};
  }

  // ---- merge-join (`mergeJoinBlocks`) ----

  // Each a of `as` gets f(a, first b of `bs` with keyB b == keyA a) or f(a, nullopt).
  // The reader on `bs` moves only past keys below keyA a (`skipBelow`, at most |bs| steps);
  // `bs` blocks never read are counted in `skips`.
  template <class R, class A, class Bt, class KA, class KB, class F>
  DevStream<R> mergeJoin(KA keyA, KB keyB, F f, const DevStream<A>& as, const DevStream<Bt>& bs) {
    Reader r{Run{0, bs.length()}};
    if (as.length() > 0 && bs.length() > 0) {
      auto [a, b] = readBlock(0, bs.length(), 0);
      r.next = 1; r.blk = a; r.blkEnd = b; r.pos = a;
    }
    Writer<R> w;
    w.out.reserve(as.length());
    for (u64 i = 0; i < numBlocks(as.length()); ++i) {
      auto [a, b] = readBlock(0, as.length(), i);
      for (u64 j = a; j < b; ++j) {
        const A& x = as.data[j];
        u64 k = keyA(x);
        for (u64 step = 0; step < bs.length(); ++step) {  // `skipBelow`
          if (!r.hasHead() || !(keyB(bs.data[r.pos]) < k)) break;
          advance(r);
        }
        if (r.hasHead() && keyB(bs.data[r.pos]) == k) push(w, f(x, std::optional<Bt>(bs.data[r.pos])));
        else push(w, f(x, std::optional<Bt>()));
      }
      release(b - a);
    }
    release(r.blkEnd - r.blk);
    st.skips += numBlocks(bs.length()) - r.next;
    return {close(w)};
  }

  // ---- uncharged, for the harness and tests ----

  // `ofList`: `store` with the whole state (counts, held, peak) set back afterwards.
  template <class T>
  DevStream<T> ofList(const std::vector<T>& l) {
    DevStats saved = st;
    DevStream<T> s = store(l);
    st = saved;
    return s;
  }
};

}  // namespace extcc
