// Port of the charges in `ExtCC/Cost.lean`, the recurrence `ccBound` (`ExtCC/Proofs/CCBound.lean`)
// and the closed form of `time_cc_le_affine` as Bench computes it (`closedD`, `closedForm`).
#pragma once

#include <cstdint>

namespace extcc {

using u64 = std::uint64_t;

// Mathlib's `n ⌈/⌉ d` on `Nat` (d > 0 here).
inline u64 ceilDiv(u64 n, u64 d) { return (n + d - 1) / d; }

// Mathlib's `Nat.clog b n`: the least m with n ≤ b^m (0 when b ≤ 1 or n ≤ 1).
inline u64 clog(u64 b, u64 n) {
  if (b <= 1) return 0;
  u64 m = 0, p = 1;
  while (p < n) { p *= b; ++m; }
  return m;
}

// `Machine`: memory M, block size B, merge fan-in k, sort constant c (all in records).
struct Machine {
  u64 M, B, k, c;

  // `Bench.machine?`'s constraints: B ≥ 1, k ≥ 2, c ≥ 2, B ∣ M, (k + 1)·B ≤ M.
  bool valid() const { return B > 0 && k >= 2 && c >= 2 && M % B == 0 && (k + 1) * B <= M; }

  u64 scan(u64 n) const { return ceilDiv(n, B); }
  u64 sort(u64 n) const { return c * scan(n) * (1 + clog(k, ceilDiv(n, M))); }

  u64 baseCost(u64 n) const { return scan(n) + scan(2 * n); }

  // ov(n), term for term as `stepCost` in CCBound.lean.
  u64 stepCost(u64 n) const {
    u64 h = n - n / 2;
    return (scan(n) + scan(n / 2) + scan(h)) +
           (sort(n) + 2 * sort(h) + 2 * (2 * scan(h) + scan(n)) + 2 * scan(h)) +
           (sort(2 * h) + 2 * sort(n) + 2 * (2 * scan(n) + scan(2 * h))) +
           (scan(2 * h) + scan(n) + scan(2 * n));
  }

  // T(n) = baseCost n if n ≤ M, else 2·T(⌈n/2⌉) + stepCost n.
  u64 ccBound(u64 n) const {
    if (n <= M) return baseCost(n);
    return 2 * ccBound(n - n / 2) + stepCost(n);
  }

  u64 closedD(u64 n) const { return clog(2, ceilDiv(n, M)); }
  u64 closedForm(u64 n) const { return (200 + 64 * closedD(n)) * sort(n); }
};

}  // namespace extcc
