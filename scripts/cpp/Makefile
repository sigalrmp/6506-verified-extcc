# C++ port of the workload generators, the simulated block device and Algorithm CC.
# Plain Makefile; C++20, no dependencies. See README.md.

CXX ?= clang++
CXXFLAGS ?= -std=c++20 -O2 -Wall -Wextra -pedantic
BUILD := build

COMMON := src/workload.cpp src/specs.cpp
HEADERS := $(wildcard src/*.hpp)

JOBS ?= 8

.PHONY: all test test-gen test-unit test-main mutants timing clean

all: $(BUILD)/gen $(BUILD)/check_main $(BUILD)/unit $(BUILD)/time_main

$(BUILD)/gen: src/gen_main.cpp $(COMMON) $(HEADERS) | $(BUILD)
	$(CXX) $(CXXFLAGS) -o $@ src/gen_main.cpp $(COMMON)

$(BUILD)/check_main: src/check_main.cpp $(COMMON) $(HEADERS) | $(BUILD)
	$(CXX) $(CXXFLAGS) -o $@ src/check_main.cpp $(COMMON) -lpthread

$(BUILD)/unit: src/unit_main.cpp $(COMMON) $(HEADERS) | $(BUILD)
	$(CXX) $(CXXFLAGS) -o $@ src/unit_main.cpp $(COMMON)

$(BUILD)/time_main: src/time_main.cpp $(COMMON) $(HEADERS) | $(BUILD)
	$(CXX) $(CXXFLAGS) -o $@ src/time_main.cpp $(COMMON)

$(BUILD):
	mkdir -p $(BUILD)

# Every check; each prints what it compared and PASS/FAIL.
test: test-gen test-unit test-main

# Generated graphs and the `main` spec grid against stored Lean output.
test-gen: $(BUILD)/gen
	./tests/check_gen.sh

# Per-operation unit checks (mirroring the Lean device tests), and exact device counters
# and cc forests against the Lean device (tests/lean_ops.txt, from lean/DumpOps.lean).
test-unit: $(BUILD)/unit
	./$(BUILD)/unit
	@./$(BUILD)/unit dump-ops > $(BUILD)/cpp_ops.txt; \
	if cmp -s $(BUILD)/cpp_ops.txt tests/lean_ops.txt; then \
	  echo "PASS unit/lean-ops: $$(wc -l < tests/lean_ops.txt | tr -d ' ') lines of exact counters (reads writes held peak skips) and cc forests identical to the Lean device's"; \
	else \
	  echo "FAIL unit/lean-ops: $$(diff $(BUILD)/cpp_ops.txt tests/lean_ops.txt | grep -c '^>') lines differ from the Lean device's (diff $(BUILD)/cpp_ops.txt tests/lean_ops.txt)"; exit 1; \
	fi

# Every row of main.csv reproduced, the oracle, and the base-order invariance (about 30 s
# on 8 threads).
test-main: $(BUILD)/check_main
	./$(BUILD)/check_main --jobs $(JOBS) --orders 2>/dev/null

# Not part of `test`: device mutants must each change tests/lean_ops.txt (about a minute).
mutants: all
	python3 tests/mutate.py

# Not part of `test`: time every run of the main sweep, sequentially (a few minutes).
# Run on a quiet machine; see README.
timing: $(BUILD)/time_main
	mkdir -p out
	uptime | tee out/cpp-main-load.txt
	./$(BUILD)/time_main --reps 3 --out out/cpp-main.csv
	uptime | tee -a out/cpp-main-load.txt
	python3 tests/timing_summary.py out/cpp-main.csv

clean:
	rm -rf $(BUILD)
