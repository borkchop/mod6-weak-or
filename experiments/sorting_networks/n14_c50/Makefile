CXX := g++
CXXFLAGS := -O3 -std=c++17 -mavx2 -mbmi -mpopcnt -Wall -Wextra
OMP := -fopenmp

.PHONY: all clean test

all: search repair sat_finish verify scan_deletions bench_fast prefix_hunt lns scan_c52

search: search.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) $(OMP) -o $@ search.cpp

repair: repair.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) $(OMP) -o $@ repair.cpp

sat_finish: sat_finish.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) -o $@ sat_finish.cpp

verify: verify.cpp common.hpp
	$(CXX) $(CXXFLAGS) -o $@ verify.cpp

scan_deletions: scan_deletions.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) $(OMP) -o $@ scan_deletions.cpp

bench_fast: bench_fast.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) -o $@ bench_fast.cpp

prefix_hunt: prefix_hunt.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) $(OMP) -o $@ prefix_hunt.cpp

lns: lns.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) $(OMP) -o $@ lns.cpp

scan_c52: scan_c52.cpp eval.hpp eval_fast.hpp common.hpp
	$(CXX) $(CXXFLAGS) $(OMP) -o $@ scan_c52.cpp

test: verify bench_fast
	python3 verify.py data/known51.txt; test $$? -eq 1
	./verify data/known51.txt; test $$? -eq 1
	./bench_fast

clean:
	rm -f search repair sat_finish verify scan_deletions bench_fast bench_eval
