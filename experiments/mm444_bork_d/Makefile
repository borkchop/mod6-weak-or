CXX ?= g++
CXXFLAGS ?= -O3 -std=c++20 -march=native -fopenmp -Wall -Wextra

.PHONY: all clean test

all: lns_engine koszul_bound

lns_engine: lns_engine.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

koszul_bound: koszul_bound.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

clean:
	rm -f lns_engine koszul_bound

test: lns_engine koszul_bound
	python3 sat_rank.py --selftest
	./lns_engine --pool seeds/pool_rank47.txt --out . --mode selftest
	./koszul_bound /dev/null /tmp/koszul_selftest.jsonl
	python3 verify_gf2_444.py certificates/alphatensor_r47.json
