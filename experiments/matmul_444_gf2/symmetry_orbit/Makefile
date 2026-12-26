CXX ?= g++
CXXFLAGS ?= -O3 -std=c++20 -fopenmp -Wall -Wextra -march=native
LDFLAGS ?= -fopenmp

.PHONY: all clean seeds selftest

all: orbit_search

orbit_search: orbit_search.cpp
	$(CXX) $(CXXFLAGS) -o $@ $< $(LDFLAGS)

seeds:
	python3 seeds.py --out seeds

selftest: orbit_search seeds
	python3 verify_gf2_444.py seeds/constructed/strassen2_r49.json
	python3 verify_gf2_444.py seeds/constructed/strassen2_r49.txt
	./orbit_search --seeds seeds --selftest

clean:
	rm -f orbit_search
