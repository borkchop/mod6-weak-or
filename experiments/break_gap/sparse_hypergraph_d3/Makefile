CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -fopenmp -Wall -Wextra -Wno-unused-parameter

.PHONY: all clean

all: search verify

search: search.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

verify: verify.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

clean:
	rm -f search verify
