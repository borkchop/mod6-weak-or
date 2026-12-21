CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -march=native -fopenmp -Wall -Wno-unused-function

.PHONY: all clean

all: search verify

search: search.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

verify: verify.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

clean:
	rm -f search verify
