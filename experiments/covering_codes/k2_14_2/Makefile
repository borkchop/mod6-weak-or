CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -march=native -Wall -Wextra -Wno-unused-parameter

.PHONY: all clean verify-tools

all: search verify_bfs

search: search.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

verify_bfs: verify_bfs.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

clean:
	rm -f search verify_bfs
