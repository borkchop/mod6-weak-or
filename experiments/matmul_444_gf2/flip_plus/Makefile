CXX ?= g++
CXXFLAGS ?= -O3 -march=native -mavx2 -fopenmp -std=c++20 -Wall -Wextra -Wno-unused-function

.PHONY: all clean selftest

all: flip_plus_siege

flip_plus_siege: flip_plus_siege.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

selftest: flip_plus_siege
	./flip_plus_siege --selftest

clean:
	rm -f flip_plus_siege
