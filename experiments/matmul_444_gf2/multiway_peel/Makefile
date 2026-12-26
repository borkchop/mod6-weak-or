CXX = g++
CXXFLAGS = -O3 -std=c++20 -fopenmp -Wall -Wextra -Wno-unused-parameter

all: multiway_collapse peel_siege

multiway_collapse: multiway_collapse.cpp gf2_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ multiway_collapse.cpp

peel_siege: peel_siege.cpp gf2_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ peel_siege.cpp

clean:
	rm -f multiway_collapse peel_siege

.PHONY: all clean
