CXX = g++
CXXFLAGS = -O3 -march=native -fopenmp -std=c++20 -Wall -Wextra -Wno-unused-parameter

all: collapse_engine

collapse_engine: collapse_engine.cpp
	$(CXX) $(CXXFLAGS) -o $@ collapse_engine.cpp

clean:
	rm -f collapse_engine

.PHONY: all clean
