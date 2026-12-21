CXX = g++
CXXFLAGS = -O3 -march=native -std=c++17 -fopenmp -Wall

all: engine verify

engine: engine.cpp
	$(CXX) $(CXXFLAGS) engine.cpp -o engine

verify: verify.cpp
	$(CXX) $(CXXFLAGS) verify.cpp -o verify

clean:
	rm -f engine verify

.PHONY: all clean
