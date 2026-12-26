CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -fopenmp -Wall -Wextra -Wno-unused-parameter
LDFLAGS ?= -fopenmp

.PHONY: all clean test

all: engine

engine: src/engine.cpp
	$(CXX) $(CXXFLAGS) -o engine src/engine.cpp $(LDFLAGS)

clean:
	rm -f engine

test: engine
	python3 verify_covering.py --self-test
	./engine yates-self-test
	./engine local-self-test
