CXX ?= g++
CXXFLAGS ?= -O3 -march=native -fopenmp -std=c++17 -Wall -Wextra -Wno-unused-parameter

.PHONY: all engine clean self-test

all: engine

engine: src/cover_engine.cpp
	$(CXX) $(CXXFLAGS) -o cover_engine src/cover_engine.cpp

self-test: engine
	./cover_engine --self-test
	python3 verify.py --self-test

clean:
	rm -f cover_engine
