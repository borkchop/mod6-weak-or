CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -march=native -Wall -Wextra -Wno-unused-parameter
OMPFLAGS ?= -fopenmp

.PHONY: all clean verify test

all: verify_cpp flip_engine

verify_cpp: verify_cpp.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

flip_engine: flip_engine.cpp
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) -o $@ $<

verify: verify_cpp
	python3 verify_python.py --self-test
	python3 verify_python.py schemes/hopcroft_kerr_40.yml
	./verify_cpp schemes/hopcroft_kerr_40.yml

test: all verify
	./flip_engine --self-test --scheme schemes/hopcroft_kerr_40.yml

clean:
	rm -f verify_cpp flip_engine
