CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -pthread -Wall -Wextra

.PHONY: all engine verify self-test clean

all: engine

engine: src/cover_engine.cpp
	$(CXX) $(CXXFLAGS) -o cover_engine src/cover_engine.cpp

verify: 
	python3 verify_covering.py --self-test

self-test: engine verify
	./cover_engine --self-test

clean:
	rm -f cover_engine
