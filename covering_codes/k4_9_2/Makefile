CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -Wall -Wextra -pthread

.PHONY: all clean test seeds

all: search

search: search.cpp
	$(CXX) $(CXXFLAGS) -o search search.cpp

seeds: 
	python3 verify_covering.py --self-test
	python3 construct_seeds.py --seed 1

test: search seeds
	./search --mode selftest
	python3 verify_covering.py --n 8 --R 2 --code seeds/octacode_n8_M256.txt --expect-M 256
	python3 verify_covering.py --n 9 --R 2 --code seeds/seed_octacode_ext_M1024.txt --expect-M 1024
	python3 verify_covering.py --n 9 --R 2 --code seeds/seed_f4_linear_M1024.txt --expect-M 1024

clean:
	rm -f search
