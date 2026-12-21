CXX = g++
CC = gcc
CXXFLAGS = -O3 -march=native -std=c++17 -fopenmp -Wall
CFLAGS = -O3 -march=native -Wall

.PHONY: all clean run

all: engine verify

engine: engine.cpp
	$(CXX) $(CXXFLAGS) -o engine engine.cpp

verify: verify.c
	$(CC) $(CFLAGS) -o verify verify.c

clean:
	rm -f engine verify witness.txt
