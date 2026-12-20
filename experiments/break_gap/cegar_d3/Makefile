CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -pedantic

all: sweep verify

sweep: sweep.cpp
	$(CXX) $(CXXFLAGS) -pthread $< -o $@

verify: verify.cpp
	$(CXX) $(CXXFLAGS) $< -o $@

.PHONY: all
