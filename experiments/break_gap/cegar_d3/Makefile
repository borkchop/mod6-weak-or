CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -pedantic

all: sweep verify profile_scan

sweep: sweep.cpp
	$(CXX) $(CXXFLAGS) -pthread $< -o $@

verify: verify.cpp
	$(CXX) $(CXXFLAGS) $< -o $@

profile_scan: profile_scan.cpp
	$(CXX) $(CXXFLAGS) $< -o $@

.PHONY: all
