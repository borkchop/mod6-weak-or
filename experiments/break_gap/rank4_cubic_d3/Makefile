CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -pedantic

all: census solve_pair search_columns hunt_thin exact_zerosum verify

census: census.cpp f3cube.hpp
	$(CXX) $(CXXFLAGS) census.cpp -o $@

solve_pair: solve_pair.cpp
	$(CXX) $(CXXFLAGS) solve_pair.cpp -o $@

search_columns: search_columns.cpp f3cube.hpp
	$(CXX) $(CXXFLAGS) search_columns.cpp -o $@

hunt_thin: hunt_thin.cpp f3cube.hpp
	$(CXX) $(CXXFLAGS) hunt_thin.cpp -o $@

exact_zerosum: exact_zerosum.cpp
	$(CXX) $(CXXFLAGS) exact_zerosum.cpp -o $@

verify: verify.cpp
	$(CXX) $(CXXFLAGS) verify.cpp -o $@

.PHONY: all
