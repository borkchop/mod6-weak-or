CXX ?= g++
CXXFLAGS ?= -O3 -march=native -fopenmp -std=c++20 -Wall -Wextra -Wno-unused-function

.PHONY: all clean selftest seeds

all: harvest verify_pool classify_pool

harvest: harvest.cpp gf2.hpp
	$(CXX) $(CXXFLAGS) -o $@ harvest.cpp

verify_pool: verify_pool.cpp gf2.hpp
	$(CXX) $(CXXFLAGS) -o $@ verify_pool.cpp

classify_pool: classify_pool.cpp gf2.hpp
	$(CXX) -O3 -march=native -std=c++20 -Wall -Wextra -Wno-unused-function -o $@ classify_pool.cpp

selftest: harvest
	./harvest --selftest

seeds:
	python3 collect_seeds.py

clean:
	rm -f harvest
