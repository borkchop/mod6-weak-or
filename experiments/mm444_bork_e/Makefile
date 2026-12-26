CXX ?= g++
CXXFLAGS ?= -O3 -march=native -fopenmp -std=c++20 -Wall -Wextra -Wno-unused-function

.PHONY: all clean selftest

all: coldstart als46 repair46

coldstart: coldstart.cpp seeds.hpp gf2.hpp local_sat.hpp
	$(CXX) $(CXXFLAGS) -o $@ coldstart.cpp

als46: als46.cpp gf2.hpp seeds.hpp
	$(CXX) $(CXXFLAGS) -o $@ als46.cpp

repair46: repair46.cpp gf2.hpp
	$(CXX) $(CXXFLAGS) -o $@ repair46.cpp

selftest: coldstart als46
	./coldstart --selftest
	./als46 --selftest

clean:
	rm -f coldstart als46
