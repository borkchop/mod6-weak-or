CXX ?= c++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
CADICAL ?= ./cadical
DRAT_TRIM ?= drat-trim

search: search.cpp sat.hpp
	$(CXX) $(CXXFLAGS) -I$(CADICAL)/src search.cpp $(CADICAL)/build/libcadical.a -o $@

.PHONY: clean
clean:
	rm -f search
