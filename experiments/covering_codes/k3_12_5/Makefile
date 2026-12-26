CXX = g++
CXXFLAGS = -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp
SRC = src

.PHONY: all clean

all: search verify_bfs expand_linear fast_search repair pool_search patch lns classic_sa ils

search: $(SRC)/search.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/search.cpp

verify_bfs: $(SRC)/verify_bfs.cpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/verify_bfs.cpp

expand_linear: $(SRC)/expand_linear.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/expand_linear.cpp

fast_search: $(SRC)/fast_search.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/fast_search.cpp

repair: $(SRC)/repair.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/repair.cpp

pool_search: $(SRC)/pool_search.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/pool_search.cpp

patch: $(SRC)/patch.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/patch.cpp

lns: $(SRC)/lns.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/lns.cpp

classic_sa: $(SRC)/classic_sa.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/classic_sa.cpp

ils: $(SRC)/ils.cpp $(SRC)/k3_common.hpp
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/ils.cpp

clean:
	rm -f search verify_bfs expand_linear fast_search repair pool_search patch lns classic_sa ils
