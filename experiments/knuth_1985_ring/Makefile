CXX = g++
CXXFLAGS = -O3 -std=c++20 -Wall -Wextra -Wno-unused-parameter

BIN = bin
SRC = src

.PHONY: all clean

CADICAL_DIR ?= /tmp/solvers/cadical
CADICAL_INC = $(CADICAL_DIR)/src
CADICAL_LIB = $(CADICAL_DIR)/build/libcadical.a

all: $(BIN)/verify $(BIN)/cnf $(BIN)/decode_model $(BIN)/local_search $(BIN)/cegar

$(BIN)/verify: $(SRC)/verify.cpp $(SRC)/ring.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/verify.cpp

$(BIN)/cnf: $(SRC)/cnf.cpp $(SRC)/ring.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/cnf.cpp

$(BIN)/decode_model: $(SRC)/decode_model.cpp $(SRC)/ring.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/decode_model.cpp

$(BIN)/local_search: $(SRC)/local_search.cpp $(SRC)/ring.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/local_search.cpp

$(BIN)/cegar: $(SRC)/cegar.cpp $(SRC)/ring.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) -I$(CADICAL_INC) -o $@ $(SRC)/cegar.cpp $(CADICAL_LIB)

$(BIN):
	mkdir -p $(BIN)

clean:
	rm -rf $(BIN)
