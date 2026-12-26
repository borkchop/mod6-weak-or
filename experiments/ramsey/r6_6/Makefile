CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -pthread -Wall -Wextra -Wno-unused-parameter

SRC = src
BIN = bin

.PHONY: all clean test

all: $(BIN)/search $(BIN)/verify_bk $(BIN)/count

$(BIN):
	mkdir -p $(BIN)

$(BIN)/search: $(SRC)/search.cpp $(SRC)/graph.hpp $(SRC)/construct.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/search.cpp

$(BIN)/verify_bk: $(SRC)/verify_bk.cpp | $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/verify_bk.cpp

$(BIN)/count: $(SRC)/count.cpp $(SRC)/graph.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC)/count.cpp

test: all
	$(BIN)/search --mode selftest --outdir .
	./bin/search --mode paley --seconds 1 --outdir . || true

clean:
	rm -rf $(BIN)
