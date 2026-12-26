CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -Wall -Wextra -pthread

.PHONY: all engine verify repair clean test

all: engine verify repair sa95 setcover

engine: src/engine.cpp
	$(CXX) $(CXXFLAGS) -o engine src/engine.cpp

verify: src/verify.cpp
	$(CXX) $(CXXFLAGS) -o verify_cpp src/verify.cpp

repair: src/repair.cpp
	$(CXX) $(CXXFLAGS) -o repair src/repair.cpp

sa95: src/sa95.cpp
	$(CXX) $(CXXFLAGS) -o sa95 src/sa95.cpp

setcover: src/setcover.cpp
	$(CXX) $(CXXFLAGS) -o setcover src/setcover.cpp

test: engine verify
	./verify_cpp --self-test
	python3 verify.py --self-test
	./engine --self-test

clean:
	rm -f engine verify_cpp repair sa95 setcover
