CXX = g++
CXXFLAGS = -O3 -march=native -mavx2 -fopenmp -std=c++17

all: engine verify

engine: engine.cpp
	$(CXX) $(CXXFLAGS) -o engine engine.cpp

verify: verify.cpp
	$(CXX) $(CXXFLAGS) -o verify verify.cpp

clean:
	rm -f engine verify
