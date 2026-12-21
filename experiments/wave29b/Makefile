CXX ?= g++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra

.PHONY: all verify clean

all: bridge

bridge: bridge.cpp
	$(CXX) $(CXXFLAGS) -o bridge bridge.cpp

verify: bridge
	python3 -B verify.py

clean:
	rm -f bridge
