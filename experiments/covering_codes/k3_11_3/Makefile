CXX = g++
CXXFLAGS = -O3 -march=native -fopenmp -std=c++17 -Wall -Wextra

.PHONY: all clean test-linear

all: solver verify

solver: solver.cpp
	$(CXX) $(CXXFLAGS) solver.cpp -o solver

verify: verify.cpp
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra verify.cpp -o verify

clean:
	rm -f solver verify

test-linear: solver verify
	python3 - <<'PY'
	from analyze_linear_seed import linear_code, encode
	words = [''.join(map(str,w)) for w in linear_code()]
	open('/tmp/linear243.txt','w').write('\n'.join(words)+'\n')
	print(len(words))
	PY
	./verify /tmp/linear243.txt 243
	python3 verify.py /tmp/linear243.txt --expect-M 243 --skip-deletion
