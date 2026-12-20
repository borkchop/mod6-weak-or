"""Tamper test helper: flip one coefficient of an orbit or explicit witness, write *_tampered.json."""
import json, sys
p = sys.argv[1]; w = json.load(open(p))
key = 'b' if 'b' in w else 'b_explicit'
w[key][0][1] = 3 - w[key][0][1]
json.dump(w, open(p.replace('.json', '_tampered.json'), 'w'))
print('tampered', key, 'term 0 ->', p.replace('.json', '_tampered.json'))
