/-
Kernel-checkable search for degree-2 obstructions on eight odd vertices.

Vertices are `0,…,7`. Labels `c_i ∈ {0,1,2}` are packed two bits each.
An edge bit `1` means the pair value `2`, and bit `0` means the pair value `1`.
Pair `(i,j)` with `i < j` occupies bit
`i * 7 - i * (i - 1) / 2 + (j - i - 1)`.
-/

import Mathlib

set_option maxRecDepth 20000

namespace Mod6Statements
namespace CutM6Exact

def pairIdx (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a * 7 - a * (a - 1) / 2 + (b - a - 1)

def edge (bits i j : Nat) : Nat :=
  if (bits >>> pairIdx i j) &&& 1 == 1 then 2 else 1

def labAt (labs i : Nat) : Nat := (labs >>> (2 * i)) &&& 3

/-- Interpolation value `E(S) - (|S| - 2) c(S)` modulo `3`. -/
def bOn (labs bits : Nat) (S : List Nat) : Nat :=
  let k := S.length
  let cs := S.foldl (fun acc i => acc + labAt labs i) 0
  let es := S.foldl (fun acc i =>
    acc + S.foldl (fun acc2 j => if i < j then acc2 + edge bits i j else acc2) 0) 0
  let km2 := (k + 1) % 3
  ((es % 3) + 3 - (km2 * (cs % 3)) % 3) % 3

def bitOn (mask i : Nat) : Bool := (mask >>> i) &&& 1 == 1

def vertsOf (n mask : Nat) : List Nat :=
  (List.range n).filter fun i => bitOn mask i

/-- Every even subset of `{0,…,v}` that contains `v` has nonzero `b`. -/
def okNew (labs bits v : Nat) : Bool :=
  (List.range (2 ^ (v + 1))).all fun mask =>
    if bitOn mask v then
      if (vertsOf (v + 1) mask).length % 2 == 0 then
        bOn labs bits (vertsOf (v + 1) mask) != 0
      else true
    else true

def keyOf (labs bits : Nat) : Nat := labs * 2 ^ 28 + bits

def memKey (fuel : Nat) (xs : List Nat) (k : Nat) : Bool :=
  match fuel, xs with
  | 0, _ => false
  | _, [] => false
  | fuel + 1, _ =>
    let mid := xs.length / 2
    match xs[mid]? with
    | none => false
    | some m =>
      if k == m then true
      else if k < m then memKey fuel (xs.take mid) k
      else memKey fuel (xs.drop (mid + 1)) k

/-- Search vertices `v,…,target-1`. At depth `target`, succeed only when the
packed state occurs in `keys`. -/
def coverUntil (target : Nat) (keys : List Nat) (fuel v labs bits prev : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if v == target then memKey 20 keys (keyOf labs bits)
    else
      (List.range 3).all fun L =>
        if L < prev then true
        else
          let labs' := labs ||| (L <<< (2 * v))
          (List.range (2 ^ v)).all fun eb =>
            let bits' := (List.range v).foldl (fun bits i =>
              if (eb >>> i) &&& 1 == 1 then bits ||| (1 <<< pairIdx i v) else bits) bits
            if okNew labs' bits' v then
              coverUntil target keys fuel (v + 1) labs' bits' L
            else true

def coverWith (keys : List Nat) (fuel v labs bits prev : Nat) : Bool :=
  coverUntil 7 keys fuel v labs bits prev

/-- Try to add an eighth odd vertex. Returns `true` when some extension keeps
every nonempty even set nonzero. -/
def extendB8 (labs bits prev : Nat) : Bool :=
  (List.range 3).any fun L =>
    if L < prev then false
    else
      let labs' := labs ||| (L <<< 14)
      (List.range 128).any fun eb =>
        let bits' := (List.range 7).foldl (fun bits i =>
          if (eb >>> i) &&& 1 == 1 then bits ||| (1 <<< pairIdx i 7) else bits) bits
        okNew labs' bits' 7

/-- Edge value when vertex `7` is the unique even vertex. Pairs among
`{0,…,6}` stay in `{1,2}`; edges to `7` are packed two bits each and may be
`0`. A packed trit `3` is congruent to `0` modulo `3`. -/
def edgeA1 (bits bitsA i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  if b == 7 then (bitsA >>> (2 * a)) &&& 3
  else edge bits i j

/-- Interpolation value using the mixed `|B| = 7`, `|A| = 1` edge packing. -/
def bOnA1 (labs bits bitsA : Nat) (S : List Nat) : Nat :=
  let k := S.length
  let cs := S.foldl (fun acc i => acc + labAt labs i) 0
  let es := S.foldl (fun acc i =>
    acc + S.foldl (fun acc2 j => if i < j then acc2 + edgeA1 bits bitsA i j else acc2) 0) 0
  let km2 := (k + 1) % 3
  ((es % 3) + 3 - (km2 * (cs % 3)) % 3) % 3

/-- Every even `T ⊆ {0,…,k-1}` has `b(T ∪ {7}) ≠ 0`. Edges from `7` to
`{0,…,k-1}` must already be packed in `bitsA`. -/
def okA1New (labs bits bitsA k : Nat) : Bool :=
  (List.range (2 ^ k)).all fun mask =>
    if (vertsOf k mask).length % 2 == 0 then
      bOnA1 labs bits bitsA (vertsOf k mask ++ [7]) != 0
    else true

/-- Assign edges from vertex `7` to vertices `i,…,6`, pruning as soon as a
completed even set through `7` evaluates to zero. -/
def searchA1 (fuel labs bits bitsA i : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if i == 7 then true
    else
      (List.range 3).any fun val =>
        let bitsA' := bitsA ||| (val <<< (2 * i))
        if okA1New labs bits bitsA' (i + 1) then
          searchA1 fuel labs bits bitsA' (i + 1)
        else false

/-- Try to add one even vertex after seven odd vertices. -/
def extendA1 (labs bits : Nat) : Bool :=
  (List.range 3).any fun L =>
    let labs' := labs ||| (L <<< 14)
    if okA1New labs' bits 0 0 then searchA1 8 labs' bits 0 0 else false

end CutM6Exact
end Mod6Statements
