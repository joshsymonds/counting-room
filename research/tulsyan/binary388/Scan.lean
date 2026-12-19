import Profiles

namespace BinaryGrid.Six

def edges : ℕ → ℤ
  | 0 => 0
  | k+1 => edges k + k

def waste (d : ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => waste d k + loss d k + 16*(edges k*d/16)

def Counts (d l : ℤ) := ∀ n : ℕ, n ≤ 16 → edges n*l ≤ 256 + waste d n

/-- Choose one complete graph for each third drop. -/
def vertices (d : ℤ) : ℕ :=
  if d = 0 then 14 else if d = 1 then 13 else if d = 2 then 10 else
  if d ≤ 4 then 8 else if d ≤ 6 then 7 else if d ≤ 11 then 6 else if d ≤ 26 then 5 else 4

def ceilingL (d : ℤ) : ℤ :=
  let n := vertices d
  (256 + waste d n) / edges n

theorem graphBound {d l : ℤ} (p : Counts d l) : l ≤ ceilingL d := by
  have hn : vertices d ≤ 16 ∧ 0 < edges (vertices d) := by
    unfold vertices
    split_ifs <;> decide
  apply (Int.le_ediv_iff_mul_le hn.2).mpr
  rw [mul_comm]
  exact p _ hn.1

def up (x n : ℤ) := 16*((x+16*n-1)/(16*n))

def sixLow (x z : ℤ) :=
  max (up (x+3*z-256) 3) (max ((up (x+2*z-256) 2+up (x+4*z-256) 4)/2)
    ((2*up (x+2*z-256) 2+up (x+5*z-256) 5)/3))

def order (d : ℤ) : ℕ :=
  if d ≤ 1 then 10 else if d = 2 then 8 else if d = 3 then 7 else
  if d = 4 ∨ d = 6 then 6 else if d = 5 ∨ d = 7 then 5 else 4

theorem order_le (d : ℤ) : order d ≤ 10 := by unfold order; split_ifs <;> decide

def profit (d l c : ℤ) := edges (order d)*(l-d-c) - waste d (order d)
def bonus (d l c : ℤ) := profit d l c - 16*(edges (order d)*d/16)

/-- m,x are lower bounds, stop bounds x from above. h rounds the pair up.
L bounds the unrounded pair from above and k bounds the triple from below. -/
def reject (z d L h k extra stop : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => false
  | n+1, m, x =>
    let v := up (x+2*z-256) 2
    if x > stop ∨ m > 85 ∨ z < m+d+k+h ∨
        7*x+3*v+10*m+27*d+17*k > 1163+15*z then true
    else
      let m' := (2*x+sixLow x z-5*z+6*d+4*k+119)/3
      let m'' := (extra+v+2*d+2*z-2*L+376-2*stop)/4
      let a := 3*z-16*((2*(z-m)-3*d-2*k)/16)-L+(h-L+1)/2
      let b := (3*z+4*m+max (12*d+3*up (x+z-256) 1+11*k) (9*d+3*v+8*k)
        -6*L+377)/5
      reject z d L h k extra stop n (max m (max m' m'')) (max a b)

def every (f : ℤ → Bool) (lo : ℤ) : ℕ → Bool
  | 0 => true
  | n+1 => f (lo+n) && every f lo n

def run (z d L h k extra lo start stop : ℤ) :=
  let m := max lo (73+36*d-12*L)
  reject z d L h k extra stop 18 m (max start (z+2*m+3*d-L))

def exactPair (z d l h c : ℤ) :=
  let e := bonus d l c
  let base := max 54 (max ((e+379)/7) ((profit d l c+380)/8))
  run z d l h c e base 0 256 ||
    (run z d l h c e base 0 (352-z) && run z d l h c e base (353-z) 256)

/-- First try an upper bound for l and a lower bound for c. Refine only on failure. -/
def refinePairs (z d h : ℤ) : ℕ → ℤ → Bool
  | 0, _ => false
  | n+1, L =>
    decide (L < h-15 ∨ L < 3*d-1) || run z d L h 0 0 54 0 256 ||
      (exactPair z d L h 0 &&
        (run z d L h 1 0 54 0 256 ||
          (exactPair z d L h 1 && run z d L h 2 0 54 0 256)) &&
        refinePairs z d h n (L-1))

def band (d C j : ℤ) :=
  let h := 16*j
  let L := min h C
  let lo := max 54 (73+36*d-12*L)+d+h
  if L < 3*d-1 then true else
    every (fun z => refinePairs z d h 8 L) lo (116+L-2*d-lo).toNat

def sweep (d : ℤ) :=
  let C := ceilingL d
  every (band d C) 0 (((C+15)/16).toNat+1)

set_option maxHeartbeats 12000000 in
theorem checked : every sweep 0 27 = true := by decide +kernel
end BinaryGrid.Six
