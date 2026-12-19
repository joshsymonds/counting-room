import Scan

namespace BinaryGrid.Six

/-- d = b-c. The last four bounds use the full triple dimension c. -/
structure Test (m z d c l x t : ℤ) : Prop where
  nn : 0 ≤ d
  lp : 0 ≤ l
  triple : 0 ≤ c
  top : m ≤ 85
  single : m ≤ t
  counts : Counts d l
  graph : profit d l c ≤ t
  extra : bonus d l c+m ≤ t
  mixed : max 0 (bonus d l c)+up (x+2*z-256) 2+2*d+2*z+4*m-2*l-2*x ≤ t
  pair : 16*((l+15)/16) ≤ z-m-d-c
  xpos : 0 ≤ x
  cap : x ≤ 256
  joint : 2*(3*z-l-x)-l+16*((l+15)/16) ≤ 32*((2*(z-m)-3*d-2*c)/16)
  same : 3*up (x+z-256) 1+3*z+12*m+12*d+11*c-6*l-5*x ≤ t
  apart : 3*up (x+2*z-256) 2+3*z+12*m+9*d+8*c-6*l-5*x ≤ t
  four : 3*up (x+2*z-256) 2-15*z+18*m+27*d+17*c+7*x-1536 ≤ t
  split : sixLow x z-5*(z-m)+6*d+4*c+2*x-256 ≤ t

theorem useEvery {f : ℤ → Bool} {lo i : ℤ} {n : ℕ}
    (a : every f lo n = true) (b : lo ≤ i) (c : i < lo+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at a
    by_cases h : i = lo+n
    · rw [h]; exact a.1
    exact ih a.2 (by omega)

variable {m z d c l x t : ℤ}

private theorem inc6 {b : ℤ} (hb : b ≤ x) : sixLow b z ≤ sixLow x z := by
  unfold sixLow up
  apply max_le_max
  · omega
  · have : (b+4*z-256+16*4-1)/64 ≤ (x+4*z-256+16*4-1)/64 := by omega
    have : (b+5*z-256+16*5-1)/80 ≤ (x+5*z-256+16*5-1)/80 := by omega
    have : (b+2*z-256+16*2-1)/32 ≤ (x+2*z-256+16*2-1)/32 := by omega
    omega

private theorem sound (p : Test m z d c l x t) (bad : t ≤ 8*m-373)
    {L k E T : ℤ} (hl : l ≤ L) (hc : k ≤ c) (he : E ≤ max 0 (bonus d l c))
    (ht : x ≤ T) (n : ℕ) {a b : ℤ} (ha : a ≤ m) (hb : b ≤ x) :
    reject z d L (16*((l+15)/16)) k E T n a b = false := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [reject]
    dsimp only
    split
    · have := p.top
      have := p.pair
      have := p.four
      unfold up at *
      omega
    apply ih
    · have := p.split
      have := inc6 (z:=z) hb
      have := p.mixed
      unfold up at *
      omega
    apply max_le
    · have := p.joint
      have : (2*(z-m)-3*d-2*c)/16 ≤ (2*(z-a)-3*d-2*k)/16 := by omega
      omega
    · have := p.same
      have := p.apart
      unfold up at *
      omega

private theorem box (p : Test m z d c l x t) (bad : t ≤ 8*m-373) :
    54 ≤ m ∧ 73+36*d-12*l ≤ m ∧ 3*d-1 ≤ l ∧ d ≤ 26 ∧ z ≤ 115+l-2*d := by
  have a := p.apart
  have b := p.split
  have r : up (x+3*z-256) 3 ≤ sixLow x z := le_max_left _ _
  have s := p.same
  unfold up at a r s
  have := p.top
  have := p.single
  have := p.triple
  have := p.nn
  have h : 3*d-1 ≤ l := by omega
  have small := p.counts 5 (by decide)
  norm_num [edges,waste,loss] at small
  have := p.cap
  omega

private theorem runFalse (p : Test m z d c l x t) (bad : t ≤ 8*m-373)
    {L k E lo start stop : ℤ} (hl : l ≤ L) (hc : k ≤ c) (he : E ≤ max 0 (bonus d l c))
    (hm : lo ≤ m) (hs : start ≤ x) (ht : x ≤ stop) :
    run z d L (16*((l+15)/16)) k E lo start stop = false := by
  have := (box p bad).2.1
  have := p.joint
  have := p.triple
  unfold run
  apply sound p bad hl hc he ht <;> omega

private theorem exactFalse (p : Test m z d c l x t) (bad : t ≤ 8*m-373) :
    exactPair z d l (16*((l+15)/16)) c = false := by
  have := (box p bad).1
  have := p.graph
  have := p.extra
  unfold exactPair
  dsimp only
  have hm : max 54 (max ((bonus d l c+379)/7) ((profit d l c+380)/8)) ≤ m := by omega
  have f {i j : ℤ} (a : i ≤ x) (b : x ≤ j) := runFalse p bad le_rfl le_rfl (le_max_right 0 _) hm a b
  rw [f p.xpos p.cap, Bool.false_or]
  by_cases low : x ≤ 352-z
  · rw [f p.xpos low,Bool.false_and]
  rw [f (show 353-z ≤ x by omega) p.cap,Bool.and_false]

private theorem refineFalse (p : Test m z d c l x t) (bad : t ≤ 8*m-373)
    (n : ℕ) {L : ℤ} (hl : l ≤ L) :
    refinePairs z d (16*((l+15)/16)) n L = false := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hm,_,hd,_,_⟩ := box p bad
    have f {k : ℤ} (hk : k ≤ c) := runFalse p bad hl hk (le_max_left 0 _) hm p.xpos p.cap
    rw [refinePairs,decide_eq_false (by omega),Bool.false_or,f p.triple,Bool.false_or]
    by_cases eq : l = L
    · have := p.triple
      by_cases a : c = 0
      · subst L c
        rw [exactFalse p bad,Bool.false_and,Bool.false_and]
      rw [f (k:=1) (by omega),Bool.false_or]
      by_cases b : c = 1
      · subst L c
        rw [exactFalse p bad,Bool.false_and,Bool.and_false,Bool.false_and]
      rw [f (k:=2) (by omega),Bool.and_false,Bool.and_false,Bool.false_and]
    rw [ih (by omega),Bool.and_false]

theorem score (p : Test m z d c l x t) : 8*m-372 ≤ t := by
  by_contra! ht
  have bad : t ≤ 8*m-373 := by omega
  obtain ⟨hm,mm,hd,dd,hz⟩ := box p bad
  have sw := useEvery checked p.nn (by omega)
  have cl := graphBound p.counts
  unfold sweep at sw
  have := p.nn
  have := p.lp
  have bj := useEvery sw (i:=(l+15)/16) (by omega) (by omega)
  unfold band at bj
  dsimp only at bj
  have hl : l ≤ min (16*((l+15)/16)) (ceilingL d) := by omega
  rw [ite_eq_right (by omega)] at bj
  have := p.pair
  have := p.triple
  have zz := useEvery bj (i:=z) (by omega) (by omega)
  rw [refineFalse p bad _ hl] at zz
  contradiction
#print axioms score
end BinaryGrid.Six
