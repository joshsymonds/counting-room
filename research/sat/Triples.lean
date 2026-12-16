-- KG(9,3). The triangle lists below come from the proof found by modular.py.
-- Only the indicated edges are needed. Lean checks disjointness itself.
namespace CountingRoom.Triples

structure Triple where
  a : Fin 9
  b : Fin 9
  c : Fin 9
  ab : a < b
  bc : b < c

private def tr (a b c : Fin 9) (ab : a < b := by decide) (bc : b < c := by decide) :
    Triple := ⟨a,b,c,ab,bc⟩

def apart (s t : Triple) : Bool :=
  s.a != t.a && s.a != t.b && s.a != t.c &&
  s.b != t.a && s.b != t.b && s.b != t.c &&
  s.c != t.a && s.c != t.b && s.c != t.c

def Proper (f : Triple → Fin 3) : Prop :=
  ∀ s t, apart s t = true → f s ≠ f t

private def bit (c d : Fin 3) : Int := if d = c then 1 else 0

private theorem exactlyOne : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    bit d a + bit d b + bit d c = 1 := by decide

private theorem covers : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    a = d ∨ b = d ∨ c = d := by decide

private theorem perColor (f : Triple → Fin 3) (ok : Proper f) (d : Fin 3) :
    3 ∣ bit d (f (tr 5 6 7)) + bit d (f (tr 5 6 8)) +
        bit d (f (tr 5 7 8)) + bit d (f (tr 6 7 8)) := by
  have triangle (a b c : Triple)
      (h : apart a b && apart a c && apart b c := by decide) :
      bit d (f a) + bit d (f b) + bit d (f c) = 1 := by
    simp only [Bool.and_eq_true] at h
    exact exactlyOne _ _ _ _ (ok _ _ h.1.1) (ok _ _ h.2) (ok _ _ h.1.2)
  have zero {a : Triple} (ha : f a = d) (b : Triple)
      (h : apart b a := by decide) : bit d (f b) = 0 :=
    ite_eq_right (ha ▸ ok b a h : f b ≠ d)
  rcases covers (f (tr 0 1 2)) (f (tr 3 4 5)) (f (tr 6 7 8)) d
    (ok _ _ (by decide)) (ok _ _ (by decide)) (ok _ _ (by decide)) with h | h | h
  · have := zero h (tr 5 6 7)
    have := zero h (tr 5 6 8)
    have := zero h (tr 5 7 8)
    have := zero h (tr 6 7 8)
    omega
  · have := triangle (tr 0 1 2) (tr 3 6 7) (tr 4 5 8)
    have := triangle (tr 0 1 2) (tr 3 6 8) (tr 4 5 7)
    have := triangle (tr 0 1 2) (tr 3 7 8) (tr 4 5 6)
    have := triangle (tr 0 1 3) (tr 2 5 6) (tr 4 7 8)
    have := triangle (tr 0 1 3) (tr 2 5 7) (tr 4 6 8)
    have := triangle (tr 0 1 3) (tr 2 5 8) (tr 4 6 7)
    have := triangle (tr 0 1 3) (tr 2 6 7) (tr 4 5 8)
    have := triangle (tr 0 1 3) (tr 2 6 8) (tr 4 5 7)
    have := triangle (tr 0 1 3) (tr 2 7 8) (tr 4 5 6)
    have := triangle (tr 0 1 4) (tr 2 3 6) (tr 5 7 8)
    have := triangle (tr 0 1 4) (tr 2 3 7) (tr 5 6 8)
    have := triangle (tr 0 1 4) (tr 2 3 8) (tr 5 6 7)
    have := triangle (tr 0 1 4) (tr 2 5 6) (tr 3 7 8)
    have := triangle (tr 0 1 4) (tr 2 5 7) (tr 3 6 8)
    have := triangle (tr 0 1 4) (tr 2 5 8) (tr 3 6 7)
    have := triangle (tr 0 1 5) (tr 2 3 6) (tr 4 7 8)
    have := triangle (tr 0 1 5) (tr 2 3 7) (tr 4 6 8)
    have := triangle (tr 0 1 5) (tr 2 3 8) (tr 4 6 7)
    have := zero h (tr 0 1 2)
    have := zero h (tr 2 6 7)
    have := zero h (tr 2 6 8)
    have := zero h (tr 2 7 8)
    have := zero h (tr 6 7 8)
    omega
  · have := triangle (tr 0 1 2) (tr 3 4 5) (tr 6 7 8)
    have := triangle (tr 0 1 2) (tr 3 6 7) (tr 4 5 8)
    have := triangle (tr 0 1 3) (tr 2 5 8) (tr 4 6 7)
    have := triangle (tr 0 1 4) (tr 2 3 7) (tr 5 6 8)
    have := triangle (tr 0 1 4) (tr 2 3 8) (tr 5 6 7)
    have := triangle (tr 0 1 4) (tr 2 5 8) (tr 3 6 7)
    have := triangle (tr 0 1 5) (tr 2 3 8) (tr 4 6 7)
    have := triangle (tr 0 1 6) (tr 2 3 4) (tr 5 7 8)
    have := triangle (tr 0 1 6) (tr 2 3 7) (tr 4 5 8)
    have := zero h (tr 0 1 2)
    have := zero h (tr 0 1 3)
    have := zero h (tr 0 1 4)
    have := zero h (tr 0 1 5)
    have := zero h (tr 2 3 4)
    have := zero h (tr 3 4 5)
    omega

theorem noThreeColoring (f : Triple → Fin 3) : ¬ Proper f := by
  intro ok
  have sum (s : Triple) : bit 0 (f s) + bit 1 (f s) + bit 2 (f s) = 1 := by
    generalize f s = x
    revert x
    decide
  have := perColor f ok 0
  have := perColor f ok 1
  have := perColor f ok 2
  have := sum (tr 5 6 7)
  have := sum (tr 5 6 8)
  have := sum (tr 5 7 8)
  have := sum (tr 6 7 8)
  omega

#print axioms noThreeColoring
end CountingRoom.Triples
