import Result

open BinaryGrid CountingRoom.Tulsyan

#check @bundled388
#check @grid388
#check @Triangle.minimum388
#check @Triangle.incident388
#check @Triangle.charge388

#print axioms Six.checked
#print axioms Six.score
#print axioms Six.budget
#print axioms Six.slices388
#print axioms bundled388
#print axioms grid388
#print axioms Triangle.minimum388
#print axioms Triangle.incident388
#print axioms Triangle.charge388

/-- Example use at the original network boundary. -/
example {A I J K : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J] [Field K]
    (ha : Fintype.card A = 2)
    (N : I → Triangle true A K) (P : J → Triangle false A K)
    (h : (∑ i, (N i).charge) + (∑ j, (P j).charge) ≤ 387 ∨
      (∑ i, (N i).d01 * (N i).d02) + (∑ j, (P j).d01 * (P j).d02) ≤ 387) :
    (∑ i, (N i).eval) + (∑ j, (P j).eval) ≠ matching Full A K := by
  intro he
  have := Triangle.charge388 ha N P he
  have := Triangle.incident388 ha N P he
  omega
