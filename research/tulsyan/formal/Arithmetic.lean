import Budget

namespace BinaryGrid

structure Refined (m t e d l : ℤ) : Prop extends Profile m t e d l where
  nonneg : 0 ≤ l
  joint : 16*((l+15)/16) ≤ l + 2*(256+l+16*((2*e-3*d)/16)+16*((3*e-5*d)/16)-4*(m+e))
  sixStar : m+5*(l-d) ≤ t + 16*(d/16+2*d/16+3*d/16+4*d/16+5*d/16)
  eightStar : m+7*(l-d) ≤ t + 16*(d/16+2*d/16+3*d/16+4*d/16+5*d/16+6*d/16+7*d/16)

def Possible (m t : ℤ) : Prop :=
  m ≤ 67 ∨ m = 68 ∧ 112 ≤ t ∨ m = 69 ∧ 122 ≤ t ∨ m = 70 ∧ 128 ≤ t ∨
  m = 71 ∧ 134 ≤ t ∨ m = 72 ∧ 136 ≤ t

def Border (m t e d l : ℤ) : Prop :=
  (m = 70 → t = 128 → e = 46 ∧ d = 4 ∧ l = 16) ∧
  (m = 72 → t ≤ 144 → d = 0 ∧ (l ≥ 6 ∨ (l = 0 ∧ (e = 32 ∨ e = 40))))

set_option maxHeartbeats 20000000 in
theorem refinedTable {m t e d l : ℤ} (p : Refined m t e d l) : Possible m t ∧ Border m t e d l := by
  unfold Possible Border
  by_cases h : m ≤ 67
  · omega
  obtain ⟨⟨hd,hp,h7,h7r,h8,h15,h3,h4,ht⟩,hl,hj,s6,s8⟩ := p
  have hb : d ≤ 17 := by omega
  have hu : (2*e-3*d)/16 ≤ 11 := by omega
  have hlc : 0 ≤ (2*e-3*d)/16 := by omega
  have hu2 : (3*e-5*d)/16 ≤ 16 := by omega
  have hl2 : 0 ≤ (3*e-5*d)/16 := by omega
  have hlb : (l+15)/16 ≤ 6 := by omega
  have hla : 0 ≤ (l+15)/16 := by omega
  generalize hq : (l+15)/16 = q at *
  generalize hf : (3*e-5*d)/16 = f at *
  generalize he : (2*e-3*d)/16 = c at *
  interval_cases d <;> norm_num at * <;> first | omega |
    (interval_cases c <;> first | omega | (interval_cases f <;> first | omega | (interval_cases q <;> omega)))

theorem refinedBound {m t e d l m' u e' d' l' r s : ℤ}
    (p : Refined m t e d l) (q : Refined m' u e' d' l')
    (cost : r+s = 512-m-m') (h : t+u ≤ 256) : 372 ≤ r+s := by
  have a := (refinedTable p).1
  have b := (refinedTable q).1
  unfold Possible at a b
  omega
#print axioms refinedBound
end BinaryGrid
