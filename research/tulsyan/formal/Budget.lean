import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace BinaryGrid
/-- Profiles of one side of the split. All dimensions are regarded as integers.
m = z - e. The other notation is that of README.md. -/
structure Profile (m t e d l : ℤ) : Prop where
  nn : 0 ≤ d
  pair : l ≤ 16 * ((e-d)/16)
  seven : 7*l ≤ m+e+21*d
  exactSeven : 7*l ≤ m+e+16*(d/16+2*d/16+3*d/16+4*d/16+5*d/16+6*d/16)
  eight : 8*l ≤ m+e+16*(d/16+2*d/16+3*d/16+4*d/16+5*d/16+6*d/16+7*d/16)
  fifteen : 15*l ≤ m+e+16*(d/16+2*d/16+3*d/16+4*d/16+5*d/16+6*d/16+7*d/16+
    8*d/16+9*d/16+10*d/16+11*d/16+12*d/16+13*d/16+14*d/16)
  three : 3*(m+e) ≤ 256+l+16*((2*e-3*d)/16)
  four : 4*(m+e) ≤ 256+l+16*((2*e-3*d)/16)+16*((3*e-5*d)/16)
  ker : 2*m-l+d ≤ t

def Allowed (m t : ℤ) : Prop :=
  m ≤ 69 ∨ m = 70 ∧ 117 ≤ t ∨ m = 71 ∧ 123 ≤ t ∨
  m = 72 ∧ 132 ≤ t ∨ m = 73 ∧ 139 ≤ t

set_option maxHeartbeats 6000000 in
theorem table {m t e d l : ℤ} (p : Profile m t e d l) : Allowed m t := by
  unfold Allowed
  by_cases h : m ≤ 69
  · exact Or.inl h
  obtain ⟨hd,hp,h7,h7r,h8,h15,h3,h4,ht⟩ := p
  have hb : d ≤ 12 := by omega
  have hu : (2*e-3*d)/16 ≤ 8 := by omega
  have hl : 0 ≤ (2*e-3*d)/16 := by omega
  have hu2 : (3*e-5*d)/16 ≤ 12 := by omega
  have hl2 : 0 ≤ (3*e-5*d)/16 := by omega
  generalize hf : (3*e-5*d)/16 = f at *
  generalize he : (2*e-3*d)/16 = c at *
  interval_cases d <;> norm_num at * <;> first | omega | (interval_cases c <;> first | omega | (interval_cases f <;> omega))

/-- The last hypothesis follows from the one-dimensional expansion test. -/
theorem bound {m t e d l m' u e' d' l' r s : ℤ}
    (p : Profile m t e d l) (q : Profile m' u e' d' l')
    (cost : r+s = 512-m-m') (h : t+u ≤ 256)
    (gap : 255 ≤ t+u → ∃ j : ℤ, t ≤ 16*j ∧ 16*j ≤ 256-u) : 370 ≤ r+s := by
  have a := table p
  have b := table q
  unfold Allowed at a b
  by_contra neg
  obtain ⟨j,hj,hj'⟩ := gap (by omega)
  omega

#print axioms table
#print axioms bound
end BinaryGrid
