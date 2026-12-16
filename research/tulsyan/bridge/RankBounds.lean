import Grid33TwoCuts
import Grid

/-! The every-field bounds for Tulsyan's original cuts and target. -/
namespace Grid33.TwoCuts.Checked
open Lossy CountingRoom.Tulsyan

variable {K A : Type} [Field K] [Fintype A] [DecidableEq A]
    {ι : Type*} (s : Finset ι) (T : ι → Tensor K L A) (hs : ∑ i ∈ s, T i = G)

include hs
theorem square [Nonempty A] :
    coeff * bits A - Real.sqrt (2 * (coeff * bits A) - 1) ≤
      Real.logb 2 (↑(∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank) : ℝ) :=
  rankSum_grid Bridge.prices s T hs

/-- Zero has real logarithm zero in Lean. In that case use positivity of the
original rank sum, without assuming either network family is nonempty. -/
private theorem transfer [Nonempty A] {b : ℝ}
    (h : ∀ {m n : ℕ} (R : Fin m → Net true A K) (C : Fin n → Net false A K),
      groupT R + groupT C = CountingRoom.Tulsyan.matching Full A K →
      b ≤ Real.logb 2 (↑(total R + total C) : ℝ)) :
    b ≤ Real.logb 2 (↑(∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank) : ℝ) := by
  obtain ⟨m,n,U,V,he,hcost⟩ := toNetworks s T hs
  refine (h U V he).trans ?_
  rcases Nat.eq_zero_or_pos (total U + total V) with hz | hp
  · rw [hz, Nat.cast_zero, Real.logb_zero]
    have hpos := (Nat.one_le_pow 8 _ (Fintype.card_pos (α := A))).trans (Grid33.rankSum_ge s T hs)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast hcost)

theorem linear [Nonempty A] :
    9.32552 * bits A - 9.39226 ≤
      Real.logb 2 (↑(∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank) : ℝ) :=
  transfer s T hs fun R C h => Bridge.linear R C h

theorem exponent [Nonempty A] {ε : ℝ} (he : 0 < ε) (h₁ : 1 ≤ bits A)
    (h₂ : (2 * coeff) / ε^2 ≤ bits A) :
    (coeff - ε) * bits A ≤
      Real.logb 2 (↑(∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank) : ℝ) :=
  transfer s T hs fun R C h => Bridge.exponent R C h he h₁ h₂

theorem nine (size : Fintype.card A ≤ 1 ∨ 485200000 ≤ Fintype.card A) :
    Fintype.card A ^ 9 ≤ ∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank := by
  by_cases empty : Fintype.card A = 0
  · simp [empty]
  have hA : Nonempty A := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero empty)
  rcases size with small | large
  · refine le_trans ?_ (Grid33.rankSum_ge s T hs)
    rw [show Fintype.card A = 1 by omega, one_pow, one_pow]
  exact rankSum_nine Bridge.prices large s T hs

#check square
#check linear
#check exponent
#check nine
#print axioms square
#print axioms linear
#print axioms exponent
#print axioms nine
end Grid33.TwoCuts.Checked
