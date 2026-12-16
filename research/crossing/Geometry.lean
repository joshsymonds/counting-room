import Mathlib

/-! Scalar part of the moving-centre argument. The tensor network estimates
    used as inputs here are derived in Frontier.md. -/
namespace CountingRoom.Crossing

noncomputable def charge (L t d w : ℝ) :=
  4*L*Real.sqrt (1-2*t*d+d^2) + 2*d*w

theorem hubBound {L t d w : ℝ} (hL : 0 < L) (ht : t^2 ≤ 1) (hd : 0 ≤ d)
    (hw : w ≤ 2*L*(t-d)) : charge L t d w ≤ 4*L-2*L*d^2 := by
  have h : 0 ≤ 1-2*t*d+d^2 := by nlinarith [sq_nonneg (d-t)]
  have hs : 2*Real.sqrt (1-2*t*d+d^2) ≤ 2-2*t*d+d^2 := by
    nlinarith [Real.sq_sqrt h, sq_nonneg (Real.sqrt (1-2*t*d+d^2)-1)]
  unfold charge
  linarith [mul_le_mul_of_nonneg_left hs hL.le, mul_le_mul_of_nonneg_left hw hd]

/-- If the two groups have log ranks w,z, the moving-centre price bound
    forces one of them close to its predicted coordinate. -/
theorem obstruction {L a b d w z : ℝ} (hL : 0 < L) (hab : a^2 + b^2 = 1)
    (hd : 0 ≤ d) (hgap : 2 < L*d^2)
    (price : 4*L ≤ max (charge L a d w) (charge L b d z) + 4) :
    2*L*(a-d) < w ∨ 2*L*(b-d) < z := by
  by_contra! h
  have ha := hubBound hL (show a^2 ≤ 1 by nlinarith [sq_nonneg b]) hd h.1
  have hb := hubBound hL (show b^2 ≤ 1 by nlinarith [sq_nonneg a]) hd h.2
  linarith [max_le ha hb]

theorem boxes {m : ℕ} (x y : Fin (m+1) → ℝ) (r c : Fin m → ℝ) (δ B : ℝ)
    (sep : ∀ i j, i < j → B ≤ x i + y j)
    (cover : ∀ i, ∃ k, x i ≤ r k + δ ∧ y i ≤ c k + δ) :
    ∃ k, B ≤ r k + c k + 2*δ := by
  choose f hf using cover
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne ne with h | h
  · refine ⟨f j, ?_⟩
    have hi := (hf i).1
    rw [eq] at hi
    linarith [sep i j h, (hf j).2]
  · refine ⟨f j, ?_⟩
    have hi := (hf i).2
    rw [eq] at hi
    linarith [sep j i h, (hf j).1]

theorem three (r c : Fin 3 → ℝ) (δ : ℝ)
    (cover : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a^2 + b^2 = 1 →
      ∃ k, a ≤ r k + δ ∧ b ≤ c k + δ) :
    ∃ k, 8/5 ≤ r k + c k + 2*δ := by
  apply boxes ![1,4/5,3/5,0] ![0,3/5,4/5,1] r c δ
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i
    apply cover <;> fin_cases i <;> norm_num

theorem shared {α β : Type} [Fintype α] [Fintype β]
    (A : α → β → ℤ) (B : β → ℤ) :
    (∑ s, ∑ j, A s j * B j) = ∑ j, (∑ s, A s j) * B j := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

#print axioms obstruction
#print axioms three
#print axioms shared
end CountingRoom.Crossing
