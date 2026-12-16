import Mathlib

/-! Coordinate and price arithmetic for Grid.md. No spectral theorem is assumed
as a Lean axiom. The price inequality in the last two results is a hypothesis. -/
namespace CountingRoom.Crossing

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem spoke (x u : V) (t : ℝ) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (dot : inner ℝ x u = 1/2) :
    ‖x - (t / Real.sqrt 2) • u‖^2 = 1 - t / Real.sqrt 2 + t^2 / 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, dot, norm_smul, Real.norm_eq_abs,
      hx, hu, mul_one, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring
end

/-- The 36-leg calculation also works for any number of rectangles.
    X = retained rectangle count times log₂ alphabet size.
    A = upper bound on price of either grouped tensor at unit hub distance.
    W = terminal selector price. -/
theorem gridPrice {X t A W : ℝ} (hX : 0 ≤ X) (ht : 0 < t)
    (price : 4*X ≤ 4*X*Real.sqrt (1-t/Real.sqrt 2+t^2/2) + t*A + W) :
    Real.sqrt 2 * X ≤ A + X*t + W/t := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : t/Real.sqrt 2 = t*Real.sqrt 2/2 := by
    field_simp
    nlinarith
  rw [he] at price
  have hp : 0 ≤ 1-t*Real.sqrt 2/2+t^2/2 := by
    nlinarith [sq_nonneg (2*t - Real.sqrt 2)]
  have hs : 2 * Real.sqrt (1-t*Real.sqrt 2/2+t^2/2) ≤ 2-t*Real.sqrt 2/2+t^2/2 := by
    nlinarith [Real.sq_sqrt hp, sq_nonneg (Real.sqrt (1-t*Real.sqrt 2/2+t^2/2)-1)]
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  linarith [mul_le_mul_of_nonneg_left hs hX]

theorem triangle {L s : ℝ} (hL : 0 < L)
    (price : ∀ t : ℝ, 0 < t → 4*(9*L) ≤
      4*(9*L)*Real.sqrt (1-t/Real.sqrt 2+t^2/2) + t*(3/2*s) + 36) :
    6 * Real.sqrt 2 * L - 24 * Real.sqrt L ≤ s := by
  have ht : 0 < 2/Real.sqrt L := by positivity
  have h := gridPrice (by positivity) ht (price _ ht)
  have h₁ : 9*L*(2/Real.sqrt L) = 18*Real.sqrt L := by
    field_simp
    nlinarith [Real.sq_sqrt hL.le]
  rw [h₁, div_div_eq_mul_div] at h
  linarith

#print axioms spoke
#print axioms gridPrice
#print axioms triangle
end CountingRoom.Crossing
