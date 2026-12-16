import Wires
import Flat

noncomputable section
namespace CountingRoom.Tulsyan.Bridge
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal

variable {E A K : Type} [Fintype E] [Nonempty E] [Fintype A] [Field K]
    (P : SpectralPlacementPrices K Plane)
    (cv : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (P.price T))

/-- Recover the scale of the pulled-back spectrum, even if labels repeat. -/
private theorem scale (φ : normalizedSpectrum (fun a b : TensorClass.{0} (Legs E) K => a ≤ b))
    (c : ℝ) : rawLogPrice φ c (Raw.diagonal (Legs E) K (Fin 2)) = c := by
  have he := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} (Legs E) K) = 2 at he
  simp [rawLogPrice, he]

private theorem normalized_value (p : Legs E → Pt) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (φ : normalizedSpectrum (fun a d : TensorClass.{0} (Legs E) K => a ≤ d))
    (hp : ∀ T : Raw.{0} (Legs E) K, P.price T (loc ∘ p) = rawLogPrice φ c T)
    (T : ArrayT E A K) :
    value P p T ^ b⁻¹ = (coeffValue φ T : ℝ) ^ (c / (2*b)) := by
  by_cases h : T = 0
  · simp [h, Real.zero_rpow (by positivity : c / (2*b) ≠ 0),
      Real.zero_rpow (by positivity : b⁻¹ ≠ 0)]
  have ht : 0 < (coeffValue φ T : ℝ) :=
    NNReal.coe_pos.mpr (zero_lt_one.trans_le (coeffValue_one_le φ h))
  rw [value, ite_eq_right h, hp]
  change ((2:ℝ) ^ (c * Real.logb 2 (coeffValue φ T) / 2)) ^ b⁻¹ = _
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    show c * Real.logb 2 (coeffValue φ T) / 2 * b⁻¹ =
      Real.logb 2 (coeffValue φ T) * (c / (2*b)) by ring,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) ht]

include cv in
theorem add (p : Legs E → Pt) (b : ℝ) (hb : 0 < b) (hp : Shadow p b) (T U : ArrayT E A K) :
    value P p (T+U) ^ b⁻¹ ≤ value P p T ^ b⁻¹ + value P p U ^ b⁻¹ := by
  by_cases hT : T = 0
  · simp [hT, Real.zero_rpow (by positivity : b⁻¹ ≠ 0)]
  by_cases hU : U = 0
  · simp [hU, Real.zero_rpow (by positivity : b⁻¹ ≠ 0)]
  by_cases hsum : T+U = 0
  · rw [hsum, value_zero, Real.zero_rpow (by positivity : b⁻¹ ≠ 0)]
    exact add_nonneg (Real.rpow_nonneg (value_nn _ _ _) _) (Real.rpow_nonneg (value_nn _ _ _) _)
  rcases P.all_zero_or_normalized_at (loc ∘ p) with hz | ⟨φ, c, hc, h⟩
  · simp [value, hT, hU, hsum, hz]
  have bound := diagonal_le P cv hp
  rw [h, scale] at bound
  have ha := ordinary_sum_value_le φ ![T,U]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have ha' : (coeffValue φ (T+U) : ℝ) ≤ (coeffValue φ T : ℝ) + (coeffValue φ U : ℝ) := by
    exact_mod_cast ha
  simp only [normalized_value P p hb hc φ h]
  exact (Real.rpow_le_rpow (by positivity) ha' (by positivity)).trans
    (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
      ((div_le_one (by positivity)).mpr bound))

def ofPlane [Nonempty A] [DecidableEq A]
    (joint : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (P.price T)) :
    EP E A K where
  F := value P
  nn := value_nn P
  zero := value_zero P
  wires := wires P
  move := move P
  pure := pureValue P
  add := add P joint

#print axioms ofPlane
end CountingRoom.Tulsyan.Bridge
