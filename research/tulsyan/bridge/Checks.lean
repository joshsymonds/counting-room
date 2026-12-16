import Adapter
import Theorem

namespace CountingRoom.Tulsyan.Bridge
open OAI.LinearAlgebra.SpectralBooks SiteTensor Real

variable {K A E : Type} [Field K] [Fintype A] [Fintype E]

/-- The nonempty alphabet condition in the grid theorem matters. For a nonempty
wire set and empty alphabet there are no assignments, so even matching is zero. -/
theorem noEmptyAlphabet [Nonempty E] [IsEmpty A] [DecidableEq A] : IsEmpty (EP E A K) := by
  constructor
  intro Q
  have he : matching E A K = 0 := by
    funext x
    exact isEmptyElim (x (Classical.arbitrary E, false))
  have hw := Q.wires (fun _ => (0,0))
  rw [he, Q.zero] at hw
  exact (ne_of_lt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)) hw

theorem collapsed_value (P : SpectralPlacementPrices K Plane) (T : ArrayT E A K)
    (h : T ≠ 0) (x : Pt) : value P (fun _ => x) T = 1 := by
  rw [value, ite_eq_right h]
  change (2:ℝ) ^ (P.price (raw T) (fun _ => loc x) / 2) = 1
  simp [P.collapsed]

/-- Naive exponentiation would return one even on exact cancellation. -/
theorem cancellation (P : SpectralPlacementPrices K Plane) (T : ArrayT E A K) (p : Legs E → Pt) :
    value P p (T + -T) = 0 ∧
    (2:ℝ) ^ (P.price (raw (T + -T)) (loc ∘ p) / 2) = 1 := by
  rw [add_neg_cancel, value_zero, P.zero_tensor _ rfl]
  simp

/-- Test the complete application with the exact conclusion of matrix_spectral_plane.
The direct import and instantiation live in Grid.lean. -/
theorem fromPlane [Nonempty A] [DecidableEq A] {I J : Type} [Fintype I] [Fintype J]
    (plane : ∃ P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)),
      ∀ {ι : Type} [Fintype ι] (T : Raw.{0} ι K), ConvexOn ℝ Set.univ (P.price T))
    (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = matching Full A K) :
    (coeff * bits A - √(2 * (coeff * bits A) - 1) ≤ logb 2 (↑(total R + total C) : ℝ)) ∧
    (9.32552 * bits A - 9.39226 ≤ logb 2 (↑(total R + total C) : ℝ)) ∧
    (485200000 ≤ Fintype.card A → Fintype.card A ^ 9 ≤ total R + total C) := by
  obtain ⟨P, joint⟩ := plane
  let Q : EP Wire A K := ofPlane P joint
  exact ⟨grid Q R C h, polygon Q R C h, nine Q R C h⟩

#print axioms noEmptyAlphabet
#print axioms collapsed_value
#print axioms cancellation
#print axioms fromPlane
end CountingRoom.Tulsyan.Bridge
