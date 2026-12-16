import Values
import OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal
import OAI.LinearAlgebra.SpectralBooks.CrossingWireClass

noncomputable section
namespace CountingRoom.Tulsyan.Bridge
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal
local instance (priority := high) : DecidableEq Plane := fun _ _ => Classical.propDecidable _

variable {E A K : Type} [Fintype E] [Fintype A] [Field K]

private def edge (K A : Type) [Field K] [Fintype A] (e : E) : Raw.{0} (Legs E) K :=
  (Raw.diagonal Bool K A).group (Prod.mk e)

private theorem diag [DecidableEq A] (x : Bool → A) :
    (Raw.diagonal Bool K A).coeff x = if x false = x true then 1 else 0 := by
  have he (a : A) : x = (fun _ => a) ↔ x false = a ∧ x true = a := by
    simp [funext_iff, Bool.forall_bool]
  simp [Raw.diagonal, he, ite_and, eq_comm]

omit [Fintype E] in
private theorem edge_ne [Nonempty A] [DecidableEq A] (e : E) : (edge K A e).coeff ≠ 0 := by
  apply (Raw.group_ne_zero_iff _ _).mpr
  intro h
  have bad : (Raw.diagonal Bool K A).coeff (fun _ => Classical.arbitrary A) = 0 := congrFun h _
  simp [diag] at bad

/-- At each leg exactly one factor supplies its label. This reindexing precedes
any identification of sites, including a collision of both ends of a wire. -/
theorem matching_class [Nonempty E] [DecidableEq A] :
    ofRaw (raw (matching E A K)) = ∏ e, ofRaw (edge K A (E := E) e) := by
  let r := (Fintype.equivFin E).symm
  rw [← r.prod_comp (fun e => ofRaw (edge K A e)), ← ofRaw_finProduct]
  let iso (i : Legs E) : A ≃ (∀ j, (edge K A (r j)).Leg i) :=
    { toFun := fun a _ _ => a
      invFun := fun x => x (r.symm i.1) ⟨i.2, by simp⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        funext j b
        rcases b with ⟨b,hb⟩
        change (r j, b) = i at hb
        subst i
        simp
        have aux (k) (h : k = j) (he : (r k,b) = (r j,b)) :
            x k ⟨b,he⟩ = x j ⟨b,rfl⟩ := by subst k; rfl
        exact aux _ (r.symm_apply_apply j) _ }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent iso ?_)
  intro x
  symm
  apply Fintype.prod_equiv r
  intro j
  exact diag (fun b => x (r j,b))

variable [Nonempty E] [Nonempty A] [DecidableEq A]
    (P : SpectralPlacementPrices K Plane)

theorem wires (p : Legs E → Pt) :
    value P p (matching E A K) =
      (2:ℝ) ^ ((∑ e, d (p (e,false)) (p (e,true))) * bits A / 2) := by
  have hne : matching E A K ≠ 0 := by
    intro h
    have bad : matching E A K (fun _ => Classical.arbitrary A) = 0 := congrFun h _
    simp [matching] at bad
  rw [value, ite_eq_right hne]
  congr 2
  let y := loc ∘ p
  have binary (e : E) : P.price (edge K (Fin 2) e) y = d (p (e,false)) (p (e,true)) := by
    have him : Finset.univ.image (y ∘ Prod.mk e) = {y (e,false), y (e,true)} := by
      ext; simp [or_comm]
    rw [edge, ← P.group, P.price_binaryDiagonal_eq, him, P.diagonal_pair]
    exact distance _ _
  rw [Finset.sum_mul]
  rcases P.all_zero_or_normalized_at y with hz | ⟨φ, c, _, h⟩
  · change P.price _ y = _
    rw [hz]
    simp only [← binary, hz, zero_mul, Finset.sum_const_zero]
  change P.price _ y = _
  have hw (e : E) : rawLogPrice φ c (edge K A e) =
      d (p (e,false)) (p (e,true)) * bits A := by
    rw [← binary, h]
    exact rawLogPrice_group_diagonal φ (Prod.mk e) c
  simp_rw [← hw]
  rw [h]
  change c * Real.logb 2 ((normalizedSpectrum.toRingHom φ) (ofRaw (raw (matching E A K))) : ℝ) = _
  rw [matching_class, map_prod, NNReal.coe_prod, Real.logb_prod, Finset.mul_sum]
  · rfl
  intro i _
  apply ne_of_gt
  exact NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_raw_spectralValue φ _ (edge_ne i)))

end CountingRoom.Tulsyan.Bridge
