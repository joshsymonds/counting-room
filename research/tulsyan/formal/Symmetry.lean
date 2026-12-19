import Expansion

noncomputable section
namespace BinaryGrid
open Matrix

variable {K I J : Type} [Field K] [Fintype J]

omit [Fintype J] in
/-- Transport dimensions even when the change of coordinates twists scalars. -/
theorem twistDim (σ : K ≃+* K) (U V : Space K J)
    (h : ∀ v : J → K, v ∈ U ↔ (fun j => σ (v j)) ∈ V) : dim U = dim V := by
  let e : U ≃+ V :=
    { toFun := fun v => ⟨_,(h v.val).mp v.property⟩
      invFun := fun v => ⟨fun j => σ.symm (v.val j),
        (h _).mpr (by simp)⟩
      left_inv := by intro v; ext j; exact σ.symm_apply_apply _
      right_inv := by intro v; ext j; exact σ.apply_symm_apply _
      map_add' := by intro x y; ext j; exact map_add σ _ _ }
  have eq := rank_eq_of_equiv_equiv σ e σ.bijective
    (by intro r v; ext j; exact map_mul σ r (v.val j))
  unfold dim Module.finrank
  rw [eq]

def SymmetricRows (A : Family K I J) : Prop :=
  ∀ π : Equiv.Perm Label, ∃ σ : K ≃+* K, ∀ i u v, A (π i) u v = σ (A i u v)

omit [Fintype J] in
theorem SymmetricRows.transpose {A : Family K I J} (h : SymmetricRows A) :
    SymmetricRows (fun i => (A i)ᵀ) := by
  intro π
  obtain ⟨σ,hσ⟩ := h π
  exact ⟨σ,fun i u v => hσ i v u⟩

theorem twistKer {A : Family K I J} {π : Equiv.Perm Label} {σ : K ≃+* K}
    (h : ∀ i u v, A (π i) u v = σ (A i u v)) (i : Label) (v : J → K) :
    v ∈ kerAt A i ↔ (fun j => σ (v j)) ∈ kerAt A (π i) := by
  simp only [kerAt, LinearMap.mem_ker, mulVecLin_apply, funext_iff, mulVec, dotProduct,
    Pi.zero_apply, h, ← map_mul, ← map_sum, map_eq_zero]

private theorem perm2 (i j : Label) (h : i ≠ j) :
    ∃ π : Equiv.Perm Label, π 0 = i ∧ π 1 = j := by
  let p := Equiv.swap 0 i
  have a : p 0 = i := Equiv.swap_apply_left _ _
  have b : i ≠ p 1 := a ▸ p.injective.ne (by decide : (0:Label) ≠ 1)
  exact ⟨p.trans (Equiv.swap (p 1) j), by simp [a,Equiv.swap_apply_of_ne_of_ne b h], by simp⟩

private theorem perm3 (i j k : Label) (h : i ≠ j) (u : i ≠ k) (v : j ≠ k) :
    ∃ π : Equiv.Perm Label, π 0 = i ∧ π 1 = j ∧ π 2 = k := by
  obtain ⟨p,a,b⟩ := perm2 i j h
  have c : i ≠ p 2 := a ▸ p.injective.ne (by decide : (0:Label) ≠ 2)
  have d : j ≠ p 2 := b ▸ p.injective.ne (by decide : (1:Label) ≠ 2)
  exact ⟨p.trans (Equiv.swap (p 2) k), by simp [a,Equiv.swap_apply_of_ne_of_ne c u],
    by simp [b,Equiv.swap_apply_of_ne_of_ne d v], by simp⟩

theorem SymmetricRows.uniform {A : Family K I J} (h : SymmetricRows A) : Uniform A := by
  refine ⟨dim (kerAt A 0),dim (kerAt A 0 ⊓ kerAt A 1),
    dim ((kerAt A 0 ⊓ kerAt A 1) ⊓ kerAt A 2),?_,?_,?_⟩
  · intro i
    obtain ⟨σ,s⟩ := h (Equiv.swap 0 i)
    symm
    apply twistDim σ
    simpa only [Equiv.swap_apply_left] using twistKer s 0
  · intro i j hij
    obtain ⟨π,a,b⟩ := perm2 i j hij
    obtain ⟨σ,s⟩ := h π
    symm
    apply twistDim σ
    intro v
    simpa only [a,b,Submodule.mem_inf] using and_congr (twistKer s 0 v) (twistKer s 1 v)
  · intro i j k hij hik hjk
    obtain ⟨π,a,b,c⟩ := perm3 i j k hij hik hjk
    obtain ⟨σ,s⟩ := h π
    symm
    apply twistDim σ
    intro v
    simpa only [a,b,c,Submodule.mem_inf] using
      and_congr (and_congr (twistKer s 0 v) (twistKer s 1 v)) (twistKer s 2 v)

#print axioms SymmetricRows.uniform
end BinaryGrid
