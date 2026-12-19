import Grid
import Generic
import Stars

namespace BinaryGrid
open CountingRoom.Tulsyan

variable {A K I J : Type} [Fintype A] [DecidableEq A] [Field K] [Fintype I] [Fintype J]

theorem grid370 (ha : Fintype.card A = 2) (N : I → Net true A K) (P : J → Net false A K)
    (h : groupT N + groupT P = matching Full A K) : 370 ≤ total N + total P := by
  obtain ⟨X,Y,Z,W,hb⟩ := bundle ha N P h
  rw [← size, ← size]
  exact bundled370 X Y Z W hb

#print axioms grid370

open Matrix
variable {R S : Type} [Fintype R] [Fintype S]

theorem stronger {X : Family K Block R} {W : Family K S Block}
    (h : FreeSlices X W) (hx : Uniform X) (hw : Uniform W)
    (hx' : Uniform (fun i => (X i)ᵀ)) (hw' : Uniform (fun i => (W i)ᵀ)) :
    372 ≤ Fintype.card R + Fintype.card S := by
  obtain ⟨e,b,c,p⟩ := hx
  obtain ⟨z,l,g,q⟩ := hw
  obtain ⟨z',l',g',q'⟩ := hx'
  obtain ⟨e',b',c',p'⟩ := hw'
  let D : Label → Small K := fun i => if i = 15 then 1 else 0
  obtain ⟨Y,Z,hr⟩ := h D
  have zero (i : Label) (hi : i.val < 9) : D i = 0 := by
    exact ite_eq_right (by rintro rfl; exact (by decide : ¬ (15:Label).val < 9) hi)
  have a := refineProfile h p q hr zero
  have a' := refineProfile h.flip p' q' hr.flip (fun i hi => by simp [zero i hi])
  have incl : Y.mulVecLin.ker ≤ Z.mulVecLin.range := by
    intro v hv
    refine ⟨(W 15).mulVecLin v, ?_⟩
    have id := hr 15
    simp only [D,ite_true,amp_one] at id
    change Z *ᵥ ((W 15) *ᵥ v) = v
    have eq := congrArg (fun M : Matrix Block Block K => M *ᵥ v) id
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show Y *ᵥ v = 0 from hv,
      mulVec_zero, zero_add, one_mulVec] at eq
    exact eq
  have num : dim Z.mulVecLin.range + dim Zᵀ.mulVecLin.ker = 256 := by
    have t := nullity Zᵀ
    rw [rank_transpose, show Fintype.card Block = 256 by simp [Block, Label]] at t
    exact t
  exact_mod_cast refinedBound a a' (costEq p q p' q') (by have := mono incl; omega)

theorem bundled372 (X : Family K Block R) (Y : Corner → Matrix R Block K)
    (Z : Corner → Matrix Block S K) (W : Family K S Block)
    (h : ∀ a b c d, (X a * Y d + Z d * W a) b c = Target K a b c d) :
    372 ≤ Fintype.card R + Fintype.card S := by
  have free := changeInputs (liftSlices (scalar K) X Y Z W h) _ (invertible K)
  have p := genericSymm X
  have q := genericSymm W
  exact stronger free p.uniform q.uniform p.transpose.uniform q.transpose.uniform

#print axioms bundled372
theorem grid372 (ha : Fintype.card A = 2) (N : I → Net true A K) (P : J → Net false A K)
    (h : groupT N + groupT P = matching Full A K) : 372 ≤ total N + total P := by
  obtain ⟨X,Y,Z,W,hb⟩ := bundle ha N P h
  rw [← size, ← size]
  exact bundled372 X Y Z W hb

#print axioms grid372
end BinaryGrid
