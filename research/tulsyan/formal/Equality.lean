import Theorems

noncomputable section
namespace BinaryGrid
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
variable {X : Family K Block R} {W : Family K S Block}
  {D : Label → Small K} {Y : Matrix R Block K} {Z : Matrix Block S K}
  {e b c z l g : ℤ}

theorem Realizes.incl (hr : Realizes X W D Y Z) (i : Label) :
    ∀ v ∈ Y.mulVecLin.ker, act (D i) v ∈ Z.mulVecLin.range := by
  intro v hv
  refine ⟨(W i).mulVecLin v, ?_⟩
  change Z *ᵥ ((W i) *ᵥ v) = (amp (D i)) *ᵥ v
  rw [← hr i, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    show Y *ᵥ v = 0 from hv, mulVec_zero, zero_add]

theorem Realizes.room (hr : Realizes X W D Y Z) (id : D 15 = 1) :
    Y.mulVecLin.ker ≤ Z.mulVecLin.range ∧
    dim Y.mulVecLin.ker + dim Zᵀ.mulVecLin.ker ≤ 256 ∧
    (dim Y.mulVecLin.ker + dim Zᵀ.mulVecLin.ker = 256 →
      Y.mulVecLin.ker = Z.mulVecLin.range) := by
  have inc : Y.mulVecLin.ker ≤ Z.mulVecLin.range := fun _ hv => by
    simpa only [id, act_one] using hr.incl 15 _ hv
  have num : dim Z.mulVecLin.range + dim Zᵀ.mulVecLin.ker = 256 := by
    have t := nullity Zᵀ
    rw [rank_transpose, show Fintype.card Block = 256 by simp [Block, Label]] at t
    exact t
  refine ⟨inc,by have := mono inc; omega,fun h => ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq inc (Int.ofNat_inj.mp
    (show dim Y.mulVecLin.ker = dim Z.mulVecLin.range by omega))

theorem tripleTest (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (hr : Realizes X W D Y Z) (off : ∀ i, i.val < 9 → D i = 0) :
    3*(z-e)-l-16*((2*e-3*(b-c))/16) ≤ dim Y.mulVecLin.ker := by
  let L := kerAt W
  let E := kerAt X
  have maps : (L 0 ⊔ L 1 ⊔ L 2).map Y.mulVecLin ≤ E 0 ⊔ E 1 ⊔ E 2 := by
    rintro _ ⟨v,hv,rfl⟩
    exact pushSup (f:=Y.mulVecLin) (pushSup (fun _ => hr.off (off 0 (by decide)))
      (fun _ => hr.off (off 1 (by decide)))) (fun _ => hr.off (off 2 (by decide))) v hv
  have u := subadd (E 0) (E 1)
  have w := subadd (E 0 ⊔ E 1) (E 2)
  rw [p.one,p.one] at u
  rw [p.one] at w
  have a := modular (L 0) (L 1)
  have b' := modular (L 0 ⊔ L 1) (L 2)
  rw [q.two _ _ (by decide),q.one,q.one] at a
  rw [q.one] at b'
  have := (outer h p q).2.2.2.2.1
  have := mono maps
  have := imageDim (L 0 ⊔ L 1 ⊔ L 2) Y.mulVecLin
  have := mono (inf_le_right : (L 0 ⊔ L 1 ⊔ L 2) ⊓ Y.mulVecLin.ker ≤ Y.mulVecLin.ker)
  dsimp only [L] at *
  omega

def probe (i : Label) : Small K :=
  if i = 15 then 1 else if i = 14 then rot else if i = 13 then proj else 0

theorem probe_zero (i : Label) (hi : i.val < 9) : probe i = (0 : Small K) := by
  have a : i ≠ 15 := by rintro rfl; exact (by decide : ¬ (15:Label).val < 9) hi
  have b : i ≠ 14 := by rintro rfl; exact (by decide : ¬ (14:Label).val < 9) hi
  have c : i ≠ 13 := by rintro rfl; exact (by decide : ¬ (13:Label).val < 9) hi
  simp [probe,a,b,c]

/-- At equality the kernel T and a saturated fourth overlap A are stable.
    Compare their intersection with T ∩ L₀. -/
theorem rigidity (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (hr : Realizes X W probe Y Z)
    (full : dim Y.mulVecLin.ker + dim Zᵀ.mulVecLin.ker = 256)
    (sat : 4*z = 256+l+16*((2*e-3*(b-c))/16)+16*((3*e-5*(b-c))/16)) :
    ∃ n : ℤ, 16*((3*e-5*(b-c))/16)-e ≤ 16*n ∧
      16*n ≤ dim Y.mulVecLin.ker - (z-e) + l := by
  let T := Y.mulVecLin.ker
  let L := kerAt W
  have eq : T = Z.mulVecLin.range := (hr.room rfl).2.2 full
  obtain ⟨A,H,sub,inc,lo,up,ha⟩ := (outer h p q).2.2.2.2.2
  have ah : A = H :=
    Submodule.eq_of_le_of_finrank_eq inc (Int.ofNat_inj.mp
      (show dim A = dim H by have := mono inc; omega))
  subst H
  have stab (i : Label) : ∀ v ∈ A ⊓ T, act (probe i) v ∈ A ⊓ T := by
    intro v hv
    exact ⟨ha _ _ hv.1,by rw [eq]; exact hr.incl i v hv.2⟩
  obtain ⟨n,hn⟩ := stableDim (A ⊓ T) (stab 14) (stab 13)
  have lower (B : Space K Block) (i : Label) (hi : i.val < 9) (le : B ≤ L i) :
      dim B - e ≤ dim (B ⊓ T) := by
    have map : B.map Y.mulVecLin ≤ kerAt X i := by
      rintro _ ⟨x,hx,rfl⟩
      exact hr.off (probe_zero i hi) (le hx)
    have u := mono map
    rw [p.one] at u
    have := imageDim B Y.mulVecLin
    dsimp only [T]
    omega
  have la := lower A 3 (by decide) sub
  have lb := lower (L 0) 0 (by decide) le_rfl
  rw [q.one] at lb
  have u := modular (A ⊓ T) (L 0 ⊓ T)
  have small : (A ⊓ T) ⊓ (L 0 ⊓ T) ≤ L 3 ⊓ L 0 :=
    le_inf ((inf_le_left.trans inf_le_left).trans sub) (inf_le_right.trans inf_le_left)
  have m := mono small
  rw [q.two _ _ (by decide)] at m
  have := mono (show (A ⊓ T) ⊔ (L 0 ⊓ T) ≤ T from sup_le inf_le_right inf_le_right)
  refine ⟨n,?_⟩
  dsimp only [T] at *
  omega
#print axioms rigidity
end BinaryGrid
