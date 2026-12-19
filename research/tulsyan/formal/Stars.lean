import Arithmetic
import Profiles

noncomputable section
namespace BinaryGrid
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
variable {X : Family K Block R} {W : Family K S Block}
  {D : Label → Small K} {Y : Matrix R Block K} {Z : Matrix Block S K}
  {e b c z l g : ℤ}

omit [Fintype S] in
theorem starCarry (s : Finset Label) (f : Vec K →ₗ[K] (R → K))
    (h0 : ∀ v ∈ kerAt W 0, f v ∈ kerAt X 0)
    (hs : ∀ i ∈ s, ∀ v ∈ kerAt W i, f v ∈ kerAt X i) :
    ∀ v ∈ inside W s, f v ∈ inside X s := by
  unfold inside
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact pushSup (fun v hv => ⟨h0 v hv.1, hs a (Finset.mem_insert_self _ _) v hv.2⟩)
      (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)))

/-- Use L₁ and k further intersections within L₀, including L₀ ∩ L₁ for the count. -/
theorem starOn {n : ℕ} (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (hr : Realizes X W D Y Z) (off : ∀ i, i.val < n → D i = 0)
    {s : Finset Label} (h0 : 0 ∉ s) (h1 : 1 ∉ s) (hs : ∀ i ∈ s, i.val < n)
    (hn : 1 < n) (k : ℕ) (card : s.card = k) :
    (z-e)+k*(l-(b-c)) ≤ dim Y.mulVecLin.ker + loss (b-c) (k+1) := by
  let U := inside W (insert 1 s)
  let L := kerAt W 1
  let f := (X 1).mulVecLin
  let A := (U ⊔ L).map Y.mulVecLin
  have count := insideDim h p q (insert 1 s) (by simp [h0])
  rw [Finset.card_insert_of_notMem h1, card, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at count
  have small : U ≤ kerAt W 0 := Finset.sup_le fun _ _ => inf_le_left
  have meet := (mono (inf_le_inf_left L small))
  rw [q.two _ _ (by decide)] at meet
  have total := modular L U
  rw [q.one, sup_comm] at total
  have lo := imageDim (U ⊔ L) Y.mulVecLin
  have kerY := mono (inf_le_right : (U ⊔ L) ⊓ Y.mulVecLin.ker ≤ Y.mulVecLin.ker)
  have u := imageDim A f
  have kerX := mono (inf_le_right : A ⊓ f.ker ≤ kerAt X 1)
  change _ ≤ dim (kerAt X 1) at kerX
  rw [p.one] at kerX
  have mapA : A.map f ≤ (inside X s).map f := by
    have cy : ∀ v ∈ U ⊔ L, Y.mulVecLin v ∈ inside X s ⊔ kerAt X 1 := by
      have cy1 : ∀ v ∈ L, Y.mulVecLin v ∈ kerAt X 1 :=
        fun _ => hr.off (off 1 hn)
      have cys : ∀ v ∈ inside W s, Y.mulVecLin v ∈ inside X s :=
        starCarry s _ (fun _ => hr.off (off 0 (by change 0 < n; omega)))
          (fun i hi _ => hr.off (off i (hs i hi)))
      unfold U inside
      rw [Finset.sup_insert]
      rw [sup_comm (kerAt W 0 ⊓ _), sup_assoc, sup_of_le_right (show kerAt W 0 ⊓ kerAt W 1 ≤ L from inf_le_right)]
      exact pushSup cys cy1
    rintro _ ⟨v,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (cy w hw)
    refine ⟨x,hx,?_⟩
    rw [← he, map_add, show f y = 0 from hy, add_zero]
  have bound := (mono mapA).trans (innerImage p (by decide : (1:Label) ≠ 0) s h0 h1)
  rw [card] at bound
  dsimp only [A,f,U,L] at *
  rw [mul_sub]
  omega

theorem refineProfile (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (hr : Realizes X W D Y Z) (off : ∀ i, i.val < 9 → D i = 0) :
    Refined (z-e) (dim Y.mulVecLin.ker) e (b-c) l := by
  have j := (outer h p q).2.2.2.1
  have get (k : ℕ) (hk : k ≤ 7) :
      (z-e)+k*(l-(b-c)) ≤ dim Y.mulVecLin.ker + loss (b-c) (k+1) := by
    let pool : Finset Label := {2,3,4,5,6,7,8}
    obtain ⟨s,hs,card⟩ := Finset.exists_subset_card_eq (s:=pool) (n:=k) (hk.trans (by decide))
    exact starOn h p q hr off (s:=s)
      (fun hx => (by decide : 0 ∉ pool) (hs hx)) (fun hx => (by decide : 1 ∉ pool) (hs hx))
      (fun i hi => (by decide : ∀ a ∈ pool, a.val < 9) i (hs hi)) (by decide) k card
  have v := get 5 (by decide)
  have w := get 7 (by decide)
  norm_num [loss] at v w
  refine ⟨profile h p q hr (off 0 (by decide)) (off 1 (by decide)), ?_, ?_, ?_, ?_⟩
  · rw [← q.two 0 1 (by decide)]
    exact Int.natCast_nonneg _
  · rw [sub_add_cancel]
    exact j
  · omega
  · omega
#print axioms refineProfile
end BinaryGrid
