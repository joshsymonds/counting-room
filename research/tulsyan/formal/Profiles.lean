import Slices
import Budget
noncomputable section
namespace BinaryGrid
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
variable {X : Family K Block R} {W : Family K S Block}
  {D : Label → Small K} {Y : Matrix R Block K} {Z : Matrix Block S K}
  {e b c z l g : ℤ}

def inside {I J : Type} [Fintype J] (A : Family K I J) (s : Finset Label) :=
  s.sup fun j => kerAt A 0 ⊓ kerAt A j

theorem innerImage (p : Regular X e b c) {i : Label} (hi : i ≠ 0)
    (s : Finset Label) (hs : 0 ∉ s) (ht : i ∉ s) :
    dim ((inside X s).map (X i).mulVecLin) ≤ s.card * (b-c) := by
  unfold inside
  induction s using Finset.induction_on with
  | empty => simp [dim]
  | @insert a s ha ih =>
    rw [Finset.mem_insert, not_or] at hs ht
    rw [Finset.sup_insert, Submodule.map_sup, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
    exact (subadd _ _).trans (add_le_add
      (p.tripleImage hs.1 hi.symm (Ne.symm ht.1)).le (ih hs.2 ht.2))

omit [Fintype S] in
theorem innerCarry {i : Label} (hi : i ≠ 0) (s : Finset Label) (ht : i ∉ s)
    (f : Vec K →ₗ[K] (R → K))
    (hf : ∀ j, j ≠ i → ∀ v ∈ kerAt W j, f v ∈ kerAt X j) :
    ∀ v ∈ inside W s, f v ∈ inside X s := by
  unfold inside
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.mem_insert, not_or] at ht
    rw [Finset.sup_insert, Finset.sup_insert]
    exact pushSup (fun v hv => ⟨hf 0 hi.symm v hv.1, hf a (Ne.symm ht.1) v hv.2⟩) (ih ht.2)

def loss (d : ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => loss d k + 16*(k*d/16)

theorem insideDim (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (s : Finset Label) (hs : 0 ∉ s) :
      s.card*l ≤ dim (inside W s) + loss (b-c) s.card := by
    induction s using Finset.induction_on with
    | empty => simp [inside, loss, dim]
    | @insert i s hi ih =>
      rw [Finset.mem_insert, not_or] at hs
      specialize ih hs.2
      have ov := h.overlap i (innerImage p (Ne.symm hs.1) s hs.2 hi) (innerCarry (Ne.symm hs.1) s hi)
      have low : (kerAt W 0 ⊓ kerAt W i) ⊓ inside W s ≤ inside W s ⊓ kerAt W i :=
        le_inf inf_le_right (inf_le_left.trans inf_le_right)
      have := (mono low).trans ov
      have hm := modular (kerAt W 0 ⊓ kerAt W i) (inside W s)
      rw [q.two _ _ hs.1] at hm
      rw [Finset.card_insert_of_notMem hi, loss, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        show inside W (insert i s) = (kerAt W 0 ⊓ kerAt W i) ⊔ inside W s from Finset.sup_insert]
      omega

theorem inner (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (k : ℕ) (hk : k ≤ 15) : k*l ≤ z + loss (b-c) k := by
  obtain ⟨s,hs,hk'⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset Label).erase 0) (n:=k) (by simpa [Label] using hk)
  have small : inside W s ≤ kerAt W 0 := Finset.sup_le fun _ _ => inf_le_left
  rw [← hk', ← q.one 0]
  exact (insideDim h p q s (fun hm => (Finset.mem_erase.mp (hs hm)).1 rfl)).trans
    (add_le_add_left (mono small) _)

theorem Realizes.budget (h : Realizes X W D Y Z) (p : Regular X e b c) (q : Regular W z l g)
    (h0 : D 0 = 0) (h1 : D 1 = 0) : 2*(z-e)-l+(b-c) ≤ dim Y.mulVecLin.ker := by
  let L := kerAt W 0 ⊔ kerAt W 1
  have low := imageDim L Y.mulVecLin
  have up : L.map Y.mulVecLin ≤ kerAt X 0 ⊔ kerAt X 1 := by
    rintro _ ⟨v,hv,rfl⟩
    exact pushSup (f:=Y.mulVecLin) (fun _ => h.off h0) (fun _ => h.off h1) v hv
  have a := modular (kerAt W 0) (kerAt W 1)
  have u := modular (kerAt X 0) (kerAt X 1)
  rw [q.two _ _ (by decide),q.one,q.one] at a
  rw [p.two _ _ (by decide),p.one,p.one] at u
  have ht := mono (inf_le_right : L ⊓ Y.mulVecLin.ker ≤ Y.mulVecLin.ker)
  have hu := mono up
  have := p.coeff
  dsimp only [L] at *
  omega

set_option maxHeartbeats 800000 in
theorem profile (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (hr : Realizes X W D Y Z) (h0 : D 0 = 0) (h1 : D 1 = 0) :
    Profile (z-e) (dim Y.mulVecLin.ker) e (b-c) l := by
  obtain ⟨pair,three,four,_,_⟩ := outer h p q
  have a := inner h p q 7 (by decide)
  have u := inner h p q 8 (by decide)
  have v := inner h p q 15 (by decide)
  norm_num [loss] at a u v
  refine ⟨p.coeff.2,pair,?_,?_,?_,?_,?_,?_,hr.budget p q h0 h1⟩ <;> omega

#print axioms profile
end BinaryGrid
