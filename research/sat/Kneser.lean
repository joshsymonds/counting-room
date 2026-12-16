import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The triangle span test on KG(3k,k). A vector has coordinates on k-sets
and a final coordinate t. We ignore values of its function on other sets. -/

namespace CountingRoom.Kneser
open Finset

abbrev Block (k : ℕ) := Finset (Fin (3*k))

variable {k : ℕ} {F : Type} [CommRing F]

structure Triangle (A B C : Block k) : Prop where
  sizeA : A.card = k
  sizeB : B.card = k
  sizeC : C.card = k
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C

structure Branch (A : Block k) (x : Block k → F) (t : F) : Prop where
  line : ∀ S T U, Triangle S T U → x S + x T + x U = t
  zero : ∀ S : Block k, S.card = k → Disjoint S A → x S = 0

-- The sum of three linear subspaces consists of one vector from each.
def Feasible (F : Type) [CommRing F] (A B C : Block k) : Prop :=
  ∃ (x y z : Block k → F) (r s t : F),
    Branch A x r ∧ Branch B y s ∧ Branch C z t ∧
    (∀ S : Block k, S.card = k → x S + y S + z S = 1) ∧ r+s+t = 3

private theorem both {a b : Fin (3*k)} {R S : Block k}
    (hR : R.card + 1 = k) (hS : S.card + 1 = k)
    (ha : a ∉ R) (hb : b ∉ S) (hd : Disjoint (insert a R) (insert b S)) :
    Triangle (insert a R) (insert b S) (insert a R ∪ insert b S)ᶜ := by
  have h₁ : (insert a R).card = k := by rw [card_insert_of_notMem ha, hR]
  have h₂ : (insert b S).card = k := by rw [card_insert_of_notMem hb, hS]
  refine ⟨h₁, h₂, ?_, hd, ?_, ?_⟩
  · rw [card_compl, Fintype.card_fin, card_union_of_disjoint hd, h₁, h₂]
    omega
  · simp only [disjoint_left, mem_compl, mem_union]; grind
  · simp only [disjoint_left, mem_compl, mem_union]; grind

variable {A B C : Block k} {x : Block k → F} {t : F}

private theorem swap_disjoint (h : Branch A x t) (a b : Fin (3*k)) (R S : Block k)
    (hR : R.card + 1 = k) (hS : S.card + 1 = k)
    (ar : a ∉ R) (br : b ∉ R) (as' : a ∉ S) (bs : b ∉ S) (rs : Disjoint R S) :
    x (insert a R) - x (insert b R) = x (insert a S) - x (insert b S) := by
  by_cases ab : a = b
  · simp [ab]
  have d₁ : Disjoint (insert a R) (insert b S) := by
    simp [disjoint_insert_left, disjoint_insert_right, Ne.symm ab, as', br, rs]
  have d₂ : Disjoint (insert b R) (insert a S) := by
    simp [disjoint_insert_left, disjoint_insert_right, ab, bs, ar, rs]
  have e : insert a R ∪ insert b S = insert b R ∪ insert a S := by
    ext; simp only [mem_union, mem_insert]; grind
  have l := h.line _ _ _ (both hR hS ar bs d₁)
  have r := h.line _ _ _ (both hR hS br as' d₂)
  rw [e] at l
  linear_combination l - r

-- A common disjoint context removes the restriction on R and S.
private theorem swap (h : Branch A x t) (a b : Fin (3*k)) (R S : Block k)
    (hR : R.card + 1 = k) (hS : S.card + 1 = k)
    (ar : a ∉ R) (br : b ∉ R) (as' : a ∉ S) (bs : b ∉ S) :
    x (insert a R) - x (insert b R) = x (insert a S) - x (insert b S) := by
  have big : k-1 ≤ (insert a (insert b (R ∪ S)))ᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_le R S
    have := card_insert_le b (R ∪ S)
    have := card_insert_le a (insert b (R ∪ S))
    omega
  obtain ⟨T, sub, sz⟩ := exists_subset_card_eq big
  simp only [subset_iff, mem_compl, mem_insert, mem_union] at sub
  have at' : a ∉ T := by grind
  have bt : b ∉ T := by grind
  have rt : Disjoint R T := by rw [disjoint_left]; grind
  have st : Disjoint S T := by rw [disjoint_left]; grind
  exact (swap_disjoint h a b R T hR (by omega) ar br at' bt rt).trans
    (swap_disjoint h a b S T hS (by omega) as' bs at' bt st).symm

-- Every branch vector is additive on labels. This is an identity over
-- the ring, without a Boolean assumption or a maximality argument.
theorem Branch.additive (h : Branch A x t) (hk : 0 < k) (hA : A.card = k) :
    ∃ w : Fin (3*k) → F, (∀ i, i ∉ A → w i = 0) ∧
      ∀ S : Block k, S.card = k → x S = ∑ i ∈ S, w i := by
  obtain ⟨R, sub, sz⟩ := exists_subset_card_eq
    (show k-1 ≤ Aᶜ.card by rw [card_compl, Fintype.card_fin, hA]; omega)
  simp only [subset_iff, mem_compl] at sub
  let w := fun a => if a ∈ A then x (insert a R) else 0
  refine ⟨w, fun _ hi => ite_eq_right hi, ?_⟩
  suffices ∀ n : ℕ, ∀ S : Block k, S.card = k → (S ∩ A).card = n →
      x S = ∑ i ∈ S, w i from fun S hS => this _ S hS rfl
  intro n
  induction n with
  | zero =>
    intro S hS e
    have d : Disjoint S A := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e)
    rw [h.zero S hS d]
    exact (sum_eq_zero fun i hi => ite_eq_right (disjoint_left.mp d hi)).symm
  | succ n ih =>
    intro S hS e
    obtain ⟨a, ain⟩ := card_pos.mp (show 0 < (S ∩ A).card by omega)
    obtain ⟨as', aa⟩ := mem_inter.mp ain
    let T := S.erase a
    have at' : a ∉ T := notMem_erase _ _
    have ht : T.card + 1 = k := by
      rw [show T = S.erase a from rfl, card_erase_of_mem as']; omega
    have large : 0 < (A ∪ T ∪ R)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_union_le A T
      have := card_union_le (A ∪ T) R
      omega
    obtain ⟨b, fb⟩ := card_pos.mp large
    simp only [mem_compl, mem_union, not_or] at fb
    have ar : a ∉ R := fun ha => sub ha aa
    have eq := swap h a b T R ht (by omega) at' fb.1.2 ar fb.2
    have zr : x (insert b R) = 0 := by
      apply h.zero
      · rw [card_insert_of_notMem fb.2]; omega
      · exact disjoint_insert_left.mpr ⟨fb.1.1, disjoint_left.mpr sub⟩
    have eqT : insert b T ∩ A = (S ∩ A).erase a := by
      ext; simp only [T, mem_inter, mem_insert, mem_erase]; grind
    have rec' := ih (insert b T) (by rw [card_insert_of_notMem fb.1.2, ht])
      (by rw [eqT, card_erase_of_mem ain, e]; omega)
    have back : insert a T = S := insert_erase as'
    rw [back, zr, sub_zero] at eq
    rw [sum_insert fb.1.2, show w b = 0 from ite_eq_right fb.1.1, zero_add] at rec'
    rw [← back, sum_insert at', back, show w a = x (insert a R) from ite_eq_left aa]
    exact (sub_eq_iff_eq_add.mp eq).trans (by rw [rec'])

private theorem constant_sum (hk : 0 < k) (w : Fin (3*k) → F)
    (h : ∀ S : Block k, S.card = k → ∑ i ∈ S, w i = 1) :
    ∃ d : F, (k : F) * d = 1 ∧ ∀ i, w i = d := by
  have same (a b : Fin (3*k)) : w a = w b := by
    have big : k-1 ≤ (insert a ({b} : Block k))ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have le := card_insert_le a ({b} : Block k)
      rw [card_singleton] at le
      omega
    obtain ⟨R, sub, sz⟩ := exists_subset_card_eq big
    simp only [subset_iff, mem_compl, mem_insert, mem_singleton] at sub
    have ar : a ∉ R := by grind
    have br : b ∉ R := by grind
    have ha := h (insert a R) (by rw [card_insert_of_notMem ar]; omega)
    have hb := h (insert b R) (by rw [card_insert_of_notMem br]; omega)
    rw [sum_insert ar] at ha
    rw [sum_insert br] at hb
    exact add_right_cancel (ha.trans hb.symm)
  obtain ⟨S, _, sz⟩ := exists_subset_card_eq
    (show k ≤ (univ : Block k).card by rw [card_univ, Fintype.card_fin]; omega)
  have eq := h S sz
  let a : Fin (3*k) := ⟨0, by omega⟩
  rw [sum_congr rfl (g := fun _ => w a) (fun i _ => same i a), sum_const, sz, nsmul_eq_mul] at eq
  exact ⟨w a, eq, fun i => same i a⟩

private theorem Triangle.count (h : Triangle A B C) (S : Block k) :
    (S ∩ A).card + (S ∩ B).card + (S ∩ C).card = S.card := by
  have d : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨h.ac, h.bc⟩
  have all : A ∪ B ∪ C = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint d, card_union_of_disjoint h.ab,
      h.sizeA, h.sizeB, h.sizeC, Fintype.card_fin]
    omega
  have e : S = S ∩ (A ∪ B ∪ C) := by rw [all, inter_univ]
  have d₁ := h.ab.mono (inter_subset_right (s₁ := S)) (inter_subset_right (s₁ := S))
  have d₂ := d.mono (inter_subset_right (s₁ := S)) (inter_subset_right (s₁ := S))
  conv_rhs => rw [e, inter_union_distrib_left, card_union_of_disjoint d₂,
    inter_union_distrib_left, card_union_of_disjoint d₁]

def share (d : F) (A S : Block k) : F :=
  ((A ∩ S).card : F) * d

private theorem share_sum (h : Triangle A B C) (S : Block k) (sz : S.card = k)
    {d : F} (inv : (k : F) * d = 1) :
    share d S A + share d S B + share d S C = 1 := by
  unfold share
  rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, h.count S, sz, inv]

private theorem share_branch (hA : A.card = k) {d : F} (inv : (k : F) * d = 1) :
    Branch A (share d A) 1 := by
  constructor
  · exact fun _ _ _ h => share_sum h A hA inv
  · intro S _ d
    simp [share, disjoint_iff_inter_eq_empty.mp d.symm]

-- Even when feasible, the affine system has only one solution on k-sets.
theorem forced_share (hk : 0 < k) (h : Triangle A B C)
    {y z : Block k → F} {r s : F} (hx : Branch A x r) (hy : Branch B y s)
    (hz : Branch C z t) (full : ∀ S : Block k, S.card = k → x S + y S + z S = 1) :
    ∃ d : F, (k : F) * d = 1 ∧ ∀ S : Block k, S.card = k → x S = share d A S := by
  obtain ⟨u, u0, hu⟩ := hx.additive hk h.sizeA
  obtain ⟨v, v0, hv⟩ := hy.additive hk h.sizeB
  obtain ⟨w, w0, hw⟩ := hz.additive hk h.sizeC
  have total : ∀ S : Block k, S.card = k → ∑ i ∈ S, (u i + v i + w i) = 1 := by
    intro S sz
    rw [sum_add_distrib, sum_add_distrib, ← hu S sz, ← hv S sz, ← hw S sz, full S sz]
  obtain ⟨d, inv, he⟩ := constant_sum hk _ total
  have coord (i : Fin (3*k)) : u i = if i ∈ A then d else 0 := by
    by_cases hi : i ∈ A
    · simpa only [v0 i (disjoint_left.mp h.ab hi), w0 i (disjoint_left.mp h.ac hi),
        add_zero, ite_eq_left hi] using he i
    · rw [u0 _ hi, ite_eq_right hi]
  refine ⟨d, inv, fun S sz => ?_⟩
  rw [hu S sz, sum_congr rfl (fun i _ => coord i), ← sum_filter, sum_const, nsmul_eq_mul]
  have e : S.filter (· ∈ A) = A ∩ S := by ext; simp [and_comm]
  rw [e, share]

theorem feasible_iff (hk : 0 < k) (h : Triangle A B C) :
    Feasible F A B C ↔ IsUnit (k : F) := by
  constructor
  · rintro ⟨x,y,z,r,s,t,hx,hy,hz,full,_⟩
    obtain ⟨d, inv, _⟩ := forced_share hk h hx hy hz full
    exact isUnit_iff_exists_inv.mpr ⟨d, inv⟩
  · intro unit
    obtain ⟨d, nz⟩ := unit.exists_right_inv
    refine ⟨_, _, _, 1, 1, 1, share_branch h.sizeA nz, share_branch h.sizeB nz,
      share_branch h.sizeC nz, ?_, by norm_num⟩
    intro S sz
    simpa only [share, inter_comm A S, inter_comm B S, inter_comm C S] using share_sum h S sz nz

/-- Over a composite modulus the same linear feasibility question is
governed by coprimality. The Python elimination only runs over fields. -/
theorem modular_iff (m : ℕ) (hk : 0 < k) (h : Triangle A B C) :
    Feasible (ZMod m) A B C ↔ k.Coprime m := by
  rw [feasible_iff hk h, ZMod.isUnit_iff_coprime]

/-- For every anchor triangle and every prime, the span test rejects
exactly in characteristics dividing the block size. -/
theorem rejects_iff (p : ℕ) [Fact p.Prime] (hk : 0 < k) (h : Triangle A B C) :
    ¬ Feasible (ZMod p) A B C ↔ p ∣ k := by
  rw [feasible_iff hk h, isUnit_iff_ne_zero, not_not, ZMod.natCast_eq_zero_iff]

-- The anchor fixes the individual last coordinates even though the
-- algorithm only asks that their sum be three.
def Pinned (F : Type) [CommRing F] (A B C : Block k) : Prop :=
  ∃ x y z : Block k → F, Branch A x 1 ∧ Branch B y 1 ∧ Branch C z 1 ∧
    ∀ S : Block k, S.card = k → x S + y S + z S = 1

theorem pinned_iff (h : Triangle A B C) : Feasible F A B C ↔ Pinned F A B C := by
  constructor
  · rintro ⟨x,y,z,r,s,t,hx,hy,hz,full,_⟩
    have xa := hx.line _ _ _ h
    have yb := hy.line _ _ _ h
    have zc := hz.line _ _ _ h
    have fa := full A h.sizeA
    have fb := full B h.sizeB
    have fc := full C h.sizeC
    simp only [hx.zero _ h.sizeB h.ab.symm, hx.zero _ h.sizeC h.ac.symm,
      hy.zero _ h.sizeA h.ab, hy.zero _ h.sizeC h.bc.symm,
      hz.zero _ h.sizeA h.ac, hz.zero _ h.sizeB h.bc, zero_add, add_zero]
      at xa yb zc fa fb fc
    exact ⟨x,y,z, (xa.symm.trans fa) ▸ hx, (yb.symm.trans fb) ▸ hy,
      (zc.symm.trans fc) ▸ hz, full⟩
  · rintro ⟨x,y,z,hx,hy,hz,full⟩
    exact ⟨x,y,z,1,1,1,hx,hy,hz,full,by norm_num⟩

theorem has_anchor (k : ℕ) : ∃ A B C : Block k, Triangle A B C := by
  obtain ⟨A, _, a⟩ := exists_subset_card_eq
    (show k ≤ (univ : Block k).card by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨B, sub, b⟩ := exists_subset_card_eq
    (show k ≤ Aᶜ.card by rw [card_compl, Fintype.card_fin, a]; omega)
  have ab : Disjoint A B := by
    simp only [subset_iff, mem_compl] at sub
    exact (disjoint_left.mpr sub).symm
  refine ⟨A,B,(A ∪ B)ᶜ,a,b,?_,ab,?_,?_⟩
  · rw [card_compl, Fintype.card_fin, card_union_of_disjoint ab, a, b]; omega
  · simp only [disjoint_left, mem_compl, mem_union]; grind
  · simp only [disjoint_left, mem_compl, mem_union]; grind

theorem integer_iff (hk : 0 < k) (h : Triangle A B C) :
    Feasible ℤ A B C ↔ k = 1 := by
  rw [feasible_iff hk h, Int.isUnit_iff]
  omega

#print axioms forced_share
#print axioms integer_iff
#print axioms feasible_iff
#print axioms modular_iff
#print axioms pinned_iff
#print axioms has_anchor
#print axioms rejects_iff
end CountingRoom.Kneser
