import Shared

noncomputable section
namespace BinaryGrid.Six
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
  {X : Family K Block R} {W : Family K S Block} {e b c z l g : ℤ}

/-- A collection of pairs on s. The cost is paid only when adding a fresh input. -/
structure Pack (X : Family K Block R) (W : Family K S Block) (s : Finset Label)
    (cost low bill : ℤ) where
  U : Space K Block
  V : Space K R
  large : low ≤ dim U
  small : dim V ≤ bill
  cheap : ∀ i ∉ s, dim (V.map (X i).mulVecLin) ≤ cost
  carry : ∀ f : Vec K →ₗ[K] (R → K),
    (∀ j ∈ s, ∀ v ∈ kerAt W j, f v ∈ kerAt X j) → ∀ v ∈ U, f v ∈ V

private theorem star (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (i : Label) (s : Finset Label) (hi : i ∉ s) :
    ∃ P : Pack X W (insert i s) (s.card*(b-c)) (s.card*l-loss (b-c) s.card) (s.card*b),
      P.U ≤ kerAt W i := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨⊥,⊥,by simp [dim,loss],by simp [dim],by simp [dim],by simp⟩,bot_le⟩
  | @insert j s hj ih =>
    rw [Finset.mem_insert,not_or] at hi
    obtain ⟨P,small⟩ := ih hi.2
    have fresh : j ∉ insert i s := by simp [Ne.symm hi.1,hj]
    have ov := h.overlap j (U:=P.U) (P.cheap j fresh)
      (fun f hf => P.carry f (fun a ha => hf a (by rintro rfl; contradiction)))
    let A := kerAt W i ⊓ kerAt W j
    let B := kerAt X i ⊓ kerAt X j
    refine ⟨⟨P.U ⊔ A, P.V ⊔ B,?_,?_,?_,?_⟩,sup_le small inf_le_left⟩
    · have := P.large
      have := modular P.U A
      have := mono (inf_le_inf_left P.U (show A ≤ kerAt W j from inf_le_right))
      have : dim A = l := q.two _ _ hi.1
      rw [Finset.card_insert_of_notMem hj,loss,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      omega
    · rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (subadd _ _).trans (add_le_add P.small (p.two _ _ hi.1).le)
    · intro k hk
      simp only [Finset.mem_insert,not_or] at hk
      rw [Submodule.map_sup, Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      exact (subadd _ _).trans (add_le_add (P.cheap k (by simp [hk.1,hk.2.2]))
        (p.tripleImage hi.1 (Ne.symm hk.1) (Ne.symm hk.2.1)).le)
    · intro f hf
      apply pushSup
      · exact P.carry f (fun a ha => hf a (by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem ha))
      · exact fun v hv => ⟨hf i (by simp) v hv.1,hf j (by simp) v hv.2⟩

private theorem complete (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (s : Finset Label) :
    Nonempty (Pack X W s (edges s.card*(b-c)) (edges s.card*l-waste (b-c) s.card) (edges s.card*b)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨⊥,⊥,by simp [dim,edges,waste],by simp [dim,edges],by simp [dim,edges],by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨P⟩ := ih
    obtain ⟨Q,sub⟩ := star h p q i s hi
    have ov := h.overlap i (U:=P.U) (P.cheap i hi)
      (fun f hf => P.carry f (fun a ha => hf a (by rintro rfl; contradiction)))
    rw [Finset.card_insert_of_notMem hi, waste, edges,add_mul,add_mul]
    refine ⟨⟨P.U ⊔ Q.U,P.V ⊔ Q.V,?_,?_,?_,?_⟩⟩
    · have := P.large
      have := Q.large
      have := modular P.U Q.U
      have := mono (inf_le_inf_left P.U sub)
      omega
    · rw [add_mul]
      exact (subadd _ _).trans (add_le_add P.small Q.small)
    · intro k hk
      rw [Submodule.map_sup]
      exact (subadd _ _).trans (add_le_add (P.cheap k (fun a => hk (Finset.mem_insert_of_mem a)))
        (Q.cheap k hk))
    · exact fun f hf => pushSup (P.carry f (fun a ha => hf a (Finset.mem_insert_of_mem ha)))
        (Q.carry f hf)

theorem countPairs (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g) :
    Counts (b-c) l := by
  intro n hn
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset Label))
    (n:=n) (by simpa [Label] using hn)
  obtain ⟨P⟩ := complete h p q s
  have := P.large.trans (cap P.U)
  rw [hs] at this
  omega

/-- The additional space needs to lie in L₀. Its construction may use the
same partners as the graph, since only vertex 0 needs to be fresh. -/
theorem graphPay (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    {Y : Matrix R Block K} {Z : Matrix Block S K} {M : Label → Small K}
    (hr : Realizes X W M Y Z) (off : ∀ i, i.val < 11 → M i = 0) :
    profit (b-c) l c ≤ dim Y.mulVecLin.ker ∧
    ∀ (U : Space K Block) (C : Space K R), U ≤ kerAt W 0 →
      (∀ v ∈ U, Y.mulVecLin v ∈ C) →
      max 0 (bonus (b-c) l c) + dim U - dim C ≤ dim Y.mulVecLin.ker := by
  let partners : Finset Label := {1,2,3,4,5,6,7,8,9,10}
  obtain ⟨s,hs,card⟩ := Finset.exists_subset_card_eq (s:=partners)
    (n:=order (b-c)) ((order_le _).trans (by decide))
  have fresh : 0 ∉ s := fun hx => (by decide : (0:Label) ∉ partners) (hs hx)
  have zero (j : Label) (hj : j ∈ s) : M j = 0 :=
    off j ((by decide : ∀ a ∈ partners, a.val < 11) j (hs hj))
  obtain ⟨P⟩ := complete h p q s
  have carry := P.carry Y.mulVecLin (fun j hj _ => hr.off (zero j hj))
  have large : profit (b-c) l c ≤ dim P.U - dim P.V := by
    have := P.large
    have := P.small
    rw [profit,show l-(b-c)-c = l-b by omega,← card,mul_sub]
    omega
  refine ⟨large.trans (pay carry),fun U C sub send => ?_⟩
  have ov := h.overlap 0 (U:=P.U) (P.cheap 0 fresh)
    (fun f hf => P.carry f (fun a ha => hf a (by rintro rfl; contradiction)))
  conv at ov => rhs; rw [card]
  have := mono (inf_le_inf_left P.U sub)
  have := modular P.U U
  have := subadd P.V C
  have := pay send
  have := pay (Y:=Y) (pushSup carry send)
  unfold bonus
  omega
#print axioms graphPay
end BinaryGrid.Six
