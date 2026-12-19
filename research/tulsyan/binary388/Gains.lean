import Shared

noncomputable section
namespace BinaryGrid.Six
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
  {X : Family K Block R} {W : Family K S Block} {e b c z l g : ℤ}
  {B D : ℕ → ℤ} {Y : Matrix R Block K} {Z : Matrix Block S K} {M : Label → Small K}

omit [Fintype S] in
private theorem deficiency {I : Type} [Fintype I] {A B U V : Space K I} (ha : U ≤ A) (hb : V ≤ B) :
    dim (A ⊔ B) + dim U + dim V ≤ dim (U ⊔ V) + dim A + dim B := by
  have := modular A B
  have := modular U V
  have := mono (inf_le_inf ha hb)
  omega

structure Gain (X : Family K Block R) (W : Family K S Block) (Y : Matrix R Block K)
    (i j k : Label) (v : ℤ) where
  U : Space K Block
  C : Space K R
  sub : U ≤ kerAt W i
  left : kerAt X i ⊓ kerAt X j ≤ C
  right : kerAt X i ⊓ kerAt X k ≤ C
  send : ∀ x ∈ U, Y.mulVecLin x ∈ C
  large : v ≤ dim U - dim C

/-- Two sets of partners of size n, union N-1, intersection a. -/
def Pick (i j k : Label) (n N a : ℕ) (s t : Finset Label) :=
  i ∈ pool ∧ i ∉ s ∧ i ∉ t ∧ j ∈ s ∧ k ∈ s ∧ s ⊆ pool ∧ t ⊆ pool ∧
  s.card = n ∧ t.card = n ∧ (s ∪ t).card+1 = N ∧ (s ∩ t).card = a

def value (e z : ℤ) (B D : ℕ → ℤ) (n N a : ℕ) :=
  B N-e-2*B n + 2*(z+D n-D (n+1)) + (e+B a-B (a+1))

theorem two (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (r : Series X B) (u : Series W D) (hr : Realizes X W M Y Z)
    (off : ∀ i ∈ pool, M i = 0) {i j k : Label} {n N a : ℕ} {s t : Finset Label}
    (pick : Pick i j k n N a s t) :
    Nonempty (Gain X W Y i j k (value e z B D n N a)) := by
  obtain ⟨hi,is,it,hj,hk,sp,tp,sc,tc,uc,ic⟩ := pick
  have sub (w : Finset Label) (hw : i ∉ w) : meetK W i w ≤ Q X i w :=
    fun v hv => by simpa using insideQ h hw 1 v hv
  have send (w : Finset Label) (hw : w ⊆ pool) :
      ∀ v ∈ meetK W i w, Y.mulVecLin v ∈ meetK X i w :=
    fun v hv => ⟨offSet hr off hw v hv.1,hr.off (off i hi) hv.2⟩
  have contained (j : Label) (mem : j ∈ s) : kerAt X i ⊓ kerAt X j ≤ meetK X i s :=
    le_inf (inf_le_right.trans (Finset.le_sup mem)) inf_le_left
  refine ⟨⟨meetK W i s ⊔ meetK W i t, meetK X i s ⊔ meetK X i t,
    sup_le inf_le_right inf_le_right,(contained j hj).trans le_sup_left,
    (contained k hk).trans le_sup_left,pushSup (send s sp) (send t tp),?_⟩⟩
  have low := deficiency (sub s is) (sub t it)
  have qu : Q X i s ⊔ Q X i t = Q X i (s ∪ t) := by
    rw [Q,Q,Q,spanK,spanK,spanK,Finset.sup_union,Submodule.map_sup]
  rw [qu,qdim p r (by simp [is,it]),qdim p r is,qdim p r it] at low
  have high := modular (meetK X i s) (meetK X i t)
  have meet := mono (show meetK X i (s ∩ t) ≤ meetK X i s ⊓ meetK X i t from
    le_inf (inf_le_inf (Finset.sup_mono Finset.inter_subset_left) le_rfl)
      (inf_le_inf (Finset.sup_mono Finset.inter_subset_right) le_rfl))
  have a1 : dim (meetK W i s) = z+D n-D (n+1) := by rw [meetK,u.meet q is,sc]
  have a2 : dim (meetK W i t) = z+D n-D (n+1) := by rw [meetK,u.meet q it,tc]
  have b1 : dim (meetK X i s) = e+B n-B (n+1) := by rw [meetK,r.meet p is,sc]
  have b2 : dim (meetK X i t) = e+B n-B (n+1) := by rw [meetK,r.meet p it,tc]
  have b3 : dim (meetK X i (s ∩ t)) = e+B a-B (a+1) := by
    rw [meetK,r.meet p (by simp [is]),ic]
  rw [uc,sc,tc] at low
  unfold value
  omega

omit [Fintype S] in
private theorem three (p : Regular X e b c) (q : Regular W z l g)
    (u : Series W D) {v : ℤ} (A : Gain X W Y 0 1 2 v) (F : Gain X W Y 1 0 2 v)
    (G : Gain X W Y 2 0 1 v) :
    3*v+D 3-3*z+3*b-c ≤ dim Y.mulVecLin.ker := by
  let E := kerAt X
  have payment := pay (Y:=Y) (pushSup (pushSup A.send F.send) G.send)
  have d1 := deficiency A.sub F.sub
  have d2 := deficiency (sup_le_sup A.sub F.sub) G.sub
  have tr := u {2,0,1}
  rw [spanK,Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton,sup_comm,
    show ({2,0,1}:Finset Label).card = 3 by decide] at tr
  rw [q.one,q.one] at d1
  rw [q.one] at d2
  have i1 := mono (show E 0 ⊓ E 1 ≤ A.C ⊓ F.C from
    le_inf A.left ((inf_comm _ _).le.trans F.left))
  have i2 := mono (show (E 0 ⊓ E 2) ⊔ (E 1 ⊓ E 2) ≤ (A.C ⊔ F.C) ⊓ G.C from
    sup_le (le_inf (A.right.trans le_sup_left) ((inf_comm _ _).le.trans G.left))
      (le_inf (F.right.trans le_sup_right) ((inf_comm _ _).le.trans G.right)))
  have m := modular (E 0 ⊓ E 2) (E 1 ⊓ E 2)
  rw [show (E 0 ⊓ E 2) ⊓ (E 1 ⊓ E 2) = E 0 ⊓ E 1 ⊓ E 2 by
    ext; simp only [Submodule.mem_inf]; tauto,p.three _ _ _ (by decide) (by decide) (by decide),
    p.two _ _ (by decide),p.two _ _ (by decide)] at m
  rw [p.two _ _ (by decide)] at i1
  have := modular A.C F.C
  have := modular (A.C ⊔ F.C) G.C
  have := A.large
  have := F.large
  have := G.large
  omega

def chargeGain (e b c z : ℤ) (B D : ℕ → ℤ) (n N a : ℕ) :=
  3*value e z B D n N a+D 3-3*z+3*b-c

theorem gains (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (r : Series X B) (u : Series W D) (hr : Realizes X W M Y Z)
    (off : ∀ i ∈ pool, M i = 0) :
    chargeGain e b c z B D 2 4 1 ≤ dim Y.mulVecLin.ker ∧
    chargeGain e b c z B D 2 5 0 ≤ dim Y.mulVecLin.ker ∧
    chargeGain e b c z B D 3 5 2 ≤ dim Y.mulVecLin.ker := by
  have get (n N a : ℕ) (s t v w y f : Finset Label)
      (h0 : Pick 0 1 2 n N a s t) (h1 : Pick 1 0 2 n N a v w) (h2 : Pick 2 0 1 n N a y f) :
      chargeGain e b c z B D n N a ≤ dim Y.mulVecLin.ker :=
    three p q u (two h p q r u hr off h0).some (two h p q r u hr off h1).some
      (two h p q r u hr off h2).some
  refine ⟨get 2 4 1 {1,2} {1,3} {0,2} {0,3} {0,1} {0,3} ?_ ?_ ?_,
    get 2 5 0 {1,2} {3,4} {0,2} {3,4} {0,1} {3,4} ?_ ?_ ?_,
    get 3 5 2 {1,2,3} {1,2,4} {0,2,3} {0,2,4} {0,1,3} {0,1,4} ?_ ?_ ?_⟩
  all_goals unfold Pick; decide

#print axioms gains
end BinaryGrid.Six
