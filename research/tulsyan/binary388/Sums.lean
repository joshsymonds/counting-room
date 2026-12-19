import Symmetry
import Score
noncomputable section
namespace BinaryGrid.Six
open Matrix
variable {K I J R S : Type} [Field K] [Fintype J] [Fintype R] [Fintype S]

def spanK (A : Family K I J) (s : Finset Label) := s.sup (kerAt A)
def Series (A : Family K I J) (f : ℕ → ℤ) : Prop :=
  ∀ s : Finset Label, dim (spanK A s) = f s.card

variable {A : Family K I J} {f : ℕ → ℤ}
theorem series (ha : SymmetricRows A) : ∃ f, Series A f := by
  classical
  let set (n : ℕ) := if h : ∃ s : Finset Label, s.card = n then h.choose else ∅
  refine ⟨fun n => dim (spanK A (set n)),fun s => ?_⟩
  have hs : s.card = (set s.card).card := by
    have ex : ∃ t : Finset Label, t.card = s.card := ⟨s,rfl⟩
    simp only [set,dite_eq_left ex,ex.choose_spec]
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq s _ hs
  obtain ⟨σ,hσ⟩ := ha π
  dsimp only
  rw [← hπ]
  apply twistDim σ
  clear hπ hs
  induction s using Finset.induction_on with
  | empty =>
    intro v
    simp [spanK,funext_iff]
  | @insert i s _ ih =>
    intro v
    simp only [spanK,Finset.map_insert,Finset.sup_insert,Submodule.mem_sup]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨_,(twistKer hσ i x).mp hx,_,(ih y).mp hy,by ext; simp⟩
    · rintro ⟨x,hx,y,hy,he⟩
      exact ⟨fun j => σ.symm (x j),(twistKer hσ i _).mpr (by simpa using hx),
        fun j => σ.symm (y j),(ih _).mpr (by simpa [spanK] using hy),by
          ext j
          apply σ.injective
          simpa using congrFun he j⟩

theorem Series.meet {a b c : ℤ} (r : Series A f) (p : Regular A a b c)
    {i : Label} {s : Finset Label} (hi : i ∉ s) :
    dim (spanK A s ⊓ kerAt A i) = a+f s.card-f (s.card+1) := by
  have t := r (insert i s)
  rw [Finset.card_insert_of_notMem hi, spanK,Finset.sup_insert,sup_comm] at t
  have u := modular (spanK A s) (kerAt A i)
  rw [r s,p.one] at u
  unfold spanK at u ⊢
  omega

theorem Series.pair {a b c : ℤ} (r : Series A f) (p : Regular A a b c) :
    f 2 = 2*a-b := by
  have t := r {0,1}
  rw [show ({0,1}:Finset Label).card = 2 by decide,spanK,Finset.sup_insert,Finset.sup_singleton] at t
  have u := modular (kerAt A 0) (kerAt A 1)
  rw [p.one,p.one,p.two _ _ (by decide)] at u
  omega

theorem Series.bound {a b c : ℤ} (r : Series A f) (p : Regular A a b c) :
    f 3 ≤ 3*a-3*b+c := by
  have t := r {2,0,1}
  rw [show ({2,0,1}:Finset Label).card = 3 by decide,spanK,Finset.sup_insert,Finset.sup_insert,
    Finset.sup_singleton] at t
  let E := kerAt A
  have lo : (E 0 ⊓ E 2) ⊔ (E 1 ⊓ E 2) ≤ E 2 ⊓ (E 0 ⊔ E 1) :=
    sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_right (inf_le_left.trans le_sup_right))
  have a1 := modular (E 0 ⊓ E 2) (E 1 ⊓ E 2)
  rw [show (E 0 ⊓ E 2) ⊓ (E 1 ⊓ E 2) = E 0 ⊓ E 1 ⊓ E 2 by
    ext; simp only [Submodule.mem_inf]; tauto,p.three _ _ _ (by decide) (by decide) (by decide),
    p.two _ _ (by decide),p.two _ _ (by decide)] at a1
  have a2 := modular (E 0) (E 1)
  have a3 := modular (E 2) (E 0 ⊔ E 1)
  rw [p.one,p.one,p.two _ _ (by decide)] at a2
  rw [p.one] at a3
  have := mono lo
  dsimp only [E] at *
  omega

variable {X : Family K Block R} {W : Family K S Block} {e b c z l g : ℤ}
  {B D : ℕ → ℤ}

omit [Fintype S] in
theorem sendSpan {s : Finset Label} {F : Vec K →ₗ[K] (R → K)}
    (hf : ∀ j ∈ s, ∀ v ∈ kerAt W j, F v ∈ kerAt X j) :
    ∀ v ∈ spanK W s, F v ∈ spanK X s := by
  unfold spanK
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert]
    exact pushSup (hf i (by simp)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

def Q (X : Family K Block R) (i : Label) (s : Finset Label) :=
  (spanK X s).map (X i).mulVecLin

theorem qdim (p : Regular X e b c) (r : Series X B)
    {s : Finset Label} {i : Label} (hi : i ∉ s) :
    dim (Q X i s) = B (s.card+1)-e := by
  have a := imageDim (spanK X s) (X i).mulVecLin
  change dim (Q X i s) + dim (spanK X s ⊓ kerAt X i) = _ at a
  rw [r.meet p hi,r s] at a
  omega

theorem growsBy (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (r : Series X B) (u : Series W D)
    (s : Finset Label) (i : Label) (hi : i ∉ s) :
    z+D s.card-D (s.card+1) ≤ 16*((B (s.card+1)-e)/16) := by
  rw [← u.meet q hi]
  exact h.overlap i (qdim p r hi).le
    (fun _ hf => sendSpan (fun j hj => hf j (by rintro rfl; contradiction)))

theorem lengths (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (r : Series X B) (u : Series W D) :
    0 ≤ D 3 ∧ D 3 ≤ 256 ∧ D 4 ≤ 256 ∧
    up (D 3+z-256) 1 ≤ B 4-e ∧ up (D 3+2*z-256) 2 ≤ B 5-e ∧
    sixLow (D 3) z ≤ B 6-e := by
  let s : Finset Label := {0,1,2}
  let t := insert 3 s
  let v := insert 4 t
  let w := insert 5 v
  let y := insert 6 w
  let last := insert 7 y
  have endCard : last.card = 8 := by decide
  have he : y.card = 7 := by decide
  have ha : s.card = 3 := by decide
  have hb : t.card = 4 := by decide
  have hc : v.card = 5 := by decide
  have hd : w.card = 6 := by decide
  have a := growsBy h p q r u s 3 (by decide)
  have b1 := growsBy h p q r u t 4 (by decide)
  have c1 := growsBy h p q r u v 5 (by decide)
  have d1 := growsBy h p q r u w 6 (by decide)
  have cd := mono (show spanK X w ≤ spanK X y from Finset.sup_mono (by decide : w ⊆ y))
  have e1 := growsBy h p q r u y 7 (by decide)
  have de := mono (show spanK X y ≤ spanK X last from Finset.sup_mono (by decide : y ⊆ last))
  have drop2 := mono (inf_le_inf (show spanK X w ≤ spanK X y from Finset.sup_mono (by decide : w ⊆ y))
    (le_refl (kerAt X 7)))
  rw [r.meet p (by decide : (7:Label) ∉ w),r.meet p (by decide : (7:Label) ∉ y),hd,he] at drop2
  have drop := mono (inf_le_inf (show spanK X v ≤ spanK X w from Finset.sup_mono (by decide : v ⊆ w)) (le_refl (kerAt X 6)))
  rw [r.meet p (by decide : (6:Label) ∉ v),r.meet p (by decide : (6:Label) ∉ w),hc,hd] at drop
  have ab := mono (show spanK X t ≤ spanK X v from Finset.sup_mono (by decide : t ⊆ v))
  have bc := mono (show spanK X v ≤ spanK X w from Finset.sup_mono (by decide : v ⊆ w))
  have nn : 0 ≤ dim (spanK W s) := Int.natCast_nonneg _
  have u3 := cap (spanK W s)
  have u4 := cap (spanK W t)
  have u5 := cap (spanK W v)
  have u6 := cap (spanK W w)
  have u7 := cap (spanK W y)
  have u8 := cap (spanK W last)
  simp only [r _,u _,ha,hb,hc,hd,he,endCard,Nat.reduceAdd] at a b1 c1 d1 e1 ab bc cd de nn u3 u4 u5 u6 u7 u8
  norm_num at drop drop2
  have m4 := Int.ediv_le_ediv (by decide : (0:ℤ) < 16) (show B 4-e ≤ B 5-e by omega)
  have m5 := Int.ediv_le_ediv (by decide : (0:ℤ) < 16) (show B 5-e ≤ B 6-e by omega)
  have m6 := Int.ediv_le_ediv (by decide : (0:ℤ) < 16) (show B 6-e ≤ B 7-e by omega)
  have m7 := Int.ediv_le_ediv (by decide : (0:ℤ) < 16) (show B 7-e ≤ B 8-e by omega)
  have r4 : up (D 3+z-256) 1 ≤ B 4-e := by unfold up; omega
  have r5 : up (D 3+2*z-256) 2 ≤ B 5-e := by unfold up; omega
  have r6 : up (D 3+3*z-256) 3 ≤ B 6-e := by unfold up; omega
  have r7 : up (D 3+4*z-256) 4 ≤ B 7-e := by unfold up; omega
  have r8 : up (D 3+5*z-256) 5 ≤ B 8-e := by unfold up; omega
  exact ⟨nn,u3,u4,r4,r5,max_le r6 (max_le (by omega) (by omega))⟩
end BinaryGrid.Six
