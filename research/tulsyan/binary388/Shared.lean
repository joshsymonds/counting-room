import Sums
noncomputable section
namespace BinaryGrid.Six
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
  {X : Family K Block R} {W : Family K S Block} {e b c z l g : ℤ}
  {B D : ℕ → ℤ}

def meetK {I J : Type} [Fintype J] (A : Family K I J) (i : Label) (s : Finset Label) :=
  spanK A s ⊓ kerAt A i

theorem insideQ (h : FreeSlices X W) {i : Label} {s : Finset Label} (hi : i ∉ s) :
    ∀ M : Small K, ∀ v ∈ meetK W i s, act M v ∈ Q X i s := by
  intro M v hv
  obtain ⟨Y,Z,hr⟩ := h (fun j => if j = i then M else 0)
  have send : ∀ j ∈ s, ∀ w ∈ kerAt W j, Y.mulVecLin w ∈ kerAt X j :=
    fun j hj _ => hr.off (ite_eq_right (by rintro rfl; contradiction))
  exact ⟨_,sendSpan send v hv.1,by simpa using hr.eval i hv.2⟩

/-- Saturate two different final additions to the same triple. -/
theorem joint3 (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (r : Series X B) (u : Series W D) :
    2*(3*z-l-D 3)-l+16*((l+15)/16) ≤ 32*((2*e-3*(b-c)-2*c)/16) := by
  have step (i : Label) (s : Finset Label) (hi : i ∉ s) (hs : s.card = 2) :
      ∃ H : Space K Block, meetK W i s ≤ H ∧ dim H ≤ 16*((B 3-e)/16) ∧
        dim (meetK W i s) = 3*z-l-D 3 ∧
        ∀ M : Small K, ∀ v ∈ meetK W i s, act M v ∈ H := by
    have a := qdim p r hi
    rw [hs] at a
    obtain ⟨H,sub,small,actH⟩ := enclose a.le (insideQ h hi)
    refine ⟨H,sub,small,?_,actH⟩
    rw [meetK,u.meet q hi,hs,u.pair q,show 2+1 = (3:ℕ) by rfl]
    omega
  let A := meetK W 2 {0,1}
  let F := meetK W 1 {0,2}
  obtain ⟨H,ha,dh,da,ma⟩ := step 2 {0,1} (by decide) (by decide)
  obtain ⟨G,hf,dg,df,mf⟩ := step 1 {0,2} (by decide) (by decide)
  have ij := q.two 1 2 (by decide)
  have sa := mono (show A ⊓ F ≤ kerAt W 1 ⊓ kerAt W 2 from
    le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
  have sf := mono (sup_le_sup ha hf)
  have h1 : kerAt W 1 ≤ spanK W {0,1} := Finset.le_sup (by decide : (1:Label) ∈ ({0,1}:Finset Label))
  have h2 : kerAt W 2 ≤ spanK W {0,2} := Finset.le_sup (by decide : (2:Label) ∈ ({0,2}:Finset Label))
  have joint := rounded (U:=kerAt W 1 ⊓ kerAt W 2) (le_refl (dim (H ⊓ G)))
    (fun M v hv => ⟨ma M v ⟨h1 hv.1,hv.2⟩,mf M v ⟨h2 hv.2,hv.1⟩⟩)
  have := modular A F
  have := modular H G
  have := r.bound p
  have := p.coeff
  dsimp only [A,F] at *
  omega

variable {Y : Matrix R Block K} {Z : Matrix Block S K} {M : Label → Small K}
def pool : Finset Label := {0,1,2,3,4,5}

omit [Fintype S] in
theorem pay {U : Space K Block} {V : Space K R} (send : ∀ v ∈ U, Y.mulVecLin v ∈ V) :
    dim U - dim V ≤ dim Y.mulVecLin.ker := by
  have := imageDim U Y.mulVecLin
  have := mono (show U.map Y.mulVecLin ≤ V from by rintro _ ⟨v,hv,rfl⟩; exact send v hv)
  have := mono (inf_le_right : U ⊓ Y.mulVecLin.ker ≤ Y.mulVecLin.ker)
  omega

theorem offSet (hr : Realizes X W M Y Z) (off : ∀ i ∈ pool, M i = 0)
    {s : Finset Label} (hs : s ⊆ pool) : ∀ v ∈ spanK W s, Y.mulVecLin v ∈ spanK X s :=
  sendSpan (fun j hj _ => hr.off (off j (hs hj)))

/-- Intersect two disjoint triple sums instead of passing to the quotient. -/
theorem disjoint (hr : Realizes X W M Y Z) (off : ∀ i ∈ pool, M i = 0)
    (r : Series X B) (u : Series W D) :
    B 6-2*B 3+2*D 3-256 ≤ dim Y.mulVecLin.ker := by
  let s : Finset Label := {0,1,2}
  let t : Finset Label := {3,4,5}
  have key := pay (Y:=Y) (U:=spanK W s ⊓ spanK W t) (V:=spanK X s ⊓ spanK X t)
    (fun v hv => ⟨offSet hr off (by decide : s ⊆ pool) v hv.1,
      offSet hr off (by decide : t ⊆ pool) v hv.2⟩)
  have a := modular (spanK W s) (spanK W t)
  have b1 := modular (spanK X s) (spanK X t)
  have := cap (spanK W s ⊔ spanK W t)
  have eq : spanK X s ⊔ spanK X t = spanK X (s ∪ t) := Finset.sup_union.symm
  rw [eq,r _,r _,r _,show (s ∪ t).card = 6 by decide,show s.card = 3 by decide,
    show t.card = 3 by decide] at b1
  rw [u _,u _,show s.card = 3 by decide,show t.card = 3 by decide] at a
  omega
end BinaryGrid.Six
