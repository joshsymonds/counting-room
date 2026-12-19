import Units

noncomputable section
namespace BinaryGrid
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]

abbrev Family (K I J : Type) := Label → Matrix I J K

def kerAt {I J : Type} [Fintype J] (X : Family K I J) (i : Label) : Space K J :=
  (X i).mulVecLin.ker

def Realizes (X : Family K Block R) (W : Family K S Block) (D : Label → Small K)
    (Y : Matrix R Block K) (Z : Matrix Block S K) : Prop :=
  ∀ i, X i * Y + Z * W i = amp (D i)

def FreeSlices (X : Family K Block R) (W : Family K S Block) : Prop :=
  ∀ D, ∃ Y Z, Realizes X W D Y Z

variable {X : Family K Block R} {W : Family K S Block}
  {D : Label → Small K} {Y : Matrix R Block K} {Z : Matrix Block S K}

theorem Realizes.flip (h : Realizes X W D Y Z) :
    Realizes (fun i => (W i)ᵀ) (fun i => (X i)ᵀ) (fun i => (D i)ᵀ) Zᵀ Yᵀ := by
  intro i
  simpa only [transpose_add, transpose_mul, add_comm, amp_transpose]
    using congrArg Matrix.transpose (h i)

theorem FreeSlices.flip (h : FreeSlices X W) :
    FreeSlices (fun i => (W i)ᵀ) (fun i => (X i)ᵀ) := by
  intro D'
  obtain ⟨Y',Z',hz⟩ := h (fun i => (D' i)ᵀ)
  exact ⟨_,_,hz.flip⟩

theorem Realizes.eval (h : Realizes X W D Y Z) (i : Label)
    {v : Vec K} (hv : v ∈ kerAt W i) :
    (X i).mulVecLin (Y.mulVecLin v) = act (D i) v := by
  have t := congrArg (fun M : Matrix Block Block K => M.mulVec v) (h i)
  rw [kerAt, LinearMap.mem_ker, mulVecLin_apply] at hv
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero, add_zero] at t
  exact t

theorem Realizes.off (h : Realizes X W D Y Z) {i : Label} (hi : D i = 0)
    {v : Vec K} (hv : v ∈ kerAt W i) : Y.mulVecLin v ∈ kerAt X i := by
  apply LinearMap.mem_ker.mpr
  rw [h.eval i hv, hi]
  simp [act]

theorem FreeSlices.encloseOverlap (h : FreeSlices X W) (i : Label)
    {U : Space K Block} {V : Space K R} {n : ℤ}
    (hv : dim (V.map (X i).mulVecLin) ≤ n)
    (carry : ∀ f : (Vec K) →ₗ[K] (R → K),
      (∀ j, j ≠ i → ∀ v ∈ kerAt W j, f v ∈ kerAt X j) → ∀ v ∈ U, f v ∈ V) :
    ∃ H : Space K Block, U ⊓ kerAt W i ≤ H ∧ dim H ≤ 16*(n/16) ∧
      ∀ M : Small K, ∀ v ∈ U ⊓ kerAt W i, act M v ∈ H := by
  apply enclose hv
  intro M v hm
  obtain ⟨Y',Z',hr⟩ := h (fun j => if j = i then M else 0)
  exact ⟨_,carry Y'.mulVecLin (fun _ hj _ => hr.off (ite_eq_right hj)) _ hm.1,
    by simpa only [ite_true] using hr.eval i hm.2⟩

theorem FreeSlices.overlap (h : FreeSlices X W) (i : Label)
    {U : Space K Block} {V : Space K R} {n : ℤ}
    (hv : dim (V.map (X i).mulVecLin) ≤ n)
    (carry : ∀ f : (Vec K) →ₗ[K] (R → K),
      (∀ j, j ≠ i → ∀ v ∈ kerAt W j, f v ∈ kerAt X j) → ∀ v ∈ U, f v ∈ V) :
    dim (U ⊓ kerAt W i) ≤ 16 * (n / 16) := by
  obtain ⟨_,low,high,_⟩ := h.encloseOverlap i hv carry
  exact (mono low).trans high

structure Regular {I J : Type} [Fintype J] (A : Family K I J) (a b c : ℤ) : Prop where
  one : ∀ i, dim (kerAt A i) = a
  two : ∀ i j, i ≠ j → dim (kerAt A i ⊓ kerAt A j) = b
  three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    dim ((kerAt A i ⊓ kerAt A j) ⊓ kerAt A k) = c

variable {e b c z l g : ℤ}

omit [Fintype S] in
theorem Regular.pairImage (h : Regular X e b c) {i j : Label} (hij : i ≠ j) :
    dim ((kerAt X i).map (X j).mulVecLin) = e-b := by
  have t := imageDim (kerAt X i) (X j).mulVecLin
  change _ + dim (kerAt X i ⊓ kerAt X j) = _ at t
  rw [h.one, h.two i j hij] at t
  omega

theorem Regular.tripleImage (h : Regular X e b c) {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dim ((kerAt X i ⊓ kerAt X j).map (X k).mulVecLin) = b-c := by
  have t := imageDim (kerAt X i ⊓ kerAt X j) (X k).mulVecLin
  change _ + dim ((kerAt X i ⊓ kerAt X j) ⊓ kerAt X k) = _ at t
  rw [h.two i j hij, h.three i j k hij hik hjk] at t
  omega

theorem Regular.coeff (h : Regular X e b c) :
    0 ≤ c ∧ 0 ≤ b-c := by
  have u := h.three 0 1 2 (by decide) (by decide) (by decide)
  have v := h.tripleImage (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  unfold dim at *
  omega

theorem pushSup {I J : Type} {U V : Space K I} {A B : Space K J}
    {f : (I → K) →ₗ[K] (J → K)} (h : ∀ v ∈ U, f v ∈ A)
    (k : ∀ v ∈ V, f v ∈ B) : ∀ v ∈ U ⊔ V, f v ∈ A ⊔ B := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,h x hx,_,k y hy,rfl⟩

set_option maxHeartbeats 800000 in
/-- Track the two orders ending in 2,3 and 3,2. Their product spaces must both
contain the enlarged pair intersection. Keep one enclosure for the equality test. -/
theorem outer (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g) :
    l ≤ 16*((e-(b-c))/16) ∧
    3*z ≤ 256+l+16*((2*e-3*(b-c))/16) ∧
    4*z ≤ 256+l+16*((2*e-3*(b-c))/16)+16*((3*e-5*(b-c))/16) ∧
    16*((l+15)/16) ≤ l + 2*(256+l+16*((2*e-3*(b-c))/16)+16*((3*e-5*(b-c))/16)-4*z) ∧
    dim ((kerAt W 0 ⊔ kerAt W 1) ⊓ kerAt W 2) ≤ 16*((2*e-3*(b-c))/16) ∧
    ∃ A H : Space K Block, A ≤ kerAt W 3 ∧ A ≤ H ∧
      4*z-256-l-16*((2*e-3*(b-c))/16) ≤ dim A ∧ dim H ≤ 16*((3*e-5*(b-c))/16) ∧
      ∀ M : Small K, ∀ v ∈ A, act M v ∈ H := by
  let L := kerAt W
  let E := kerAt X
  obtain ⟨hc,hd⟩ := p.coeff
  have pair := h.overlap 1 (U:=L 0) (V:=E 0) (p.pairImage (i:=0) (by decide)).le
    (fun _ hf => hf 0 (by decide))
  rw [q.two _ _ (by decide)] at pair
  have pr : l ≤ 16*((e-(b-c))/16) := pair.trans (Int.mul_le_mul_of_nonneg_left (Int.ediv_le_ediv (by decide) (by omega)) (by decide))
  have cost (i : Label) (hi : i ≠ 0) (hj : i ≠ 1) :
      dim ((E 0 ⊔ E 1).map (X i).mulVecLin) ≤ 2*e-3*(b-c) := by
    let f := (X i).mulVecLin
    have low : (E 0 ⊓ E 1).map f ≤ (E 0).map f ⊓ (E 1).map f :=
      le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    rw [Submodule.map_sup]
    have a := mono low
    have u := modular ((E 0).map f) ((E 1).map f)
    rw [p.tripleImage (by decide) hi.symm hj.symm] at a
    rw [p.pairImage hi.symm, p.pairImage hj.symm] at u
    dsimp only [f] at u a
    omega
  have last (i j : Label) (i0 : i ≠ 0) (i1 : i ≠ 1) (j0 : j ≠ 0) (j1 : j ≠ 1)
      (ij : i ≠ j) :
      ∃ H : Space K Block, (L 0 ⊔ L 1 ⊔ L i) ⊓ L j ≤ H ∧
        dim H ≤ 16*((3*e-5*(b-c))/16) ∧
        4*z-256-l-16*((2*e-3*(b-c))/16) ≤ dim ((L 0 ⊔ L 1 ⊔ L i) ⊓ L j) ∧
        ∀ M : Small K, ∀ v ∈ (L 0 ⊔ L 1 ⊔ L i) ⊓ L j, act M v ∈ H := by
    have cost3 : dim ((E 0 ⊔ E 1 ⊔ E i).map (X j).mulVecLin) ≤ 3*e-5*(b-c) := by
      let f := (X j).mulVecLin
      have low : (E 0 ⊓ E i).map f ≤ (E 0 ⊔ E 1).map f ⊓ (E i).map f :=
        le_inf (Submodule.map_mono (inf_le_left.trans le_sup_left)) (Submodule.map_mono inf_le_right)
      rw [Submodule.map_sup]
      have a := mono low
      have u := modular ((E 0 ⊔ E 1).map f) ((E i).map f)
      rw [p.tripleImage i0.symm j0.symm ij] at a
      rw [p.pairImage ij] at u
      have := cost j j0 j1
      dsimp only [f] at u a
      omega
    have t := h.overlap i (U:=L 0 ⊔ L 1) (cost i i0 i1)
      (fun _ hf => pushSup (hf 0 i0.symm) (hf 1 i1.symm))
    obtain ⟨H,lo,up,actH⟩ := h.encloseOverlap j (U:=L 0 ⊔ L 1 ⊔ L i) cost3
      (fun _ hf => pushSup (pushSup (hf 0 j0.symm) (hf 1 j1.symm)) (hf i ij))
    refine ⟨H,lo,up,?_,actH⟩
    have t1 := modular (L 0) (L 1)
    have t2 := modular (L 0 ⊔ L 1) (L i)
    have t3 := modular (L 0 ⊔ L 1 ⊔ L i) (L j)
    rw [q.two _ _ (by decide), q.one, q.one] at t1
    rw [q.one] at t2 t3
    have := cap (L 0 ⊔ L 1 ⊔ L i ⊔ L j)
    dsimp only [L] at *
    omega
  obtain ⟨H,hH,uH,aH,mH⟩ := last 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨G,hG,uG,aG,mG⟩ := last 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  let A := (L 0 ⊔ L 1 ⊔ L 2) ⊓ L 3
  let B := (L 0 ⊔ L 1 ⊔ L 3) ⊓ L 2
  have ab := modular A B
  have small := mono (show A ⊓ B ≤ L 2 ⊓ L 3 from
    le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
  have big := mono (sup_le_sup hH hG)
  rw [q.two _ _ (by decide)] at small
  have both := modular H G
  have joint := rounded (U:=L 2 ⊓ L 3) (le_refl (dim (H ⊓ G)))
    (fun M v hv => ⟨mH M v ⟨Submodule.mem_sup_right hv.1,hv.2⟩,
      mG M v ⟨Submodule.mem_sup_right hv.2,hv.1⟩⟩)
  rw [q.two _ _ (by decide)] at joint
  have cj : (l+15)/16 ≤ dim (H ⊓ G)/16 := by
    apply Int.le_of_lt_add_one
    rw [Int.ediv_lt_iff_lt_mul (by decide)]
    omega
  have t := h.overlap 2 (U:=L 0 ⊔ L 1) (cost 2 (by decide) (by decide))
    (fun _ hf => pushSup (hf 0 (by decide)) (hf 1 (by decide)))
  have t1 := modular (L 0) (L 1)
  have t2 := modular (L 0 ⊔ L 1) (L 2)
  rw [q.two _ _ (by decide), q.one, q.one] at t1
  rw [q.one] at t2
  have := cap (L 0 ⊔ L 1 ⊔ L 2)
  have := mono hH
  refine ⟨pr,?_,?_,?_,t,A,H,inf_le_right,hH,aH,uH,mH⟩
  all_goals dsimp only [A,B,L] at *
  all_goals omega
end BinaryGrid
