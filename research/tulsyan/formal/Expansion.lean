import Profiles

noncomputable section
namespace BinaryGrid
open Matrix
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]

def test (i : Label) : Small K :=
  if i = 2 then 1 else if i = 3 then rot else if i = 4 then proj else
  if i = 5 then rot*rot else if i = 6 then rot*proj else
  if i = 7 then proj*rot else if i = 8 then proj*proj else 0

def grow (U : Space K Block) := U ⊔ U.map (act rot) ⊔ U.map (act proj)

theorem grows (U : Space K Block) : U ≤ grow U := le_sup_left.trans le_sup_left

theorem stationary {U : Space K Block} (h : dim (grow U) = dim U) :
    ∃ q : ℤ, dim U = 16*q := by
  have eq := Submodule.eq_of_le_of_finrank_eq (grows U) (Int.ofNat_inj.mp h.symm)
  apply stableDim
  · intro v hv
    rw [eq]
    exact (le_sup_right.trans le_sup_left : U.map (act rot) ≤ grow U) ⟨v,hv,rfl⟩
  · intro v hv
    rw [eq]
    exact (le_sup_right : U.map (act proj) ≤ grow U) ⟨v,hv,rfl⟩

theorem oneStep {U V : Space K Block} {M : Small K}
    (h : ∀ v ∈ U, act M v ∈ V) (hr : ∀ v ∈ U, act (M*rot) v ∈ V)
    (hp : ∀ v ∈ U, act (M*proj) v ∈ V) :
    ∀ v ∈ grow U, act M v ∈ V := by
  have step (N : Small K) (hn : ∀ v ∈ U, act (M*N) v ∈ V) :
      U.map (act N) ≤ V.comap (act M) := by
    rintro _ ⟨w,hw,rfl⟩
    exact (show act M (act N w) ∈ V by rw [act_mul]; exact hn w hw)
  exact fun _ hv => (show grow U ≤ V.comap (act M) from
    sup_le (sup_le (fun v => h v) (step rot hr)) (step proj hp)) hv

theorem expand {U V : Space K Block}
    (h : ∀ i, ∀ v ∈ U, act (test i) v ∈ V) : grow (grow U) ≤ V := by
  have id : ∀ v ∈ grow U, act 1 v ∈ V :=
    oneStep (h 2) (by rw [Matrix.one_mul]; exact h 3) (by rw [Matrix.one_mul]; exact h 4)
  have r : ∀ v ∈ grow U, act rot v ∈ V := oneStep (h 3) (h 5) (h 6)
  have p : ∀ v ∈ grow U, act proj v ∈ V := oneStep (h 4) (h 7) (h 8)
  intro v hv
  simpa using oneStep id (by rw [Matrix.one_mul]; exact r) (by rw [Matrix.one_mul]; exact p) v hv

theorem expansion {X : Family K Block R} {W : Family K S Block}
    {Y : Matrix R Block K} {Z : Matrix Block S K} (h : Realizes X W test Y Z) :
    let t := dim Y.mulVecLin.ker
    let u := dim Zᵀ.mulVecLin.ker
    t+u ≤ 256 ∧ (255 ≤ t+u → ∃ j : ℤ, t ≤ 16*j ∧ 16*j ≤ 256-u) := by
  let U := Y.mulVecLin.ker
  let V := Z.mulVecLin.range
  have incl : grow (grow U) ≤ V := by
    apply expand
    intro i v hv
    refine ⟨(W i).mulVecLin v, ?_⟩
    change Z *ᵥ ((W i) *ᵥ v) = (amp (test i)) *ᵥ v
    rw [← h i, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      show Y *ᵥ v = 0 from hv, mulVec_zero, zero_add]
  have num : dim V + dim Zᵀ.mulVecLin.ker = 256 := by
    have t := nullity Zᵀ
    rw [rank_transpose, show Fintype.card Block = 256 by simp [Block, Label]] at t
    exact t
  have one := mono (grows U)
  have two := mono (grows (grow U))
  have high := mono incl
  change dim U + _ ≤ 256 ∧ (255 ≤ dim U + _ → ∃ j : ℤ, dim U ≤ 16*j ∧ _)
  constructor
  · omega
  intro near
  by_cases eq : dim (grow U) = dim U
  · obtain ⟨q,hq⟩ := stationary eq
    exact ⟨q, by omega, by omega⟩
  · obtain ⟨q,hq⟩ := stationary (U:=grow U) (by omega)
    exact ⟨q, by omega, by omega⟩

def Uniform {I J : Type} [Fintype J] (A : Family K I J) : Prop :=
  ∃ a b c, Regular A a b c

theorem costEq {X : Family K Block R} {W : Family K S Block}
    {e b c z l g e' b' c' z' l' g' : ℤ}
    (p : Regular X e b c) (q : Regular W z l g)
    (p' : Regular (fun i => (W i)ᵀ) e' b' c') (q' : Regular (fun i => (X i)ᵀ) z' l' g') :
    (Fintype.card R : ℤ) + Fintype.card S = 512-(z-e)-(z'-e') := by
    have u := nullity (X 0)
    have v := nullity (W 0)
    have u' := nullity (X 0)ᵀ
    have v' := nullity (W 0)ᵀ
    rw [rank_transpose] at u' v'
    have card : Fintype.card Block = 256 := by simp [Block,Label]
    rw [← q.one 0, ← p.one 0, ← q'.one 0, ← p'.one 0]
    unfold kerAt
    dsimp only
    omega

theorem strong {X : Family K Block R} {W : Family K S Block}
    (h : FreeSlices X W) (hx : Uniform X) (hw : Uniform W)
    (hx' : Uniform (fun i => (X i)ᵀ)) (hw' : Uniform (fun i => (W i)ᵀ)) :
    370 ≤ Fintype.card R + Fintype.card S := by
  obtain ⟨e,b,c,p⟩ := hx
  obtain ⟨z,l,g,q⟩ := hw
  obtain ⟨z',l',g',q'⟩ := hx'
  obtain ⟨e',b',c',p'⟩ := hw'
  obtain ⟨Y,Z,hr⟩ := h test
  have a := profile h p q hr rfl rfl
  have a' := profile h.flip p' q' hr.flip (by rw [show test 0 = (0 : Small K) from rfl]; simp)
    (by rw [show test 1 = (0 : Small K) from rfl]; simp)
  obtain ⟨le,gap⟩ := expansion hr
  have cost := costEq p q p' q'
  exact_mod_cast bound a a' cost le gap

#print axioms strong
end BinaryGrid
