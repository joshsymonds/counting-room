import Flag

noncomputable section
namespace BinaryGrid
open Module Matrix
variable {K I J : Type} [Field K] [Fintype I]

abbrev Space (K I : Type) [Field K] := Submodule K (I → K)
def dim (U : Space K I) : ℤ := finrank K U

theorem mono {U V : Space K I} (h : U ≤ V) : dim U ≤ dim V :=
  Int.ofNat_le.mpr (Submodule.finrank_mono h)

theorem modular (U V : Space K I) :
    dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U V

theorem subadd (U V : Space K I) : dim (U ⊔ V) ≤ dim U + dim V := by
  have := modular U V
  unfold dim at *
  omega

theorem cap (U : Space K Block) : dim U ≤ 256 := by
  have := U.finrank_le
  rw [finrank_pi] at this
  exact Int.ofNat_le.mpr (by simpa [Block, Label] using this)

theorem imageDim (U : Space K I) (f : (I → K) →ₗ[K] (J → K)) :
    dim (U.map f) + dim (U ⊓ f.ker) = dim U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  have eq : (f.domRestrict U).ker.map U.subtype = U ⊓ f.ker := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    · intro hv
      exact ⟨⟨v,hv.1⟩,hv.2,rfl⟩
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq U, eq] at h
  unfold dim
  exact_mod_cast h

theorem nullity (A : Matrix J I K) : (A.rank : ℤ) + dim A.mulVecLin.ker = Fintype.card I := by
  unfold dim
  rw [← finrank_pi K]
  exact_mod_cast A.mulVecLin.finrank_range_add_finrank_ker

abbrev Small (K : Type) := Matrix Label Label K
abbrev Vec (K : Type) := Block → K

def amp (M : Small K) : Matrix Block Block K :=
  of fun b c => if b.1 = c.1 then M b.2 c.2 else 0

@[simp] theorem amp_zero : amp (0 : Small K) = 0 := by ext; simp [amp]
@[simp] theorem amp_one : amp (1 : Small K) = 1 := by
  ext b c
  simp [amp, one_apply, Prod.ext_iff, ite_and]
@[simp] theorem amp_transpose (M : Small K) : (amp M)ᵀ = amp Mᵀ := by
  ext b c
  simp [amp, eq_comm]

def act (M : Small K) := (amp M).mulVecLin

theorem act_apply (M : Small K) (v : Vec K) (j i : Label) :
    act M v (j,i) = ∑ k, M i k * v (j,k) := by
  simp [act, amp, mulVec, dotProduct, Block, Fintype.sum_prod_type, ite_mul]

theorem act_mul (M N : Small K) (v : Vec K) : act M (act N v) = act (M*N) v := by
  funext ⟨j,i⟩
  simp only [act_apply, mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

@[simp] theorem act_one (v : Vec K) : act 1 v = v := by simp [act]

def rot : Small K := of fun i j => if j = i+1 then 1 else 0
def proj : Small K := of fun i j => if i = 0 ∧ j = 0 then 1 else 0

def turn (a : Label) (v : Vec K) : Vec K := fun b => v (b.1,b.2+a)
def put (a : Label) (w : Label → K) : Vec K := fun b => if b.2 = a then w b.1 else 0

/-- Rotations and a coordinate projection move any column to any output slot. -/
theorem stableDim (U : Space K Block) (hr : ∀ v ∈ U, act rot v ∈ U)
    (hp : ∀ v ∈ U, act proj v ∈ U) : ∃ q : ℤ, dim U = 16*q := by
  have cycle (v : Vec K) (hv : v ∈ U) (a : Label) : turn a v ∈ U := by
    induction a using Fin.induction with
    | zero => rw [show turn 0 v = v by ext; simp [turn]]; exact hv
    | succ a ih =>
      have eq : turn a.succ v = act rot (turn a.castSucc v) := by
        funext ⟨j,i⟩
        rw [act_apply, show a.succ = a.castSucc + 1 from (by decide : ∀ i : Fin 15, i.succ = i.castSucc + 1) a]
        simp [rot, turn, ite_mul, add_assoc, add_comm (1 : Label)]
      rw [eq]
      exact hr _ ih
  let H : Space K Label :=
    { carrier := {w | put 0 w ∈ U}
      zero_mem' := by change put 0 (0 : Label → K) ∈ U; rw [show put 0 (0 : Label → K) = 0 by ext; simp [put]]; exact U.zero_mem
      add_mem' := by
        intro x y hx hy
        change put 0 (x+y) ∈ U
        rw [show put 0 (x+y) = put 0 x + put 0 y by ext; simp [put]; split <;> simp]
        exact U.add_mem hx hy
      smul_mem' := by
        intro r x hx
        change put 0 (r • x) ∈ U
        rw [show put 0 (r • x) = r • put 0 x by ext; simp [put]]
        exact U.smul_mem r hx }
  have col (v : U) (i : Label) : (fun j => v.val (j,i)) ∈ H := by
    change put 0 _ ∈ U
    have eq : put 0 (fun j => v.val (j,i)) = act proj (turn i v.val) := by
      funext ⟨j,k⟩
      rw [act_apply]
      by_cases h : k = 0 <;> simp [proj, put, turn, h, ite_mul]
    rw [eq]
    exact hp _ (cycle _ v.property i)
  have pack (w : Label → H) : (fun b : Block => (w b.2).val b.1) ∈ U := by
    have h (i : Label) : put i (w i).val ∈ U := by
      rw [show put i (w i).val = turn (-i) (put 0 (w i).val) by
        ext; simp [put,turn,← sub_eq_add_neg,sub_eq_zero]]
      exact cycle _ (w i).property _
    rw [show (fun b : Block => (w b.2).val b.1) = ∑ i, put i (w i).val by
      ext; simp [Finset.sum_apply, put]]
    exact U.sum_mem (fun i _ => h i)
  let e : U ≃ₗ[K] (Label → H) :=
    { toFun := fun v i => ⟨_,col v i⟩
      invFun := fun w => ⟨_,pack w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨finrank K H, ?_⟩
  unfold dim
  rw [e.finrank_eq, finrank_pi_fintype]
  simp [Label]

theorem enclose {U V : Space K Block} {n : ℤ} (hv : dim V ≤ n)
    (h : ∀ M : Small K, ∀ v ∈ U, act M v ∈ V) : ∃ H : Space K Block, U ≤ H ∧ dim H ≤ 16*(n/16) ∧
      ∀ M : Small K, ∀ v ∈ U, act M v ∈ H := by
  let H := ⨆ M : Small K, U.map (act M)
  have low : U ≤ H := by
    intro v hv'
    exact (le_iSup (fun M => U.map (act M)) 1 : _ ≤ H) ⟨v,hv',act_one v⟩
  have high : H ≤ V := by
    refine iSup_le fun M => ?_
    rintro _ ⟨v,hv',rfl⟩
    exact h M v hv'
  have stable (N : Small K) (v : Vec K) (hv' : v ∈ H) : act N v ∈ H := by
    refine Submodule.iSup_induction (fun M => U.map (act M))
      (motive := fun w => act N w ∈ H) hv' ?_ (by simp) ?_
    · rintro M _ ⟨w,hw,rfl⟩
      exact (le_iSup (fun M => U.map (act M)) (N*M) : _ ≤ H) ⟨w,hw,(act_mul _ _ _).symm⟩
    · intro x y hx hy
      rw [map_add]
      exact H.add_mem hx hy
  obtain ⟨q,hq⟩ := stableDim H (stable rot) (stable proj)
  have := mono high
  refine ⟨H,low,by omega,fun M v h' => ?_⟩
  exact (le_iSup (fun M => U.map (act M)) M : _ ≤ H) ⟨v,h',rfl⟩

theorem rounded {U V : Space K Block} {n : ℤ} (hv : dim V ≤ n)
    (h : ∀ M : Small K, ∀ v ∈ U, act M v ∈ V) : dim U ≤ 16*(n/16) := by
  obtain ⟨_,low,high,_⟩ := enclose hv h
  exact (mono low).trans high
#print axioms rounded
end BinaryGrid
