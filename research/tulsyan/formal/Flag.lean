import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-! A three-slice lower bound for rectangular crossings, with no field extension. -/
namespace BinaryGrid
open Module Matrix
open scoped Matrix
variable {K : Type*} {B R S : Type} [Field K] [Fintype B] [DecidableEq B] [Fintype R] [Fintype S]

/-- The two products act in opposite orders on the slice indices. -/
def Split (X : Fin 3 → Matrix B R K) (Y : Fin 3 → Matrix R B K)
    (Z : Fin 3 → Matrix B S K) (W : Fin 3 → Matrix S B K) : Prop :=
  ∀ i j, X i * Y j + Z j * W i = if i = j then 1 else 0

variable {X : Fin 3 → Matrix B R K} {Y : Fin 3 → Matrix R B K}
  {Z : Fin 3 → Matrix B S K} {W : Fin 3 → Matrix S B K}

omit [Fintype B] in
theorem Split.flip (h : Split X Y Z W) :
    Split (fun i => (W i)ᵀ) (fun j => (Z j)ᵀ) (fun j => (Y j)ᵀ) (fun i => (X i)ᵀ) := by
  intro i j
  have t := congrArg Matrix.transpose (h i j)
  rw [transpose_add, transpose_mul, transpose_mul, add_comm] at t
  simpa only [apply_ite Matrix.transpose, transpose_one, transpose_zero] using t

theorem Split.act (h : Split X Y Z W) (i j : Fin 3)
    {v : B → K} (hv : v ∈ (W i).mulVecLin.ker) :
    (X i).mulVecLin ((Y j).mulVecLin v) = if i = j then v else 0 := by
  have t := congrArg (fun M : Matrix B B K => M.mulVec v) (h i j)
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero, add_zero] at t
  rw [mulVecLin_apply, mulVecLin_apply, t]
  split <;> simp

/-- Bound the two successive overlaps by images of coefficient kernels. -/
theorem Split.ordered (h : Split X Y Z W) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank K (W i).mulVecLin.ker + finrank K (W j).mulVecLin.ker +
      finrank K (W k).mulVecLin.ker ≤ Fintype.card B +
      2 * finrank K (X i).mulVecLin.ker + finrank K (X j).mulVecLin.ker := by
  let L := fun t => (W t).mulVecLin.ker
  let E := fun t => (X t).mulVecLin.ker
  have off (a b : Fin 3) (hab : a ≠ b) (v : B → K) (hv : v ∈ L a) :
      (Y b).mulVecLin v ∈ E a := by
    exact LinearMap.mem_ker.mpr ((h.act a b hv).trans (ite_eq_right hab))
  have diag (a : Fin 3) (v : B → K) (hv : v ∈ L a) :
      (X a).mulVecLin ((Y a).mulVecLin v) = v := (h.act a a hv).trans (ite_eq_left rfl)
  have pair : L i ⊓ L j ≤ (E i).map (X j).mulVecLin := by
    intro v hv
    exact ⟨_, off i j hij v hv.1, diag j v hv.2⟩
  have triple : (L i ⊔ L j) ⊓ L k ≤ (E i ⊔ E j).map (X k).mulVecLin := by
    intro v hv
    refine ⟨(Y k).mulVecLin v, ?_, diag k v hv.2⟩
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hv.1
    rw [← he, map_add]
    exact Submodule.mem_sup.mpr ⟨_, off i k hik _ ha, _, off j k hjk _ hb, rfl⟩
  have hp := (Submodule.finrank_mono pair).trans (Submodule.finrank_map_le _ _)
  have ht := (Submodule.finrank_mono triple).trans (Submodule.finrank_map_le _ _)
  have total := (L i ⊔ L j ⊔ L k).finrank_le
  rw [finrank_pi] at total
  change finrank K (L i) + finrank K (L j) + finrank K (L k) ≤
    Fintype.card B + 2 * finrank K (E i) + finrank K (E j)
  linarith only [total, hp, ht, Submodule.finrank_sup_add_finrank_inf_eq (L i) (L j),
    Submodule.finrank_sup_add_finrank_inf_eq (L i ⊔ L j) (L k),
    Submodule.finrank_sup_add_finrank_inf_eq (E i) (E j),
    Nat.zero_le (finrank K ↥(E i ⊓ E j))]

theorem Split.flag (h : Split X Y Z W) :
    2 * Fintype.card B + (X 0).rank + (X 1).rank + (X 2).rank ≤
      3 * Fintype.card R + (W 0).rank + (W 1).rank + (W 2).rank := by
  have rk {m n : Type} [Fintype n] (M : Matrix m n K) :
      M.rank + finrank K M.mulVecLin.ker = Fintype.card n := by
    rw [← finrank_pi K]
    exact M.mulVecLin.finrank_range_add_finrank_ker
  have a := h.ordered (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have b := h.ordered (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
  linarith only [a, b, rk (X 0), rk (X 1), rk (X 2), rk (W 0), rk (W 1), rk (W 2)]

theorem Split.bound (h : Split X Y Z W) :
    4 * Fintype.card B ≤ 3 * (Fintype.card R + Fintype.card S) := by
  have t := h.flip.flag
  simp only [rank_transpose] at t
  linarith only [h.flag, t]

theorem Split.binary (h : Split X Y Z W) (hB : Fintype.card B = 256) :
    342 ≤ Fintype.card R + Fintype.card S := by
  have := h.bound
  omega

abbrev Label := Fin 16
abbrev Block := Label × Label
abbrev Corner := Label × Label × Label

/-- The four blocks A,B,C,D of the grid after freezing the two DD wires.
    The last three equalities are BC, BD and CD respectively. -/
def Target (K : Type*) [Field K] (a : Label) (b c : Block) (d : Corner) : K :=
  if a = d.1 ∧ b.1 = c.1 ∧ b.2 = d.2.1 ∧ c.2 = d.2.2 then 1 else 0

private def pick (i : Fin 3) : Label := ⟨i.val, by omega⟩

private theorem contract (i j : Fin 3) (b c : Block) :
    (∑ k : Label, Target K (pick i) b c (pick j,k,k)) =
      (if i = j then (1 : Matrix Block Block K) else 0) b c := by
  have eq : pick i = pick j ↔ i = j := by simp [pick, Fin.ext_iff]
  rw [Finset.sum_eq_single b.2]
  · by_cases h : i = j
    · simp [Target, h, Matrix.one_apply, Prod.ext_iff, eq_comm (a := c.2)]
    · simp [Target, eq, h]
  · intro k _ hk
    simp [Target, Ne.symm hk]
  · simp

/-- The factor lengths can be ordinary ranks from rank factorization. -/
theorem bundled (A : Label → Matrix Block R K) (D : Corner → Matrix R Block K)
    (C : Corner → Matrix Block S K) (B' : Label → Matrix S Block K)
    (h : ∀ a b c d, (A a * D d + C d * B' a) b c = Target K a b c d) :
    342 ≤ Fintype.card R + Fintype.card S := by
  let Y' := fun j : Fin 3 => ∑ k : Label, D (pick j,k,k)
  let Z' := fun j : Fin 3 => ∑ k : Label, C (pick j,k,k)
  have split : Split (A ∘ pick) Y' Z' (B' ∘ pick) := by
    intro i j
    unfold Y' Z'
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    ext b c
    rw [Matrix.sum_apply]
    simp_rw [Function.comp_apply, h]
    exact contract i j b c
  exact split.binary (by simp [Block, Label])

#print axioms bundled
end BinaryGrid
