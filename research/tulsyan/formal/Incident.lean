import Bound

noncomputable section
namespace BinaryGrid
open CountingRoom.Tulsyan
variable {A K I J : Type} [Fintype A] [DecidableEq A] [Field K] [Fintype I] [Fintype J]
variable {row : Bool}

abbrev LocalInput (row : Bool) (i : Fin 3) (A : Type) :=
  {l : Legs Full // node row l = i} → A

def localize (row : Bool) (i : Fin 3) (x : Legs Full → A) : LocalInput row i A :=
  fun l => x l.val

/-- Each vertex has access to exactly its incident bonds and its own external legs. -/
structure Triangle (row : Bool) (A K : Type) where
  d01 : ℕ
  d02 : ℕ
  d12 : ℕ
  zero : Fin d01 → Fin d02 → LocalInput row 0 A → K
  one : Fin d01 → Fin d12 → LocalInput row 1 A → K
  two : Fin d02 → Fin d12 → LocalInput row 2 A → K

namespace Triangle
variable (T : Triangle row A K)

def eval (x : Legs Full → A) : K :=
  ∑ a, ∑ b, ∑ c, T.zero a b (localize row 0 x) *
    (T.one a c (localize row 1 x) * T.two b c (localize row 2 x))

def charge : ℕ := T.d01 * T.d02 * T.d12

/-- Contract the internal bond on the two-vertex side before expanding. -/
def cut : Net row A K where
  dim := ![T.d01,T.d02,1]
  table s i x := if i = 0 then T.zero (s 0) (s 1) (localize row 0 x)
    else if i = 1 then ∑ c, T.one (s 0) c (localize row 1 x) * T.two (s 1) c (localize row 2 x)
    else 1
  locality := by
    intro s i x y h
    have eq (j : Fin 3) (hj : j = 0 ↔ i = 0) : localize row j x = localize row j y := by
      funext l
      exact h l.val (by rw [l.property]; exact hj)
    split
    · next hi => rw [eq 0 (by simp [hi])]
    · next hi => rw [eq 1 (by simp [hi]), eq 2 (by simp [hi])]

omit [Fintype A] [DecidableEq A] in
theorem cut_eval : T.cut.eval = T.eval := by
  let e : State T.cut ≃ Fin T.d01 × Fin T.d02 :=
    { toFun := fun s => (s 0,s 1)
      invFun := fun p i => match i with
        | 0 => p.1
        | 1 => p.2
        | 2 => (0 : Fin 1)
      left_inv := by
        intro s
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact Subsingleton.elim (α:=Fin 1) _ _
      right_inv := fun _ => rfl }
  funext x
  rw [Net.eval, Finset.sum_apply, eval, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ ?_
  intro s
  simp [cut, e, Finset.mul_sum]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem cut_mass : mass T.cut = T.d01 * T.d02 := by
  simp [mass,cut,Fin.prod_univ_succ]

omit [Fintype A] [DecidableEq A] in
theorem grouped (N : I → Triangle row A K) :
    groupT (fun i => (N i).cut) = ∑ i, (N i).eval := by
  simp [groupT,cut_eval]

theorem incident373 (ha : Fintype.card A = 2)
    (N : I → Triangle true A K) (P : J → Triangle false A K)
    (h : (∑ i, (N i).eval) + (∑ j, (P j).eval) = matching Full A K) :
    373 ≤ (∑ i, (N i).d01 * (N i).d02) + ∑ j, (P j).d01 * (P j).d02 := by
  have a := grid373 ha (fun i => (N i).cut) (fun j => (P j).cut) (by rw [grouped,grouped,h])
  simpa only [total,cut_mass] using a

/-- An empty internal bond gives the zero term, including when both incident bonds are nonempty. -/
private def paid : Net row A K :=
  if T.d12 = 0 then
    { dim := fun _ => 0
      table := fun _ _ _ => 0
      locality := fun _ _ _ _ _ => rfl }
  else T.cut

omit [Fintype A] [DecidableEq A] in
private theorem paid_eval : T.paid.eval = T.eval := by
  by_cases h : T.d12 = 0
  · have : IsEmpty (Fin T.d12) := by rw [h]; infer_instance
    funext x
    rw [paid,ite_eq_left h]
    simp [Net.eval,eval]
  · simp [paid,h,cut_eval]

omit [Fintype A] [DecidableEq A] in
private theorem paid_le : mass T.paid ≤ T.charge := by
  by_cases h : T.d12 = 0
  · simp [mass, paid, h, charge]
  · rw [paid,ite_eq_right h,cut_mass]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)

theorem charge373 (ha : Fintype.card A = 2)
    (N : I → Triangle true A K) (P : J → Triangle false A K)
    (h : (∑ i, (N i).eval) + (∑ j, (P j).eval) = matching Full A K) :
    373 ≤ (∑ i, (N i).charge) + ∑ j, (P j).charge := by
  have a := grid373 ha (fun i => (N i).paid) (fun j => (P j).paid)
    (by simpa only [groupT,paid_eval] using h)
  exact a.trans (Nat.add_le_add (Finset.sum_le_sum fun i _ => (N i).paid_le)
    (Finset.sum_le_sum fun j _ => (P j).paid_le))

#print axioms incident373
#print axioms charge373
end Triangle
end BinaryGrid
