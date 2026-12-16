namespace CountingRoom

def splitClause (x y z : Bool) : Prop :=
  ∃ u v w : Bool, (u ^^ v ^^ w) = true ∧
    (u = true → x = true) ∧ (v = true → y = true) ∧ (w = true → z = true)

theorem split_iff (x y z : Bool) :
    splitClause x y z ↔ (x || y || z) = true := by
  unfold splitClause
  simp only [Bool.exists_bool]
  cases x <;> cases y <;> cases z <;> decide

-- A multilinear quadratic over the field of two elements.
def quad (a b c d e f g x y z : Bool) : Bool :=
  a ^^ (b && x) ^^ (c && y) ^^ (d && z) ^^ (e && x && y) ^^
    (f && x && z) ^^ (g && y && z)

theorem eighth (a b c d e f g : Bool)
    (h : ∀ x y z, splitClause x y z → quad a b c d e f g x y z = false) :
    quad a b c d e f g false false false = false := by
  have hx := h true false false ((split_iff ..).mpr rfl)
  have hy := h false true false ((split_iff ..).mpr rfl)
  have hz := h false false true ((split_iff ..).mpr rfl)
  have hxy := h true true false ((split_iff ..).mpr rfl)
  have hxz := h true false true ((split_iff ..).mpr rfl)
  have hyz := h false true true ((split_iff ..).mpr rfl)
  have hxyz := h true true true ((split_iff ..).mpr rfl)
  clear h
  unfold quad at *
  revert hx hy hz hxy hxz hyz hxyz
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem no_quadratic_system {ι : Type} (a b c d e f g : ι → Bool) :
    ¬ ∀ x y z, (splitClause x y z ↔
      ∀ i, quad (a i) (b i) (c i) (d i) (e i) (f i) (g i) x y z = false) := by
  intro eqv
  have h := (eqv false false false).mpr fun i =>
    eighth _ _ _ _ _ _ _ fun x y z hs => (eqv x y z).mp hs i
  exact Bool.false_ne_true ((split_iff ..).mp h)

#print axioms split_iff
#print axioms no_quadratic_system
end CountingRoom
