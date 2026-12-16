-- Boolean polynomials as functions, so multiplication automatically uses x² = x.
-- A certificate adds multiples of the input equations over F₂. Its budget
-- charges the input degree plus one for each literal factor, before cancellation.
namespace CountingRoom

abbrev Poly (V : Type) := (V → Bool) → Bool
abbrev System (V : Type) := Nat → Poly V → Prop

variable {V I : Type}

structure Lit (V : Type) where
  var : V
  neg : Bool

def Lit.eval (l : Lit V) (x : V → Bool) : Bool := x l.var ^^ l.neg

def Lit.flip (l : Lit V) : Lit V := ⟨l.var, !l.neg⟩

inductive Cert (A : System V) : Nat → Poly V → Prop
  | input {d p} : A d p → Cert A d p
  | zero (d) : Cert A d (fun _ => false)
  | add {d p q} : Cert A d p → Cert A d q → Cert A d (fun x => p x ^^ q x)
  | mul {d p} (l : Lit V) : Cert A d p → Cert A (d+1) (fun x => p x && l.eval x)
  | weaken {d e p} : Cert A d p → d ≤ e → Cert A e p

def Refutes (A : System V) (d : Nat) := Cert A d (fun _ => true)

theorem sound {A : System V} {d : Nat} (h : Refutes A d) (x : V → Bool)
    (sat : ∀ k p, A k p → p x = false) : False := by
  suffices ∀ e p, Cert A e p → p x = false from Bool.noConfusion (this _ _ h)
  intro e p hp
  induction hp with
  | input h => exact sat _ _ h
  | zero => rfl
  | add _ _ ih jh => simp [ih, jh]
  | mul _ _ ih => simp [ih]
  | weaken _ _ ih => exact ih

-- A formula has one triple of signed literals per clause index.
abbrev Formula (V I : Type) := I → Fin 3 → Lit V
abbrev Ext (V I : Type) := V ⊕ (I × Fin 3)

def bad (f : Formula V I) (i : I) (x : V → Bool) : Bool :=
  !(f i 0).eval x && !(f i 1).eval x && !(f i 2).eval x

inductive Direct (f : Formula V I) : System V
  | clause (i : I) : Direct f 3 (bad f i)

def base (y : Ext V I → Bool) (v : V) := y (.inl v)
def aux (i : I) (j : Fin 3) (y : Ext V I → Bool) := y (.inr (i,j))

inductive Split (f : Formula V I) : System (Ext V I)
  | parity (i : I) : Split f 1 (fun y => !(aux i 0 y ^^ aux i 1 y ^^ aux i 2 y))
  | imp (i : I) (j : Fin 3) : Split f 2 (fun y => aux i j y && !(f i j).eval (base y))

-- Try the first literal, then the second, then default to the third.
-- Even on a false clause only the last implication fails.
def extend (f : Formula V I) (x : V → Bool) : Ext V I → Bool
  | .inl v => x v
  | .inr (i,0) => (f i 0).eval x
  | .inr (i,1) => !(f i 0).eval x && (f i 1).eval x
  | .inr (i,2) => !(f i 0).eval x && !(f i 1).eval x

variable {f : Formula V I} {d : Nat}

private theorem Cert.congr {A : System V} {p q : Poly V} (h : Cert A d p)
    (eq : ∀ x, q x = p x) : Cert A d q := (funext eq).symm ▸ h

private theorem pullInput {p : Poly (Ext V I)} (h : Split f d p) :
    Cert (Direct f) (2*d) (fun x => p (extend f x)) := by
  cases h with
  | parity i =>
    refine (Cert.zero _).congr ?_
    intro x
    simp only [aux, extend]
    cases (f i 0).eval x <;> cases (f i 1).eval x <;> rfl
  | imp i j =>
    match j with
    | 0 =>
      refine (Cert.zero _).congr ?_
      intro x
      change ((f i 0).eval x && !(f i 0).eval x) = false
      cases (f i 0).eval x <;> rfl
    | 1 =>
      refine (Cert.zero _).congr ?_
      intro x
      change (!(f i 0).eval x && (f i 1).eval x && !(f i 1).eval x) = false
      cases (f i 1).eval x <;> simp
    | 2 => exact Cert.weaken (.input (.clause i)) (by decide)

@[simp] theorem Lit.eval_flip (l : Lit V) (x : V → Bool) :
    l.flip.eval x = !(l.eval x) := by
  unfold flip eval
  cases l.neg <;> cases x l.var <;> rfl

private theorem pullFactor {p : Poly V} (h : Cert (Direct f) d p) (v : Ext V I) :
    Cert (Direct f) (d+2) (fun x => p x && extend f x v) := by
  match v with
  | .inl v =>
    refine ((h.mul ⟨v, false⟩).weaken (e := d+2) (by omega)).congr ?_
    simp [extend, Lit.eval]
  | .inr (i,0) => exact (h.mul (f i 0)).weaken (by omega)
  | .inr (i,1) =>
    refine ((h.mul (f i 0).flip).mul (f i 1)).congr ?_
    simp [extend, Bool.and_assoc]
  | .inr (i,2) =>
    refine ((h.mul (f i 0).flip).mul (f i 1).flip).congr ?_
    simp [extend, Bool.and_assoc]

theorem pull {p : Poly (Ext V I)} (h : Cert (Split f) d p) :
    Cert (Direct f) (2*d) (fun x => p (extend f x)) := by
  induction h with
  | input h => exact pullInput h
  | zero => exact .zero _
  | add _ _ ih jh => exact ih.add jh
  | weaken _ le ih => exact ih.weaken (by omega)
  | @mul k p l _ ih =>
    rw [Nat.mul_add]
    have t := pullFactor ih l.var
    cases l with
    | mk v neg =>
      cases neg with
      | false => simpa [Lit.eval] using t
      | true =>
        refine ((ih.weaken (e := 2*k+2) (by omega)).add t).congr ?_
        intro x
        simp only [Lit.eval]
        cases p (extend f x) <;> cases extend f x v <;> rfl

theorem split_to_direct (h : Refutes (Split f) d) : Refutes (Direct f) (2*d) :=
  pull (p := fun _ => true) h

def Lit.lift (l : Lit V) : Lit (Ext V I) := ⟨.inl l.var, l.neg⟩

private theorem combine (a b c u v w : Bool) :
    (a && b && c) =
    ((!(u ^^ v ^^ w) && a && b && c) ^^ (u && a && b && c) ^^
     (v && b && a && c) ^^ (w && c && a && b)) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> rfl

private theorem pushInput (i : I) :
    Cert (Split f) 4 (fun y => bad f i (base y)) := by
  let a : Lit (Ext V I) := (f i 0).flip.lift
  let b : Lit (Ext V I) := (f i 1).flip.lift
  let c : Lit (Ext V I) := (f i 2).flip.lift
  have parity : Cert (Split f) 1 _ := .input (.parity i)
  have imp (j : Fin 3) : Cert (Split f) 2 _ := .input (.imp i j)
  have t := (((parity.mul a).mul b).mul c).add (((imp 0).mul b).mul c)
  have s := (t.add (((imp 1).mul a).mul c)).add (((imp 2).mul a).mul b)
  refine s.congr ?_
  intro y
  have lift (l : Lit V) : l.lift.eval y = l.eval (base y) := rfl
  simp only [bad, a, b, c, lift, Lit.eval_flip]
  exact combine _ _ _ _ _ _

theorem push {p : Poly V} (h : Cert (Direct f) d p) :
    Cert (Split f) (d+1) (fun y => p (base y)) := by
  induction h with
  | input h => cases h with | clause i => exact pushInput i
  | zero => exact .zero _
  | add _ _ ih jh => exact ih.add jh
  | mul l _ ih => exact ih.mul l.lift
  | weaken _ le ih => exact ih.weaken (by omega)

theorem direct_to_split (h : Refutes (Direct f) d) : Refutes (Split f) (d+1) :=
  push (p := fun _ => true) h

#print axioms sound
#print axioms split_to_direct
#print axioms direct_to_split
end CountingRoom
