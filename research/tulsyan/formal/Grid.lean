import Model
import Flag

noncomputable section
namespace BinaryGrid
open CountingRoom.Tulsyan Matrix
variable {A K : Type} [Fintype A] [DecidableEq A] [Field K]
variable {I J : Type} [Fintype I] [Fintype J]

abbrev Digits (A : Type) := Label ≃ (Bool × Bool → A)

def fill (p : Digits A) (a : Label) (b c : Block) (d : Corner) : Legs Full → A
  | ((none,_),_) => p 0 (false,false)
  | ((some (true,i,j),false),t) => p (if t then d.1 else a) (i,j)
  | ((some (true,i,j),true),t) => p (if t then c.1 else b.1) (i,j)
  | ((some (false,true,j),k),t) => p (if t then d.2.1 else b.2) (j,k)
  | ((some (false,false,j),k),t) => p (if xor k t then d.2.2 else c.2) (j,k)

omit [Fintype A] in
theorem fill_match (p : Digits A) (a : Label) (b c : Block) (d : Corner) :
    matching Full A K (fill p a b c d) = Target K a b c d := by
  let x := fill p a b c d
  have iff : (∀ e : Full, x (e,false) = x (e,true)) ↔
      a = d.1 ∧ b.1 = c.1 ∧ b.2 = d.2.1 ∧ c.2 = d.2.2 := by
    constructor
    · intro h
      refine ⟨p.injective (funext ?_), p.injective (funext ?_),
        p.injective (funext ?_), p.injective (funext ?_)⟩
      · exact fun ⟨i,j⟩ => h (some (true,i,j),false)
      · exact fun ⟨i,j⟩ => h (some (true,i,j),true)
      · exact fun ⟨j,k⟩ => h (some (false,true,j),k)
      · rintro ⟨j,_|_⟩
        · exact h (some (false,false,j),false)
        · exact (h (some (false,false,j),true)).symm
    · rintro ⟨ha,hb,hk,hl⟩ ⟨_|⟨_|_,_|_,j⟩,_|_⟩ <;> simp [x,fill,ha,hb,hk,hl]
  change (∏ e : Full, if x (e,false) = x (e,true) then (1 : K) else 0) = _
  unfold Target
  split
  next h => simp [iff.mpr h]
  next h =>
    obtain ⟨e,he⟩ := not_forall.mp (mt iff.mp h)
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

omit [Fintype A] [DecidableEq A] in
private theorem restrict_node (p : Digits A) (a : Label) (b c : Block) (d : Corner)
    {row : Bool} (N : Net row A K) (s : State N) (i : Fin 3) :
    N.table s i (fill p a b c d) =
    N.table s i (if i = 0 then
      (if row then fill p a b 0 0 else fill p a 0 c 0)
      else (if row then fill p 0 0 c d else fill p 0 b 0 d)) := by
  apply N.locality
  rintro ⟨⟨_|⟨_|_,_|_,j⟩,_|_⟩,_|_⟩ <;> cases row <;> by_cases h : i = 0 <;>
    simp [h, node, pairs, pick, fill] <;> cases j <;> simp

abbrev Idx {row : Bool} (N : I → Net row A K) := Σ i, State (N i)
omit [Fintype A] [DecidableEq A] in
theorem size {row : Bool} (N : I → Net row A K) : Fintype.card (Idx N) = total N := by
  simp [Idx, State, Fintype.card_sigma, Fintype.card_pi, total, mass]

/-- Row products use AB and CD. Column products use BD and AC in that order. -/
theorem bundle (ha : Fintype.card A = 2) (N : I → Net true A K) (P : J → Net false A K)
    (h : groupT N + groupT P = matching Full A K) :
    ∃ (X : Label → Matrix Block (Idx N) K) (Y : Corner → Matrix (Idx N) Block K)
      (Z : Corner → Matrix Block (Idx P) K) (W : Label → Matrix (Idx P) Block K),
      ∀ a b c d, (X a * Y d + Z d * W a) b c = Target K a b c d := by
  let p : Digits A := Fintype.equivOfCardEq (by simp [Label, ha])
  refine ⟨fun a => of fun b ⟨i,s⟩ => (N i).table s 0 (fill p a b 0 0),
    fun d => of fun ⟨i,s⟩ c => ((N i).table s 1 * (N i).table s 2) (fill p 0 0 c d),
    fun d => of fun b ⟨i,s⟩ => ((P i).table s 1 * (P i).table s 2) (fill p 0 b 0 d),
    fun a => of fun ⟨i,s⟩ c => (P i).table s 0 (fill p a 0 c 0), ?_⟩
  intro a b c d
  rw [← fill_match p, ← h]
  simp only [groupT, Net.eval, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
    Matrix.add_apply, Matrix.mul_apply, Idx, Fintype.sum_sigma, of_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro s _
    simp [restrict_node p a b c d]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_comm]
    simp [restrict_node p a b c d]

theorem grid342 (ha : Fintype.card A = 2) (N : I → Net true A K) (P : J → Net false A K)
    (h : groupT N + groupT P = matching Full A K) : 342 ≤ total N + total P := by
  obtain ⟨X,Y,Z,W,hb⟩ := bundle ha N P h
  rw [← size, ← size]
  exact bundled X Y Z W hb

#print axioms grid342
end BinaryGrid
