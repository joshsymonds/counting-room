import P.M00506
import P.M82827
import P.M32970
import P.M64137
import P.M36453
import Statements.AbcInequalityRationals

open w357961
namespace CountingRoom

-- The source's four corners test equality across the two diagonals.
example : w747749 1 ![0, 1, 0, 1] = 1 := by decide
example : w747749 1 ![0, 1, 1, 0] = 0 := by decide

-- In any "Flat" from the release, sharing one of n choices at two
-- positions measures their ordinary distance times log n.
theorem ruler (F : Flat) (n : ℕ) (y : Fin 2 → v297605) :
    F.val (w156992 (w472680 (A := Fin n) {0, 1}) y) =
      dist (y 0) (y 1) * Real.log n := by
  simpa only [Fintype.card_fin, F.w749239] using
    F.tov412880.w273235 (A := Fin n) 0 1 y

-- Toy arithmetic behind the illustration. These examples do not assume abc.
example : (9 : ZMod 8) = 1 ∧ (9 : ZMod 16) ≠ 1 := by decide
example : (9 : ZMod 9) = 0 ∧ (9 : ZMod 27) ≠ 0 := by decide
example : padicValInt 2 (9 - 1) = 3 ∧ padicValInt 3 9 = 2 := by
  change padicValNat 2 (2^3) = 3 ∧ padicValNat 3 (3^2) = 2
  exact ⟨padicValNat.prime_pow _, padicValNat.prime_pow _⟩

#print axioms ruler
-- Specialize the release's "star" constraint to one addition row [1, 1].
-- This bounds an abstract score discrepancy, not the number of carries
-- or prime factors in the output of ordinary integer addition.
theorem oneBit {N : Type} [w855532 N] [DecidableEq N]
    {Q : w142571 N → Prop} {J : w473935 N} {localScore : ℕ → w473935 N}
    (model : w988133 Q J localScore) (s : w911996 N Unit Bool)
    (valid : s.v225906 Q) (addition : s.v = fun _ _ => 1)
    (primes : Finset ℕ) (hp : ∀ p ∈ primes, p.Prime) :
    ∑ p ∈ primes, Real.log p * (J s - localScore p s) ≤ Real.log 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, _, hw, bound⟩ := model.star s valid primes hp ε hε
  refine bound.trans (add_le_add ?_ le_rfl)
  rw [addition] at hw ⊢
  have row : w () false = 1 - w () true := by
    linarith [hw.row (), Fintype.sum_bool (w ())]
  simpa [w082968, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)

#print axioms oneBit
#check AbcInequalityRationals.AbcStatement.NaturalInequalityAt
end CountingRoom
