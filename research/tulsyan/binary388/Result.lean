import Incident
import Pairs
import Gains

noncomputable section
namespace BinaryGrid
open Matrix CountingRoom.Tulsyan
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
  {X : Family K Block R} {W : Family K S Block}

namespace Six
theorem budget (h : FreeSlices X W) (hx : SymmetricRows X) (hw : SymmetricRows W)
    {e b c z l g : ℤ} (p : Regular X e b c) (q : Regular W z l g)
    {Y : Matrix R Block K} {Z : Matrix Block S K} {M : Label → Small K}
    (hr : Realizes X W M Y Z) (zeros : ∀ i, i.val < 11 → M i = 0) :
    8*(z-e)-372 ≤ dim Y.mulVecLin.ker := by
  have off (i : Label) (hi : i ∈ pool) := zeros i ((by decide : ∀ j ∈ pool, j.val < 11) i hi)
  obtain ⟨B,r⟩ := series hx
  obtain ⟨D,u⟩ := series hw
  obtain ⟨nn,cap3,cap4,len4,len5,len6⟩ := lengths h p q r u
  have pair := (outer h p q).1
  have triple := (outer h p q).2.1
  have single := pay (Y:=Y) (U:=kerAt W 0) (V:=kerAt X 0) (fun _ => hr.off (off 0 (by decide)))
  rw [q.one,p.one] at single
  obtain ⟨same,apart,four⟩ := gains h p q r u hr off
  have sp := disjoint hr off r u
  have b0 := r ∅
  have b1 := r {0}
  simp only [spanK,Finset.sup_empty,Finset.card_empty] at b0
  rw [spanK,Finset.sup_singleton,p.one,Finset.card_singleton] at b1
  have zero : B 0 = 0 := by rw [← b0]; simp [dim]
  have := r.bound p
  have := p.coeff
  simp only [chargeGain,value,Nat.reduceAdd,r.pair p,u.pair q,zero,← b1] at same apart four
  obtain ⟨graph,append⟩ := graphPay h p q hr zeros
  have extra := append (kerAt W 0) (kerAt X 0) le_rfl (fun _ => hr.off (off 0 (by decide)))
  rw [q.one,p.one] at extra
  obtain ⟨A⟩ := two h p q r u hr off
    (show Pick 0 1 2 2 5 0 {1,2} {3,4} by unfold Pick; decide)
  have mixPay := append A.U A.C A.sub A.send
  have mixLow := A.large
  simp only [value,Nat.reduceAdd,r.pair p,u.pair q,zero,← b1] at mixLow
  have small := h.overlap 1 (U:=kerAt W 0) (p.pairImage (i:=0) (by decide)).le
    (fun _ hf => hf 0 (by decide))
  rw [q.two _ _ (by decide)] at small
  have lp : 0 ≤ l := by rw [← q.two 0 1 (by decide)]; exact Int.natCast_nonneg _
  refine score (z:=z) (x:=D 3) (d:=b-c) (c:=c) (l:=l)
    ⟨p.coeff.2,lp,p.coeff.1,?_,single,countPairs h p q,graph,?_,?_,?_,nn,cap3,?joint,?_,?_,?_,?_⟩
  case joint =>
    rw [sub_sub_cancel]
    exact joint3 h p q r u
  all_goals omega

theorem slices388 (h : FreeSlices X W) (hx : SymmetricRows X) (hw : SymmetricRows W) :
    388 ≤ Fintype.card R + Fintype.card S := by
  obtain ⟨e,b,c,p⟩ := hx.uniform
  obtain ⟨z,l,g,q⟩ := hw.uniform
  obtain ⟨e',b',c',p'⟩ := hw.transpose.uniform
  obtain ⟨z',l',g',q'⟩ := hx.transpose.uniform
  obtain ⟨Y,Z,hr⟩ := h probe
  have off (i : Label) (hi : i.val < 11) : probe i = (0 : Small K) := by
    obtain ⟨a,f,k⟩ := (by decide : ∀ j : Label, j.val < 11 → j ≠ 15 ∧ j ≠ 14 ∧ j ≠ 13) i hi
    simp [probe,a,f,k]
  have := budget h hx hw p q hr off
  have := budget h.flip hw.transpose hx.transpose p' q' hr.flip (fun i hi => by simp [off i hi])
  have := costEq p q p' q'
  have room := (hr.room rfl).2.1
  by_contra neg
  have full : dim Y.mulVecLin.ker + dim Zᵀ.mulVecLin.ker = 256 := by omega
  have eq := (hr.room rfl).2.2 full
  have stable (i : Label) : ∀ v ∈ Y.mulVecLin.ker, act (probe i) v ∈ Y.mulVecLin.ker :=
    fun v hv => by rw [eq]; exact hr.incl i v hv
  obtain ⟨j,hj⟩ := stableDim _ (stable 14) (stable 13)
  omega
end Six

theorem bundled388 (A : Family K Block R) (Y : Corner → Matrix R Block K)
    (Z : Corner → Matrix Block S K) (B : Family K S Block)
    (h : ∀ a b c d, (A a * Y d + Z d * B a) b c = Target K a b c d) :
    388 ≤ Fintype.card R + Fintype.card S :=
  Six.slices388 (changeInputs (liftSlices (scalar K) A Y Z B h) _ (invertible K))
    (genericSymm A) (genericSymm B)

variable {A I J : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J]

theorem grid388 (ha : Fintype.card A = 2) (N : I → Net true A K) (P : J → Net false A K)
    (h : groupT N + groupT P = matching Full A K) : 388 ≤ total N + total P := by
  obtain ⟨X',Y,Z,W',hb⟩ := bundle ha N P h
  rw [← size, ← size]
  exact bundled388 X' Y Z W' hb

namespace Triangle
variable {row : Bool}

/-- A common refinement of both bills, also for zero dimensions. -/
private def billed (T : Triangle row A K) : Net row A K :=
  if T.d12 = 0 then
    { dim := fun _ => 0
      table := fun _ _ _ => 0
      locality := fun _ _ _ _ _ => rfl }
  else T.cut

omit [Fintype A] [DecidableEq A] in
private theorem billed_spec (T : Triangle row A K) :
    T.billed.eval = T.eval ∧ mass T.billed = min (T.d01*T.d02) T.charge := by
  by_cases h : T.d12 = 0
  · have : IsEmpty (Fin T.d12) := by rw [h]; infer_instance
    rw [billed,ite_eq_left h]
    constructor
    · funext x
      simp [Net.eval,eval]
    · simp [mass,charge,h]
  · rw [billed,ite_eq_right h,cut_eval,cut_mass, min_eq_left
      (show T.d01*T.d02 ≤ T.charge from Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))]
    exact ⟨rfl,rfl⟩

variable (ha : Fintype.card A = 2) (N : I → Triangle true A K) (P : J → Triangle false A K)
    (h : (∑ i, (N i).eval) + (∑ j, (P j).eval) = matching Full A K)
include ha h

theorem minimum388 :
    388 ≤ (∑ i, min ((N i).d01*(N i).d02) (N i).charge) +
      ∑ j, min ((P j).d01*(P j).d02) (P j).charge := by
  have a := grid388 ha (fun i => (N i).billed) (fun j => (P j).billed)
    (by simpa only [groupT,fun T => (billed_spec T).1] using h)
  simpa only [total,fun T => (billed_spec T).2] using a

theorem incident388 :
    388 ≤ (∑ i, (N i).d01 * (N i).d02) + ∑ j, (P j).d01 * (P j).d02 :=
  (minimum388 ha N P h).trans (Nat.add_le_add (Finset.sum_le_sum fun _ _ => min_le_left _ _)
    (Finset.sum_le_sum fun _ _ => min_le_left _ _))

theorem charge388 :
    388 ≤ (∑ i, (N i).charge) + ∑ j, (P j).charge :=
  (minimum388 ha N P h).trans (Nat.add_le_add (Finset.sum_le_sum fun _ _ => min_le_right _ _)
    (Finset.sum_le_sum fun _ _ => min_le_right _ _))
end Triangle
end BinaryGrid
