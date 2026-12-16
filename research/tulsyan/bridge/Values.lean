import ShadowWidth
import OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.ShortenPrice
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
namespace CountingRoom.Tulsyan.Bridge
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal

variable {E A K : Type} [Fintype E] [Fintype A] [Field K]
    (P : SpectralPlacementPrices K Plane)

def raw (T : ArrayT E A K) : Raw.{0} (Legs E) K := ⟨fun _ => A, fun _ => inferInstance, T⟩

/-- Log price zero is shared by zero and nonzero vectors. Separate them before powering. -/
def value (p : Legs E → Pt) (T : ArrayT E A K) : ℝ :=
  if T = 0 then 0 else (2:ℝ) ^ (P.price (raw T) (loc ∘ p) / 2)

theorem value_nn (p : Legs E → Pt) (T : ArrayT E A K) : 0 ≤ value P p T := by
  unfold value
  split <;> positivity

@[simp] theorem value_zero (p : Legs E → Pt) : value P p (0 : ArrayT E A K) = 0 := by
  simp [value]

theorem move (p q : Legs E → Pt) (T : ArrayT E A K) :
    value P q T ≤ value P p T * (2:ℝ) ^ ((∑ i, d (p i) (q i)) * bits A / 2) := by
  by_cases h : T = 0
  · simp [h]
  simp only [value, ite_eq_right h, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ha := P.transport (raw T) (loc ∘ p) (loc ∘ q)
  rw [Real.dist_eq] at ha
  have hb := (abs_le.mp ha).1
  simp only [Function.comp_apply, distance, raw] at hb
  unfold raw bits
  rw [Finset.sum_mul]
  linarith! only [hb]


private theorem unitPrice {I : Type} [Fintype I] [Nonempty I] (p : I → Plane) :
    P.price (Raw.one I K) p = 0 := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, h⟩
  · exact hz _
  rw [h, rawLogPrice, ofRaw_one, φ.property.2.1]
  simp

/-- Each site reads only its own fiber. The two distinguished slots may be unused. -/
theorem pureValue [Nonempty A] (p : Legs E → Pt) (u v : Pt) (f g : ArrayT E A K)
    (hd : d u v = 2) (hf : LocalAt p u f) (hg : LocalAt p v g) :
    value P p (f*g) ≤ 1 := by
  have huv : u ≠ v := by
    rintro rfl
    simp [d] at hd
  let J := Bool ⊕ Legs E
  let σ : Legs E → J := fun i =>
    if p i = u then .inl false else if p i = v then .inl true else .inr i
  let y : J → Plane := Sum.elim (fun b => if b then loc v else loc u) (loc ∘ p)
  have hy : loc ∘ p = y ∘ σ := by
    funext i
    by_cases hu : p i = u
    · simp [y, σ, hu]
    by_cases hv : p i = v
    · simp [y, σ, hv, Ne.symm huv]
    simp [y, σ, hu, hv]
  let X := (raw (f*g)).group σ
  let fill (j : J) (x : X.Leg j) (i : Legs E) : A :=
    if h : σ i = j then x ⟨i,h⟩ else Classical.arbitrary A
  let M (j : J) (x : X.Leg j) (_ : (Raw.one J K).Leg j) :=
    (if j = .inl false then f (fill j x) else 1) *
    (if j = .inl true then g (fill j x) else 1)
  have hr : X.Restricts (Raw.one J K) := by
    refine ⟨M, fun x => ?_⟩
    let (j : J) : Unique ((Raw.one J K).Leg j) := inferInstanceAs (Unique PUnit)
    rw [Fintype.sum_unique]
    change f (fun i => x (σ i) ⟨i,rfl⟩) * g (fun i => x (σ i) ⟨i,rfl⟩) =
      1 * ∏ j, M j (x j) PUnit.unit
    simp only [one_mul, M, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' _ _ (fun j => f (fill j (x j))),
        Finset.prod_ite_eq' _ _ (fun j => g (fill j (x j))), ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    have fill_eq (i : Legs E) (j : J) (h : σ i = j) : x (σ i) ⟨i,rfl⟩ = fill j (x j) i := by
      subst j
      simp [fill]
    exact congrArg₂ (· * ·) (hf _ _ fun i hi => fill_eq i (.inl false) (by simp [σ, hi]))
      (hg _ _ fun i hi => fill_eq i (.inl true) (by simp [σ, hi, Ne.symm huv]))
  unfold value
  split
  · exact zero_le_one
  rw [hy, P.group]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  exact div_nonpos_of_nonpos_of_nonneg ((P.placed_mono y hr).trans_eq (unitPrice P y)) (by norm_num)

end CountingRoom.Tulsyan.Bridge
