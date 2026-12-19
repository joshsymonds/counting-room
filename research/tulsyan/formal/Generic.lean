import Symmetry
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Rename

noncomputable section
namespace BinaryGrid
open Matrix

variable {K L I J R S : Type} [Field K] [Field L] [Fintype R] [Fintype S]

def mix (B : Small L) (A : Family L I J) : Family L I J :=
  fun i => ∑ a, B i a • A a

theorem changeInputs {X : Family L Block R} {W : Family L S Block}
    (h : FreeSlices X W) (B : Small L) (hb : IsUnit B.det) :
    FreeSlices (mix B X) (mix B W) := by
  intro D
  let D' : Label → Small L := fun a => ∑ j, (B⁻¹) a j • D j
  obtain ⟨Y,Z,hz⟩ := h D'
  unfold Realizes at hz
  refine ⟨Y,Z,fun i => ?_⟩
  have undo : (∑ a, B i a • amp (D' a)) = amp (D i) := by
    ext b c
    by_cases eq : b.1 = c.1
    · simp only [amp, of_apply, eq, ite_true, D', Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv B hb]
      simp [Matrix.one_apply, ite_mul]
    · simp [amp,eq,Matrix.sum_apply]
  simp only [mix, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_add_distrib, ← smul_add, hz]
  exact undo

theorem contractFull (X : Family K Block R) (Y : Corner → Matrix R Block K)
    (Z : Corner → Matrix Block S K) (W : Family K S Block)
    (h : ∀ a b c d, (X a * Y d + Z d * W a) b c = Target K a b c d) :
    FreeSlices X W := by
  intro D
  let w : Corner → K := fun d => D d.1 d.2.1 d.2.2
  refine ⟨∑ d, w d • Y d, ∑ d, w d • Z d, fun i => ?_⟩
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_add_distrib, ← smul_add]
  ext b c
  simp only [Matrix.sum_apply, Matrix.smul_apply, h, smul_eq_mul]
  rw [Finset.sum_eq_single (i,b.2,c.2)]
  · by_cases eq : b.1 = c.1 <;> simp [Target,amp,eq,w]
  · rintro ⟨j,k,l⟩ _ hne
    simp only [Target]
    split
    · next he => exact (hne (by simp [he.1, he.2.2.1, he.2.2.2])).elim
    · exact mul_zero _
  · simp

theorem liftSlices (f : K →+* L)
    (X : Family K Block R) (Y : Corner → Matrix R Block K)
    (Z : Corner → Matrix Block S K) (W : Family K S Block)
    (h : ∀ a b c d, (X a * Y d + Z d * W a) b c = Target K a b c d) :
    FreeSlices (fun i => (X i).map f) (fun i => (W i).map f) := by
  apply contractFull _ (fun i => (Y i).map f) (fun i => (Z i).map f)
  intro a b c d
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f),
    Matrix.map_apply,h]
  simp [Target,apply_ite f]

abbrev Pol (K : Type) [Field K] := MvPolynomial (Label × Label) K
abbrev Ext (K : Type) [Field K] := FractionRing (Pol K)

def scalar (K : Type) [Field K] : K →+* Ext K :=
  (algebraMap (Pol K) (Ext K)).comp MvPolynomial.C

def generic (K : Type) [Field K] : Small (Ext K) :=
  (algebraMap (Pol K) (Ext K)).mapMatrix (mvPolynomialX Label Label K)

theorem invertible (K : Type) [Field K] : IsUnit (generic K).det := by
  rw [isUnit_iff_ne_zero, generic, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (det_mvPolynomialX_ne_zero Label K)

/-- Row permutations rename independent entries and fix the original coefficients. -/
theorem genericSymm (A : Family K I J) :
    SymmetricRows (mix (generic K) (fun i => (A i).map (scalar K))) := by
  intro π
  let e := MvPolynomial.renameEquiv K (Equiv.prodCongr π (Equiv.refl Label))
  let σ : Ext K ≃+* Ext K := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  have twist (p : Pol K) : σ (algebraMap (Pol K) (Ext K) p) = algebraMap _ (Ext K) (e p) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  have x (i j : Label) : σ (generic K i j) = generic K (π i) j := by
    change σ (algebraMap _ _ (MvPolynomial.X (i,j) : Pol K)) =
      algebraMap _ _ (MvPolynomial.X (π i,j) : Pol K)
    simp [twist, e]
  have y (r : K) : σ (scalar K r) = scalar K r := by simp [scalar, twist, e]
  refine ⟨σ,fun i u v => ?_⟩
  simp only [mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    map_sum, map_mul, x, y]

theorem bundled370 (X : Family K Block R) (Y : Corner → Matrix R Block K)
    (Z : Corner → Matrix Block S K) (W : Family K S Block)
    (h : ∀ a b c d, (X a * Y d + Z d * W a) b c = Target K a b c d) :
    370 ≤ Fintype.card R + Fintype.card S := by
  have free := changeInputs (liftSlices (scalar K) X Y Z W h) _ (invertible K)
  have p := genericSymm X
  have q := genericSymm W
  exact strong free p.uniform q.uniform p.transpose.uniform q.transpose.uniform

#print axioms bundled370
end BinaryGrid
