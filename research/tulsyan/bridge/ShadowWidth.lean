import Prices
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth

noncomputable section
namespace CountingRoom.Tulsyan.Bridge
open OAI.LinearAlgebra.SpectralBooks MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def loc (p : Pt) : Plane := !₂[p.1, p.2]

theorem distance (x y : Pt) : dist (loc x) (loc y) = d x y := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, loc, Real.dist_eq, sq_abs, d]

theorem dot (g : Plane) (x : Pt) : ⟪g, loc x⟫ = project (g 0, g 1) x := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, loc, project, mul_comm]

/-- The support function is a one-sided maximum. Reflection supplies the minimum. -/
theorem width_bound [DecidableEq Plane] {E : Type} [Fintype E] {p : Legs E → Pt} {b : ℝ} (hp : Shadow p b)
    (hs : (Finset.univ.image (loc ∘ p)).Nonempty) :
    meanWidth (Finset.univ.image (loc ∘ p)) hs ≤ 2*b := by
  obtain ⟨n, u, v, len, test⟩ := hp
  let s := Finset.univ.image (loc ∘ p)
  let f := support s hs
  let z := fun k => loc (u k) - loc (v k)
  have att (g : Plane) : ∃ i, f g = ⟪g, loc (p i)⟫ := by
    obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' hs (fun x => ⟪g, x⟫)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, he⟩
  have bound (g : Plane) : 2 * (f g + f (-g)) ≤ ∑ k, |⟪g, z k⟫| := by
    obtain ⟨i, hi⟩ := att g
    obtain ⟨j, hj⟩ := att (-g)
    simp only [hi, hj, inner_neg_left, ← sub_eq_add_neg, z, inner_sub_right, dot]
    exact test _ i j
  let μ := stdGaussian Plane
  let r := LinearIsometryEquiv.neg ℝ (E := Plane)
  have hr : MeasurePreserving r μ μ := ⟨r.continuous.measurable, stdGaussian_map r⟩
  have hf : Integrable f μ := integrable_support s hs
  have hneg : Integrable (fun g => f (-g)) μ := hr.integrable_comp_of_integrable hf
  have heq : (∫ g, f (-g) ∂μ) = ∫ g, f g ∂μ := by
    calc
      _ = ∫ g, f g ∂(μ.map r) :=
        (integral_map hr.measurable.aemeasurable (by rw [hr.map_eq]; exact hf.aestronglyMeasurable)).symm
      _ = _ := by rw [hr.map_eq]
  have hz (k : Fin n) (_ : k ∈ Finset.univ) :
      Integrable (fun g : Plane => |⟪g, z k⟫|) μ :=
    ((IsGaussian.integrable_fun_id (μ := stdGaussian Plane)).inner_const (z k)).abs
  have h := integral_mono ((hf.fun_add hneg).const_mul 2) (integrable_finsetSum _ hz) bound
  rw [integral_const_mul, integral_add hf hneg, heq, integral_finsetSum _ hz] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (2 * Real.pi))
  rw [Finset.mul_sum] at h'
  have segment (k : Fin n) :
      Real.sqrt (2 * Real.pi) * (∫ g, |⟪g, z k⟫| ∂μ) = 2 * d (u k) (v k) := by
    rw [← distance, dist_eq_norm]
    exact normalized_integral_abs_inner (z k)
  simp only [segment, ← Finset.mul_sum] at h'
  change Real.sqrt (2 * Real.pi) * (∫ g, f g ∂μ) ≤ _
  linarith only [h', len]

end CountingRoom.Tulsyan.Bridge
