import ShadowWidth
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw

noncomputable section
namespace CountingRoom.Tulsyan.Bridge
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical
local instance (priority := high) : DecidableEq Plane := fun _ _ => Classical.propDecidable _

variable {K : Type} [Field K] (P : SpectralPlacementPrices K Plane)
    (cv : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (P.price T))

include cv in
theorem flat (s : Finset Plane) (hs : s.Nonempty) : P.diagonal s = meanWidth s hs := by
  apply flatDiagonalLaw (C := Set.univ) _ convex_univ s hs (Set.subset_univ _)
  refine ⟨P.diagonal_mono, P.intersectingSubmodular, ?_,
    fun x _ y _ => P.diagonal_pair x y,
    fun x _ y _ z _ => P.diagonal_triangle_le_half_perimeter x y z⟩
  intro t ht _ a b ha hb hab
  let : Nonempty t := ht.to_subtype
  have him (f : Plane × Plane → Plane) :
      Finset.univ.image (fun i : t => f i.val) = t.image f := by ext; simp
  have h := (cv (Raw.diagonal t K (Fin 2))).2
    (Set.mem_univ (fun i : t => i.val.1)) (Set.mem_univ (fun i : t => i.val.2)) ha hb hab
  change P.price _ (fun i : t => a • i.val.1 + b • i.val.2) ≤
    a * P.price _ (fun i : t => i.val.1) + b * P.price _ (fun i : t => i.val.2) at h
  simpa only [P.price_binaryDiagonal_eq, him (fun i => a • i.1 + b • i.2),
    him Prod.fst, him Prod.snd] using h

include cv in
theorem diagonal_le {E : Type} [Fintype E] [Nonempty E] {p : Legs E → Pt} {b : ℝ}
    (hp : Shadow p b) :
    P.price (Raw.diagonal (Legs E) K (Fin 2)) (loc ∘ p) ≤ 2*b := by
  have hs := Finset.univ_nonempty.image (loc ∘ p)
  rw [P.price_binaryDiagonal_eq, flat P cv _ hs]
  exact width_bound hp hs

end CountingRoom.Tulsyan.Bridge
