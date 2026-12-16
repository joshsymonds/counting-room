import Adapter
import Theorem
import OAI.LinearAlgebra.SpectralBooks.EveryField

noncomputable section
namespace CountingRoom.Tulsyan.Bridge
open OAI.LinearAlgebra.SpectralBooks Real

variable {A K I J : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Field K]
    [Fintype I] [Fintype J]

/-- One plane and one choice of prices suffice for all grid placements. -/
def prices : EP Wire A K :=
  ofPlane (matrix_spectral_plane K).choose (matrix_spectral_plane K).choose_spec

variable (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = CountingRoom.Tulsyan.matching Full A K)
include h

theorem square :
    coeff * bits A - √(2 * (coeff * bits A) - 1) ≤ logb 2 (↑(total R + total C) : ℝ) :=
  Tulsyan.grid prices R C h

theorem linear :
    9.32552 * bits A - 9.39226 ≤ logb 2 (↑(total R + total C) : ℝ) :=
  Tulsyan.polygon prices R C h

theorem exponent {ε : ℝ} (he : 0 < ε) (h₁ : 1 ≤ bits A) (h₂ : (2 * coeff) / ε^2 ≤ bits A) :
    (coeff - ε) * bits A ≤ logb 2 (↑(total R + total C) : ℝ) :=
  Tulsyan.exponent prices R C h he h₁ h₂

theorem nine (large : 485200000 ≤ Fintype.card A) :
    Fintype.card A ^ 9 ≤ total R + total C :=
  Tulsyan.nine prices R C h large

#check square
#check linear
#check exponent
#check nine
#print axioms matrix_spectral_plane
#print axioms prices
#print axioms square
#print axioms linear
#print axioms exponent
#print axioms nine
end CountingRoom.Tulsyan.Bridge
