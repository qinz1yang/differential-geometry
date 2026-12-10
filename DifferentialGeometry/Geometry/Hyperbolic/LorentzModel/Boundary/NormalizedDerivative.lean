/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongzhou Lin
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
public import DifferentialGeometry.Analysis.Calculus.Quasiconformal.NormalizedDerivative
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.ChartConformality

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.NormalizedDerivative


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E]

section Boundary

open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary GeodesicFlow
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.ChartAction DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.ChartConformality

variable {m : ℕ} [Nonempty (Fin m)]

local instance : MulAction (IsometryGroup m) (BoundaryH (m + 1)) :=
  poBoundaryMulAction (by omega)

theorem ae_normalizedTensor_conjugacy (g h : IsometryGroup m)
    (ψ : BoundaryH (m + 1) → BoundaryH (m + 1)) (F : Horizontal m → Horizontal m)
    (hF : ∀ x, embed (F x) = ψ (embed x))
    (heq : ∀ v, ψ (g • v) = h • ψ v)
    (hdiff : ∀ᵐ x ∂(volume : Measure (Horizontal m)), DifferentiableAt ℝ F x) :
    ∀ᵐ x ∂(volume : Measure (Horizontal m)),
      normalizedTensor ((fderiv ℝ F (chartAction g x)).comp (fderiv ℝ (chartAction g) x)) =
        chartTensor F x := by
  filter_upwards [ae_fderiv_conjugacy g h ψ F hF heq hdiff] with x hx
  rw [hx.2.2]
  exact normalizedTensor_conformal_left _ _ (isConformalMap_fderiv_chartAction h hx.2.1)

end Boundary

end DifferentialGeometry.NormalizedDerivative
