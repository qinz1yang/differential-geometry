module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.ModelLinearHomeomorphDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace ModelWithCorners

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]

noncomputable def diffeomorphEuclidean {n : ℕ} [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = n) :
    Diffeomorph I (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) H (EuclideanSpace ℝ (Fin n)) ∞ :=
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
      (F := EuclideanSpace ℝ (Fin n)) (by simpa using hdim)
  DifferentialGeometry.Manifold.modelLinearHomeomorphDiffeomorph I
    (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I.toHomeomorph.trans L.toHomeomorph) L
    (by intro x; rfl)

end ModelWithCorners
