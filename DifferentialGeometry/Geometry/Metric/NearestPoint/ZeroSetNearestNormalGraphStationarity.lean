module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Geometry.Normal.NearestNormalProjector
public import DifferentialGeometry.Geometry.Metric.NearestPoint.NearestNormalGraphStationarity

public section

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Analysis
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry.Metric.NearestPoint.ZeroSetNearestNormalGraphStationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {k : ℕ} {Z : Set H} [ChartedSpace (Fin k → ℝ) Z]

theorem parametrization_derivative_mem_tangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hemb : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
      (Subtype.val : Z → H))
    (U : TopologicalSpace.Opens E) (f : U → H)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ f) (hrange : ∀ x, f x ∈ Z)
    (x : U) (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) f x v ∈
      DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace k Z ⟨f x, hrange x⟩ :=
  DifferentialGeometry.Geometry.Metric.NearestPoint.mfderiv_mem_tangentSpace_of_mapsTo
    hemb U f hf hrange x v

theorem normal_equation_of_normal_graph
    (hemb : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
      (Subtype.val : Z → H))
    (L : Submodule ℝ H) [CompleteSpace L] [CompleteSpace Lᗮ]
    (o : H) (g : L → Lᗮ) (U : TopologicalSpace.Opens L)
    (hg : ContDiffOn ℝ ∞ g U)
    (hgraph : ∀ s ∈ U, o + orthogonalCoordinateSum L (s, g s) ∈ Z)
    (t : U) (y : Z) (hy : (y : H) = o + orthogonalCoordinateSum L (t, g t))
    (z : H) (hn : z - (y : H) ∈ (DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace k Z y)ᗮ) :
    (t : L) - L.orthogonalProjectionOnto (z - o) +
      (ContinuousLinearMap.adjoint (fderiv ℝ g t))
        (g t - Lᗮ.orthogonalProjectionOnto (z - o)) = 0 :=
  DifferentialGeometry.Geometry.Metric.NearestPoint.normal_equation_of_normal_graph
    hemb L o g U hg hgraph t y hy z hn

end DifferentialGeometry.Geometry.Metric.NearestPoint.ZeroSetNearestNormalGraphStationarity
