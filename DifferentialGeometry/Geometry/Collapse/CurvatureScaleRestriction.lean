module

public import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtypeBall
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Restriction
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormRestriction
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

theorem curvatureDerivativesControlled_restrictOpen_of_isClosed
    [I.Boundaryless] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (hU : IsClosed (U : Set M)) {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (h : curvatureDerivativesControlled g K A w₀) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    curvatureDerivativesControlled (g.restrictOpen U) K A w₀ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro p w r hw hc hr hρ hv k hk q hq
  have hρM : ENNReal.ofReal r < curvatureRadius g p.val := by
    rwa [curvatureRadius_restrictOpen_of_isClosed g U hU p] at hρ
  have hvolume : ballVolume (g.restrictOpen U) p r = ballVolume g p.val r := by
    exact Integral.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed g U hU p r
  have hvM : ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p.val r := by
    rwa [hvolume] at hv
  have hqM : q.val ∈ riemannianBallOf g p.val r :=
    (riemannianEDistOf_le_restrictOpen g U p q).trans_lt hq
  rw [curvatureDerivativeNorm_restrictOpen]
  exact h p.val w r hw hc hr hρM hvM k hk q.val hqM

end DifferentialGeometry.Geometry.Collapse
