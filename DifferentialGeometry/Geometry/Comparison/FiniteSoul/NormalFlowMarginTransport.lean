import Mathlib
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.AmbientBufferComparison
import DifferentialGeometry.Geometry.Comparison.Distance.Hessian
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.FiniteParallelSliceApplications
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalFlowGradient
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RelativeShaveTopDimension
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SeparationApplications
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulTube
import DifferentialGeometry.Geometry.Comparison.Soul.DistanceGradient
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Exponential.FiniteMetric.UniformNormalCharts
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.ShortSegment
import DifferentialGeometry.Geometry.Metric.Approximation.Transport
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.TensorField.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.Manifold.AddCircle.ParameterDerivative
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import DifferentialGeometry.Geometry.Exponential.FiniteMetric
import DifferentialGeometry.Geometry.Geodesic.Equation.FiniteMetric
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Completeness
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Homogeneity
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.SpeedBound
import DifferentialGeometry.Geometry.Geodesic.Flow.FiniteMetric
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Exponential.Isometry

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

section Curves

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

theorem hasMFDerivAt_comp_add_transport {γ : ℝ → N} {a s : ℝ} {v : TangentSpace IN (γ (a + s))}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) IN γ (a + s) ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) IN (fun τ => γ (a + τ)) s ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => a + τ) s (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id s).const_add a)
  exact (h.comp s hshift).congr_mfderiv (ContinuousLinearMap.ext fun x => rfl)

theorem eq_of_hasMFDerivAt_curve_transport {γ : ℝ → N} {s : ℝ} {v w : TangentSpace IN (γ s)}
    (hv : HasMFDerivAt 𝓘(ℝ, ℝ) IN γ s ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hw : HasMFDerivAt 𝓘(ℝ, ℝ) IN γ s ((1 : ℝ →L[ℝ] ℝ).smulRight w)) : v = w := by
  have h := hv.mfderiv.symm.trans hw.mfderiv
  have h1 := congrArg (fun L : ℝ →L[ℝ] TangentSpace IN (γ s) => L 1) h
  change (1 : ℝ →L[ℝ] ℝ) 1 • v = (1 : ℝ →L[ℝ] ℝ) 1 • w at h1
  rwa [one_apply_eq_self, one_smul, one_smul] at h1

theorem mk_snd_eq_of_proj_eq_transport (p : TangentBundle IN N) {y : N} (h : p.proj = y) :
    (⟨y, p.snd⟩ : TangentBundle IN N) = p := by
  obtain ⟨a, b⟩ := p
  subst h
  rfl

end Curves

theorem eq_expMap_of_segment [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {c : ℝ → M} {c' : (t : ℝ) → TangentSpace I (c t)} {d : ℝ} (hd : 0 < d)
    (hseg : ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (c s) (c t) = |s - t|)
    (hc : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight (c' t))) :
    g.inner (c 0) (c' 0) (c' 0) = 1 ∧
      ∀ t ∈ Icc 0 d, c t = g.expMap (⟨c 0, t • c' 0⟩ : TangentBundle I M) := by
  exact DifferentialGeometry.Geometry.Riemannian.Exponential.eq_expMap_of_segment g hr hnorm hd hseg hc

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I' x)] [IsRiemannianManifold I' N] [CompleteSpace N]

theorem mfderiv_mem_finiteMinimizingDirectionsTo_of_isometry
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {r' : ℕ∞} (G : ContMDiffRiemannianMetric I' ((r' : ℕ∞ω) + 1) E' (TangentSpace I' : N → Type _))
    (hr' : 2 ≤ r')
    (hGnorm : ∀ (x : N) (w : TangentSpace I' x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    {F : N → M} (hF : ∀ y, MDifferentiableAt I' I F y) (hFi : Isometry F)
    (hinner : ∀ (y : N) (v w : TangentSpace I' y),
      G.inner y v w = g.inner (F y) (mfderiv I' I F y v) (mfderiv I' I F y w))
    {T : Set N} {y : N} {v : TangentSpace I' y} (hv : v ∈ G.finiteMinimizingDirectionsTo T y) :
    mfderiv I' I F y v ∈ g.finiteMinimizingDirectionsTo (F '' T) (F y) := by
  exact DifferentialGeometry.Geometry.Riemannian.Exponential.mfderiv_mem_finiteMinimizingDirectionsTo_of_isometry
    g hr hnorm G hr' hGnorm hF hFi hinner hv

theorem inner_le_of_finiteMinimizingDirectionsTo_of_isometry
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {r' : ℕ∞} (G : ContMDiffRiemannianMetric I' ((r' : ℕ∞ω) + 1) E' (TangentSpace I' : N → Type _))
    (hr' : 2 ≤ r')
    (hGnorm : ∀ (x : N) (w : TangentSpace I' x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    {F : N → M} (hF : ∀ y, MDifferentiableAt I' I F y) (hFi : Isometry F)
    (hinner : ∀ (y : N) (v w : TangentSpace I' y),
      G.inner y v w = g.inner (F y) (mfderiv I' I F y v) (mfderiv I' I F y w))
    (X : (x : M) → TangentSpace I x) (W : (y : N) → TangentSpace I' y)
    (hWX : ∀ y, mfderiv I' I F y (W y) = X (F y)) (n : N) {A κ : ℝ}
    (hX : ∀ q, A ≤ dist (F n) q → ∀ u ∈ g.finiteMinimizingDirectionsTo {F n} q,
      g.inner q (X q) u ≤ -κ) :
    ∀ y, A ≤ dist n y → ∀ v ∈ G.finiteMinimizingDirectionsTo {n} y, G.inner y (W y) v ≤ -κ := by
  intro y hy v hv
  have hmem := mfderiv_mem_finiteMinimizingDirectionsTo_of_isometry g hr hnorm G hr' hGnorm hF hFi
    hinner hv
  rw [image_singleton] at hmem
  rw [hinner, hWX]
  exact hX (F y) (by rw [hFi.dist_eq]; exact hy) _ hmem

end Transport

end DifferentialGeometry.Geometry.FiniteSoul
