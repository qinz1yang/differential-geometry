import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.AffineHeightDifferential
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.LipschitzSmoothing
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.VerticalDirectionLimit
import DifferentialGeometry.Geometry.Collapse.RadialAdaptedCoordinates
import DifferentialGeometry.Geometry.Collapse.RankOneAdaptedCoordinates
import DifferentialGeometry.Geometry.Collapse.RankOneValueCoordinates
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
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Fibration.ManifoldBlockDerivativeApplications
import DifferentialGeometry.Geometry.Fibration.RiemannianDerivativeTools
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.AllBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Estimate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Limit.Smooth
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Existence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.VectorFieldFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.FlatInteriorRicciFlowPde
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderAffineRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.CoordinateSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderPermutationH4Bounds
import DifferentialGeometry.Geometry.Metric.Approximation.Transport
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_lt_abs_sub_le_of_slopes_BCG7 (g : SmoothRiemannianMetric I M) (x : M)
    (f h : TangentSpace I x →L[ℝ] ℝ) {θ δ₀ δ₁ δ₂ δ₃ s₁ s₂ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (h0 : 0 ≤ δ₀) (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (h3 : 0 ≤ δ₃)
    (hbud : δ₀ + δ₁ + δ₂ + δ₃ ≤ θ ^ 2 / 100000)
    (hf : ∀ u : TangentSpace I x, |f u| ≤ (1 + δ₀) * Real.sqrt (g.inner x u u))
    (hh : ∀ u : TangentSpace I x, |h u| ≤ (1 + δ₀) * Real.sqrt (g.inner x u u))
    (v : TangentSpace I x) (hv : g.inner x v v = 1) (hfs : |f v - s₁| ≤ δ₁)
    (hhs : |h v - s₂| ≤ δ₂) (hs₁ : 1 - δ₃ ≤ s₁) (hs₂ : 1 - δ₃ ≤ s₂) :
    ∃ θ' < θ, ∀ u : TangentSpace I x, |f u - h u| ≤ θ' * Real.sqrt (g.inner x u u) := by
  let K : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hKcont : ContinuousAt (fun v : TangentSpace I x => K.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hKbounded : Bornology.IsVonNBounded ℝ
      {v : TangentSpace I x | RCLike.re (K.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    K.toNormedAddCommGroupOfTopology hKcont hKbounded
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology K hKcont hKbounded
  have _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ _
  have hinner (v w : TangentSpace I x) : inner ℝ v w = g.inner x v w := rfl
  have hnorm (v : TangentSpace I x) : ‖v‖ = Real.sqrt (g.inner x v v) := by
    rw [norm_eq_sqrt_real_inner, hinner]
  have hfn : ‖f‖ ≤ 1 + δ₀ := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => by
    rw [Real.norm_eq_abs, hnorm]
    exact hf u
  have hhn : ‖h‖ ≤ 1 + δ₀ := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => by
    rw [Real.norm_eq_abs, hnorm]
    exact hh u
  have hv1 : ‖v‖ = 1 := by rw [hnorm, hv, Real.sqrt_one]
  have hlt := norm_sub_lt_of_slopes_BCG4 f h hθ hθ1 h0 h1 h2 h3 hbud hfn hhn v hv1 hfs hhs hs₁ hs₂
  refine ⟨‖f - h‖, hlt, fun u => ?_⟩
  have hle := (f - h).le_opNorm u
  rw [Real.norm_eq_abs, hnorm, sub_apply] at hle
  exact hle

omit [FiniteDimensional ℝ E] in
theorem sqrt_scaleMetric_inner_BCG7 (g : SmoothRiemannianMetric I M) {R : ℝ} (hR : 0 < R)
    (x : M) (u : TangentSpace I x) :
    Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x u u) =
      R⁻¹ * Real.sqrt (g.inner x u u) := by
  rw [scaleMetric_inner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hR).le]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mvfderiv_affineHeight_BCG7 {η : M → ℝ} {x : M}
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x) (a R : ℝ) (u : TangentSpace I x) :
    mvfderiv I (fun y => (η y - a) / R) x u = R⁻¹ * mvfderiv I η x u := by
  have hφ : HasDerivAt (fun t : ℝ => (t - a) / R) (1 / R) (η x) :=
    ((hasDerivAt_id (η x)).sub_const a).div_const R
  rw [mvfderiv_comp_hasDerivAt hη hφ u, one_div]

omit [FiniteDimensional ℝ E] in
theorem abs_mvfderiv_affineHeight_le_BCG7 (g : SmoothRiemannianMetric I M) {η : M → ℝ} {x : M}
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x) (a : ℝ) {R C : ℝ} (hR : 0 < R)
    (hC : ∀ u : TangentSpace I x, |mvfderiv I η x u| ≤ C * Real.sqrt (g.inner x u u))
    (u : TangentSpace I x) :
    |mvfderiv I (fun y => (η y - a) / R) x u| ≤
      C * Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x u u) := by
  rw [mvfderiv_affineHeight_BCG7 hη a R u, sqrt_scaleMetric_inner_BCG7 g hR x u, abs_mul,
    abs_of_pos (inv_pos.mpr hR)]
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  calc R⁻¹ * |mvfderiv I η x u| ≤ R⁻¹ * (C * Real.sqrt (g.inner x u u)) :=
        mul_le_mul_of_nonneg_left (hC u) hRi.le
    _ = C * (R⁻¹ * Real.sqrt (g.inner x u u)) := by ring

end Dual

section Row

theorem abs_row_apply_le_BCG7 {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hA : ‖A‖ ≤ 1)
    (v : EuclideanSpace ℝ (Fin m)) : |A v 0| ≤ ‖v‖ := by
  have h0 : ‖A v 0‖ ≤ ‖A v‖ := PiLp.norm_apply_le (A v) 0
  rw [Real.norm_eq_abs] at h0
  calc |A v 0| ≤ ‖A v‖ := h0
    _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg v)
    _ = ‖v‖ := one_mul _

theorem abs_row_sub_div_le_BCG7 {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hA : ‖A‖ ≤ 1)
    (d p q : EuclideanSpace ℝ (Fin m)) (ℓ : ℝ) :
    |A d 0 - (A q 0 - A p 0) / ℓ| ≤ ‖d - ℓ⁻¹ • (q - p)‖ := by
  have he : A d 0 - (A q 0 - A p 0) / ℓ = A (d - ℓ⁻¹ • (q - p)) 0 := by
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact abs_row_apply_le_BCG7 A hA _

theorem abs_sign_sub_div_le_BCG7 {a : ℝ} (ha : a = 1 ∨ a = -1) (d p q ℓ : ℝ) :
    |a * d - (a * q - a * p) / ℓ| = |d - (q - p) / ℓ| := by
  have he : a * d - (a * q - a * p) / ℓ = a * (d - (q - p) / ℓ) := by ring
  rw [he, abs_mul]
  rcases ha with rfl | rfl <;> simp

end Row

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [SigmaCompactSpace M]

theorem norm_mvfderiv_le_of_lipschitz_rescale_BCG7 {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {f : M → F}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖f y - f z‖ ≤ L * (R⁻¹ * dist y z)) (u : TangentSpace I x) :
    ‖mvfderiv I f x u‖ ≤
      L * Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x u u) := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have h := norm_mvfderiv_le_of_lipschitzOn_riem g hmetric hU hx hf (L := L * R⁻¹)
    (mul_nonneg hL hRi.le) (fun y hy z hz => by
      calc ‖f y - f z‖ ≤ L * (R⁻¹ * dist y z) := hlip y hy z hz
        _ = L * R⁻¹ * dist y z := by ring) u
  rw [sqrt_scaleMetric_inner_BCG7 g hR x u]
  calc ‖mvfderiv I f x u‖ ≤ L * R⁻¹ * Real.sqrt (g.inner x u u) := h
    _ = L * (R⁻¹ * Real.sqrt (g.inner x u u)) := by ring

end Lipschitz

section Consumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem bcg02_covector_comparison_BCG7 (g : SmoothRiemannianMetric I M) {η : M → ℝ} {x : M}
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x) (a : ℝ) {R : ℝ} (hR : 0 < R)
    (h : TangentSpace I x →L[ℝ] ℝ) {θ δ₀ δ₁ δ₂ δ₃ s₁ s₂ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (h0 : 0 ≤ δ₀) (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (h3 : 0 ≤ δ₃)
    (hbud : δ₀ + δ₁ + δ₂ + δ₃ ≤ θ ^ 2 / 100000)
    (hηn : ∀ u : TangentSpace I x, |mvfderiv I η x u| ≤ (1 + δ₀) * Real.sqrt (g.inner x u u))
    (hhn : ∀ u : TangentSpace I x, |h u| ≤
      (1 + δ₀) * Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x u u))
    (v : TangentSpace I x)
    (hv : (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x v v = 1)
    (hfs : |mvfderiv I (fun y => (η y - a) / R) x v - s₁| ≤ δ₁) (hhs : |h v - s₂| ≤ δ₂)
    (hs₁ : 1 - δ₃ ≤ s₁) (hs₂ : 1 - δ₃ ≤ s₂) :
    ∃ θ' < θ, ∀ u : TangentSpace I x, |mvfderiv I (fun y => (η y - a) / R) x u - h u| ≤
      θ' * Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x u u) :=
  exists_lt_abs_sub_le_of_slopes_BCG7 (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g) x
    (mvfderiv I (fun y => (η y - a) / R) x) h hθ hθ1 h0 h1 h2 h3 hbud
    (abs_mvfderiv_affineHeight_le_BCG7 g hη a hR hηn) hhn v hv hfs hhs hs₁ hs₂

end Consumer

end DifferentialGeometry.Geometry.Collapse
