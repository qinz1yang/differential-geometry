module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroSelection
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.MetricSegment
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.VolumeInjectivity
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCompleteRiemannianSegments

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem inducedMetricSpace_rescale_segments_of_riemannianMetricComplete
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete (I := I) g)
    {c : ℝ} (hc : 0 < c) :
    letI := (inducedMetricSpace g).rescale c hc
    ∀ x y : M, ∃ f : Icc (0 : ℝ) 1 → M,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
        ∀ s t, dist (f s) (f t) = dist x y * dist s t :=
  DifferentialGeometry.Geometry.Metric.Approximation.rescale_segments (inducedMetricSpace g) hc
    (inducedMetricSpace_segments_of_complete hg)

end DifferentialGeometry.Geometry.Collapse

end MoveCompleteRiemannianSegments

section MoveBasepointInjectivity

open Set Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Curvature

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

@[reducible] noncomputable def alignedPointed {n : ℕ} (M : Type u) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) (p : M) :
    Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) :=
  { M := M, basepoint := p, metric := g }

theorem exists_uniform_injRadius_of_basepoint_volume (n : ℕ) (hn : 2 ≤ n) {r v S A : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hS : 0 < S) (hA : 0 < A) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (show n ≠ 0 by omega)⟩
    ∃ ι : ℝ, 0 < ι ∧ ∀ (M : Type u) [MetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)] [SigmaCompactSpace M]
      [CompleteSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M),
      (∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) →
      ∀ p : M, ENNReal.ofReal v ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p r →
      (∀ y ∈ ball p (2 * S + r + 2),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g y 4 (metricRm04At g y)) ≤ A) →
      ∀ x ∈ ball p S, HasInjRadiusAt (alignedPointed M g p) x ι := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (show n ≠ 0 by omega)⟩
  obtain ⟨ι, hι, hinj⟩ := exists_uniform_injRadius_of_base_volume.{u} n hn hr hv hS hA
  refine ⟨ι, hι, ?_⟩
  intro M _ _ _ _ _ _ g hmetric p hvol hRm x hx
  have hmem : ∀ {y : M} {R : ℝ}, y ∈ riemannianBallOf g p R ↔ y ∈ ball p R := by
    intro y R
    change riemannianEDistOf g p y < ENNReal.ofReal R ↔ _
    rw [hmetric, mem_ball, dist_comm]
    constructor
    · intro h
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
    · intro h
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg h)).2 h
  have hcomplete : RiemannianMetricComplete g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  exact hinj (alignedPointed M g p) hcomplete.complete hvol
    (fun y hy => hRm y (hmem.1 hy)) x (hmem.2 hx)

theorem exists_uniform_injRadius_of_basepoint_volume_seq (n : ℕ) (hn : 2 ≤ n) {r v S A : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hS : 0 < S) (hA : 0 < A)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i))]
    [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) (hvol : ∀ i, ENNReal.ofReal v ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g i) (p i) r) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (show n ≠ 0 by omega)⟩
    (∀ i, ∀ y ∈ ball (p i) (2 * S + r + 2),
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (g i) y 4 (metricRm04At (g i) y)) ≤ A) →
    ∃ ι : ℝ, 0 < ι ∧ ∀ i, ∀ x ∈ ball (p i) S,
      HasInjRadiusAt (alignedPointed (X i) (g i) (p i)) x ι := by
  intro hRm
  obtain ⟨ι, hι, h⟩ := exists_uniform_injRadius_of_basepoint_volume.{u} n hn hr hv hS hA
  exact ⟨ι, hι, fun i => h (X i) (g i) (hmetric i) (p i) (hvol i) (hRm i)⟩

end DifferentialGeometry.Geometry.Collapse

end MoveBasepointInjectivity

end
