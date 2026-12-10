module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Completeness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricBounds
public import DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts
public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Neck.StandardCap

open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E4 := EuclideanSpace ℝ (Fin 4)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E4) 1
abbrev source (R : ℝ) : TopologicalSpace.Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 :=
  ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball⟩
abbrev target (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ) : TopologicalSpace.Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3 :=
  ⟨compactDoubleCapPartialDiffeomorph north R '' (source R : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3),
    image_opens_isOpen (compactDoubleCapPartialDiffeomorph north R) (U := source R) subset_rfl⟩
abbrev originalChart (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ) : source R ≃ₘ⟮𝓡 3, 𝓡 3⟯ target north R :=
  DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo (compactDoubleCapPartialDiffeomorph north R)
    (U := source R) subset_rfl
private local instance (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ) : SigmaCompactSpace (target north R) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) (target north R).isOpen)
def pulledMetric (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ) (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) :
    SmoothRiemannianMetric (𝓡 3) (source R) :=
  DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g.restrictOpen (target north R)) (originalChart north R)
def capReference (R : ℝ) : SmoothRiemannianMetric (𝓡 3) (source R) :=
  metric.restrictOpen (source R)

private theorem pulledMetric_inner (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ)
    (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (x : source R)
    (v w : TangentSpace (𝓡 3) x) :
    (pulledMetric north R g).inner x v w =
      g.inner (compactDoubleCapMap north R x.val)
        (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x.val v)
        (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x.val w) := by
  unfold pulledMetric
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  change g.inner (compactDoubleCapPartialDiffeomorph north R x.val)
    (mfderiv (𝓡 3) (𝓡 3) (originalChart north R) x v)
    (mfderiv (𝓡 3) (𝓡 3) (originalChart north R) x w) = _
  dsimp only [TangentSpace] at v w ⊢
  erw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo,
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo]
  rfl

private theorem pulledMetric_initial (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R) :
    pulledMetric north R (compactDoubleMetric north R hR) = capReference R := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pulledMetric_inner]
  exact compactDoubleMetric_cap_pullback north R hR x.val x.property v w

private theorem pulled_spatial_norm (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R)
    (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (N : ℕ) (x : source R) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm N (pulledMetric north R g) (capReference R) x =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm N g (compactDoubleMetric north R hR) (compactDoubleCapMap north R x.val) := by
  rw [← pulledMetric_initial north R hR]
  unfold pulledMetric
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_pullback, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.covNorm_restrictOpen]
  rfl

private theorem pulled_time_norm (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R)
    (g h : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (N : ℕ) (x : source R) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (pulledMetric north R g) (pulledMetric north R h) (capReference R) x =
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N g h (compactDoubleMetric north R hR) (compactDoubleCapMap north R x.val) := by
  rw [← pulledMetric_initial north R hR]
  unfold pulledMetric
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_pullback, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
  rfl

private theorem pulled_comparison (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R) (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3)
    (Λ : ℝ) (he : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ (compactDoubleMetric north R hR) g Λ) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ (capReference R) (pulledMetric north R g) Λ := by
  refine ⟨he.1, ?_⟩
  intro x _ v
  have hh := he.2 (compactDoubleCapMap north R x.val) (mem_univ _)
    (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x.val v)
  rw [compactDoubleMetric_cap_pullback north R hR x.val x.property v v] at hh
  rw [pulledMetric_inner]
  exact hh

def compactCapApproximationRadius (j : ℕ) : ℝ := max transitionEnd 2 + 2 + j

theorem compactCapApproximationRadius_large (j : ℕ) : max transitionEnd 2 + 2 ≤ compactCapApproximationRadius j :=
  le_add_of_nonneg_right (Nat.cast_nonneg j)

abbrev compactCapPointedModel : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3) where
  M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3
  basepoint := 0
  metric := metric
theorem cap_balls_exhaust : DifferentialGeometry.Topology.ExhaustsByOpen (fun j => Metric.ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) (compactCapApproximationRadius j + 1)) where
  isOpen := fun _ => Metric.isOpen_ball
  mono_step := by
    intro j
    apply _root_.Metric.ball_subset_ball
    simp only [compactCapApproximationRadius, Nat.cast_add, Nat.cast_one]
    linarith
  subset := by
    intro K hK
    obtain ⟨r, hrK⟩ := hK.isBounded.subset_ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3)
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (r - (max transitionEnd 2 + 2) - 1)
    refine ⟨j₀, ?_⟩
    intro j hj
    apply hrK.trans (_root_.Metric.ball_subset_ball ?_)
    have hcast : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
    dsimp only [compactCapApproximationRadius]
    linarith

abbrev compactCapPointedFlowSequence {D : Analysis.TimeInterval.RealTimeInterval} (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3)) (hS : ∀ j, IsSolutionOn (S j) D) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowSeq (𝓡 3) where
  D := D
  term j := {
    M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3
    basepoint := compactDoubleCapMap north (compactCapApproximationRadius j) 0
    S := S j
    isSolution := hS j }

def compactCapPointedMaps {D : Analysis.TimeInterval.RealTimeInterval} (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3)) (hS : ∀ j, IsSolutionOn (S j) D) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps (compactCapPointedFlowSequence north S hS) compactCapPointedModel id where
  partialDiffeomorph j := compactDoubleCapPartialDiffeomorph north (compactCapApproximationRadius j)
  source_exhausts := cap_balls_exhaust
  base_mem := by
    intro j
    change (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) ∈ Metric.ball 0 (compactCapApproximationRadius j + 1)
    have hr : 0 < compactCapApproximationRadius j + 1 := by linarith [compactCapApproximationRadius_large j, le_max_right transitionEnd 2]
    simpa only [Metric.mem_ball, dist_self] using hr
  basepoint_map := fun j =>
    compactDoubleCapPartialDiffeomorph_apply north (compactCapApproximationRadius j) 0

section Sequence
variable {D : Analysis.TimeInterval.RealTimeInterval} (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3)
  (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3)) (hS : ∀ j, IsSolutionOn (S j) D)
private local instance (j : ℕ) : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop (compactCapPointedMaps north S hS) j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted (compactCapPointedMaps north S hS) j
private local instance (j : ℕ) : T2Space (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomT2 (compactCapPointedMaps north S hS) j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth (compactCapPointedMaps north S hS) j
private theorem source_sigma : SourceIsSigmaCompact (compactCapPointedMaps north S hS) :=
  fun j => DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.source_open (compactCapPointedMaps north S hS) j)
private theorem target_sigma : TargetIsSigmaCompact (compactCapPointedMaps north S hS) :=
  fun j => DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.target_open (compactCapPointedMaps north S hS) j)
private local instance (j : ℕ) : SigmaCompactSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSigmaOf (compactCapPointedMaps north S hS) j (source_sigma north S hS j)

private theorem actual_source_metric (j : ℕ) (t : ℝ) :
    sourceMetric (compactCapPointedMaps north S hS) j t =
      pulledMetric north (compactCapApproximationRadius j) ((S j).metric t) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  let data := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomainMetricData.ofRestrictPullback
    (Φ := compactCapPointedMaps north S hS) (k := j) (source_sigma north S hS j)
    (fun _ => capReference (compactCapApproximationRadius j)) (fun _ => metric)
  let : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) := data.topology
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) := data.charted
  let : T2Space (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) := data.t2
  let : IsManifold (𝓡 3) ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) := data.smooth
  let : SigmaCompactSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) := data.sigmaCompact
  change (data.pullbackMetric t).inner x v w = _
  dsimp only [TangentSpace] at v w ⊢
  erw [data.pullback_inner]

private theorem actual_reference (j : ℕ) :
    sourceMetricRestriction (compactCapPointedMaps north S hS) metric j = capReference (compactCapApproximationRadius j) := rfl

private theorem closed_limit_data (τ : ℝ) (hτ : 0 ≤ τ)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) (C L : ℕ → ℝ) (hC : ∀ N, 0 ≤ C N) (hL : ∀ N, 0 ≤ L N)
    (hzero : ∀ j, (S j).metric 0 = compactDoubleMetric north (compactCapApproximationRadius j) (compactCapApproximationRadius_large j))
    (he : ∀ j, ∀ t ∈ Icc 0 τ, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ
      (compactDoubleMetric north (compactCapApproximationRadius j) (compactCapApproximationRadius_large j)) ((S j).metric t) Λ)
    (hspace : ∀ j N, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm N ((S j).metric t)
        (compactDoubleMetric north (compactCapApproximationRadius j) (compactCapApproximationRadius_large j)) x ≤ C N)
    (htime : ∀ j N, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N ((S j).metric s) ((S j).metric t)
        (compactDoubleMetric north (compactCapApproximationRadius j) (compactCapApproximationRadius_large j)) x ≤ L N * |s - t|) :
    ∃ bf : BumpFamily (compactCapPointedMaps north S hS),
    ∃ cLow : ℝ, 0 < cLow ∧
    ∃ co : FlowMetricConvergenceData (compactCapPointedMaps north S hS) metric bf (source_sigma north S hS) 0 τ,
      (∀ j t, t ∈ Icc 0 τ → ∀ (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j)
        (v : TangentSpace (𝓡 3) y), cLow * metric.inner y.val v v ≤
          (sourceMetric (compactCapPointedMaps north S hS)
            j t).inner y v v) ∧
      (∀ q : ℕ, ∃ Cq : ℝ, ∀ j t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow j,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeqExt (compactCapPointedMaps north S hS) metric bf
          (source_sigma north S hS) j t) metric x ≤ Cq) ∧
      co.gInf 0 = metric ∧
      (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
      ∀ K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
        ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (co.gInf s) (co.gInf t) metric x ≤ Lp * |s - t| := by
  let Φ := compactCapPointedMaps north S hS
  let hsrc : SourceIsSigmaCompact Φ := source_sigma north S hS
  let htgt : TargetIsSigmaCompact Φ := target_sigma north S hS
  let bf : BumpFamily Φ := Classical.choice (nonempty_bumpFamily Φ)
  have hlow : 0 < Λ⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hΛ)
  have hbound (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ)
      (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ j) (v : TangentSpace (𝓡 3) y) :
      Λ⁻¹ * metric.inner y.val v v ≤ (sourceMetric Φ j t).inner y v v := by
    rw [actual_source_metric north S hS j t]
    exact ((pulled_comparison north (compactCapApproximationRadius j)
      (compactCapApproximationRadius_large j) ((S j).metric t) Λ (he j t ht)).2
      y (mem_univ y) v).1
  have hcov (N j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ j) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm N (sourceMetric Φ j t) (sourceMetricRestriction Φ metric j) y ≤ C N := by
    rw [actual_source_metric north S hS j t, actual_reference north S hS j]
    erw [pulled_spatial_norm north (compactCapApproximationRadius j) (compactCapApproximationRadius_large j)]
    exact hspace j N t ht (compactDoubleCapMap north (compactCapApproximationRadius j) y.val)
  have hlip (p : ℕ) : ∃ Lp : ℝ, 0 ≤ Lp ∧
      ∀ (j : ℕ) (s t : ℝ), s ∈ Icc 0 τ → t ∈ Icc 0 τ → ∀ a : ℕ, a ≤ p →
        ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ j,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (sourceMetric Φ j s) (sourceMetric Φ j t)
            (sourceMetricRestriction Φ metric j) y ≤ Lp * |s - t| := by
    refine ⟨∑ a ∈ Finset.range (p + 1), L a, Finset.sum_nonneg (fun a _ => hL a), ?_⟩
    intro j s t hs ht a ha y
    rw [actual_source_metric north S hS j s, actual_source_metric north S hS j t,
      actual_reference north S hS j]
    erw [pulled_time_norm north (compactCapApproximationRadius j) (compactCapApproximationRadius_large j)]
    refine (htime j a s hs t ht
      (compactDoubleCapMap north (compactCapApproximationRadius j) y.val)).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact Finset.single_le_sum (s := Finset.range (p + 1)) (a := a) (f := L)
      (fun b _ => hL b) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ha))
  have hcovTail := covTail_of_bounds Φ metric bf hsrc 0 τ
    (fun q => ⟨C q, hC q, fun j t ht y _ => hcov q j t ht y⟩)
  have hlipTail := lipTail_of_source Φ metric bf hsrc 0 τ (by
    intro p
    obtain ⟨Lp, hLp, hh⟩ := hlip p
    exact ⟨Lp, hLp, fun j s t hs ht a ha y _ => hh j s t hs ht a ha y⟩)
  have hlipSrc (j : ℕ) (K : Set (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ j)) (_hK : IsCompact K) (p : ℕ) :
      ∃ Lp : ℝ, 0 ≤ Lp ∧ ∀ s t : ℝ, s ∈ Icc 0 τ → t ∈ Icc 0 τ →
        ∀ a : ℕ, a ≤ p → ∀ y ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (sourceMetric Φ j s) (sourceMetric Φ j t)
            (sourceMetricRestriction Φ metric j) y ≤ Lp * |s - t| := by
    obtain ⟨Lp, hLp, hh⟩ := hlip p
    exact ⟨Lp, hLp, fun s t hs ht a ha y _ => hh j s t hs ht a ha y⟩
  have co : FlowMetricConvergenceData Φ metric bf hsrc 0 τ :=
    flowMetricConvergenceData Φ metric bf hsrc 0 τ hτ Λ⁻¹ hlow hbound hcovTail hlipTail hlipSrc
  have hseq := gSeqExt_lower Φ metric bf hsrc Λ⁻¹ 0 τ hlow hbound
  refine ⟨bf, Λ⁻¹, hlow, co, hbound, hcovTail, ?_, ?_, ?_⟩
  · apply gInf_zero_eq Φ metric bf hsrc 0 τ co ⟨le_rfl, hτ⟩ metric
    intro x v w ε hε
    refine ⟨0, fun j _ hx => ?_⟩
    have hmetric : sourceMetric Φ j 0 = capReference (compactCapApproximationRadius j) :=
      (actual_source_metric north S hS j 0).trans
        ((congrArg (pulledMetric north (compactCapApproximationRadius j)) (hzero j)).trans
          (pulledMetric_initial north (compactCapApproximationRadius j)
            (compactCapApproximationRadius_large j)))
    rw [hmetric]
    change |metric.inner x v w - metric.inner x v w| < ε
    simpa only [sub_self, abs_zero] using hε
  · intro t ht
    refine RiemannianMetricComplete.mk (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) ?_
    exact co.complete_at Φ metric_complete.complete (lt_min hlow zero_lt_one)
      (fun j r hr x v => hseq (co.φ j) r hr x v) ht
  · intro K hK p
    obtain ⟨Lp, hLp, hseqLip⟩ := hgLip_gSeqExt Φ metric bf hsrc 0 τ hlipTail hlipSrc K hK p
    refine ⟨Lp, hLp, ?_⟩
    apply DifferentialGeometry.Geometry.Metric.Convergence.metric_limit_derivative_norm_lipschitz K 0 τ p (gSeqExt Φ metric bf hsrc) co.gInf metric co.φ Lp hseqLip
    intro t ht ε hε
    obtain ⟨j₀, hj₀⟩ := co.convergencePt K hK p ε hε
    exact ⟨j₀, fun j hj a ha x hx => hj₀ j hj t ht a ha x hx⟩
end Sequence

private theorem closed_gram_jets_of_time_bounds
    (τ : ℝ) (g : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3)
    (hlip : ∀ K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (g s) (g t) metric x ≤ Lp * |s - t|) :
    ∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3)),
      ContinuousOn
        (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (g p.1) x₀ i j) p.2)
        (Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target) := by
  intro r x₀ i j p₀ hp₀
  obtain ⟨C, hCc, hCint, hCsub⟩ := exists_compact_subset isOpen_interior hp₀.2
  have hCtgt : C ⊆ (extChartAt (𝓡 3) x₀).target := hCsub.trans interior_subset
  let K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 := (extChartAt (𝓡 3) x₀).symm '' C
  have hKc : IsCompact K :=
    hCc.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 3) x₀).mono hCtgt)
  have hKchart : K ⊆ (chartAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 x₀).source := by
    rintro y ⟨z, hz, rfl⟩
    rw [← extChartAt_source_eq_chartAt_source (I := 𝓡 3)]
    exact (extChartAt (𝓡 3) x₀).map_target (hCtgt hz)
  obtain ⟨Cjet, hCjet, hjet⟩ := DifferentialGeometry.Geometry.Metric.Convergence.Compactness.chartJet_sub_le metric x₀ hKc hKchart r
  obtain ⟨Lp, hLp, hb⟩ := hlip K hKc r
  let A := Cjet * ((r + 1 : ℕ) : ℝ) * Lp
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcOn : ContinuousOn
      (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (g p.1) x₀ i j) p.2)
      (Icc 0 τ ×ˢ C) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨A, hA⟩
    · intro t _ z hz
      have hh := (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := 𝓡 3) (g t) x₀ i j).mono interior_subset
      exact ((hh.contDiffAt (isOpen_interior.mem_nhds (hCsub hz))).continuousAt_iteratedFDeriv
        (WithTop.coe_le_coe.2 (le_top : (r : ℕ∞) ≤ (⊤ : ℕ∞)))).continuousWithinAt
    · intro z hz
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      let y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 := (extChartAt (𝓡 3) x₀).symm z
      have hyK : y ∈ K := ⟨z, hz, rfl⟩
      have hright : extChartAt (𝓡 3) x₀ y = z := (extChartAt (𝓡 3) x₀).right_inv (hCtgt hz)
      rw [dist_eq_norm, Real.dist_eq]
      change ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (g s) x₀ i j) z -
        iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (g t) x₀ i j) z‖ ≤ A * |s - t|
      have hh := hjet (g s) (g t) y hyK i j
      rw [hright] at hh
      refine hh.trans ?_
      calc
        Cjet * ∑ q ∈ Finset.range (r + 1), DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (g s) (g t) metric y
            ≤ Cjet * ∑ _q ∈ Finset.range (r + 1), Lp * |s - t| := by
              apply mul_le_mul_of_nonneg_left _ hCjet
              exact Finset.sum_le_sum (fun q hq => hb s hs t ht q
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) y hyK)
        _ = A * |s - t| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [A]
          ring
  have hmem : Icc 0 τ ×ˢ C ∈ 𝓝[Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target] p₀ := by
    have hnhds : (univ ×ˢ interior C : Set (ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3)) ∈ 𝓝 p₀ :=
      prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hCint)
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hnhds) ?_
    rintro ⟨t, z⟩ ⟨⟨ht, _⟩, _, hzC⟩
    exact ⟨ht, interior_subset hzC⟩
  exact (hcOn.continuousWithinAt ⟨hp₀.1, interior_subset hCint⟩).mono_of_mem_nhdsWithin hmem

theorem exists_complete_closed_cap_limit_data :
    ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ ∀ north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3,
    ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3),
    ∃ hS : ∀ j, IsSolutionOn (S j) (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le),
      (∀ j, (S j).metric 0 = compactDoubleMetric north (compactCapApproximationRadius j)
        (compactCapApproximationRadius_large j)) ∧
      (∀ j, ∀ t ∈ Icc 0 τ, RiemannianMetricComplete ((S j).metric t)) ∧
      (∀ j (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (i k : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix ((S j).metric p.1) x₀ p.2 i k)
          (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
      (∀ j, ∀ t ∈ Icc 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3) (v w : TangentSpace (𝓡 3) x),
        HasDerivWithinAt (fun r => ((S j).metric r).inner x v w)
          (-2 * ricciTensor ((S j).metric t) x v w) (Ici 0) t) ∧
      (∀ N j a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3,
        Real.sqrt (normSq0S ((S j).metric t) x (4 + a)
          (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin (S j).metric
            (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (S j) r a x) (Icc 0 τ) b t)) ≤ B N) ∧
      ∃ bf : BumpFamily (compactCapPointedMaps north S hS),
      ∃ hsrc : SourceIsSigmaCompact (compactCapPointedMaps north S hS),
      ∃ _ : TargetIsSigmaCompact (compactCapPointedMaps north S hS),
      ∃ cLow : ℝ, 0 < cLow ∧
      ∃ co : FlowMetricConvergenceData (compactCapPointedMaps north S hS) metric bf hsrc 0 τ,
        (∀ j t, t ∈ Icc 0 τ →
          letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
            DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop (compactCapPointedMaps north S hS) j
          letI : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
            DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted (compactCapPointedMaps north S hS) j
          letI : IsManifold (𝓡 3) ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) :=
            DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth (compactCapPointedMaps north S hS) j
          ∀ (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (compactCapPointedMaps north S hS) j) (v : TangentSpace (𝓡 3) y),
            cLow * metric.inner y.val v v ≤
              (sourceMetric (compactCapPointedMaps north S hS) j t).inner y v v) ∧
        (∀ q : ℕ, ∃ Cq : ℝ, ∀ j t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow j,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeqExt (compactCapPointedMaps north S hS) metric bf hsrc j t)
            metric x ≤ Cq) ∧
        co.gInf 0 = metric ∧ (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
        (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (co.gInf p.1) x₀ p.2 i j)
            (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
        (∀ t ∈ Ioo 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) (v w : TangentSpace (𝓡 3) x),
          HasDerivAt (fun s => (co.gInf s).inner x v w) (-2 * ricciTensor (co.gInf t) x v w) t) ∧
        ∀ K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
          ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (co.gInf s) (co.gInf t) metric x ≤ Lp * |s - t| := by
  obtain ⟨τ, hτ, Λ, hΛ, B, C, L, hB, hC, hL, hflows⟩ := exists_uniform_compact_cap_metric_bounds
  refine ⟨τ, hτ, B, hB, ?_⟩
  intro north
  choose S hS hzero hcomplete hgram hpde hRm he hspace htime using
    (fun j : ℕ => hflows north (compactCapApproximationRadius j) (compactCapApproximationRadius_large j))
  obtain ⟨bf, cLow, hcLow, co, hbound, hcovTail, hinit, hlimcomplete, hlip⟩ := closed_limit_data north S hS τ hτ.le
    Λ hΛ C L hC hL hzero he hspace htime
  refine ⟨S, hS, hzero, hcomplete, hgram, hpde, (fun N j => hRm j N),
    bf, source_sigma north S hS, target_sigma north S hS, cLow, hcLow, co,
    hbound, hcovTail, hinit, hlimcomplete, ?_, ?_, hlip⟩
  · exact co.gramSmoothIcc (htgt := target_sigma north S hS) (compactCapPointedMaps north S hS) hτ subset_rfl subset_rfl
      (closed_gram_jets_of_time_bounds τ co.gInf hlip)
  · intro t ht x v w
    exact co.metricPDE_regular (htgt := target_sigma north S hS) (compactCapPointedMaps north S hS) subset_rfl ht x v w

theorem exists_complete_closed_cap_metric_limit :
    ∃ τ : ℝ, 0 < τ ∧ ∀ _north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.S3,
      ∃ g : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3,
        g 0 = metric ∧ (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (g t)) ∧
        (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
            (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
        (∀ t ∈ Ioo 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3) (v w : TangentSpace (𝓡 3) x),
          HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t) ∧
        ∀ K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
          ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (g s) (g t) metric x ≤ Lp * |s - t| := by
  obtain ⟨τ, hτ, B, _, hdata⟩ := exists_complete_closed_cap_limit_data
  refine ⟨τ, hτ, ?_⟩
  intro north
  obtain ⟨S, hS, _, _, _, _, _, bf, hsrc, htgt, cLow, _, co, _, _, hzero, hc, hg, hpde, hlip⟩ := hdata north
  exact ⟨co.gInf, hzero, hc, hg, hpde, hlip⟩
end DifferentialGeometry.RicciFlow
