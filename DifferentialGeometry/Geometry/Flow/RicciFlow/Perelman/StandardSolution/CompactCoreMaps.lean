module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.CovariantLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit
public import DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCoreCharts
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Neck.StandardCap

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E4 := EuclideanSpace ℝ (Fin 4)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E4) 1

theorem compactCapCoreApproximationRadius_large (j : ℕ) :
    transitionEnd + 4 ≤ compactCapApproximationRadius (j + 2) := by
  have hm := le_max_left transitionEnd 2
  simp only [compactCapApproximationRadius, Nat.cast_add, Nat.cast_ofNat]
  linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]

theorem core_balls_exhaust : DifferentialGeometry.Topology.ExhaustsByOpen
    (fun j => Metric.ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3) (compactCapApproximationRadius (j + 2) - 2)) where
  isOpen := fun _ => Metric.isOpen_ball
  mono_step := by
    intro j
    apply _root_.Metric.ball_subset_ball
    simp only [compactCapApproximationRadius, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
  subset := by
    intro K hK
    obtain ⟨r, hrK⟩ := hK.isBounded.subset_ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3)
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (r - (max transitionEnd 2 + 2))
    refine ⟨j₀, ?_⟩
    intro j hj
    apply hrK.trans (_root_.Metric.ball_subset_ball ?_)
    have hcast : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
    simp only [compactCapApproximationRadius, Nat.cast_add, Nat.cast_ofNat]
    linarith

abbrev compactCorePointedModel (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3) :
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3) where
  M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3
  basepoint := 0
  metric := g

abbrev compactCorePointedFlowSequence {D : Analysis.TimeInterval.RealTimeInterval} (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3)) (hS : ∀ j, IsSolutionOn (S j) D) :
    PointedFlowSeq (𝓡 3) where
  D := D
  term j := {
    M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3
    basepoint := compactDoubleCapMap north (compactCapApproximationRadius (j + 2)) 0
    S := S j
    isSolution := hS j }

def compactCorePointedMaps {D : Analysis.TimeInterval.RealTimeInterval}
    (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3) (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3)) (hS : ∀ j, IsSolutionOn (S j) D) :
    PointedCGHMaps (compactCorePointedFlowSequence north S hS) (compactCorePointedModel g) id where
  partialDiffeomorph j := compactDoubleCorePartialDiffeomorph north (compactCapApproximationRadius (j + 2))
  source_exhausts := core_balls_exhaust
  base_mem := by
    intro j
    change (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3) ∈ Metric.ball 0 (compactCapApproximationRadius (j + 2) - 2)
    rw [Metric.mem_ball, dist_self]
    linarith [compactCapApproximationRadius_large (j + 2), le_max_right transitionEnd 2]
  basepoint_map := fun j =>
    compactDoubleCorePartialDiffeomorph_apply north (compactCapApproximationRadius (j + 2)) 0

section Sequence
variable {D : Analysis.TimeInterval.RealTimeInterval} (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3) (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3)
  (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3)) (hS : ∀ j, IsSolutionOn (S j) D)
private local instance (j : ℕ) : TopologicalSpace (SourceDomain (compactCorePointedMaps g north S hS) j) :=
  sourceDomTop (compactCorePointedMaps g north S hS) j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3 (SourceDomain (compactCorePointedMaps g north S hS) j) :=
  sourceDomCharted (compactCorePointedMaps g north S hS) j
private local instance (j : ℕ) : T2Space (SourceDomain (compactCorePointedMaps g north S hS) j) :=
  sourceDomT2 (compactCorePointedMaps g north S hS) j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (SourceDomain (compactCorePointedMaps g north S hS) j) :=
  sourceDomSmooth (compactCorePointedMaps g north S hS) j

theorem compactCorePointedMaps_sourceSigma : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (compactCorePointedMaps g north S hS) :=
  fun j => DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3)
    (PointedCGHMaps.source_open (compactCorePointedMaps g north S hS) j)

theorem compactCorePointedMaps_targetSigma : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact (compactCorePointedMaps g north S hS) :=
  fun j => DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3)
    (PointedCGHMaps.target_open (compactCorePointedMaps g north S hS) j)

private local instance (j : ℕ) : SigmaCompactSpace (SourceDomain (compactCorePointedMaps g north S hS) j) :=
  sourceDomSigmaOf (compactCorePointedMaps g north S hS) j
    (compactCorePointedMaps_sourceSigma g north S hS j)

theorem compactCorePointedMaps_initial
    (hzero : ∀ j, (S j).metric 0 =
      compactDoubleTruncationMetric north (compactCapApproximationRadius (j + 2))
        (compactCapApproximationRadius_large (j + 2)) g) (j : ℕ) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (compactCorePointedMaps g north S hS)
      j 0 =
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (compactCorePointedMaps g north S hS) g j := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  let Φ := compactCorePointedMaps g north S hS
  let data := SourceDomainMetricData.ofRestrictPullback
    (Φ := Φ) (k := j) (compactCorePointedMaps_sourceSigma g north S hS j)
    (fun _ => g.restrictOpen (sourceOpen Φ j)) (fun _ => g)
  let : TopologicalSpace (SourceDomain Φ j) := data.topology
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3 (SourceDomain Φ j) := data.charted
  let : T2Space (SourceDomain Φ j) := data.t2
  let : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := data.smooth
  let : SigmaCompactSpace (SourceDomain Φ j) := data.sigmaCompact
  change (data.pullbackMetric 0).inner x v w = g.inner x.val v w
  dsimp only [TangentSpace] at v w ⊢
  erw [data.pullback_inner]
  have hd (u : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3) : mfderiv (𝓡 3) (𝓡 3)
      (fun y : SourceDomain Φ j => Φ.map j y.val) x u =
      mfderiv (𝓡 3) (𝓡 3)
        (compactDoubleCapMap north (compactCapApproximationRadius (j + 2))) x.val u := by
    have hh := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
      (f := (Subtype.val : SourceDomain Φ j → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3))
      (g := compactDoubleCapMap north (compactCapApproximationRadius (j + 2))) x
      ((contMDiff_subtype_val.comp (compactDoubleCapChart north (compactCapApproximationRadius (j + 2))).contMDiff).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)) u
    have hinc : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : SourceDomain Φ j → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3) x u = u :=
      mfderiv_subtype_val_apply (I := 𝓡 3) (sourceOpen Φ j) x u
    exact hh.trans (congrArg
      (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north (compactCapApproximationRadius (j + 2))) x.val) hinc)
  simp only [hd]
  change ((S j).metric 0).inner
    (compactDoubleCapMap north (compactCapApproximationRadius (j + 2)) x.val)
    (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north (compactCapApproximationRadius (j + 2))) x.val v)
    (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north (compactCapApproximationRadius (j + 2))) x.val w) = _
  have hslot (p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3) (u z : TangentSpace (𝓡 3) p) :=
    congrArg (fun m : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3 => m.inner p u z) (hzero j)
  exact (hslot _ _ _).trans
    (compactDoubleCorePartialDiffeomorph_truncation_pullback north
      (compactCapApproximationRadius (j + 2)) (compactCapApproximationRadius_large (j + 2))
      g x.val x.property v w)

private local instance (j : ℕ) : TopologicalSpace (TargetDomain (compactCorePointedMaps g north S hS) j) :=
  targetDomTop (compactCorePointedMaps g north S hS) j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.E3 (TargetDomain (compactCorePointedMaps g north S hS) j) :=
  targetDomCharted (compactCorePointedMaps g north S hS) j
private local instance (j : ℕ) : T2Space (TargetDomain (compactCorePointedMaps g north S hS) j) :=
  targetDomT2 (compactCorePointedMaps g north S hS) j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (TargetDomain (compactCorePointedMaps g north S hS) j) :=
  targetDomSmooth (compactCorePointedMaps g north S hS) j
private local instance (j : ℕ) : SigmaCompactSpace (TargetDomain (compactCorePointedMaps g north S hS) j) :=
  targetDomSigmaOf (compactCorePointedMaps g north S hS) j
    (compactCorePointedMaps_targetSigma g north S hS j)

private theorem canonical_metric (j : ℕ) (t : ℝ) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (compactCorePointedMaps g north S hS)
      j t =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
        (((S j).metric t).restrictOpen (targetOpen (compactCorePointedMaps g north S hS) j))
        (sourceTargetDiff (compactCorePointedMaps g north S hS) j) := rfl

theorem compactCorePointedMaps_reference_bounds
    (hzero : ∀ j, (S j).metric 0 =
      compactDoubleTruncationMetric north (compactCapApproximationRadius (j + 2))
        (compactCapApproximationRadius_large (j + 2)) g)
    (τ Λ : ℝ) (C L : ℕ → ℝ) (hC : ∀ N, 0 ≤ C N) (hL : ∀ N, 0 ≤ L N)
    (he : ∀ j, ∀ t ∈ Icc 0 τ,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ ((S j).metric 0) ((S j).metric t) Λ)
    (hc : ∀ j N, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm N ((S j).metric t) ((S j).metric 0) x ≤ C N)
    (hl : ∀ j N, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps.S3,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N ((S j).metric s) ((S j).metric t)
        ((S j).metric 0) x ≤ L N * |s - t|) :
    (∀ j, ∀ t ∈ Icc 0 τ,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (compactCorePointedMaps g north S hS) g j)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (compactCorePointedMaps g north S hS)
          j t) Λ) ∧
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.SourceMetricCovariantLipschitzBounds (compactCorePointedMaps g north S hS) g
      0 τ := by
  let Φ := compactCorePointedMaps g north S hS
  let hsrc := compactCorePointedMaps_sourceSigma g north S hS
  let htgt := compactCorePointedMaps_targetSigma g north S hS
  have hi := compactCorePointedMaps_initial g north S hS hzero
  have hcov (N j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (y : SourceDomain Φ j) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm N (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ g j) y ≤ C N := by
    rw [← hi j, canonical_metric, canonical_metric,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_pullback, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.covNorm_restrictOpen]
    exact hc j N t ht _
  have hlip (N j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 τ)
      (t : ℝ) (ht : t ∈ Icc 0 τ) (y : SourceDomain Φ j) :
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j s) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ g j) y ≤ L N * |s - t| := by
    rw [← hi j, canonical_metric, canonical_metric, canonical_metric,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_pullback, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    exact hl j N s hs t ht _
  constructor
  · intro j t ht
    have hr := DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOn_restrictOpen univ
      ((S j).metric 0) ((S j).metric t) Λ (he j t ht)
      (targetOpen Φ j) (V := univ) (fun _ _ => mem_univ _)
    have hp := DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOn_pullback univ _ _ Λ hr
      (sourceTargetDiff Φ j) (V := univ) (fun _ _ => mem_univ _)
    rw [← canonical_metric, ← canonical_metric, hi j] at hp
    exact hp
  · constructor
    · intro N
      exact ⟨C N, hC N, fun j t ht y => hcov N j t ht y⟩
    · intro N
      refine ⟨∑ a ∈ Finset.range (N + 1), L a, Finset.sum_nonneg (fun a _ => hL a), ?_⟩
      intro j s t hs ht a ha y
      refine (hlip a j s hs t ht y).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      exact Finset.single_le_sum (s := Finset.range (N + 1)) (a := a) (f := L)
        (fun b _ => hL b) (Finset.mem_range.mpr (by omega))

end Sequence
end DifferentialGeometry.RicciFlow
