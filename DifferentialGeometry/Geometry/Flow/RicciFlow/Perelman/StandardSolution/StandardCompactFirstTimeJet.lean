module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ForwardTimeDifference
public import DifferentialGeometry.Geometry.Metric.Family.EndpointDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Equation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Estimates.RicciTimeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedReferenceBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMixedBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.UniformMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LifetimeInterval
public import Mathlib.Analysis.Calculus.MeanValue
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Tactic.IntervalCases
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section
@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 := EuclideanSpace ℝ (Fin 3)

theorem uniformStandardLifetime_ricci_lipschitz_closed
    (τ : ℝ) (hτ : 0 < τ) (hlt : ENNReal.ofReal τ < uniformStandardLifetime) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ S : StandardSolution,
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3) (v w : TangentSpace (𝓡 3) x),
        |ricciTensor (S.val.metric s) x v w - ricciTensor (S.val.metric t) x v w| ≤
          L * Real.sqrt ((S.val.metric 0).inner x v v) *
            Real.sqrt ((S.val.metric 0).inner x w w) * |s - t| := by
  obtain ⟨C, hC, hcurv⟩ := uniformStandardLifetime_mixed_bounds_closed τ hτ.le hlt 2
  obtain ⟨Λ, hΛ, hmet⟩ := uniformStandardLifetime_metricComparison τ hτ.le hlt
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  refine ⟨Λ * ricciOrdinaryTimeBound 3 C,
    mul_nonneg hΛ0 (ricciOrdinaryTimeBound_nonneg _ _ hC), ?_⟩
  intro S s hs t ht x v w
  have hslab : Icc 0 τ ⊆ S.val.domain := fun r hr => (hmet S r hr).1
  have hregular : Ioo 0 τ ⊆ (lifetimeInterval S.val.lifetime S.val.lifetime_pos).regular := by
    intro r hr
    apply (mem_lifetimeInterval_regular S.val.lifetime S.val.lifetime_pos r).mpr
    exact ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2.le).trans_lt
      (hlt.trans_le (uniformStandardLifetime_le_lifetime S))⟩
  have hjet : ∀ r ∈ Ioo 0 τ, ∀ k ≤ 2,
      Real.sqrt (nablaKRm04NormSqIntrinsic S.val.toSolutionOn k r x) ≤ C := by
    intro r hr k hk
    exact hcurv S k 0 hk r (Ioo_subset_Icc_self hr) x
  have hm : ∀ r ∈ Ioo 0 τ, ∀ v : TangentSpace (𝓡 3) x,
      (S.val.metric r).inner x v v ≤ Λ * (S.val.metric 0).inner x v v := by
    intro r hr z
    rw [S.val.initial]
    exact ((hmet S r (Ioo_subset_Icc_self hr)).2 x z).2
  have hh := S.val.isSolutionOn.ricciTensor_lipschitz_of_curvature_derivative_bound
    (S.val.metric 0) x hΛ0 hC hslab hregular hm hjet hs ht v w
  rw [finrank_euclideanSpace_fin] at hh
  exact hh

section Maps

variable {τ : ℝ} {hτ : 0 < τ} {hlt : ENNReal.ofReal τ < uniformStandardLifetime}
  {S : ℕ → StandardSolution} {x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3}
  {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3)} {φ : ℕ → ℕ}
  (Φ : PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x) P φ)

private local instance : TopologicalSpace P.M := P.topology
private local instance : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 P.M := P.charted
private local instance : T2Space P.M := P.t2
private local instance : IsManifold (𝓡 3) ∞ P.M := P.smooth
private local instance : SigmaCompactSpace P.M := P.sigmaCompact

variable (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)

private local instance (j : ℕ) : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 (SourceDomain Φ j) := sourceDomCharted Φ j
private local instance (j : ℕ) : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (SourceDomain Φ j) :=
  sourceDomSigmaOf Φ j (standardClosedPointedMaps_sourceSigma Φ j)
private local instance (j : ℕ) : TopologicalSpace (TargetDomain Φ j) := targetDomTop Φ j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 (TargetDomain Φ j) := targetDomCharted Φ j
private local instance (j : ℕ) : T2Space (TargetDomain Φ j) := targetDomT2 Φ j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (TargetDomain Φ j) := targetDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (TargetDomain Φ j) :=
  targetDomSigmaOf Φ j (standardClosedPointedMaps_targetSigma Φ j)

private theorem source_ricci_lipschitz_of_original
    (hinit : ∀ j, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j 0 = DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j)
    (L : ℝ)
    (hL : ∀ U : StandardSolution,
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3) (v w : TangentSpace (𝓡 3) y),
        |ricciTensor (U.val.metric s) y v w - ricciTensor (U.val.metric t) y v w| ≤
          L * Real.sqrt ((U.val.metric 0).inner y v v) *
            Real.sqrt ((U.val.metric 0).inner y w w) * |s - t|)
    (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 τ) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (q : SourceDomain Φ j) (v w : TangentSpace (𝓡 3) q) :
    |ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j s) q v w -
        ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) q v w| ≤
      L * Real.sqrt (P.metric.inner q.val v v) *
        Real.sqrt (P.metric.inner q.val w w) * |s - t| := by
  have hzero (z : TangentSpace (𝓡 3) q) :
      ((S (φ j)).val.metric 0).inner (sourceTargetDiff Φ j q).val
        (mfderiv (𝓡 3) (𝓡 3) (sourceTargetDiff Φ j) q z)
        (mfderiv (𝓡 3) (𝓡 3) (sourceTargetDiff Φ j) q z) =
          P.metric.inner q.val z z := by
    have hh := congrArg
      (fun g : SmoothRiemannianMetric (𝓡 3) (SourceDomain Φ j) => g.inner q z z) (hinit j)
    change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (((S (φ j)).val.metric 0).restrictOpen (targetOpen Φ j))
      (sourceTargetDiff Φ j)).inner q z z =
        (P.metric.restrictOpen (sourceOpen Φ j)).inner q z z at hh
    simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner] using hh
  have hh := hL (S (φ j)) s hs t ht (sourceTargetDiff Φ j q).val
    (mfderiv (𝓡 3) (𝓡 3) (sourceTargetDiff Φ j) q v)
    (mfderiv (𝓡 3) (𝓡 3) (sourceTargetDiff Φ j) q w)
  rw [hzero v, hzero w] at hh
  change |ricciTensor (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (((S (φ j)).val.metric s).restrictOpen (targetOpen Φ j)) (sourceTargetDiff Φ j)) q v w -
    ricciTensor (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (((S (φ j)).val.metric t).restrictOpen (targetOpen Φ j)) (sourceTargetDiff Φ j)) q v w| ≤ _
  simpa only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback,
    DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen, mfderiv_subtype_val_apply] using hh

end Maps

theorem standard_closed_source_ricci_lipschitz
    (τ : ℝ) (hτ : 0 < τ) (hlt : ENNReal.ofReal τ < uniformStandardLifetime) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3)
        (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3)) (φ : ℕ → ℕ)
        (Φ : PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x) P φ)
        (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ),
        (∀ j, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j 0 = DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j) →
        letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold (𝓡 3) ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
        ∀ j : ℕ,
          letI : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
          letI : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 (SourceDomain Φ j) := sourceDomCharted Φ j
          letI : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
          letI : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
          letI : SigmaCompactSpace (SourceDomain Φ j) := sourceDomSigmaOf Φ j (hsrc j)
          ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
            ∀ (q : SourceDomain Φ j) (v w : TangentSpace (𝓡 3) q),
              |ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j s) q v w -
                  ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) q v w| ≤
                L * Real.sqrt (P.metric.inner q.val v v) *
                  Real.sqrt (P.metric.inner q.val w w) * |s - t| := by
  obtain ⟨L, hL, hactual⟩ := uniformStandardLifetime_ricci_lipschitz_closed τ hτ hlt
  refine ⟨L, hL, ?_⟩
  intro S x P φ Φ hsrc hinit
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold (𝓡 3) ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro j
  let : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedRicciLipschitz.E3 (SourceDomain Φ j) := sourceDomCharted Φ j
  let : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
  let : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
  let : SigmaCompactSpace (SourceDomain Φ j) := sourceDomSigmaOf Φ j (hsrc j)
  exact source_ricci_lipschitz_of_original Φ hinit L hactual j

end DifferentialGeometry.RicciFlow

end
end

@[expose] public section

noncomputable section

open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.E3 := EuclideanSpace ℝ (Fin 3)

section Maps

variable {τ : ℝ} {hτ : 0 < τ} {hlt : ENNReal.ofReal τ < uniformStandardLifetime}
  {S : ℕ → StandardSolution} {x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.E3}
  {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3)} {φ : ℕ → ℕ}
  (Φ : PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x) P φ)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.instTopologicalSpaceMEuclideanSpaceRealFinOfNatNat : TopologicalSpace P.M := P.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.instChartedSpaceE3MEuclideanSpaceRealFinOfNatNat : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.E3 P.M := P.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.instT2SpaceMEuclideanSpaceRealFinOfNatNat : T2Space P.M := P.t2
local instance instIsManifoldStandardFirstTimeJet : IsManifold (𝓡 3) ∞ P.M := P.smooth
private local instance : SigmaCompactSpace P.M := P.sigmaCompact
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.instIsManifoldRealEuclideanSpaceFinOfNatNatModelWithCornersSelfWithTopENatM : IsManifold (𝓡 3) 1 P.M :=
  IsManifold.of_le (I := 𝓡 3) (M := P.M) (n := ∞) (by decide)

variable (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.instTopologicalSpaceSourceDomainEuclideanSpaceRealFinOfNatNat (j : ℕ) : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.E3 (SourceDomain Φ j) := sourceDomCharted Φ j
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.instT2SpaceSourceDomainEuclideanSpaceRealFinOfNatNat (j : ℕ) : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
local instance instIsManifoldSourceDomainStandardFirstTimeJet (j : ℕ) : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (SourceDomain Φ j) :=
  sourceDomSigmaOf Φ j (standardClosedPointedMaps_sourceSigma Φ j)
private local instance (j : ℕ) : TopologicalSpace (TargetDomain Φ j) := targetDomTop Φ j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.E3 (TargetDomain Φ j) := targetDomCharted Φ j
private local instance (j : ℕ) : T2Space (TargetDomain Φ j) := targetDomT2 Φ j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (TargetDomain Φ j) := targetDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (TargetDomain Φ j) :=
  targetDomSigmaOf Φ j (standardClosedPointedMaps_targetSigma Φ j)

private theorem standard_closed_source_right_equation
    (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (q : SourceDomain Φ j) (v w : TangentSpace (𝓡 3) q) :
    HasDerivWithinAt (fun s => (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j s).inner q v w)
      (-2 * ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) q v w) (Ici 0) t := by
  have htime : t ∈ (S (φ j)).val.domain :=
    (Icc_subset_lifetimeInterval_iff (S (φ j)).val.lifetime
      (S (φ j)).val.lifetime_pos τ hτ.le).mpr
        (hlt.trans_le (uniformStandardLifetime_le_lifetime (S (φ j)))) ht
  change HasDerivWithinAt
    (fun s => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (((S (φ j)).val.metric s).restrictOpen (targetOpen Φ j))
      (sourceTargetDiff Φ j)).inner q v w)
    (-2 * ricciTensor (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (((S (φ j)).val.metric t).restrictOpen (targetOpen Φ j))
      (sourceTargetDiff Φ j)) q v w) (Ici 0) t
  simp_rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback,
    DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
    SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]
  exact (S (φ j)).val.equation t htime _ _ _

theorem standard_closed_source_ricci_converges
    (hinit : ∀ j, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j 0 = DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ) (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ P.metric bf hsrc 0 τ)
    (q : P.M) (v w : TangentSpace (𝓡 3) q) :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ hq : q ∈ Φ.source (co.φ k),
        ∀ t ∈ Icc 0 τ,
          |ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) t) ⟨q, hq⟩ v w -
            ricciTensor (co.gInf t) q v w| < ε := by
  classical
  obtain ⟨Λ, hΛ, _C, _L, _hC, _hL, hb⟩ := standard_closed_reference_bounds τ hτ hlt
  have hbounds := hb S x P φ Φ hsrc hinit
  have hcLow : 0 < Λ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  have hbound : ∀ j t, t ∈ Icc 0 τ → ∀ (y : SourceDomain Φ j)
      (z : TangentSpace (𝓡 3) y),
      Λ⁻¹ * P.metric.inner y.val z z ≤ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t).inner y z z := by
    intro j t ht y z
    exact (((hbounds.1 j).1 t ht).2 y (mem_univ y) z).1
  have hcovTail := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.covTail_of_bounds Φ P.metric bf hsrc 0 τ (by
    intro a
    obtain ⟨Ca, hCa, hcov⟩ := hbounds.2.cov a
    exact ⟨Ca, hCa, fun j t ht y _ => hcov j t ht y⟩)
  obtain ⟨kg, hkg⟩ := bf.grow_cover {q} isCompact_singleton
  let gTail : ℕ → ℝ → SmoothRiemannianMetric (𝓡 3) P.M := fun k t =>
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Φ P.metric bf hsrc (co.φ (max k kg)) t
  have hqgrow (k : ℕ) : q ∈ bf.grow (co.φ (max k kg)) :=
    hkg (co.φ (max k kg)) ((le_max_right k kg).trans (co.strictMono.id_le _)) (mem_singleton q)
  have hconv (p : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (gTail k t) (co.gInf t) P.metric q < ε := by
    obtain ⟨k₀, hk₀⟩ := co.convergencePt {q} isCompact_singleton p ε hε
    exact ⟨k₀, fun k hk t ht a ha =>
      hk₀ (max k kg) (hk.trans (le_max_left k kg)) t ht a ha q (mem_singleton q)⟩
  have hinner (t : ℝ) (ht : t ∈ Icc 0 τ) (z : TangentSpace (𝓡 3) q) :
      Tendsto (fun k => (gTail k t).inner q z z) atTop (𝓝 ((co.gInf t).inner q z z)) := by
    apply DifferentialGeometry.Geometry.Metric.Convergence.metricInner_tendsto (fun k => gTail k t) (co.gInf t) P.metric q
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := hconv 0 ε hε
    exact ⟨k₀, fun k hk => hk₀ k hk t ht 0 le_rfl⟩
  let lam : ℝ := min Λ⁻¹ 1
  have hlam : 0 < lam := lt_min hcLow one_pos
  have hlowSeq (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (z : TangentSpace (𝓡 3) q) :
      lam * P.metric.inner q z z ≤ (gTail k t).inner q z z :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt_lower Φ P.metric bf hsrc Λ⁻¹ 0 τ hcLow hbound _ t ht q z
  have hlowInf (t : ℝ) (ht : t ∈ Icc 0 τ) (z : TangentSpace (𝓡 3) q) :
      lam * P.metric.inner q z z ≤ (co.gInf t).inner q z z :=
    ge_of_tendsto (hinner t ht z) (Eventually.of_forall (fun k => hlowSeq k t ht z))
  choose A hA using hcovTail
  let Cmax : ℝ := max (A 0) (max (A 1) (A 2))
  let B : ℝ := max 0 (Cmax + 1)
  have hB : 0 ≤ B := le_max_left _ _
  have hAmax (a : ℕ) (ha : a ≤ 2) : A a ≤ Cmax := by
    interval_cases a
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hbSeqC (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (a : ℕ) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm a (gTail k t) P.metric q ≤ A a :=
    hA a _ t ht q (hqgrow k)
  have hbSeq (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (a : ℕ) (ha : a ≤ 2) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm a (gTail k t) P.metric q ≤ B := by
    have hh := (hbSeqC k t ht a).trans (hAmax a ha)
    exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  have hbInf (t : ℝ) (ht : t ∈ Icc 0 τ) (a : ℕ) (ha : a ≤ 2) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm a (co.gInf t) P.metric q ≤ B := by
    obtain ⟨k₀, hk₀⟩ := hconv 2 1 one_pos
    have hd := hk₀ k₀ le_rfl t ht a ha
    have htri := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_le_add a (co.gInf t) (gTail k₀ t) P.metric q
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_symm] at htri
    have hs := (hbSeqC k₀ t ht a).trans (hAmax a ha)
    have hh : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm a (co.gInf t) P.metric q ≤ Cmax + 1 :=
      htri.trans (by simpa only [add_comm] using add_le_add hs hd.le)
    exact hh.trans (le_max_right _ _)
  have hRic := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.ricciConvergence_of_dnConvergence P.metric q gTail co.gInf 0 τ lam B hlam hB
    hlowSeq hlowInf hbSeq hbInf (hconv 2) v w
  intro ε hε
  obtain ⟨kc, hkc⟩ := hRic ε hε
  refine ⟨max kc kg, ?_⟩
  intro k hk
  have hkgk : kg ≤ k := (le_max_right kc kg).trans hk
  have hqg : q ∈ bf.grow (co.φ k) := by
    simpa only [max_eq_left hkgk] using hqgrow k
  refine ⟨bf.grow_subset (co.φ k) hqg, ?_⟩
  intro t ht
  have hh := hkc k ((le_max_left kc kg).trans hk) t ht
  dsimp only [gTail] at hh
  rw [max_eq_left hkgk, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt_ricci Φ P.metric bf hsrc (co.φ k) t q hqg v w] at hh
  exact hh

theorem standard_closed_source_first_time_jet_converges
    (hinit : ∀ j, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j 0 = DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ) (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ P.metric bf hsrc 0 τ)
    (hgram : ∀ (q : P.M) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × P.M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (co.gInf p.1) q p.2 i j)
        (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardFirstTimeJet.E3 (TangentSpace (𝓡 3)) q).baseSet))
    (hpde : ∀ t ∈ Ioo 0 τ, ∀ (q : P.M) (v w : TangentSpace (𝓡 3) q),
      HasDerivAt (fun s => (co.gInf s).inner q v w)
        (-2 * ricciTensor (co.gInf t) q v w) t)
    (θ : ℝ) (hθτ : θ < τ)
    (q : P.M) (v w : TangentSpace (𝓡 3) q) :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ hq : q ∈ Φ.source (co.φ k),
        ∀ t ∈ Icc 0 θ,
          HasDerivWithinAt
            (fun s => (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) s).inner ⟨q, hq⟩ v w)
            (-2 * ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) t) ⟨q, hq⟩ v w) (Ici 0) t ∧
          HasDerivWithinAt (fun s => (co.gInf s).inner q v w)
            (-2 * ricciTensor (co.gInf t) q v w) (Ici 0) t ∧
          |ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) t) ⟨q, hq⟩ v w -
            ricciTensor (co.gInf t) q v w| < ε ∧
          |derivWithin (fun s => (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) s).inner ⟨q, hq⟩ v w)
              (Ici 0) t -
            derivWithin (fun s => (co.gInf s).inner q v w) (Ici 0) t| < ε := by
  have hlim (t : ℝ) (ht : t ∈ Icc 0 θ) :
      HasDerivWithinAt (fun s => (co.gInf s).inner q v w)
        (-2 * ricciTensor (co.gInf t) q v w) (Ici 0) t := by
    rcases eq_or_lt_of_le ht.1 with heq | hpos
    · subst t
      exact DifferentialGeometry.Geometry.Metric.Family.hasDerivWithinAt_metric_inner_right_of_chartGram_of_hasDerivAt_Ioo hτ co.gInf hgram hpde q v w
    · exact (hpde t ⟨hpos, ht.2.trans_lt hθτ⟩ q v w).hasDerivWithinAt
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := standard_closed_source_ricci_converges Φ hsrc hinit bf co q v w
    (ε / 2) (by positivity)
  refine ⟨k₀, ?_⟩
  intro k hk
  obtain ⟨hq, hRic⟩ := hk₀ k hk
  refine ⟨hq, ?_⟩
  intro t ht
  have htτ : t ∈ Icc 0 τ := ⟨ht.1, ht.2.trans hθτ.le⟩
  have hdsrc := standard_closed_source_right_equation Φ (co.φ k) t htτ ⟨q, hq⟩ v w
  have hdlim := hlim t ht
  have herr := hRic t htτ
  refine ⟨hdsrc, hdlim, herr.trans (by linarith), ?_⟩
  rw [hdsrc.derivWithin (uniqueDiffOn_Ici 0 t ht.1),
    hdlim.derivWithin (uniqueDiffOn_Ici 0 t ht.1), ← mul_sub, abs_mul]
  have htwo : |(-2 : ℝ)| = 2 := by norm_num
  rw [htwo]
  linarith

end Maps
end DifferentialGeometry.RicciFlow

end
end

@[expose] public section

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.E3 := EuclideanSpace ℝ (Fin 3)

section Maps

variable {τ : ℝ} {hτ : 0 < τ} {hlt : ENNReal.ofReal τ < uniformStandardLifetime}
  {S : ℕ → StandardSolution} {x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.E3}
  {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3)} {φ : ℕ → ℕ}
  (Φ : PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x) P φ)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.instTopologicalSpaceMEuclideanSpaceRealFinOfNatNat : TopologicalSpace P.M := P.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.instChartedSpaceE3MEuclideanSpaceRealFinOfNatNat : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.E3 P.M := P.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.instT2SpaceMEuclideanSpaceRealFinOfNatNat : T2Space P.M := P.t2
local instance instIsManifoldStandardClosedLimitRicciLipschitz : IsManifold (𝓡 3) ∞ P.M := P.smooth
private local instance : SigmaCompactSpace P.M := P.sigmaCompact

variable (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.instTopologicalSpaceSourceDomainEuclideanSpaceRealFinOfNatNat (j : ℕ) : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
local instance instChartedSpaceStandardClosedLimitRicciLipschitz (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.E3 (SourceDomain Φ j) := sourceDomCharted Φ j
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.StandardClosedLimitRicciLipschitz.instT2SpaceSourceDomainEuclideanSpaceRealFinOfNatNat (j : ℕ) : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
local instance instIsManifoldSourceDomainStandardClosedLimitRicciLipschitz (j : ℕ) : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (SourceDomain Φ j) :=
  sourceDomSigmaOf Φ j (standardClosedPointedMaps_sourceSigma Φ j)

theorem standard_closed_source_limit_ricci_lipschitz
    (hinit : ∀ j, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j 0 = DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ) (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ P.metric bf hsrc 0 τ) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ j : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
        ∀ (q : SourceDomain Φ j) (v w : TangentSpace (𝓡 3) q),
          |ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j s) q v w -
              ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) q v w| ≤
            L * Real.sqrt (P.metric.inner q.val v v) *
              Real.sqrt (P.metric.inner q.val w w) * |s - t|) ∧
      (∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
        ∀ (q : P.M) (v w : TangentSpace (𝓡 3) q),
          |ricciTensor (co.gInf s) q v w - ricciTensor (co.gInf t) q v w| ≤
            L * Real.sqrt (P.metric.inner q v v) *
              Real.sqrt (P.metric.inner q w w) * |s - t|) := by
  obtain ⟨L, hL, hfamily⟩ := standard_closed_source_ricci_lipschitz τ hτ hlt
  have hsource := hfamily S x P φ Φ hsrc hinit
  refine ⟨L, hL, hsource, ?_⟩
  intro s hs t ht q v w
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k, hk⟩ := standard_closed_source_ricci_converges Φ hsrc hinit bf co q v w
    (ε / 2) (by positivity)
  obtain ⟨hq, herror⟩ := hk k le_rfl
  let us : ℝ := ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) s) ⟨q, hq⟩ v w
  let ut : ℝ := ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) t) ⟨q, hq⟩ v w
  let vs : ℝ := ricciTensor (co.gInf s) q v w
  let vt : ℝ := ricciTensor (co.gInf t) q v w
  have hsClose : |us - vs| < ε / 2 := herror s hs
  have htClose : |ut - vt| < ε / 2 := herror t ht
  have hsClose' : |vs - us| < ε / 2 := by
    rw [abs_sub_comm]
    exact hsClose
  have hLip : |us - ut| ≤ L * Real.sqrt (P.metric.inner q v v) *
      Real.sqrt (P.metric.inner q w w) * |s - t| :=
    hsource (co.φ k) s hs t ht ⟨q, hq⟩ v w
  have htri₁ := abs_sub_le vs us vt
  have htri₂ := abs_sub_le us ut vt
  change |vs - vt| ≤ L * Real.sqrt (P.metric.inner q v v) *
    Real.sqrt (P.metric.inner q w w) * |s - t| + ε
  linarith

end Maps
end DifferentialGeometry.RicciFlow

end
end


noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.E3 := EuclideanSpace ℝ (Fin 3)

section Maps

variable {τ : ℝ} {hτ : 0 < τ} {hlt : ENNReal.ofReal τ < uniformStandardLifetime}
  {S : ℕ → StandardSolution} {x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.E3}
  {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3)} {φ : ℕ → ℕ}
  (Φ : PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x) P φ)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.instTopologicalSpaceMEuclideanSpaceRealFinOfNatNat : TopologicalSpace P.M := P.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.instChartedSpaceE3MEuclideanSpaceRealFinOfNatNat : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.E3 P.M := P.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.instT2SpaceMEuclideanSpaceRealFinOfNatNat : T2Space P.M := P.t2
local instance instIsManifoldStandardCompactFirstTimeJet : IsManifold (𝓡 3) ∞ P.M := P.smooth
private local instance : SigmaCompactSpace P.M := P.sigmaCompact
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.instIsManifoldRealEuclideanSpaceFinOfNatNatModelWithCornersSelfWithTopENatM : IsManifold (𝓡 3) 1 P.M :=
  IsManifold.of_le (I := 𝓡 3) (M := P.M) (n := ∞) (by decide)

variable (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.instTopologicalSpaceSourceDomainEuclideanSpaceRealFinOfNatNat (j : ℕ) : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.E3 (SourceDomain Φ j) := sourceDomCharted Φ j
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.instT2SpaceSourceDomainEuclideanSpaceRealFinOfNatNat (j : ℕ) : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
local instance instIsManifoldSourceDomainStandardCompactFirstTimeJet (j : ℕ) : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (SourceDomain Φ j) :=
  sourceDomSigmaOf Φ j (standardClosedPointedMaps_sourceSigma Φ j)
private local instance (j : ℕ) : TopologicalSpace (TargetDomain Φ j) := targetDomTop Φ j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.E3 (TargetDomain Φ j) := targetDomCharted Φ j
private local instance (j : ℕ) : T2Space (TargetDomain Φ j) := targetDomT2 Φ j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (TargetDomain Φ j) := targetDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (TargetDomain Φ j) :=
  targetDomSigmaOf Φ j (standardClosedPointedMaps_targetSigma Φ j)

private theorem source_right_equation
    (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (q : SourceDomain Φ j) (v w : TangentSpace (𝓡 3) q) :
    HasDerivWithinAt (fun s => (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j s).inner q v w)
      (-2 * ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) q v w) (Ici 0) t := by
  have htime : t ∈ (S (φ j)).val.domain :=
    (Icc_subset_lifetimeInterval_iff (S (φ j)).val.lifetime
      (S (φ j)).val.lifetime_pos τ hτ.le).mpr
        (hlt.trans_le (uniformStandardLifetime_le_lifetime (S (φ j)))) ht
  change HasDerivWithinAt
    (fun s => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (((S (φ j)).val.metric s).restrictOpen (targetOpen Φ j))
      (sourceTargetDiff Φ j)).inner q v w)
    (-2 * ricciTensor (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (((S (φ j)).val.metric t).restrictOpen (targetOpen Φ j))
      (sourceTargetDiff Φ j)) q v w) (Ici 0) t
  simp_rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback,
    DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
    SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]
  exact (S (φ j)).val.equation t htime _ _ _

private theorem value_error_of_canonical_sup
    (j : ℕ) (K : Set P.M) (hK : IsCompact K) (hKsrc : K ⊆ Φ.source j)
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) P.M) (t η : ℝ) (hη : 0 ≤ η)
    (herr : (SourceDomainMetricData.ofRestrictPullback
      (Φ := Φ) (k := j) (hsrc j) (fun _ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j) g).derivNormSupOn
        (I := 𝓡 3) K 0 t < η)
    (q : P.M) (hq : q ∈ K) (v w : TangentSpace (𝓡 3) q)
    (hv : P.metric.inner q v v ≤ 1) (hw : P.metric.inner q w w ≤ 1) :
    |(DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t).inner ⟨q, hKsrc hq⟩ v w - (g t).inner q v w| ≤ η := by
  let qs : SourceDomain Φ j := ⟨q, hKsrc hq⟩
  have hcompact : IsCompact (sourceCompactSet Φ j K) :=
    sourceCompactSet_isCompact Φ j hK hKsrc
  have hqs : qs ∈ sourceCompactSet Φ j K := hq
  have hs : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (sourceCompactSet Φ j K) 0
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ (g t) j)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j) < η := by
    exact herr
  have hn := (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hcompact (le_refl 0)
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ (g t) j)
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j) hqs).trans_lt hs
  have hpair := DifferentialGeometry.Geometry.Metric.Convergence.metricDifference_abs_le (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t)
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ (g t) j) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j) qs v w
  have hres : (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ (g t) j).inner qs v w = (g t).inner q v w := rfl
  rw [hres] at hpair
  have hsv : Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs v v) ≤ 1 := by
    change Real.sqrt (P.metric.inner q v v) ≤ 1
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv
  have hsw : Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs w w) ≤ 1 := by
    change Real.sqrt (P.metric.inner q w w) ≤ 1
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hw
  have hfactor : Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs v v) *
      Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs w w) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hsv hsw (Real.sqrt_nonneg _) zero_le_one
  calc |(DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t).inner ⟨q, hKsrc hq⟩ v w - (g t).inner q v w|
      ≤ DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm 0 (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ (g t) j)
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j) qs *
            Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs v v) *
              Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs w w) := hpair
    _ ≤ η * Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs v v) *
        Real.sqrt ((DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j).inner qs w w) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ η * 1 := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hfactor hη
    _ = η := by ring

theorem standard_closed_source_first_time_jet_converges_on_compacts
    (hinit : ∀ j, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j 0 = DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ) (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ P.metric bf hsrc 0 τ)
    (hgram : ∀ (q : P.M) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × P.M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (co.gInf p.1) q p.2 i j)
        (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCompactFirstTimeJet.E3 (TangentSpace (𝓡 3)) q).baseSet))
    (hpde : ∀ t ∈ Ioo 0 τ, ∀ (q : P.M) (v w : TangentSpace (𝓡 3) q),
      HasDerivAt (fun s => (co.gInf s).inner q v w)
        (-2 * ricciTensor (co.gInf t) q v w) t)
    (θ : ℝ) (hθτ : θ < τ) (K : Set P.M) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ hKsrc : K ⊆ Φ.source (co.φ k),
        ∀ (q : P.M) (hq : q ∈ K) (v w : TangentSpace (𝓡 3) q),
          P.metric.inner q v v ≤ 1 → P.metric.inner q w w ≤ 1 →
          ∀ t ∈ Icc 0 θ,
            HasDerivWithinAt
              (fun s => (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) s).inner ⟨q, hKsrc hq⟩ v w)
              (-2 * ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) t) ⟨q, hKsrc hq⟩ v w)
              (Ici 0) t ∧
            HasDerivWithinAt (fun s => (co.gInf s).inner q v w)
              (-2 * ricciTensor (co.gInf t) q v w) (Ici 0) t ∧
            |derivWithin
                (fun s => (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) s).inner ⟨q, hKsrc hq⟩ v w)
                (Ici 0) t -
              derivWithin (fun s => (co.gInf s).inner q v w) (Ici 0) t| < ε := by
  obtain ⟨L, hL, hsource, hlimit⟩ :=
    standard_closed_source_limit_ricci_lipschitz Φ hsrc hinit bf co
  let M : ℝ := 2 * L
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hL
  intro ε hε
  let h : ℝ := min ((τ - θ) / 2) (ε / (8 * (M + 1)))
  have hden : 0 < 8 * (M + 1) := by positivity
  have hh : 0 < h := lt_min (by positivity) (div_pos hε hden)
  have hmargin : h ≤ (τ - θ) / 2 := min_le_left _ _
  have hsmall : h ≤ ε / (8 * (M + 1)) := min_le_right _ _
  have hMh : 2 * M * h ≤ ε / 4 := by
    have hm := (le_div_iff₀ hden).mp hsmall
    nlinarith
  let η : ℝ := ε * h / 8
  have hη : 0 < η := by positivity
  obtain ⟨kc, hkc⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.restrictPullback_derivNormSupOn_tendsto_zero Φ P.metric bf hsrc
    0 τ co co.gInf (fun _ _ => rfl) K hK 0 η hη
  obtain ⟨kg, hkg⟩ := bf.grow_cover K hK
  refine ⟨max kc kg, ?_⟩
  intro k hk
  have hkconv : kc ≤ k := (le_max_left kc kg).trans hk
  have hKgrow : K ⊆ bf.grow (co.φ k) :=
    hkg (co.φ k) (((le_max_right kc kg).trans hk).trans (co.strictMono.id_le k))
  have hKsrc : K ⊆ Φ.source (co.φ k) := hKgrow.trans (bf.grow_subset (co.φ k))
  refine ⟨hKsrc, ?_⟩
  intro q hq v w hv hw
  let qs : SourceDomain Φ (co.φ k) := ⟨q, hKsrc hq⟩
  let f : ℝ → ℝ := fun r => (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) r).inner qs v w
  let f' : ℝ → ℝ := fun r => -2 * ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) r) qs v w
  let g : ℝ → ℝ := fun r => (co.gInf r).inner q v w
  let g' : ℝ → ℝ := fun r => -2 * ricciTensor (co.gInf r) q v w
  have hfdAll (r : ℝ) (hr : r ∈ Icc 0 τ) : HasDerivWithinAt f (f' r) (Ici 0) r :=
    source_right_equation Φ (co.φ k) r hr qs v w
  have hfc : ContinuousOn f (Icc 0 τ) := fun r hr =>
    (hfdAll r hr).continuousWithinAt.mono Icc_subset_Ici_self
  have hfd : ∀ r ∈ Ico 0 τ, HasDerivWithinAt f (f' r) (Ici 0) r :=
    fun r hr => hfdAll r ⟨hr.1, hr.2.le⟩
  have hgc : ContinuousOn g (Icc 0 τ) := by
    exact (tensor0SEvalCLM (I := 𝓡 3) (vec2 v w)).continuous.comp_continuousOn
      (Geometry.Metric.metricCovDeriv_contDiffOn_time co.gInf (Icc 0 τ) hgram P.metric 0 q).continuousOn
  have hgd (r : ℝ) (hr : r ∈ Ico 0 τ) : HasDerivWithinAt g (g' r) (Ici 0) r := by
    rcases eq_or_lt_of_le hr.1 with heq | hpos
    · subst r
      exact DifferentialGeometry.Geometry.Metric.Family.hasDerivWithinAt_metric_inner_right_of_chartGram_of_hasDerivAt_Ioo hτ co.gInf hgram hpde q v w
    · exact (hpde r ⟨hpos, hr.2⟩ q v w).hasDerivWithinAt
  have hsv : Real.sqrt (P.metric.inner q v v) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv
  have hsw : Real.sqrt (P.metric.inner q w w) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hw
  have hprod : Real.sqrt (P.metric.inner q v v) * Real.sqrt (P.metric.inner q w w) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hsv hsw (Real.sqrt_nonneg _) zero_le_one
  have hunit (d : ℝ) (hd : 0 ≤ d) :
      L * Real.sqrt (P.metric.inner q v v) * Real.sqrt (P.metric.inner q w w) * d ≤ L * d := by
    have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hL) hd
    simpa only [mul_one, mul_assoc] using hz
  have hfl (s : ℝ) (hs : s ∈ Icc 0 τ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      |f' s - f' t| ≤ M * |s - t| := by
    have hr := (hsource (co.φ k) s hs t ht qs v w).trans (hunit |s - t| (abs_nonneg _))
    have hh2 := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    change |-2 * ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) s) qs v w -
      (-2 * ricciTensor (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ (co.φ k) t) qs v w)| ≤ _
    rw [← mul_sub, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    simpa only [M, mul_assoc] using hh2
  have hgl (s : ℝ) (hs : s ∈ Icc 0 τ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      |g' s - g' t| ≤ M * |s - t| := by
    have hr := (hlimit s hs t ht q v w).trans (hunit |s - t| (abs_nonneg _))
    have hh2 := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    change |-2 * ricciTensor (co.gInf s) q v w - (-2 * ricciTensor (co.gInf t) q v w)| ≤ _
    rw [← mul_sub, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    simpa only [M, mul_assoc] using hh2
  have hval (r : ℝ) (hr : r ∈ Icc 0 τ) : |f r - g r| ≤ η :=
    value_error_of_canonical_sup Φ hsrc (co.φ k) K hK hKsrc co.gInf r η hη.le
      (hkc k hkconv r hr) q hq v w hv hw
  intro t ht
  have hforward : t + h ≤ τ := by linarith [ht.2]
  have herr := DifferentialGeometry.Analysis.right_derivative_error_le_of_value_error
    f f' g g' τ M η hM hfc hgc hfd hgd hfl hgl hval t h ht.1 hh hforward
  have hcancel : 2 * η / h = ε / 4 := by
    calc 2 * η / h = ((ε / 4) * h) / h := by dsimp only [η]; ring
      _ = ε / 4 := mul_div_cancel_right₀ _ hh.ne'
  rw [hcancel] at herr
  have hstrict : |f' t - g' t| < ε := herr.trans_lt (by linarith)
  have hdsrc := hfdAll t ⟨ht.1, ht.2.trans hθτ.le⟩
  have hdlim := hgd t ⟨ht.1, ht.2.trans_lt hθτ⟩
  refine ⟨hdsrc, hdlim, ?_⟩
  rw [hdsrc.derivWithin (uniqueDiffOn_Ici 0 t ht.1),
    hdlim.derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
  exact hstrict

end Maps
end DifferentialGeometry.RicciFlow

end
