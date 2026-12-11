module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalFromJets
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactnessSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedFlowSlices
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactnessStaircase
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.InjectivityRadius
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance flowJetsTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
private local instance flowJetsCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
private local instance flowJetsSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance flowJetsC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance flowJetsC2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 2 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance flowJetsT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance flowJetsSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance flowJetsTangentT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle

private theorem exists_eventually_curvDerivNorm_le_of_local_curvature_bound
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v) :
    ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            CurvatureOperator.Derivatives.curvDerivNorm (I := I) p ((X.term i).S.metric 0) x ≤ C := by
  intro A hA p
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨c, hcpos, hc⟩ := hlower 1 one_pos
  obtain ⟨K₀, hK₀, hK⟩ := hlocal (3 * A) (by linarith) 1 one_pos
  refine ⟨shiLocalUniformBound (Module.finrank ℝ E) p (max K₀ 1)
      (2 * A * Real.sqrt (c * max K₀ 1)) * max K₀ 1, ?_, ?_⟩
  · exact mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _)
      (le_trans zero_le_one (le_max_right _ _))
  · filter_upwards [hK, hc] with i hKi hci
    intro x hx
    let K : ℝ := max K₀ 1
    let ρ : ℝ := 2 * A * Real.sqrt c
    let R : ℝ := ρ * Real.sqrt K
    have hK1 : (1 : ℝ) ≤ K := le_max_right _ _
    have hKpos : 0 < K := lt_of_lt_of_le one_pos hK1
    have hRpos : 0 < R := by
      have hρ : 0 < ρ := by dsimp only [ρ]; positivity
      exact mul_pos hρ (Real.sqrt_pos.mpr hKpos)
    have hRK : R / Real.sqrt K = ρ := by
      dsimp only [R]
      rw [mul_div_assoc, div_self (Real.sqrt_pos.mpr hKpos).ne', mul_one]
    have hmem : (-1 : ℝ) ∈ X.D.carrier := by
      simp only [hD, ancientTimeInterval_carrier, Set.mem_Iic]
      norm_num
    have hcarrier : Set.Icc (-1 : ℝ) 0 ⊆ X.D.carrier := by
      intro t ht
      simp only [hD, ancientTimeInterval_carrier, Set.mem_Iic]
      exact ht.2
    have hregular : Set.Ico (-1 : ℝ) 0 ⊆ X.D.regular := by
      intro t ht
      simp only [hD, ancientTimeInterval_regular, Set.mem_Iio]
      exact ht.2
    have hcompleteMinus : RiemannianMetricComplete (I := I)
        ((X.term i).S.metric (-1)) :=
      ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) ((X.term i).atTime (I := I) (-1))
        (hcomplete.complete_on i (-1) hmem)⟩
    have hball : IsCompact {y : (X.term i).M |
        riemannianEDistOf (I := I) ((X.term i).S.metric (-1)) x y ≤
          ENNReal.ofReal (R / Real.sqrt K)} := by
      rw [hRK]
      exact hcompleteMinus.closedEBall_isCompact x ρ
    have hcurv : ∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ y : (X.term i).M,
        riemannianEDistOf (I := I) ((X.term i).S.metric (-1)) x y ≤
          ENNReal.ofReal (R / Real.sqrt K) →
          CurvatureOperator.Derivatives.curvDerivNormSq (I := I) 0 ((X.term i).S.metric t) y ≤ K ^ 2 := by
      intro t ht y hy
      change (X.term i).rmNormSq (I := I) t y ≤ K ^ 2
      rw [hRK] at hy
      have hquad : ∀ z : (X.term i).M, ∀ v : TangentSpace I z,
          c * (((X.term i).S.metric 0).inner z v v) ≤
            ((X.term i).S.metric (-1)).inner z v v :=
        fun z v => hci (-1) ⟨by norm_num, by norm_num⟩ z v
      have hcmp : ENNReal.ofReal (Real.sqrt c) *
          riemannianEDistOf (I := I) ((X.term i).S.metric 0) x y ≤
          riemannianEDistOf (I := I) ((X.term i).S.metric (-1)) x y :=
        le_edistOf_of_quad (I := I) ((X.term i).S.metric 0)
          ((X.term i).S.metric (-1)) hcpos hquad x y
      have hxy : riemannianEDistOf (I := I) ((X.term i).S.metric 0) x y ≤
          ENNReal.ofReal (2 * A) := by
        have hall := hcmp.trans hy
        have hρ : ENNReal.ofReal ρ =
            ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (2 * A) := by
          dsimp only [ρ]
          rw [show 2 * A * Real.sqrt c = Real.sqrt c * (2 * A) by ring,
            ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
        rw [hρ] at hall
        have h0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hcpos))
        have htop : ENNReal.ofReal (Real.sqrt c) ≠ ⊤ := ENNReal.ofReal_ne_top
        exact (ENNReal.mul_le_mul_iff_right h0 htop).mp hall
      have hpy : riemannianEDistOf (I := I) ((X.term i).S.metric 0)
          (X.term i).basepoint y ≤ ENNReal.ofReal (3 * A) := by
        have htri := riemannianEDistOf_triangle (I := I)
          ((X.term i).S.metric 0) (X.term i).basepoint x y
        have hsum : ENNReal.ofReal A + ENNReal.ofReal (2 * A) =
            ENNReal.ofReal (3 * A) := by
          rw [← ENNReal.ofReal_add hA.le (by linarith : (0 : ℝ) ≤ 2 * A)]
          congr 1
          ring
        exact htri.trans ((add_le_add hx hxy).trans_eq hsum)
      have hrm : (X.term i).rmNormSq (I := I) t y ≤ K₀ := hKi t ht y hpy
      have hKle : K₀ ≤ K ^ 2 := by
        have h1 : K₀ ≤ K := le_max_left _ _
        nlinarith [hK1, hK₀, h1]
      exact hrm.trans hKle
    have hcenter : riemannianEDistOf (I := I) ((X.term i).S.metric (-1)) x x ≤
        ENNReal.ofReal (R / (2 * Real.sqrt K)) :=
      (riemannianEDistOf_self (I := I) ((X.term i).S.metric (-1)) x).le.trans bot_le
    have hb := Estimates.Shi.Derivatives.shi_local_curvDerivNorm_terminal_of_solution_jets (X.term i).S
      (X.term i).isSolution hdim (a := -1) (b := 0) (K := K) (R := R)
      (by norm_num) hKpos hRpos hcarrier hregular x hball hcurv p 0
      ⟨by norm_num, le_rfl⟩ x hcenter
    have hconst : 2 * A * Real.sqrt c * Real.sqrt K = 2 * A * Real.sqrt (c * K) := by
      rw [Real.sqrt_mul hcpos.le]
      ring
    simpa only [K, R, ρ, hconst, sub_neg_eq_add, add_zero, zero_add, mul_one,
      Real.sqrt_one, one_pow, div_one] using hb

private theorem exists_eventually_curvDerivNorm_le_of_local_curvature_bound_atZero
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v) :
    ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace ((X.atZero (I := I)).obj i).M :=
          ((X.atZero (I := I)).obj i).topology
        let _ : ChartedSpace H ((X.atZero (I := I)).obj i).M :=
          ((X.atZero (I := I)).obj i).charted
        let _ : IsManifold I ∞ ((X.atZero (I := I)).obj i).M :=
          ((X.atZero (I := I)).obj i).smooth
        let _ : T2Space ((X.atZero (I := I)).obj i).M :=
          ((X.atZero (I := I)).obj i).t2
        let _ : SigmaCompactSpace ((X.atZero (I := I)).obj i).M :=
          ((X.atZero (I := I)).obj i).sigmaCompact
        ∀ x : ((X.atZero (I := I)).obj i).M,
          riemannianEDistOf (I := I) ((X.atZero (I := I)).obj i).metric
              ((X.atZero (I := I)).obj i).basepoint x ≤ ENNReal.ofReal A →
            CurvatureOperator.Derivatives.curvDerivNorm (I := I) p ((X.atZero (I := I)).obj i).metric x ≤ C :=
  exists_eventually_curvDerivNorm_le_of_local_curvature_bound X hD hcomplete hdim
    hlocal hlower

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

structure AncientZeroBallJetBound (X : PointedFlowSeq.{u, uE, uH} (I := I)) : Prop where
  bound : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ i in atTop,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      let _ : ChartedSpace H (X.term i).M := (X.term i).charted
      let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
      let _ : T2Space (X.term i).M := (X.term i).t2
      let _ : SigmaCompactSpace (X.term i).M := (X.term i).sigmaCompact
      ∀ x : (X.term i).M,
        riemannianEDistOf (I := I) ((X.term i).S.metric 0) (X.term i).basepoint x ≤
          ENNReal.ofReal A →
        CurvatureOperator.Derivatives.curvDerivNorm (I := I) p ((X.term i).S.metric 0) x ≤ C

omit [NeZero (Module.finrank ℝ E)] in
theorem ancientZeroBallJetBound_of_local_curvature_bound
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v) :
    AncientZeroBallJetBound (I := I) X :=
  ⟨exists_eventually_curvDerivNorm_le_of_local_curvature_bound_atZero (I := I) X hD
    hcomplete hdim hlocal hlower⟩

private theorem exists_metricCompactLimit_atZero_of_staircaseMetricCompactSeedFrontier
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hzero : AncientZeroBallJetBound (I := I) X)
    (hseed : ∀ Y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I),
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.StaircaseMetricCompactSeedFrontier (I := I) Y) :
    ∃ P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  have h0 : (0 : ℝ) ∈ X.D.carrier := by
    simp only [hD, ancientTimeInterval_carrier, Set.mem_Iic, le_refl]
  exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_local_pointed_metric_compactness_of_staircaseApproximateIsometryFrontier (I := I)
    (X.atZero (I := I)) (hcomplete.at_time h0) (fun i => hconnected i) hinj hzero.bound
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.staircaseApproximateIsometryFrontier_of_metricCompactSeedFrontier hseed)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem eventually_le_edistOf_atZero_of_lower_bound
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v) :
    ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x y : (X.term i).M,
          ENNReal.ofReal (Real.sqrt c) *
              riemannianEDistOf (I := I) ((X.term i).S.metric 0) x y ≤
            riemannianEDistOf (I := I) ((X.term i).S.metric t) x y := by
  intro T hT
  obtain ⟨c, hc, hev⟩ := hlower T hT
  refine ⟨c, hc, hev.mono ?_⟩
  intro i hi _ _ _ t ht x y
  exact le_edistOf_of_quad (I := I) ((X.term i).S.metric 0)
    ((X.term i).S.metric t) hc (hi t ht) x y


structure AncientFlowLimitExtension
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)))
    (phi : ℕ → ℕ) (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi) : Prop where
  atTime_zero : L.atTime (I := I) 0 = P.limit
  slice_complete : ∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)
  slice_convergence : ∀ t ∈ X.D.carrier, ∀ K : Set L.M,
    (let _ : TopologicalSpace L.M := L.topology
     IsCompact K) →
    ∀ p : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I)
        (Phi.atTime (L := L) t) k).derivNormSupOn (I := I) K p < ε

theorem exists_local_ancient_flow_compactness_of_frontier
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hzero : AncientZeroBallJetBound (I := I) X)
    (hseed : ∀ Y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I),
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.StaircaseMetricCompactSeedFrontier (I := I) Y)
    (hext : ∀ P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) →
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) →
      ∃ (phi : ℕ → ℕ) (_ : StrictMono phi)
        (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
        (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi),
        AncientFlowLimitExtension (I := I) X P phi L Phi) :
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) := by
  obtain ⟨P, hdom, _href, hconn⟩ :=
    exists_metricCompactLimit_atZero_of_staircaseMetricCompactSeedFrontier (I := I) X hD hcomplete
      hconnected hinj hzero hseed
  obtain ⟨phi, hphi, L, Phi, he⟩ := hext P hdom hconn
  refine ⟨L, phi, hphi, Phi, ?_, he.slice_complete, fun t ht => ?_⟩
  · exact Eq.subst (motive := fun Q : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I) =>
      let _ : TopologicalSpace Q.M := Q.topology
      ConnectedSpace Q.M) he.atTime_zero.symm hconn
  · exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_metricConvergenceData_canonicalSourceData (I := I)
      (Phi.atTime (L := L) t) (he.slice_convergence t ht)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem ancientFlowLimitExtension_slice_convergence_iff
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) (phi : ℕ → ℕ)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi) :
    (∀ t ∈ X.D.carrier, ∀ K : Set L.M,
      (let _ : TopologicalSpace L.M := L.topology
       IsCompact K) →
      ∀ p : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I)
          (Phi.atTime (L := L) t) k).derivNormSupOn (I := I) K p < ε) ↔
    (∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k) ∧
        (∀ k,
          let D := C.domain k
          let _ : TopologicalSpace
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
          let _ : ChartedSpace H
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
          let _ : IsManifold I ∞
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
          D.referenceMetric = D.limitMetric)) := by
  constructor
  · intro h t ht
    exact (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_metricConvergenceData_canonicalSourceData_iff (I := I)
      (Phi.atTime (L := L) t)).mpr (h t ht)
  · intro h t ht K hK p ε hε
    exact (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_metricConvergenceData_canonicalSourceData_iff (I := I)
      (Phi.atTime (L := L) t)).mp (h t ht) K hK p ε hε

theorem exists_local_ancient_flow_compactness_of_local_curvature_bound_and_frontier
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v)
    (hseed : ∀ Y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I),
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.StaircaseMetricCompactSeedFrontier (I := I) Y)
    (hext : ∀ P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.{u, uE, uH} (I := I) (X.atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) →
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) →
      ∃ (phi : ℕ → ℕ) (_ : StrictMono phi)
        (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
        (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi),
        AncientFlowLimitExtension (I := I) X P phi L Phi) :
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) :=
  exists_local_ancient_flow_compactness_of_frontier (I := I) X hD hcomplete hconnected hinj
    (ancientZeroBallJetBound_of_local_curvature_bound (I := I) X hD hcomplete hdim hlocal hlower)
    hseed hext

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end
