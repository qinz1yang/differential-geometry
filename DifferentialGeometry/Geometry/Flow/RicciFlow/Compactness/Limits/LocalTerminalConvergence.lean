module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FixedDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.TerminalConvergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.CompatibleChainLimits
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set Filter
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem exists_solution_subsequence_on_closed_interval_of_terminal_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i, IsSolutionOn (S i) D) (R : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ico a b ⊆ D.regular)
    (hterminal : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric b) R R)
    (hcurv : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        curvDerivNorm q ((S i).metric t) x ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric I M,
      g b = R ∧
      IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
      ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S (rho i)).metric t) (g t) R < epsilon := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  by_cases hM : Nonempty M
  swap
  · let _ : IsEmpty M := not_nonempty_iff.mp hM
    have heq (t : ℝ) : (S 0).metric t = R := by
      apply SmoothRiemannianMetric.ext_inner
      intro x
      exact isEmptyElim x
    refine ⟨id, strictMono_id, fun _ => R, rfl, ?_, ?_⟩
    · exact (isSolutionOn_timeRestrict (hS 0) hslab
        (Ioo_subset_Ico_self.trans hreg)).congr_metric (fun t _ => heq t)
    · intro K _ p epsilon hepsilon
      refine ⟨0, fun n _ t _ => ?_⟩
      have hsame : (S n).metric t = R := by
        apply SmoothRiemannianMetric.ext_inner
        intro x
        exact isEmptyElim x
      change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n).metric t) R R < epsilon
      rw [hsame, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNormSupOn_self]
      exact hepsilon
  let _ : Nonempty M := hM
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := fun i => (S i).pullback Φ.symm
  have hU : ∀ i, IsSolutionOn (U i) D := fun i => (hS i).pullback (S i) Φ.symm
  let R' : SmoothRiemannianMetric J M := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross R Φ.symm
  have hterminal' : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (U i).metric b) R' R' :=
    Geometry.Metric.Convergence.metricCInfConvOnCompacts_pullbackCross
      (fun i => (S i).metric b) R R Φ.symm hterminal
  have hcurv' : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        curvDerivNorm q ((U i).metric t) x ≤ C := by
    intro K hK q
    obtain ⟨C, hC, hb⟩ := hcurv (Φ.symm '' K) (hK.image Φ.symm.continuous) q
    refine ⟨C, hC, hb.mono fun i hi t ht x hx => ?_⟩
    change curvDerivNorm q (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((S i).metric t) Φ.symm) x ≤ C
    rw [DifferentialGeometry.Geometry.Curvature.curvatureDerivativeNorm_pullbackMetricCross]
    exact hi t ht (Φ.symm x) (mem_image_of_mem _ hx)
  obtain ⟨rho, hrho, g, hgb, hconv⟩ :=
    exists_metric_subsequence_on_closed_interval_of_terminal_convergence
      U hU R' hab hslab hreg hterminal' hcurv'
  let P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := J) := {
    M := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := Classical.choice hM
    metric := R' }
  have hgsol : IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) := by
    apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.isSolutionOn_of_fixed_domain_metric_convergence P U hU hab hslab
      (Ioo_subset_Ico_self.trans hreg) rho hrho g hconv
    intro K hK p
    exact Eventually.of_forall fun n => by
      obtain ⟨C, _, hC⟩ := exists_metric_time_lipschitz_constant_on_compact_of_solution
        (U n) (hU n) hab hslab hreg R' hK p
      exact ⟨C, fun s hs t ht q hq x hx => hC q hq s hs t ht x hx⟩
  have hcancel (h : SmoothRiemannianMetric I M) :
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Φ.symm) Φ = h := by
    exact SmoothRiemannianMetric.pullback_transContinuousLinearEquiv h e
  refine ⟨rho, hrho, fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) Φ, ?_, ?_, ?_⟩
  · change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g b) Φ = R
    rw [hgb]
    exact hcancel R
  · exact hgsol.pullback _ Φ
  · intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := hconv (Φ '' K) (hK.image Φ.continuous) p epsilon hepsilon
    refine ⟨N, fun i hi t ht => ?_⟩
    have hpull := Geometry.Metric.Convergence.metricDerivNormSupOn_pullbackCross_image
      K p ((U (rho i)).metric t) (g t) R' Φ
    change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((S (rho i)).metric t) Φ.symm) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross R Φ.symm) Φ) = _ at hpull
    rw [hcancel, hcancel] at hpull
    rw [hpull]
    exact hN i hi t ht

end DifferentialGeometry.RicciFlow

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

universe u uQ uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Q : Type uQ} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [SigmaCompactSpace Q]

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_local_flow_subsequence_of_terminal_metric_convergence
    (X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} I) {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := (X.obj n).M))
    (hS : ∀ n, IsSolutionOn (S n) D)
    (V : TopologicalSpace.Opens Q)
    (Phi : ∀ n : ℕ, PartialDiffeomorph I I Q (X.obj n).M ∞)
    (hsource : ∀ n, (V : Set Q) ⊆ (Phi n).source)
    (T : ℕ → SmoothRiemannianMetric I V) (R : SmoothRiemannianMetric I V)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hregular : Ico a b ⊆ D.regular)
    (hterminalMetric : ∀ n (x : V) (v w : TangentSpace I x),
      (T n).inner x v w = ((S n).metric b).inner (Phi n x)
        (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hterminal : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts T R R)
    (hcurv : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        curvDerivNorm m ((S n).metric t) (Phi n x) ≤ C) :
    ∃ L : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V),
      (∀ n, IsSolutionOn (L n) D) ∧
      (∀ n t (x : V) (v w : TangentSpace I x),
        ((L n).metric t).inner x v w = ((S n).metric t).inner (Phi n x)
          (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w)) ∧
      (∀ n, (L n).metric b = T n) ∧
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun n => (L n).metric b) R R ∧
      (∀ n m t (x : V), curvDerivNorm m ((L n).metric t) x =
        curvDerivNorm m ((S n).metric t) (Phi n x)) ∧
      ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric I V,
        g b = R ∧
        IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
        ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
          ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K m ((L (rho n)).metric t) (g t) R < epsilon := by
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  choose L hL hmetric using fun n =>
    Compactness.Solutions.exists_local_solution_of_partialDiffeomorph
      (S n) (hS n) (Phi n) V (hsource n)
  have hT (n : ℕ) : (L n).metric b = T n :=
    SmoothRiemannianMetric.ext_inner fun x v w =>
      (hmetric n b x v w).trans (hterminalMetric n x v w).symm
  have hterminalL : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun n => (L n).metric b) R R := by
    simpa only [hT] using hterminal
  have hjets (n m : ℕ) (t : ℝ) (x : V) :
      curvDerivNorm m ((L n).metric t) x =
        curvDerivNorm m ((S n).metric t) (Phi n x) :=
    curvDerivNorm_eq_of_partialDiffeomorph_restriction (Phi n) V (hsource n)
      ((L n).metric t) ((S n).metric t) (hmetric n t) m x
  have hcurvL : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        curvDerivNorm m ((L n).metric t) x ≤ C := by
    intro K hK m
    obtain ⟨C, hC, hb⟩ := hcurv K hK m
    refine ⟨C, hC, hb.mono fun n hn t ht x hx => ?_⟩
    rw [hjets]
    exact hn t ht x hx
  obtain ⟨rho, hrho, g, hgb, hsol, hg⟩ :=
    exists_solution_subsequence_on_closed_interval_of_terminal_convergence
      L hL R hab hslab hregular hterminalL hcurvL
  exact ⟨L, hL, hmetric, hT, hterminalL, hjets, rho, hrho, g, hgb, hsol, hg⟩

end DifferentialGeometry.RicciFlow
