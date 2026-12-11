module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.FixedDomain
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalTerminalConvergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricPinchingLimit
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

noncomputable section
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_nonnegative_solution_subsequence_of_pointed_terminal_pullback
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (V : TopologicalSpace.Opens P.M) (hsource : ∀ n, (V : Set P.M) ⊆ (F.partialDiffeomorph n).source)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V))
    (hS : ∀ n, IsSolutionOn (S n) D)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ico a b ⊆ D.regular)
    (hterminal : ∀ n (x : V) (v w : TangentSpace I x),
      ((S n).metric b).inner x v w = (X.obj (f n)).metric.inner (F.partialDiffeomorph n x)
        (mfderiv I I (F.partialDiffeomorph n) x v) (mfderiv I I (F.partialDiffeomorph n) x w))
    (hcurv : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) x ≤ B)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ t ∈ Icc a b, ∀ᶠ n in atTop, ∀ x : V,
      curvatureOperatorLowerBoundAt ((S n).metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n).metric t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((S n).metric t) x))) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric I V,
      g b = P.metric.restrictOpen V ∧
      IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
      (∀ t ∈ Icc a b, ∀ x : V, metricAlgebraicCurvatureTensorAt (g t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I)) ∧
      ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K m ((S (rho n)).metric t) (g t)
            (P.metric.restrictOpen V) < epsilon := by
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  have hterm : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun n => (S n).metric b)
      (P.metric.restrictOpen V) (P.metric.restrictOpen V) := by
    apply Convergence.metricCInfConvergenceOnCompacts_of_pointed_pullback F C hcanonical V 0
      (fun n => by simpa only [Nat.add_zero] using hsource n)
    intro n x v w
    simpa only [Nat.add_zero] using hterminal n x v w
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
    have heq (h k : SmoothRiemannianMetric I V) : h = k := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      let _ : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
      have hv : v = 0 := Subsingleton.elim _ _
      rw [hv, map_zero, map_zero]
    let R := P.metric.restrictOpen V
    have hconv : ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K m ((S n).metric t) R R < epsilon := by
      intro K _ m epsilon hepsilon
      refine ⟨0, fun n _ t _ => ?_⟩
      rw [heq ((S n).metric t) R, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNormSupOn_self]
      exact hepsilon
    refine ⟨id, strictMono_id, fun _ => R, rfl, ?_, ?_, hconv⟩
    · exact (isSolutionOn_timeRestrict (hS 0) hslab (Ioo_subset_Ico_self.trans hreg)).congr_metric
        (fun t _ => heq ((S 0).metric t) R)
    · intro t ht
      exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_reference
        (fun n => (S n).metric t) R R
        (fun K hK m epsilon hepsilon =>
          let ⟨N, hN⟩ := hconv K hK m epsilon hepsilon
          ⟨N, fun n hn => hN n hn t ht⟩) hPhi Q hQ (hpinching t ht)
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  obtain ⟨rho, hrho, g, hgb, hsol, hconv⟩ :=
    exists_solution_subsequence_on_closed_interval_of_terminal_convergence
      S hS (P.metric.restrictOpen V) hab hslab hreg hterm hcurv
  refine ⟨rho, hrho, g, hgb, hsol, ?_, hconv⟩
  intro t ht
  have hslice : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun n => (S (rho n)).metric t)
      (g t) (P.metric.restrictOpen V) := by
    intro K hK m epsilon hepsilon
    obtain ⟨N, hN⟩ := hconv K hK m epsilon hepsilon
    exact ⟨N, fun n hn => hN n hn t ht⟩
  exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_reference
    (fun n => (S (rho n)).metric t) (g t) (P.metric.restrictOpen V) hslice hPhi
    (fun n => Q (rho n)) (hQ.comp hrho.tendsto_atTop)
    (hrho.tendsto_atTop.eventually (hpinching t ht))

theorem exists_nonnegative_local_flow_subsequence_of_pointed_terminal_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := (X.obj (f n)).M))
    (hS : ∀ n, IsSolutionOn (S n) D)
    (V : TopologicalSpace.Opens P.M) (hsource : ∀ n, (V : Set P.M) ⊆ (F.partialDiffeomorph n).source)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ico a b ⊆ D.regular)
    (hterminal : ∀ n, (S n).metric b = (X.obj (f n)).metric)
    (hcurv : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) (F.partialDiffeomorph n x) ≤ B)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ t ∈ Icc a b, ∀ᶠ n in atTop, ∀ x : V,
      curvatureOperatorLowerBoundAt ((S n).metric t) (F.partialDiffeomorph n x)
        (metricAlgebraicCurvatureTensorAt ((S n).metric t) (F.partialDiffeomorph n x))
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi
          (metricScalarAt ((S n).metric t) (F.partialDiffeomorph n x)))) :
    ∃ L : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V),
      (∀ n, IsSolutionOn (L n) D) ∧
      (∀ n t (x : V) (v w : TangentSpace I x),
        ((L n).metric t).inner x v w = ((S n).metric t).inner (F.partialDiffeomorph n x)
          (mfderiv I I (F.partialDiffeomorph n) x v) (mfderiv I I (F.partialDiffeomorph n) x w)) ∧
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun n => (L n).metric b)
        (P.metric.restrictOpen V) (P.metric.restrictOpen V) ∧
      ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric I V,
        g b = P.metric.restrictOpen V ∧
        IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
        (∀ t ∈ Icc a b, ∀ x : V, metricAlgebraicCurvatureTensorAt (g t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I)) ∧
        ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
          ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K m ((L (rho n)).metric t) (g t)
              (P.metric.restrictOpen V) < epsilon := by
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  choose L hL hmetric using fun n => Compactness.Solutions.exists_local_solution_of_partialDiffeomorph
    (S n) (hS n) (F.partialDiffeomorph n) V (hsource n)
  have hterm : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun n => (L n).metric b)
      (P.metric.restrictOpen V) (P.metric.restrictOpen V) := by
    apply Convergence.metricCInfConvergenceOnCompacts_of_pointed_pullback F C hcanonical V 0
      (fun n => by simpa only [Nat.add_zero] using hsource n)
    intro n x v w
    simpa only [Nat.add_zero, hterminal] using hmetric n b x v w
  have hcurvL : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((L n).metric t) x ≤ B := by
    intro K hK m
    obtain ⟨B, hB, hb⟩ := hcurv K hK m
    refine ⟨B, hB, hb.mono fun n hn t ht x hx => ?_⟩
    rw [CurvatureOperator.Derivatives.curvDerivNorm_eq_of_partialDiffeomorph_restriction (F.partialDiffeomorph n) V
      (hsource n) ((L n).metric t) ((S n).metric t) (hmetric n t)]
    exact hn t ht x hx
  have hpinchL : ∀ t ∈ Icc a b, ∀ᶠ n in atTop, ∀ x : V,
      curvatureOperatorLowerBoundAt ((L n).metric t) x
        (metricAlgebraicCurvatureTensorAt ((L n).metric t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((L n).metric t) x)) := by
    intro t ht
    filter_upwards [hpinching t ht] with n hn
    intro x
    have hscalar := Naturality.Pullback.metricScalarAt_eq_of_partialDiffeomorph_restriction
      (F.partialDiffeomorph n) V (hsource n)
      ((L n).metric t) ((S n).metric t) (hmetric n t) x
    rw [hscalar]
    exact Naturality.Pullback.curvatureOperatorLowerBoundAt_of_partialDiffeomorph_restriction
      (F.partialDiffeomorph n) V (hsource n)
      ((L n).metric t) ((S n).metric t) (hmetric n t) x _ (hn x)
  obtain ⟨rho, hrho, g, hgb, hsol, hnonneg, hconv⟩ :=
    exists_nonnegative_solution_subsequence_of_pointed_terminal_pullback F C hcanonical V hsource
      L hL hab hslab hreg (fun n x v w => by simpa only [hterminal] using hmetric n b x v w)
      hcurvL hPhi Q hQ hpinchL
  exact ⟨L, hL, hmetric, hterm, rho, hrho, g, hgb, hsol, hnonneg, hconv⟩

end DifferentialGeometry.RicciFlow
