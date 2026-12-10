module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.EventualTerminalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.TimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.TimeSliceConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.EventualBounds
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem exists_eventually_metric_bounds_on_compact_of_terminal_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i, IsSolutionOn (S i) D) (R : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ico a b ⊆ D.regular)
    (hterminal : MetricCInfConvergenceOnCompacts (fun i => (S i).metric b) R R)
    (hequiv : ∀ K : Set M, IsCompact K → ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn K R ((S i).metric t) B)
    (hcurv : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm q ((S i).metric t) x ≤ C)
    (K : Set M) (hK : IsCompact K) (N : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ᶠ i in atTop,
      (∀ q ≤ N, ∀ t ∈ Icc a b, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q ((S i).metric t) R x ≤ C) ∧
      (∀ q ≤ N, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ K,
        metricDerivNorm q ((S i).metric s) ((S i).metric t) R x ≤
          L * |s - t|) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K', hK', hKK', _⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  let U : TopologicalSpace.Opens M := ⟨interior K', isOpen_interior⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  have hUK' : (U : Set M) ⊆ K' := interior_subset
  obtain ⟨B, hB, heq⟩ := hequiv K' hK'
  have heqU : ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn U R ((S i).metric t) B := by
    filter_upwards [heq] with i hi
    exact fun t ht => ⟨hB, fun x hx => (hi t ht).2 x (hUK' hx)⟩
  have hcU : ∀ q ≤ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc a b, ∀ x ∈ U, CurvatureOperator.Derivatives.curvDerivNorm q ((S i).metric t) x ≤ C := by
    intro q _
    obtain ⟨C, hC, hb⟩ := hcurv K' hK' q
    exact ⟨C, hC, hb.mono fun i hi t ht x hx => hi t ht x (hUK' hx)⟩
  have hini : ∀ᶠ i in atTop, ∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q ((S i).metric b) R x ≤ (1 : ℝ) := by
    obtain ⟨n, hn⟩ := hterminal K' hK' N 1 zero_lt_one
    filter_upwards [eventually_ge_atTop n] with i hi
    intro q hq hqN x hx
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hb := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_le_add (r + 1) ((S i).metric b) R R x
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_self_succ, zero_add] at hb
    exact hb.trans ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK' hqN ((S i).metric b) R R
      (hUK' hx)).trans (hn i hi).le)
  have hsol : ∀ᶠ i in atTop, ∃ S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U),
      IsSolutionOn S' D ∧ ∀ t, S'.metric t = ((S i).metric t).restrictOpen U :=
    Eventually.of_forall fun i => ⟨DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (S i) U,
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen (S i) (hS i) U, fun _ => rfl⟩
  obtain ⟨C, L, hC, hL, hb⟩ :=
    exists_eventually_metric_bounds_from_terminal_values_of_local_solutions
      (fun i t => (S i).metric t) R U D hab hslab hreg hsol hB heqU N hcU
      (fun _ => 1) (fun _ => zero_le_one) hini
  exact ⟨C, L, hC, hL, hb.mono fun i hi =>
    ⟨fun q hq t ht x hx => hi.1 q hq t ht x (hKK' hx),
      fun q hq s hs t ht x hx => hi.2 q hq s hs t ht x (hKK' hx)⟩⟩

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_eventually_metric_uniform_equivalence_of_terminal_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i, IsSolutionOn (S i) D) (R : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (hterminal : MetricCInfConvergenceOnCompacts (fun i => (S i).metric b) R R)
    (K : Set M) (hK : IsCompact K) {C : ℝ}
    (hcurv : ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      CurvatureOperator.Derivatives.curvDerivNorm 0 ((S i).metric t) x ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn K R ((S i).metric t) B := by
  exact exists_eventually_metric_uniform_equivalence_of_time_slice_convergence
    S hS R hab hslab hreg ⟨hab.le, le_rfl⟩ K hK (hterminal K hK 0) hcurv

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

private theorem exists_metric_subsequence_on_closed_interval_of_terminal_convergence_of_innerProductSpace
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i, IsSolutionOn (S i) D) (R : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ico a b ⊆ D.regular)
    (hterminal : MetricCInfConvergenceOnCompacts (fun i => (S i).metric b) R R)
    (hcurv : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm q ((S i).metric t) x ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric I M,
      g b = R ∧ ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
          metricDerivNormSupOn K p ((S (rho i)).metric t) (g t) R < epsilon := by
  have hequiv : ∀ K : Set M, IsCompact K → ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn K R ((S i).metric t) B := by
    intro K hK
    obtain ⟨C, _hC, hb⟩ := hcurv K hK 0
    exact exists_eventually_metric_uniform_equivalence_of_terminal_convergence S hS R hab
      hslab (Ioo_subset_Ico_self.trans hreg) hterminal K hK hb
  have hbounds := exists_eventually_metric_bounds_on_compact_of_terminal_convergence
    S hS R hab hslab hreg hterminal hequiv hcurv
  obtain ⟨rho, hrho, g, hg⟩ :=
    Window.exists_metric_subsequence_tendsto_uniformly_on_time_interval_of_eventual_pointwise_lower
      hab.le R (fun i t => (S i).metric t)
      (by
        intro i K hK p
        obtain ⟨L, hL, hb⟩ := exists_metric_time_lipschitz_constant_on_compact_of_solution
          (S i) (hS i) hab hslab hreg R hK p
        exact ⟨L, hL, fun s hs t ht q hq x hx => hb q hq s hs t ht x hx⟩)
      (by
        intro K hK p
        obtain ⟨C, L, _hC, hL, hb⟩ := hbounds K hK p
        exact ⟨L, hL, hb.mono fun i hi s hs t ht q hq x hx => hi.2 q hq s hs t ht x hx⟩)
      (by
        intro t ht q K hK
        obtain ⟨C, L, _hC, _hL, hb⟩ := hbounds K hK q
        exact ⟨C, hb.mono fun i hi x hx => hi.1 q le_rfl t ht x hx⟩)
      (by
        intro t ht x
        obtain ⟨B, hB, hb⟩ := hequiv {x} isCompact_singleton
        exact ⟨B⁻¹, inv_pos.mpr (zero_lt_one.trans_le hB),
          hb.mono fun i hi v => ((hi t ht).2 x (mem_singleton x) v).1⟩)
  refine ⟨rho, hrho, g, ?_, hg⟩
  apply metricCInf_unique (fun i => (S (rho i)).metric b) (g b) R R R
  · intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := hg K hK p epsilon hepsilon
    exact ⟨N, fun i hi => hN i hi b ⟨hab.le, le_rfl⟩⟩
  · intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := hterminal K hK p epsilon hepsilon
    exact ⟨N, fun i hi => hN (rho i) (hi.trans (hrho.id_le i))⟩

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem exists_metric_subsequence_on_closed_interval_of_terminal_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i, IsSolutionOn (S i) D) (R : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ico a b ⊆ D.regular)
    (hterminal : MetricCInfConvergenceOnCompacts (fun i => (S i).metric b) R R)
    (hcurv : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm q ((S i).metric t) x ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric I M,
      g b = R ∧ ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
          metricDerivNormSupOn K p ((S (rho i)).metric t) (g t) R < epsilon := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := fun i => (S i).pullback Φ.symm
  have hU : ∀ i, IsSolutionOn (U i) D := fun i => (hS i).pullback (S i) Φ.symm
  let R' : SmoothRiemannianMetric J M := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross R Φ.symm
  have hterminal' : MetricCInfConvergenceOnCompacts (fun i => (U i).metric b) R' R' :=
    Geometry.Metric.Convergence.metricCInfConvOnCompacts_pullbackCross
      (fun i => (S i).metric b) R R Φ.symm hterminal
  have hcurv' : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm q ((U i).metric t) x ≤ C := by
    intro K hK q
    obtain ⟨C, hC, hb⟩ := hcurv (Φ.symm '' K) (hK.image Φ.symm.continuous) q
    refine ⟨C, hC, hb.mono fun i hi t ht x hx => ?_⟩
    change CurvatureOperator.Derivatives.curvDerivNorm q (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((S i).metric t) Φ.symm) x ≤ C
    rw [DifferentialGeometry.Geometry.Curvature.curvatureDerivativeNorm_pullbackMetricCross]
    exact hi t ht (Φ.symm x) (mem_image_of_mem _ hx)
  obtain ⟨rho, hrho, g, hgb, hconv⟩ :=
    exists_metric_subsequence_on_closed_interval_of_terminal_convergence_of_innerProductSpace
      U hU R' hab hslab hreg hterminal' hcurv'
  have hcancel (h : SmoothRiemannianMetric I M) :
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Φ.symm) Φ = h := by
    exact SmoothRiemannianMetric.pullback_transContinuousLinearEquiv h e
  refine ⟨rho, hrho, fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) Φ, ?_, ?_⟩
  · change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g b) Φ = R
    rw [hgb]
    exact hcancel R
  · intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := hconv (Φ '' K) (hK.image Φ.continuous) p epsilon hepsilon
    refine ⟨N, fun i hi t ht => ?_⟩
    have hpull := Geometry.Metric.Convergence.metricDerivNormSupOn_pullbackCross_image
      K p ((U (rho i)).metric t) (g t) R' Φ
    change metricDerivNormSupOn K p
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((S (rho i)).metric t) Φ.symm) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross R Φ.symm) Φ) = _ at hpull
    rw [hcancel, hcancel] at hpull
    rw [hpull]
    exact hN i hi t ht

end DifferentialGeometry.RicciFlow
