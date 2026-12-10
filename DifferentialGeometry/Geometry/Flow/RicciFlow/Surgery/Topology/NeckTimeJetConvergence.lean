module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.IntrinsicTimeJetConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Neck.RecenteringBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinderGauge
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Neck.BufferedRotation
public import DifferentialGeometry.Geometry.Neck.Orientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalar
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem shrinkingCylinderMetric_isSolutionOn_neckBuffer_closed
    (δ a : ℝ) (ha : a ≤ 0) :
    IsSolutionOn ({ metric := fun t =>
      (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha) := by
  let : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel
      (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
  have hcyl := DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_isSolutionOn_interval
    (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (by linarith : a < 1) (le_refl (1 : ℝ))
  have htime := isSolutionOn_timeRestrict
    (D' := Analysis.TimeInterval.RealTimeInterval.closed a 0 ha) hcyl
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen _ htime (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)

theorem exists_neckBuffer_metric_difference_time_jets_on_Icc_of_spatial_convergence
    {δ a c : ℝ} {D : Analysis.TimeInterval.RealTimeInterval} (hac : a < c) (hc0 : c < 0)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hS : ∀ n, IsSolutionOn (S n) D)
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c 0,
        metricDerivNormSupOn K r ((S n).metric t)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) < ε) :
    ∃ Z : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2,
      (∀ n q t, t ∈ Icc c 0 → ∀ x,
        Z n q t x = iteratedDerivWithin q
          (fun s => metricTensorField ((S n).metric s) x -
            metricTensorField
              ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) s).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x) (Icc c 0) t) ∧
      (∀ n q t, t ∈ Icc c 0 → ∀ x,
        HasDerivWithinAt (fun s => Z n q s x) (Z n (q + 1) t x) (Icc c 0) t) ∧
      ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
        ∃ N : ℕ, ∀ n ≥ N, ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ t ∈ Icc c 0, ∀ x ∈ K,
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith r (Z n q t)
              ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
              ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x ≤ η := by
  classical
  let : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel
      (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
  have ha0 : a ≤ 0 := hac.le.trans hc0.le
  let D₀ := Analysis.TimeInterval.RealTimeInterval.closed a 0 ha0
  let U : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
    fun n => (S n)
  have hU (n : ℕ) : IsSolutionOn (U n) D₀ :=
    isSolutionOn_timeRestrict (hS n) hcarrier hregular
  let C : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
    { metric := fun t =>
        (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) }
  have hC : IsSolutionOn C D₀ := shrinkingCylinderMetric_isSolutionOn_neckBuffer_closed δ a ha0
  choose B hBzero hB using (fun n =>
    Evolution.Metric.exists_ordinary_metric_time_jets_on_closed_interval
      (U n) (hU n) hac hc0 rfl Subset.rfl)
  obtain ⟨A, hAzero, hA⟩ :=
    Evolution.Metric.exists_ordinary_metric_time_jets_on_closed_interval
      C hC hac hc0 rfl Subset.rfl
  let Z : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2 :=
    fun n q t => B n q t - A q t
  have hZ (n q : ℕ) (t : ℝ) (ht : t ∈ Icc c 0) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
      HasDerivWithinAt (fun s => Z n q s x) (Z n (q + 1) t x) (Icc c 0) t :=
    (hB n q t ht x).2.sub (hA q t ht x).2
  refine ⟨Z, ?_, hZ, ?_⟩
  · intro n q t ht x
    apply (DifferentialGeometry.Analysis.iteratedDerivWithin_eq_of_hasDerivWithinAt
      (uniqueDiffOn_Icc hc0) _ (fun q t => Z n q t x)
      (fun q t ht => hZ n q t ht x) ?_ q ht).symm
    intro s _hs
    change _ = B n 0 s x - A 0 s x
    rw [hBzero, hAzero]
  · intro K hK k η hη
    have hbound (r q : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c 0, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith r (Z n q t) (C.metric t) (C.metric t) x ≤ η :=
      Perelman.KappaSolutions.metric_time_jet_errors_uniform_on_compacts_of_closed_interval
        U hU C hC hac hc0 rfl Subset.rfl
        (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) hconv B A hBzero hAzero
        (fun n q t ht x => (hB n q t ht x).2) (fun q t ht x => (hA q t ht x).2)
        hK r q η hη
    choose N hN using hbound
    refine ⟨(Finset.range (k + 1)).sup (fun r =>
      (Finset.range (k + 1)).sup (N r)), ?_⟩
    intro n hn r q hrq t ht x hx
    apply hN r q n ?_ t ht x hx
    refine le_trans ?_ hn
    exact le_trans
      (Finset.le_sup (f := N r) (Finset.mem_range.mpr (by omega)))
      (Finset.le_sup (f := fun r => (Finset.range (k + 1)).sup (N r))
        (Finset.mem_range.mpr (by omega)))

theorem exists_neckBuffer_metric_difference_time_jets_of_spatial_convergence
    {δ a : ℝ} {D : Analysis.TimeInterval.RealTimeInterval} (ha : a < -1)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hS : ∀ n, IsSolutionOn (S n) D)
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-1 : ℝ) 0,
        metricDerivNormSupOn K r ((S n).metric t)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) < ε) :
    ∃ Z : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2,
      (∀ n q t, t ∈ Icc (-1 : ℝ) 0 → ∀ x,
        Z n q t x = iteratedDerivWithin q
          (fun s => metricTensorField ((S n).metric s) x -
            metricTensorField
              ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) s).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x) (Icc (-1 : ℝ) 0) t) ∧
      (∀ n q t, t ∈ Icc (-1 : ℝ) 0 → ∀ x,
        HasDerivWithinAt (fun s => Z n q s x) (Z n (q + 1) t x) (Icc (-1 : ℝ) 0) t) ∧
      ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
        ∃ N : ℕ, ∀ n ≥ N, ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ t ∈ Icc (-1 : ℝ) 0, ∀ x ∈ K,
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith r (Z n q t)
              ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
              ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x ≤ η := by
  exact exists_neckBuffer_metric_difference_time_jets_on_Icc_of_spatial_convergence
    ha (by norm_num) S hS hcarrier hregular hconv

theorem eventually_exists_neck_time_difference_jets_on_Icc_of_spatial_convergence
    {δ a c : ℝ} {D : Analysis.TimeInterval.RealTimeInterval} (hδ : 0 < δ) (hac : a < c) (hc0 : c < 0) (k : ℕ)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hS : ∀ n, IsSolutionOn (S n) D)
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c 0,
        metricDerivNormSupOn K r ((S n).metric t)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) < ε) :
    ∀ᶠ n in atTop,
      ∃ Z : (b : ℕ) → Icc c 0 →
        DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2,
        (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
          metricTensorField ((S n).metric t) x -
            metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
              ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x) (Icc c 0) v.1) ∧
        ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ v : Icc c 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
            let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
              ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
            Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (r + 2)
              (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  obtain ⟨Z, hZ, _, hbound⟩ :=
    exists_neckBuffer_metric_difference_time_jets_on_Icc_of_spatial_convergence
      hac hc0 S hS hcarrier hregular hconv
  obtain ⟨N, hN⟩ := hbound (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ) (DifferentialGeometry.Geometry.Neck.isCompact_neckClosedTest δ) k (δ / 2)
    (half_pos hδ)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨fun b v => Z n b v.1, ?_, δ / 2, half_lt_self hδ, ?_⟩
  · intro b v x
    rw [hZ n b v.1 v.2 x]
    apply iteratedDerivWithin_congr _ v.2
    intro t ht
    simp only [shrinkingCylinderMetric_eq_flow, min_eq_left ht.2]
  · intro r q hrq v x hx
    have hh := hN n hn r q hrq v.1 v.2 x hx
    simp only [cylinderTensorCovDeriv_eq_tensor02CovDeriv]
    change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith r (Z n q v.1)
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
      ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
        (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x ≤ δ / 2
    simpa only [shrinkingCylinderMetric_eq_flow] using hh

theorem eventually_exists_neck_time_difference_jets_of_spatial_convergence
    {δ a : ℝ} {D : Analysis.TimeInterval.RealTimeInterval} (hδ : 0 < δ) (ha : a < -1) (k : ℕ)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hS : ∀ n, IsSolutionOn (S n) D)
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-1 : ℝ) 0,
        metricDerivNormSupOn K r ((S n).metric t)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) < ε) :
    ∀ᶠ n in atTop,
      ∃ Z : (b : ℕ) → Icc (-1 : ℝ) 0 →
        DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2,
        (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
          metricTensorField ((S n).metric t) x -
            metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
              ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x) (Icc (-1 : ℝ) 0) v.1) ∧
        ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
            let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
              ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
            Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (r + 2)
              (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  exact eventually_exists_neck_time_difference_jets_on_Icc_of_spatial_convergence
    hδ ha (by norm_num) k S hS hcarrier hregular hconv

end DifferentialGeometry.RicciFlow.Surgery.Topology
