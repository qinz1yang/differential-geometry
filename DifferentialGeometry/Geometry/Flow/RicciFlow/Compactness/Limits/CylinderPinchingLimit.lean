module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.CurvatureBound
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.OpenExhaustion
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricPinchingLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinderSolution
public import DifferentialGeometry.Geometry.Neck.NormalizedConvergence
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section


set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Compactness.Limits

open Set Filter _root_.Bundle
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {δ : ℕ → ℝ}

private theorem curvatureOperator_nonnegative_of_neck_metric_limits
    (hcover : ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder, ∃ n, x ∈ (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder))
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    {a b : ℝ} (N rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)
    (hconv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
          ((G t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a b, ∀ᶠ i in atTop, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).metric t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).metric t) x))) :
    ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
      metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) := by
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 1 DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 2 DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  intro t ht x
  obtain ⟨n, hxn⟩ := hcover x
  let U := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ U := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 1 U := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 2 U := inferInstance
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel U.isOpen)
  let j : ℕ → ℕ := fun i => rho i - N n
  have hj : Tendsto j atTop atTop :=
    (Filter.tendsto_sub_atTop_nat (N n)).comp hrho.tendsto_atTop
  have hjq : Tendsto (fun i => Q (j i + N n)) atTop atTop :=
    hQ.comp ((tendsto_add_atTop_nat (N n)).comp hj)
  have hqj : ∀ i, 0 < Q (j i + N n) := fun i => hQpos _
  have hpinchj : ∀ᶠ i in atTop, ∀ y : U, curvatureOperatorLowerBoundAt
      ((S n (j i)).metric t) y
      (metricAlgebraicCurvatureTensorAt ((S n (j i)).metric t) y)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (j i + N n)) Phi
        (metricScalarAt ((S n (j i)).metric t) y)) := by
    exact hj.eventually (hpinching n t ht)
  have hconvU : MetricCInfConvergenceOnCompacts
      (fun i => (S n (j i)).metric t)
      ((G t).restrictOpen U)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen U) := by
    intro K hK p η hη
    obtain ⟨k, hk⟩ := hconv n K hK p η hη
    exact ⟨k, fun i hi => hk i hi t ht⟩
  have hconeU :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_reference
      (fun i => (S n (j i)).metric t)
      ((G t).restrictOpen U) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen U)
      hconvU hPhi (fun i => Q (j i + N n)) hjq hpinchj ⟨x, hxn⟩
  exact (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    (G t) U ⟨x, hxn⟩).mp hconeU

private theorem ricci_nonnegative_and_complete_of_terminal_roundCylinder
    {a b : ℝ} (hab : a < b)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)
    (hGb : G b = DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le))
    (hnonneg : ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
      metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)) :
    (∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder, ∀ v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x,
      0 ≤ ricciTensor (G t) x v v) ∧
    (∀ t ∈ Icc a b, RiemannianMetricComplete (G t)) := by
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 1 DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 2 DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  have hcompleteR : RiemannianMetricComplete DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric := by
    rw [DifferentialGeometry.Geometry.Neck.roundCylinderMetric_eq_geometry]
    simpa only [DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_zero] using
      (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_complete (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 0)
  have hRic : ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
      ∀ v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x, 0 ≤ ricciTensor (G t) x v v := by
    intro t ht x v
    have h := metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (G t) x (hnonneg t ht x) v
    rwa [metricRicciAt_apply_eq_ricciTensor] at h
  let L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) := { metric := G }
  have hRicAt : ∀ s ∈ Ioo a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
      ∀ v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x, 0 ≤ L.ricciAt s x (vec2 v v) := by
    intro s hs x v
    change 0 ≤ metricRicciAt (G s) x (vec2 v v)
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact hRic s ⟨hs.1.le, hs.2.le⟩ x v
  have hcompleteb : RiemannianMetricComplete (L.metric b) := by
    change RiemannianMetricComplete (G b)
    rwa [hGb]
  have hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (G t) := by
    intro t ht
    exact complete_at_earlier_time_of_ricci_nonnegative L hGsol
      (Subset.rfl : Icc a b ⊆ (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le).carrier)
      (Subset.rfl : Ioo a b ⊆ (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le).regular)
      hRicAt hcompleteb ht
  exact ⟨hRic, hcomplete⟩

theorem exists_global_complete_nonnegative_neck_limit
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ico a b ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric b)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (hcurv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a b, ∀ x ∈ K, CurvatureOperator.Derivatives.curvDerivNorm q ((S n i).metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc a b →
      (fun i => ((S n (i - N n)).metric t).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).metric t).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a b, ∀ᶠ i in atTop, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).metric t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).metric t) x))) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
        G b = DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric ∧
        IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)
          (M := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
        (∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
          metricAlgebraicCurvatureTensorAt (G t) x ∈
            algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)) ∧
        (∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder, ∀ v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x,
          0 ≤ ricciTensor (G t) x v v) ∧
        (∀ t ∈ Icc a b, RiemannianMetricComplete (G t)) ∧
        ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
            metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
              ((G t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
              (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η := by
  have hcover : ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder, ∃ n, x ∈ (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) := by
    intro x
    apply mem_iUnion.mp
    rw [DifferentialGeometry.Geometry.Neck.iUnion_neckBuffer_eq_univ_of_tendsto_zero hδ hδlim]
    exact mem_univ x
  obtain ⟨rho, hrho, G, hGb, hGsol, hconv⟩ :=
    exists_global_solution_subsequence_of_terminal_convergence_on_open_cover
      (fun n => DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) hcover S hS DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric hab hslab hreg
      hterminal hcurv N hcompat
  have hnonneg := curvatureOperator_nonnegative_of_neck_metric_limits hcover S N rho hrho G
    hconv hPhi Q hQpos hQ hpinching
  obtain ⟨hRic, hcomplete⟩ :=
    ricci_nonnegative_and_complete_of_terminal_roundCylinder hab G hGb hGsol hnonneg
  exact ⟨rho, hrho, G, hGb, hGsol, hnonneg, hRic, hcomplete, hconv⟩

theorem normSq_rm_le_of_neck_metric_limits
    {δ : ℕ → ℝ}
    (hcover : ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder, ∃ n, x ∈ (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder))
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    {a b : ℝ} (N rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)
    (hconv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
          ((G t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η)
    (hnonneg : ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
      metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel))
    {C : ℝ}
    (hbound : ∀ n, ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n), ∀ᶠ i in atTop,
      normSq0S ((S n i).metric t) x 4 (metricRm04At ((S n i).metric t) x) ≤ C) :
    ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
      normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ 100 ^ 2 * (9 * Real.sqrt C) ^ 2 := by
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 1 DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 2 DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  intro t ht x
  obtain ⟨n, hxn⟩ := hcover x
  let U := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ U := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 1 U := inferInstance
  let _ : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 2 U := inferInstance
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel U.isOpen)
  let y : U := ⟨x, hxn⟩
  have hj : Tendsto (fun i => rho i - N n) atTop atTop :=
    (tendsto_sub_atTop_nat (N n)).comp hrho.tendsto_atTop
  have hconvU : MetricCInfConvergenceOnCompacts
      (fun i => (S n (rho i - N n)).metric t)
      ((G t).restrictOpen U) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen U) := by
    intro K hK p η hη
    obtain ⟨k, hk⟩ := hconv n K hK p η hη
    exact ⟨k, fun i hi => hk i hi t ht⟩
  have hconeU :=
    (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
      (G t) U y).mpr (hnonneg t ht x)
  have hR := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.normSq_rm_le_of_metricCP_of_curvatureOperator_nonnegative
    (fun i => (S n (rho i - N n)).metric t)
    ((G t).restrictOpen U) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen U) y
    (hconvU {y} isCompact_singleton 2)
    (by simp [Module.finrank_prod]) hconeU
    (hj.eventually (hbound n t ht y))
  have hrm : metricRm04At ((G t).restrictOpen U) y = metricRm04At (G t) x := by
    ext slots
    exact CurvatureOperator.Derivatives.curvCovDeriv_restrictOpen (G t) U 0 y slots
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_restrictOpen_apply, hrm] at hR
  exact hR

theorem exists_global_complete_nonnegative_neck_limit_of_curvature_bound
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ico a b ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric b)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (hcurv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a b, ∀ x ∈ K, CurvatureOperator.Derivatives.curvDerivNorm q ((S n i).metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc a b →
      (fun i => ((S n (i - N n)).metric t).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).metric t).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a b, ∀ᶠ i in atTop, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).metric t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).metric t) x)))
    {C : ℝ}
    (hbound : ∀ n, ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n), ∀ᶠ i in atTop,
      normSq0S ((S n i).metric t) x 4 (metricRm04At ((S n i).metric t) x) ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
        G b = DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric ∧
        IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)
          (M := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
        (∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
          metricAlgebraicCurvatureTensorAt (G t) x ∈
            algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)) ∧
        (∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder, ∀ v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x,
          0 ≤ ricciTensor (G t) x v v) ∧
        (∀ t ∈ Icc a b, RiemannianMetricComplete (G t)) ∧
        (∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
          normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ 100 ^ 2 * (9 * Real.sqrt C) ^ 2) ∧
        ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
            metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
              ((G t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
              (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η := by
  obtain ⟨rho, hrho, G, hGb, hGsol, hnonneg, hRic, hcomplete, hconv⟩ :=
    exists_global_complete_nonnegative_neck_limit (δ := δ) (D := D) (a := a) (b := b)
      (Phi := Phi) hδ hδlim S hS hab hslab hreg hterminal hcurv N hcompat
      hPhi Q hQpos hQ hpinching
  have hcover : ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder, ∃ n, x ∈ (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) := by
    intro x
    apply mem_iUnion.mp
    rw [DifferentialGeometry.Geometry.Neck.iUnion_neckBuffer_eq_univ_of_tendsto_zero hδ hδlim]
    exact mem_univ x
  exact ⟨rho, hrho, G, hGb, hGsol, hnonneg, hRic, hcomplete,
    normSq_rm_le_of_neck_metric_limits (δ := δ) (a := a) (b := b) (C := C)
      hcover S N rho hrho G hconv hnonneg hbound, hconv⟩

end DifferentialGeometry.RicciFlow.Compactness.Limits
