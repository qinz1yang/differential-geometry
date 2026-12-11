module

public import DifferentialGeometry.Geometry.Comparison.DistanceFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.TimeSingularRicci

public section

set_option autoImplicit false

noncomputable section

open Set Manifold TopologicalSpace DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
  DifferentialGeometry.RicciFlow DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem dist_le_of_ricci_inv_time_component
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := M))
    (hS : IsSolutionOn S D) {a v0 v1 C : ℝ} (hC : 0 < C) (hav0 : a ≤ v0)
    (hv01 : v0 ≤ v1) (hcar : Icc v0 v1 ⊆ D.carrier) (hreg : Ioc v0 v1 ⊆ D.regular)
    (hcomplete : ∀ v ∈ Icc v0 v1, RiemannianMetricComplete (S.metric v))
    (x y : M) (hy : y ∈ connectedComponent x)
    (hRic : ∀ v ∈ Ioc v0 v1, ∀ z : M, ∀ w : TangentSpace ThreeModel z,
      (riemannianEDistOf (S.metric v) x z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C)) ∨
        riemannianEDistOf (S.metric v) y z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C))) →
      ricciTensor (S.metric v) z w w ≤ C / (v - a) * (S.metric v).inner z w w) :
    (riemannianEDistOf (S.metric v0) x y).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v0 - a) ≤
      (riemannianEDistOf (S.metric v1) x y).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v1 - a) := by
  let U := connectedComponentOpen (I := ThreeModel) x
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := ThreeModel) x
  let : SigmaCompactSpace U :=
    (show IsClosed (U : Set M) from isClosed_connectedComponent).sigmaCompactSpace
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  let xU : U := ⟨x, mem_connectedComponent⟩
  let yU : U := ⟨y, hy⟩
  let S' := solutionOnRestrictOpen S U
  have hS' : IsSolutionOn S' D := isSolutionOn_restrictOpen S hS U
  have hcomp (v : ℝ) (hv : v ∈ Icc v0 v1) : RiemannianMetricComplete (S'.metric v) :=
    riemannianMetricComplete_restrictOpen_connCompOpen (S.metric v) x (hcomplete v hv)
  have hd (v : ℝ) (p q : U) :
      riemannianEDistOf (S'.metric v) p q = riemannianEDistOf (S.metric v) p.val q.val :=
    edistOf_restrictOpen_connCompOpen (S.metric v) x p q
  have hc := continuousOn_riemannianEDistOf S'.metric ordConnected_Icc
    (hS'.smoothMetric.metricTensor_cont.mono hcar) hcomp xU
  have hc' : ContinuousOn (fun v => riemannianEDistOf (S'.metric v) xU yU) (Icc v0 v1) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hv => ⟨hv, mem_univ _⟩)
  have hcR : ContinuousOn (fun v => (riemannianEDistOf (S'.metric v) xU yU).toReal)
      (Icc v0 v1) := by
    intro v hv
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top (S'.metric v) xU yU)).comp_continuousWithinAt
      (f := fun r => riemannianEDistOf (S'.metric r) xU yU) (hc' v hv)
  have hRic' : ∀ v ∈ Ioc v0 v1, ∀ z : U, ∀ w : TangentSpace ThreeModel z,
      (riemannianEDistOf (S'.metric v) xU z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C)) ∨
        riemannianEDistOf (S'.metric v) yU z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C))) →
      ricciTensor (S'.metric v) z w w ≤ C / (v - a) * (S'.metric v).inner z w w := by
    intro v hv z w hz
    simp only [hd] at hz
    have hh := hRic v hv z.val (mfderiv ThreeModel ThreeModel (Subtype.val : U → M) z w) hz
    change ricciTensor ((S.metric v).restrictOpen U) z w w ≤ _
    rw [Geometry.Curvature.ricciTensor_restrictOpen]
    convert hh using 1
    rw [mfderiv_subtype_val_apply]
    rfl
  have hh := DifferentialGeometry.RicciFlow.dist_le_add_sqrt_of_ricci_le_inv_time
    S' hS' (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) hC hav0 hv01 hreg
    (fun v hv => hcomp v ⟨hv.1.le, hv.2⟩) xU yU hcR hRic'
  simpa only [hd] using hh

end DifferentialGeometry.RicciFlow.LongTime
