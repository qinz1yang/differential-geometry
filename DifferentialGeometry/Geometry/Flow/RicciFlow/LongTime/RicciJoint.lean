import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ForwardWindowDef
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TrackedLift
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TrackedTopology
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.TimeSlab
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.RicciJointContinuity

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
  DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem slab_ricci_inner_jointCont {P : OrientedThreeStage.{u}} {D : RealTimeInterval}
    {S : DifferentialGeometry.RicciFlow.SolutionOn (I := ThreeModel) (M := P.Carrier) D}
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn S) {J : Set ℝ} (hJ : J ⊆ D.carrier) :
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle ThreeModel P.Carrier =>
      ricciTensor (S.base.metric q.1.1) q.2.proj q.2.2 q.2.2) ∧
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle ThreeModel P.Carrier =>
      (S.base.metric q.1.1).inner q.2.proj q.2.2 q.2.2) :=
  DifferentialGeometry.PDE.RicciFlow.continuous_ricci_inner_of_smooth_metricFamily
    (I := ThreeModel) (M := P.Carrier) S hS hJ

theorem ricci_jointly_continuous (K : ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    {J : Set ℝ} (hJ : J ⊆ K.stageDomain j) (hlt : ∀ r ∈ J, r < K.horizon) :
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle ThreeModel (K.stage j).Carrier =>
      ricciTensor (K.stageMetric j q.1.1) q.2.proj q.2.2 q.2.2) ∧
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle ThreeModel (K.stage j).Carrier =>
      (K.stageMetric j q.1.1).inner q.2.proj q.2.2 q.2.2) := by
  cases j using Fin.lastCases with
  | last =>
    have hdom : K.stageDomain (Fin.last K.eventCount) =
        Icc (K.time (Fin.last K.eventCount)) K.horizon := by
      ext τ
      exact ObservedHistory.mem_stageDomain_last K τ
    by_cases h : K.time (Fin.last K.eventCount) < K.horizon
    · have hm : ∀ τ, K.stageMetric (Fin.last K.eventCount) τ = (K.finalSlab h).flow.base.metric τ :=
        fun τ => ObservedHistory.stageMetric_last_of_lt (H := K) (h := h) τ
      simp only [hm]
      exact slab_ricci_inner_jointCont (K.finalSlab h).equation (J := J)
        (fun r hr => by rw [hdom] at hJ; exact hJ hr)
    · have hempty : ∀ r : ℝ, r ∉ J := by
        intro r hr
        have h1 := hJ hr
        rw [hdom] at h1
        exact h (lt_of_le_of_lt h1.1 (hlt r hr))
      have hc : ∀ f : {r : ℝ // r ∈ J} × TangentBundle ThreeModel
          (K.stage (Fin.last K.eventCount)).Carrier → ℝ, Continuous f := fun f =>
        continuous_iff_continuousAt.mpr (fun q => absurd q.1.2 (hempty q.1.1))
      exact ⟨hc _, hc _⟩
  | cast i =>
    have hdom : K.stageDomain i.castSucc = Ico (K.time i.castSucc) (K.time i.succ) := by
      rw [ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    simp only [ObservedHistory.stageMetric_castSucc_apply]
    exact slab_ricci_inner_jointCont (K.event i).incoming.equation (J := J)
      (fun r hr => by rw [hdom] at hJ; exact hJ hr)

end DifferentialGeometry.RicciFlow.LongTime
