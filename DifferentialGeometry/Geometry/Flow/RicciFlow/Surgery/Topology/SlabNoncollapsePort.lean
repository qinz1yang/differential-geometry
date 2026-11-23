module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefix.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem RetainedCoreHistory.terminalNoncollapsedBefore_finalSlab (K : RetainedCoreHistory.{u})
    (hfinal : K.time (Fin.last K.eventCount) < K.horizon)
    {κ ρ : ℝ} (hnc : K.NoncollapsedBefore κ ρ K.horizon) :
    let J := K.prefixAt (Fin.last K.eventCount)
    let G := (K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl
    J.TerminalNoncollapsedBefore rfl G (K.horizon_slab_initial_metric hfinal) κ ρ K.horizon := by
  let J := K.prefixAt (Fin.last K.eventCount)
  let G := (K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl
  change J.TerminalNoncollapsedBefore rfl G (K.horizon_slab_initial_metric hfinal) κ ρ K.horizon
  intro T hT hTK _
  let L := J.extendHorizon T hT.le (G.closedPrefix T hT hTK) (K.horizon_slab_initial_metric hfinal)
  change L.NoncollapsedBefore κ ρ T
  have hmetric (j : Fin (K.eventCount + 1)) (v : ℝ) :
      L.toHistory.stageMetric j v = K.toHistory.stageMetric j v := by
    cases j using Fin.lastCases with
    | last =>
      refine (ObservedHistory.stageMetric_last_of_lt (H := L.toHistory) (h := hT) v).trans ?_
      refine Eq.trans ?_
        (ObservedHistory.stageMetric_last_of_lt (H := K.toHistory) (h := hfinal) v).symm
      rfl
    | cast i =>
      refine (ObservedHistory.stageMetric_castSucc_apply (H := L.toHistory) i v).trans ?_
      refine Eq.trans ?_ (ObservedHistory.stageMetric_castSucc_apply (H := K.toHistory) i v).symm
      rfl
  intro t p r _ hr hball
  let tK : Icc (0 : ℝ) K.horizon := ⟨t, t.2.1, t.2.2.trans hTK.le⟩
  have hballK : K.toHistory.isParabolicallyRmControlledBall tK p r := by
    obtain ⟨hr0, a, hat, ha, htraces⟩ := hball
    let aK : Icc (0 : ℝ) K.horizon := ⟨a, a.2.1, a.2.2.trans hTK.le⟩
    refine ⟨hr0, aK, hat, ha, ?_⟩
    intro x hx
    have hxL : x ∈ riemannianBallOf
        (L.toHistory.stageMetric (L.toHistory.activeStage t) t) p r := by
      have hm : L.toHistory.stageMetric (L.toHistory.activeStage t) t =
          K.toHistory.stageMetric (K.toHistory.activeStage tK) tK := hmetric _ _
      rw [hm]
      exact hx
    obtain ⟨A, hA⟩ := htraces x hxL
    let B : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
        (K.toHistory.activeStage tK) (K.toHistory.activeStage_mono hat) x := {
      point := fun j hj hk => A.point j hj hk
      endpoint_eq := A.endpoint_eq
      crossing := fun i hi hl => A.crossing i hi hl }
    refine ⟨B, ?_, ?_⟩
    · intro v hav hvt
      let vL : Icc (0 : ℝ) L.horizon :=
        ⟨v, v.2.1, (show (v : ℝ) ≤ (t : ℝ) from hvt).trans t.2.2⟩
      have hv := hA.1 vL hav hvt
      have hm : L.toHistory.stageMetric (L.toHistory.activeStage vL) vL =
          K.toHistory.stageMetric (K.toHistory.activeStage v) v := hmetric _ _
      rw [hm] at hv
      exact hv
    · intro i hi hl
      exact hA.2 i hi hl
  have hv := hnc tK p r tK.2.2 hr hballK
  have hm : L.toHistory.stageMetric (L.toHistory.activeStage t) t =
      K.toHistory.stageMetric (K.toHistory.activeStage tK) tK := hmetric _ _
  rw [hm]
  exact hv

end DifferentialGeometry.RicciFlow.Surgery.Topology
