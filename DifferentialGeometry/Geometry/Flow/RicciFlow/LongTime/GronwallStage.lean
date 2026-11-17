module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem stage_inner_hasDerivAt (K : ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    (z : (K.stage j).Carrier) (V : TangentSpace ThreeModel z) {ρ : ℝ}
    (hρ : ρ ∈ interior (K.stageDomain j)) :
    HasDerivAt (fun r => (K.stageMetric j r).inner z V V)
      (-2 * ricciTensor (K.stageMetric j ρ) z V V) ρ := by
  revert z V
  cases j using Fin.lastCases with
  | last =>
    intro z V
    have hdom : K.stageDomain (Fin.last K.eventCount) =
        Icc (K.time (Fin.last K.eventCount)) K.horizon := by
      ext τ
      exact ObservedHistory.mem_stageDomain_last K τ
    rw [hdom, interior_Icc] at hρ
    have hlt : K.time (Fin.last K.eventCount) < K.horizon := hρ.1.trans hρ.2
    have hm : ∀ τ, K.stageMetric (Fin.last K.eventCount) τ = (K.finalSlab hlt).flow.base.metric τ :=
      fun τ => ObservedHistory.stageMetric_last_of_lt (H := K) (h := hlt) τ
    simp only [hm]
    have h := DifferentialGeometry.RicciFlow.metricDerivAt (I := ThreeModel)
      (K.finalSlab hlt).flow (K.finalSlab hlt).equation ⟨ρ, hρ⟩ z V V
    refine h.congr_deriv ?_
    have e : (K.finalSlab hlt).flow.ricciAt ρ z (vec2 V V) =
        ricciTensor ((K.finalSlab hlt).flow.base.metric ρ) z V V :=
      metricRicciAt_apply_eq_ricciTensor _ z V V
    rw [e]
  | cast i =>
    intro z V
    have hdom : K.stageDomain i.castSucc = Ico (K.time i.castSucc) (K.time i.succ) := by
      rw [ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    rw [hdom, interior_Ico] at hρ
    simp only [ObservedHistory.stageMetric_castSucc_apply]
    have h := DifferentialGeometry.RicciFlow.metricDerivAt (I := ThreeModel)
      (K.event i).incoming.flow (K.event i).incoming.equation ⟨ρ, hρ⟩ z V V
    refine h.congr_deriv ?_
    have e : (K.event i).incoming.flow.ricciAt ρ z (vec2 V V) =
        ricciTensor ((K.event i).incoming.flow.base.metric ρ) z V V :=
      metricRicciAt_apply_eq_ricciTensor _ z V V
    rw [e]

end DifferentialGeometry.RicciFlow.LongTime
