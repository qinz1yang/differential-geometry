import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelBaseParameterExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelBaseParameters
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hasTwoLevelBaseParameters_of_positiveAccuracy (P : OrientedThreeStage.{u}) (g : P.Metric) (εW : ℝ)
    (hεW : 0 < εW) : hasTwoLevelBaseParameters.{u} εW (capWindowRadius + 1) P g := by
  obtain ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, hmake⟩ :=
    hpbaseTwoLevel_eps.{u} P g εW hεW
  refine ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, fun Rmod mmod εReserve hε => ?_⟩
  obtain ⟨pB, prepared, hbase, hdist, hres, ⟨hR, hm⟩, hcollar, hstep⟩ := hmake Rmod mmod εReserve hε
  exact ⟨pB, prepared, hbase, hdist, hres, hR, hm, hcollar, hstep⟩

theorem exists_twoLevelBaseParameters_of_hasTwoLevelBaseParameters {εW : ℝ} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : hasTwoLevelBaseParameters.{u} εW (capWindowRadius + 1) P g) :
    ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf.{u} Γf Γ ∧
      Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ εW ∧
      Γf.epsilon ≤ εStrong.{u} ∧ Γf.epsilon ≤ εW ∧
      ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γf P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        (Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder) ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve j := by
  obtain ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, hmake⟩ := h
  refine ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, fun Rmod mmod εReserve hε => ?_⟩
  obtain ⟨pB, prepared, hbase, hdist, hres, hR, hm, hcollar, hstep⟩ := hmake Rmod mmod εReserve hε
  exact ⟨pB, prepared, hbase, hdist, hres, ⟨hR, hm⟩, hcollar, hstep⟩

end DifferentialGeometry.RicciFlow.LongTime
