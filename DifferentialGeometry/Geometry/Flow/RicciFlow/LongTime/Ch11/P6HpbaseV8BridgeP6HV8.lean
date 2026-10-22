import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HpbaseV8P6HV8
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HpbaseRequestC12P

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hpbaseTwoLevel_v8_C12P_of_eps_P6HV8 (P : OrientedThreeStage.{u}) (g : P.Metric) (εW : ℝ)
    (hεW : 0 < εW) : HpbaseTwoLevel_v8_C11G2.{u} εW (capWindowRadius_C11E + 1) P g := by
  obtain ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, hmake⟩ :=
    hpbaseTwoLevel_v8_eps_P6HV8.{u} P g εW hεW
  refine ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, fun Rmod mmod εReserve hε => ?_⟩
  obtain ⟨pB, prepared, hbase, hdist, hres, ⟨hR, hm⟩, hcollar, hstep⟩ := hmake Rmod mmod εReserve hε
  exact ⟨pB, prepared, hbase, hdist, hres, hR, hm, hcollar, hstep⟩

theorem hpbaseTwoLevel_v8_C12P_of_P6HV8 (P : OrientedThreeStage.{u}) (g : P.Metric) :
    HpbaseTwoLevel_v8_C11G2.{u} epsW_CXOU2.{u} (capWindowRadius_C11E + 1) P g :=
  hpbaseTwoLevel_v8_C12P_of_eps_P6HV8 P g epsW_CXOU2.{u} epsW_CXOU2_pos.{u}

theorem hpbaseV8_P6HV8_of_C12P {εW : ℝ} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : HpbaseTwoLevel_v8_C11G2.{u} εW (capWindowRadius_C11E + 1) P g) :
    ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf_C11G2.{u} Γf Γ ∧
      Γ.epsilon ≤ εStrong_C12X.{u} ∧ Γ.epsilon ≤ εW ∧
      Γf.epsilon ≤ εStrong_C12X.{u} ∧ Γf.epsilon ≤ εW ∧
      ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γf P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius_C11E + 1) εReserve ∧
        (Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder) ∧
        collarAdmitsAllOrders_C11E.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve j := by
  obtain ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, hmake⟩ := h
  refine ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, fun Rmod mmod εReserve hε => ?_⟩
  obtain ⟨pB, prepared, hbase, hdist, hres, hR, hm, hcollar, hstep⟩ := hmake Rmod mmod εReserve hε
  exact ⟨pB, prepared, hbase, hdist, hres, ⟨hR, hm⟩, hcollar, hstep⟩

end DifferentialGeometry.RicciFlow.LongTime
