import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HtransHistoryCXHT
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilingDomC11CL2

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def htransM_CXHT (ε : ℝ) : ℝ :=
  min (1 / 20) (1 / (10 * p6FineC_C11GT6.{u} ε * Real.sqrt (p6FineC_C11GT6.{u} ε)))

theorem htransM_pos_CXHT (ε : ℝ) : 0 < htransM_CXHT.{u} ε := by
  have h1 := one_le_fineC_C11CL3.{u} ε
  have hs : 0 < Real.sqrt (p6FineC_C11GT6.{u} ε) := Real.sqrt_pos.mpr (by linarith)
  exact lt_min (by norm_num) (by positivity)

theorem htransM_le_CXHT (ε : ℝ) : htransM_CXHT.{u} ε ≤ 1 / 2 :=
  (min_le_left _ _).trans (by norm_num)

theorem htrans_D15_CXHT (Γ : ClosedBirthConstants) {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {kk : ℕ}
    (htube : ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale_P6N cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q → ∀ j,
        Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale_P6N cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q →
        ∀ D : (H.event i).BufferedFootprintData_P6ST2 p' q Γ.epsilon
          (max (p6FineC_C11GT6.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon))
          (1200 * p6FineC_C11GT6.{u} Γ.epsilon) (htransM_CXHT.{u} Γ.epsilon) kk,
        (¬ ∃ W : SpatialCanonicalWitness (H.event i).outputMetric Γ.epsilon
            (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ) (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ) q,
          W.capTubeHasNeckChart Γ.epsilon) →
        ∃ᶠ n in atTop, ¬ ∃ W : SpatialCanonicalWitness
          ((H.event i).incoming.flow.base.metric (D.v n)) (p6FineEta_C11GT6 Γ.epsilon)
          (p6FineC_C11GT6.{u} Γ.epsilon) (p6FineC_C11GT6.{u} Γ.epsilon) p',
          W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon) :=
  htrans_of_transfers_CXHT (F := F) (kk := kk) Γ.epsilon_pos
    (p6FineEta_pos_C11GT6 Γ.epsilon_pos) (thirteenK_mul_fineEta_le_C11CL3 Γ.epsilon)
    (fineEta_le_bJS_C11CL3 Γ.epsilon) (one_le_fineC_C11CL3.{u} Γ.epsilon)
    (one_le_fineC_C11CL3.{u} Γ.epsilon) le_rfl le_rfl (min_le_left _ _) (min_le_right _ _)
    (two_mul_fineCX_le_C1P6_C11CL3.{u} Γ) (thousand_mul_fineCX_le_C2P6_C11CL3.{u} Γ) htube

end DifferentialGeometry.RicciFlow.LongTime
