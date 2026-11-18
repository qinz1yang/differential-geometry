module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CeilingDomination
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryTransition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def htransM (ε : ℝ) : ℝ :=
  min (1 / 20) (1 / (10 * p6FineC.{u} ε * Real.sqrt (p6FineC.{u} ε)))

theorem htransM_pos (ε : ℝ) : 0 < htransM.{u} ε := by
  have h1 := one_le_fineC.{u} ε
  have hs : 0 < Real.sqrt (p6FineC.{u} ε) := Real.sqrt_pos.mpr (by linarith)
  exact lt_min (by norm_num) (by positivity)

theorem htransM_le (ε : ℝ) : htransM.{u} ε ≤ 1 / 2 :=
  (min_le_left _ _).trans (by norm_num)

theorem htrans (Γ : ClosedBirthConstants) {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {kk : ℕ}
    (htube : ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q → ∀ j,
        Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q →
        ∀ D : (H.event i).BufferedFootprintData p' q Γ.epsilon
          (max (p6FineC.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC.{u} Γ.epsilon))
          (1200 * p6FineC.{u} Γ.epsilon) (htransM.{u} Γ.epsilon) kk,
        (¬ ∃ W : Geometry.Neck.SpatialCanonicalWitness (H.event i).outputMetric Γ.epsilon
            (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) q,
          W.capTubeHasNeckChart Γ.epsilon) →
        ∃ᶠ n in atTop, ¬ ∃ W : Geometry.Neck.SpatialCanonicalWitness
          ((H.event i).incoming.flow.base.metric (D.v n)) (p6FineEta Γ.epsilon)
          (p6FineC.{u} Γ.epsilon) (p6FineC.{u} Γ.epsilon) p',
          W.capTubeHasNeckChart (p6FineEta Γ.epsilon) :=
  htrans_of_transfers (F := F) (kk := kk) Γ.epsilon_pos
    (p6FineEta_pos Γ.epsilon_pos) (thirteenK_mul_fineEta_le Γ.epsilon)
    (smallEta_le_backgroundJetSmallness Γ.epsilon) (one_le_fineC.{u} Γ.epsilon)
    (one_le_fineC.{u} Γ.epsilon) le_rfl le_rfl (min_le_left _ _) (min_le_right _ _)
    (two_mul_max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling.{u} Γ)
    (by linarith [p6FineC_mul_le_secondClosedTermCeiling.{u} Γ]) htube

end DifferentialGeometry.RicciFlow.LongTime
