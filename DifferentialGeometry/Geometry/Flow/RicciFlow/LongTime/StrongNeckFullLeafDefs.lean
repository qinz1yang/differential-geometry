module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckFullCrossing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem strong_clause_full_of_extendAt (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (y : (H.stage (Fin.last H.eventCount)).Carrier)
    (ŷ : ((H.extendAt hend G hG hat hts).toHistory.stageAt
      (H.extendAtTime hend G hG hat hts)).Carrier) (hŷ : HEq ŷ y) {ε C : ℝ}
    (Gs : ((H.extendAt hend G hG hat hts).toHistory.stage
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts))).IncomingSlab
      ((H.extendAt hend G hG hat hts).toHistory.time
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts))) s)
    (hGs : HEq Gs G)
    (W : Geometry.Neck.SpatialCanonicalWitness ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts)) (H.extendAtTime hend G hG hat hts)) ε C C ŷ)
    (hW : W.capTubeHasNeckChart ε)
    (hneck : (∃ n, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.neck n) →
      (H.extendAt hend G hG hat hts).toHistory.HistoryStrongNeckFull
        ((H.extendAt hend G hG hat hts).toHistory.activeStage (H.extendAtTime hend G hG hat hts))
        Gs ε ŷ (H.extendAtTime hend G hG hat hts)) :
    ∃ W' : Geometry.Neck.SpatialCanonicalWitness (G.flow.base.metric t) ε C C y,
      W'.capTubeHasNeckChart ε ∧ ((∃ n, W'.alternative = Geometry.Neck.SpatialCanonicalAlternative.neck n) →
        H.toHistory.HistoryStrongNeckFull (Fin.last H.eventCount) G ε y t) := by
  have hlast : (H.extendAt hend G hG hat hts).toHistory.activeStage
      (H.extendAtTime hend G hG hat hts) = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      (H.extendAtTime hend G hG hat hts) hat.le
  have hmet : (H.extendAt hend G hG hat hts).toHistory.stageMetric (Fin.last H.eventCount)
      (H.extendAtTime hend G hG hat hts) = G.flow.base.metric t :=
    H.stageMetric_extendHorizon_last_of_mem_Icc (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      ⟨hat.le, le_rfl⟩
  revert W hW hneck Gs hGs ŷ
  change ∀ ŷ : ((H.extendAt hend G hG hat hts).toHistory.stage
      ((H.extendAt hend G hG hat hts).toHistory.activeStage
        (H.extendAtTime hend G hG hat hts))).Carrier, HEq ŷ y → _
  generalize (H.extendAt hend G hG hat hts).toHistory.activeStage
    (H.extendAtTime hend G hG hat hts) = k at hlast ⊢
  subst hlast
  intro ŷ hŷ Gs hGs
  have hŷy : ŷ = y := eq_of_heq hŷ
  subst ŷ
  have hGsG : Gs = G := eq_of_heq hGs
  subst Gs
  rw [hmet]
  intro W hW hneck
  exact ⟨W, hW, fun hn =>
    (historyStrongNeckFull_extendHorizon_iff (H := H) t (hend ▸ hat.le)
      (G.closedPrefix t hat hts) hG (k := Fin.last H.eventCount) (G := G) (eps := ε) (y := y)
      (t := t)).mp (hneck hn)⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
