import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowDisjointness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeCapCrossing
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
  {p q : (H.stageAt t).Carrier}

theorem pairEDist_window_of_largeCap_count_record
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hε : params.modelAccuracy ≤ 1 / 2)
    (hD : StandardCap.transitionEnd + 10 < params.modelRadius)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {X : ℝ≥0∞} {M : ℝ} (n₀ : ℕ)
    (hclassA : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t),
      (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉ ((records e).static b).window ''
        {y : standardCapWindow params.modelRadius | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b : (H.event e).RetainedBoundaryIndex) (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M)
    (hclassB : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t),
      (∀ b, B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉ ((records e).static b).window ''
        {y : standardCapWindow params.modelRadius | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b : (H.event e).RetainedBoundaryIndex) (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M)
    (hCCA : Set.ncard {e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M} ≤ n₀)
    (hCCB : Set.ncard {e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M} ≤ n₀)
    (hslab : ∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (haw : a ≤ w)
      (hwt : w ≤ t), v ≤ w → H.activeStage v = H.activeStage w →
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        A.pairEDist (hat := hat) B w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v))) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (StandardCap.transitionEnd + 11)))
            ((params.modelRadius - (StandardCap.transitionEnd + 10)) /
              (StandardCap.transitionEnd + 11) ^ 2)))
            (4 * (StandardCap.transitionEnd + 11) * (StandardCap.transitionEnd + 13))) ^ (2 * n₀) *
          (A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal (Λ * ((t : ℝ) - v))) :=
  pairEDist_window_of_largeCap_count records (fun e => (records e).old_eq_retained) hcan hε hD
    (fun e => (records e).hdisj) A B hΛ n₀ hclassA hclassB hCCA hCCB hslab

theorem pair_edist_window_of_crossing_count_record (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hCC : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (θbar : ℝ) (n₀ : ℕ), 0 < θbar ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        F.tower = S.tower → ∀ q : CutoffParameters,
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ B : ℝ, 0 < B → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ * B ≤ θbar →
      let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon), T₀ ≤ (t : ℝ) →
      ∀ Q : ℝ, (q.neckRadius t ^ 2)⁻¹ < Q →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
        (t : ℝ) - a ≤ θ / Q →
      ∀ (y : (H.stageAt t).Carrier)
        (A : BackwardPointTrace H
          (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) y),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) ≤ 2 * B * Q) →
        Set.ncard {e : Fin H.eventCount |
          ∃ (hf : H.activeStage a ≤ e.castSucc)
            (hl : e.succ ≤ H.activeStage t)
            (b : (H.event e).RetainedBoundaryIndex)
            (z : standardCapWindow params.modelRadius),
            StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)} ≤ n₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (θbar : ℝ) (n₀ : ℕ), 0 < θbar ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        F.tower = S.tower → ∀ q : CutoffParameters,
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ B : ℝ, 0 < B → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ * B ≤ θbar →
      let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon), T₀ ≤ (t : ℝ) →
      ∀ Q : ℝ, (q.neckRadius t ^ 2)⁻¹ < Q →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
        (t : ℝ) - a ≤ θ / Q →
      ∀ (y x : (H.stageAt t).Carrier)
        (A : BackwardPointTrace H
          (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) y)
        (A' : BackwardPointTrace H
          (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) ≤ 2 * B * Q) →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A'.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) ≤ 2 * B * Q) →
        params.modelAccuracy ≤ 1 / 2 → StandardCap.transitionEnd + 10 < params.modelRadius →
      ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ {X : ℝ≥0∞},
        (∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
          (hl : e.succ ≤ H.activeStage t),
          (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
            ((records n e).static b).window ''
              {y : standardCapWindow params.modelRadius |
                ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
          ∃ (b : (H.event e).RetainedBoundaryIndex)
            (z : standardCapWindow params.modelRadius),
            StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)) →
        (∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
          (hl : e.succ ≤ H.activeStage t),
          (∀ b, A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
            ((records n e).static b).window ''
              {y : standardCapWindow params.modelRadius |
                ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
          ∃ (b : (H.event e).RetainedBoundaryIndex)
            (z : standardCapWindow params.modelRadius),
            StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)) →
        (∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (haw : a ≤ w)
          (hwt : w ≤ t), v ≤ w → H.activeStage v = H.activeStage w →
          (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
            A.pairEDist (hat := hat) A' s has hst < X) →
          A.pairEDist (hat := hat) A' v hav hvt ≤
            A.pairEDist (hat := hat) A' w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v))) →
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
        (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
          A.pairEDist (hat := hat) A' s has hst < X) →
        A.pairEDist (hat := hat) A' v hav hvt ≤
          ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (StandardCap.transitionEnd + 11)))
              ((params.modelRadius - (StandardCap.transitionEnd + 10)) /
                (StandardCap.transitionEnd + 11) ^ 2)))
              (4 * (StandardCap.transitionEnd + 11) *
                (StandardCap.transitionEnd + 13))) ^ (2 * n₀) *
            (A.pairEDist (hat := hat) A' t hat le_rfl +
              ENNReal.ofReal (Λ * ((t : ℝ) - v))) := by
  have h := pairEDist_window_le_of_crossing_count P g hCC
  obtain ⟨ε₀, hε₀, θbar, n₀, hθbar, h⟩ := h
  refine ⟨ε₀, hε₀, θbar, n₀, hθbar, ?_⟩
  intro pBase Γf S F hT q hdiag hacc hrad hord params records h1 h2 h3 h4 h5 h6 h7 h8 B hB
  have hm := h S F hT q hdiag hacc hrad hord params records h1 h2 h3 h4 h5 h6 h7 h8 B hB
  obtain ⟨T₀, hT₀, hmain⟩ := hm
  refine ⟨T₀, hT₀, ?_⟩
  intro n θ hθ hθB H t ht Q hQ a hat hwin y x A A' hRA hRA' hε hD
  exact hmain n θ hθ hθB t ht Q hQ a hat hwin y x A A' hRA hRA' hε hD
    (fun e => (records n e).hdisj)

end DifferentialGeometry.RicciFlow.LongTime
