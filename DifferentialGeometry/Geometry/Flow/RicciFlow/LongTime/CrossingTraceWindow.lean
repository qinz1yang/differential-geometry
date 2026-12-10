module

public import DifferentialGeometry.Analysis.Estimates.ENNReal
public import DifferentialGeometry.Analysis.Calculus.SeedSurvivalBudget
public import DifferentialGeometry.Analysis.Calculus.UniformSeedWindowConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreConsequences
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineNodes
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MovingSpatialGradient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowDisjointness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeCapCrossing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceBallRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceCapAvoidance

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal Topology

section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
  {p q : (H.stageAt t).Carrier}

theorem pairEDist_window_of_largeCap_count_record
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hε : params.modelAccuracy ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < params.modelRadius)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {X : ℝ≥0∞} {M : ℝ} (n₀ : ℕ)
    (hclassA : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t),
      (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉ ((records e).static b).window ''
        {y : Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b : (H.event e).RetainedBoundaryIndex) (z : Neck.StaticCap.standardCapWindow params.modelRadius),
        Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ Neck.transitionEnd + 10 ∧
        ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M)
    (hclassB : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t),
      (∀ b, B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉ ((records e).static b).window ''
        {y : Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b : (H.event e).RetainedBoundaryIndex) (z : Neck.StaticCap.standardCapWindow params.modelRadius),
        Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ Neck.transitionEnd + 10 ∧
        ((records e).static b).window z = B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M)
    (hCCA : Set.ncard {e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : Neck.StaticCap.standardCapWindow params.modelRadius),
        Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ Neck.transitionEnd + 10 ∧
        ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M} ≤ n₀)
    (hCCB : Set.ncard {e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : Neck.StaticCap.standardCapWindow params.modelRadius),
        Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ Neck.transitionEnd + 10 ∧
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
        ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (Neck.transitionEnd + 11)))
            ((params.modelRadius - (Neck.transitionEnd + 10)) /
              (Neck.transitionEnd + 11) ^ 2)))
            (4 * (Neck.transitionEnd + 11) * (Neck.transitionEnd + 13))) ^ (2 * n₀) *
          (A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal (Λ * ((t : ℝ) - v))) :=
  pairEDist_window_of_largeCap_count records (fun e => (records e).old_eq_retained) hcan hε hD
    (fun e => (records e).hdisj) A B hΛ n₀ hclassA hclassB hCCA hCCB hslab

theorem pair_edist_window_of_crossing_count_record (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hCC : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (θbar : ℝ) (n₀ : ℕ), 0 < θbar ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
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
            (z : Neck.StaticCap.standardCapWindow params.modelRadius),
            Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ Neck.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)} ≤ n₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (θbar : ℝ) (n₀ : ℕ), 0 < θbar ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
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
        params.modelAccuracy ≤ 1 / 2 → Neck.transitionEnd + 10 < params.modelRadius →
      ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ {X : ℝ≥0∞},
        (∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
          (hl : e.succ ≤ H.activeStage t),
          (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
            ((records n e).static b).window ''
              {y : Neck.StaticCap.standardCapWindow params.modelRadius |
                ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
          ∃ (b : (H.event e).RetainedBoundaryIndex)
            (z : Neck.StaticCap.standardCapWindow params.modelRadius),
            Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ Neck.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)) →
        (∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
          (hl : e.succ ≤ H.activeStage t),
          (∀ b, A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
            ((records n e).static b).window ''
              {y : Neck.StaticCap.standardCapWindow params.modelRadius |
                ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
          ∃ (b : (H.event e).RetainedBoundaryIndex)
            (z : Neck.StaticCap.standardCapWindow params.modelRadius),
            Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ Neck.transitionEnd + 10 ∧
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
          ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (Neck.transitionEnd + 11)))
              ((params.modelRadius - (Neck.transitionEnd + 10)) /
                (Neck.transitionEnd + 11) ^ 2)))
              (4 * (Neck.transitionEnd + 11) *
                (Neck.transitionEnd + 13))) ^ (2 * n₀) *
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

end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
  {p q : (H.stageAt t).Carrier}

theorem exists_left_pair_distance_window_mul
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {c X : ℝ≥0∞} (hc : 1 ≤ c)
    (v : Icc (0 : ℝ) H.horizon) (hav : a < v) (hvt : v ≤ t)
    (hev : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t), H.time e.succ = (v : ℝ) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[<] H.time e.succ,
        riemannianEDistOf (H.stageMetric e.castSucc s)
            (A.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl))
            (B.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl)) ≤
          c * riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
            (A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl)
            (B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl) + ENNReal.ofReal δ)
    (hpost : c * A.pairEDist (hat := hat) B v hav.le hvt < X) :
    ∃ d ∈ Ico (a : ℝ) (v : ℝ),
      ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        d < (w : ℝ) → w < v → A.pairEDist (hat := hat) B w haw hwt < X := by
  by_cases hage : H.time (H.activeStage v) < (v : ℝ)
  · have hpost1 : A.pairEDist (hat := hat) B v hav.le hvt < X :=
      (le_mul_of_one_le_left zero_le hc).trans_lt hpost
    obtain ⟨d, hd, hnear⟩ := H.exists_stage_left_window v hage
      (A.point (H.activeStage v) (H.activeStage_mono hav.le) (H.activeStage_mono hvt))
      (B.point (H.activeStage v) (H.activeStage_mono hav.le) (H.activeStage_mono hvt)) hpost1
    refine ⟨max (a : ℝ) d, ⟨le_max_left _ _, max_lt hav hd.2⟩, ?_⟩
    intro w haw hwt hdw hwv
    have hdw' : d < (w : ℝ) := (le_max_right _ _).trans_lt hdw
    have hact : H.activeStage w = H.activeStage v :=
      H.activeStage_eq_of_time_le w v (hd.1.trans hdw'.le) hwv.le
    rw [pairEDist_eq_of_activeStage A B w haw hwt _ hact
      ((H.activeStage_mono hav.le)) (H.activeStage_mono hvt)]
    exact hnear w ⟨hdw', hwv⟩
  · have hbirth : H.time (H.activeStage v) = (v : ℝ) :=
      le_antisymm (H.activeStage_time_le v) (le_of_not_gt hage)
    have hnzero : H.activeStage v ≠ 0 := by
      intro hz
      have hvzero : (v : ℝ) = 0 := by simpa only [hz, H.time_zero] using hbirth.symm
      have hav' : (a : ℝ) < v := hav
      linarith [a.2.1]
    obtain ⟨e, he⟩ := Fin.exists_succ_eq_of_ne_zero hnzero
    have htime : H.time e.succ = (v : ℝ) := by rw [he]; exact hbirth
    have hf : H.activeStage a ≤ e.castSucc :=
      Fin.le_castSucc_iff.mpr (H.time_strictMono.lt_iff_lt.mp
        (((H.activeStage_time_le a).trans_lt hav).trans_eq htime.symm))
    have hl : e.succ ≤ H.activeStage t := he.le.trans (H.activeStage_mono hvt)
    have hpost' : c * riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
        (A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl)
        (B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl) < X := by
      rw [htime]
      rwa [pairEDist_eq_of_activeStage A B v hav.le hvt e.succ he.symm
        (hf.trans e.castSucc_lt_succ.le) hl] at hpost
    obtain ⟨r, hr, hrX⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hpost'
    have hδ : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
    have hevr := hev e hf hl htime (r : ℝ) hδ
    obtain ⟨l, hlτ, hlI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hevr
    have hcs : H.time e.castSucc < H.time e.succ := H.time_strictMono e.castSucc_lt_succ
    let d := max (H.time e.castSucc) l
    have hdτ : d < H.time e.succ := max_lt hcs hlτ
    have hdv : d < (v : ℝ) := hdτ.trans_eq htime
    refine ⟨max (a : ℝ) d, ⟨le_max_left _ _, max_lt hav hdv⟩, ?_⟩
    intro w haw hwt hdw hwv
    have hdw' : d < (w : ℝ) := (le_max_right _ _).trans_lt hdw
    have hwτ : (w : ℝ) < H.time e.succ := (show (w : ℝ) < v from hwv).trans_eq htime.symm
    have hact : H.activeStage w = e.castSucc :=
      H.activeStage_eq_castSucc e w ((le_max_left _ _).trans hdw'.le) hwτ
    rw [pairEDist_eq_of_activeStage A B w haw hwt e.castSucc hact hf
      (e.castSucc_lt_succ.le.trans hl)]
    have hmem := hlI ⟨(le_max_right _ _).trans_lt hdw', hwτ⟩
    refine lt_of_le_of_lt hmem ?_
    rw [ENNReal.ofReal_coe_nnreal]
    exact hrX

theorem pair_distance_of_unexited_suffix_mul
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {c K X : ℝ≥0∞} (hc : 1 ≤ c) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hev : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a < v) (_hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t), H.time e.succ = (v : ℝ) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[<] H.time e.succ,
        riemannianEDistOf (H.stageMetric e.castSucc s)
            (A.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl))
            (B.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl)) ≤
          c * riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
            (A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl)
            (B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl) + ENNReal.ofReal δ)
    (hmargin : c * (K * (A.pairEDist (hat := hat) B t hat le_rfl +
      ENNReal.ofReal (Λ * ((t : ℝ) - a)))) < X)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        K * (A.pairEDist (hat := hat) B t hat le_rfl +
          ENNReal.ofReal (Λ * ((t : ℝ) - v)))) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      A.pairEDist (hat := hat) B v hav hvt < X ∧
        A.pairEDist (hat := hat) B v hav hvt ≤
          K * (A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal (Λ * ((t : ℝ) - v))) := by
  classical
  let D : ℝ → ℝ≥0∞ := fun s => if hs : s ∈ Icc (a : ℝ) (t : ℝ) then
    A.pairEDist (hat := hat) B
      ⟨s, a.2.1.trans hs.1, hs.2.trans t.2.2⟩ hs.1 hs.2 else 0
  have hDval (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) :
      D v = A.pairEDist (hat := hat) B v hav hvt := by
    simp only [D, dite_eq_left (show (v : ℝ) ∈ Icc (a : ℝ) (t : ℝ) from ⟨hav, hvt⟩)]
  have hmono (s : ℝ) (hs : (a : ℝ) ≤ s) :
      K * (D t + ENNReal.ofReal (Λ * ((t : ℝ) - s))) ≤
        K * (D t + ENNReal.ofReal (Λ * ((t : ℝ) - a))) :=
    mul_le_mul_right (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hs _) hΛ))) _
  have hmarginD : c * (K * (D t + ENNReal.ofReal (Λ * ((t : ℝ) - a)))) < X := by
    rw [hDval t hat le_rfl]
    exact hmargin
  have hstep (s : ℝ) (hs : s ∈ Icc (a : ℝ) (t : ℝ))
      (hstay : ∀ w ∈ Ioo s (t : ℝ), D w < X) :
      D s ≤ K * (D t + ENNReal.ofReal (Λ * ((t : ℝ) - s))) := by
    let v : Icc (0 : ℝ) H.horizon := ⟨s, a.2.1.trans hs.1, hs.2.trans t.2.2⟩
    have hb := hbound v hs.1 hs.2 (fun w haw hwt hvw hwt' => by
      rw [← hDval w haw hwt]
      exact hstay w ⟨hvw, hwt'⟩)
    simpa only [← hDval v hs.1 hs.2, ← hDval t hat le_rfl] using hb
  have hcD (s : ℝ) (hs : s ∈ Icc (a : ℝ) (t : ℝ))
      (hstay : ∀ w ∈ Ioo s (t : ℝ), D w < X) : c * D s < X :=
    ((mul_le_mul_right ((hstep s hs hstay).trans (hmono s hs.1)) c)).trans_lt hmarginD
  have hDlt (s : ℝ) (hs : s ∈ Icc (a : ℝ) (t : ℝ))
      (hstay : ∀ w ∈ Ioo s (t : ℝ), D w < X) : D s < X :=
    (le_mul_of_one_le_left zero_le hc).trans_lt (hcD s hs hstay)
  let S : Set ℝ := {s | a ≤ s ∧ s ≤ t ∧ ∀ w ∈ Icc s (t : ℝ), D w < X}
  have htS : (t : ℝ) ∈ S := by
    refine ⟨hat, le_rfl, ?_⟩
    intro w hw
    obtain rfl : w = (t : ℝ) := le_antisymm hw.2 hw.1
    exact hDlt _ ⟨hat, le_rfl⟩ (fun w hw => absurd hw.2 (not_lt_of_gt hw.1))
  have hne : S.Nonempty := ⟨t, htS⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1⟩
  have hastar : (a : ℝ) ≤ sInf S := le_csInf hne fun s hs => hs.1
  have hstart : sInf S ≤ (t : ℝ) := csInf_le hbdd htS
  have hup : ∀ w ∈ Ioc (sInf S) (t : ℝ), D w < X := by
    intro w hw
    obtain ⟨s, hsS, hsw⟩ := exists_lt_of_csInf_lt hne hw.1
    exact hsS.2.2 w ⟨hsw.le, hw.2⟩
  have hupo : ∀ w ∈ Ioo (sInf S) (t : ℝ), D w < X := fun w hw => hup w ⟨hw.1, hw.2.le⟩
  have hstar_lt : D (sInf S) < X := hDlt _ ⟨hastar, hstart⟩ hupo
  have hstarS : sInf S ∈ S := by
    refine ⟨hastar, hstart, ?_⟩
    intro w hw
    rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h]
      exact hstar_lt
    · exact hup w ⟨h, hw.2⟩
  have hstar_eq : sInf S = (a : ℝ) := by
    by_contra hneq
    have hlt : (a : ℝ) < sInf S := lt_of_le_of_ne hastar (Ne.symm hneq)
    let v : Icc (0 : ℝ) H.horizon :=
      ⟨sInf S, a.2.1.trans hastar, hstart.trans t.2.2⟩
    have hstayv : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X := by
      intro w haw hwt hvw hwt'
      rw [← hDval w haw hwt]
      exact hupo w ⟨hvw, hwt'⟩
    have hpost : c * A.pairEDist (hat := hat) B v hlt.le hstart < X := by
      rw [← hDval v hlt.le hstart]
      exact hcD _ ⟨hastar, hstart⟩ hupo
    obtain ⟨d, hd, hnear⟩ := exists_left_pair_distance_window_mul (hat := hat) A B hc
      v hlt hstart (fun e hf hl he => hev v hlt hstart hstayv e hf hl he) hpost
    let d' := (d + sInf S) / 2
    have hdd' : d < d' := by dsimp [d']; linarith [hd.2]
    have hd's : d' < sInf S := by dsimp [d']; linarith [hd.2]
    have had' : (a : ℝ) ≤ d' := hd.1.trans hdd'.le
    have hd'S : d' ∈ S := by
      refine ⟨had', hd's.le.trans hstart, ?_⟩
      intro w hw
      rcases lt_or_ge w (sInf S) with hwlt | hwge
      · let u : Icc (0 : ℝ) H.horizon :=
          ⟨w, a.2.1.trans (had'.trans hw.1), hw.2.trans t.2.2⟩
        rw [hDval u (had'.trans hw.1) hw.2]
        exact hnear u (had'.trans hw.1) hw.2 (hdd'.trans_le hw.1) hwlt
      · exact hstarS.2.2 w ⟨hwge, hw.2⟩
    have := csInf_le hbdd hd'S
    exact (not_lt_of_ge this) hd's
  intro v hav hvt
  have hstay : ∀ w ∈ Icc (a : ℝ) (t : ℝ), D w < X := by
    simpa only [hstar_eq] using hstarS.2.2
  refine ⟨?_, hbound v hav hvt ?_⟩
  · rw [← hDval v hav hvt]
    exact hstay v ⟨hav, hvt⟩
  · intro w haw hwt _ _
    rw [← hDval w haw hwt]
    exact hstay w ⟨haw, hwt⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_right_sameStage {H : EventData.ObservedHistory.{u}}
    (v t : Icc (0 : ℝ) H.horizon) (hvt : v < t) :
    ∃ v' : Icc (0 : ℝ) H.horizon, v < v' ∧ v' < t ∧ H.activeStage v' = H.activeStage v := by
  have hnext : ∃ τ : ℝ, (v : ℝ) < τ ∧ τ ≤ t ∧
      ∀ e : Fin H.eventCount, H.activeStage v = e.castSucc → τ ≤ H.time e.succ := by
    by_cases hc : ∃ e : Fin H.eventCount, H.activeStage v = e.castSucc
    · obtain ⟨e, he⟩ := hc
      refine ⟨min (t : ℝ) (H.time e.succ),
        lt_min hvt (H.lt_time_succ_of_activeStage_eq v e he), min_le_left _ _, ?_⟩
      intro e' he'
      obtain rfl : e = e' := Fin.castSucc_injective _ (he.symm.trans he')
      exact min_le_right _ _
    · exact ⟨t, hvt, le_rfl, fun e he => absurd ⟨e, he⟩ hc⟩
  obtain ⟨τ, hvτ, hτt, hτ⟩ := hnext
  let v' : Icc (0 : ℝ) H.horizon :=
    ⟨((v : ℝ) + τ) / 2, by linarith [v.2.1], by linarith [t.2.2]⟩
  have h1 : (v : ℝ) < v' := by change (v : ℝ) < ((v : ℝ) + τ) / 2; linarith
  have h2 : ((v' : ℝ)) < τ := by change ((v : ℝ) + τ) / 2 < τ; linarith
  refine ⟨v', h1, h2.trans_le hτt, ?_⟩
  exact H.activeStage_eq_of_regular_stage v' (H.activeStage v)
    ((H.activeStage_time_le v).trans h1.le) (fun e he => h2.trans_le (hτ e he))

theorem one_le_cbuf (D : ℝ) :
    (1 : ℝ) ≤ max (1 + 4 * (22 / min (1 / (2 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11)))
          ((D - (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)) /
            (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) ^ 2)))
        (4 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) * (DifferentialGeometry.Geometry.Neck.transitionEnd + 13)) := by
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  refine le_max_of_le_right ?_
  nlinarith

theorem crossing_class_of_good_suffix {ε₀ : ℝ}
    (hprotect : ∀ {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
        {p : (H.stageAt t).Carrier}
        (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) p)
        {params : CutoffParameters}
        (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params),
        params.modelAccuracy ≤ ε₀ → 2 ≤ params.modelOrder →
        (∀ e b, ((records e).static b).hasCanonicalWindow) →
        DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius →
        ∀ {ε C1 C2 q M s : ℝ} {Ctime : ℝ≥0}, 0 < M → q ≤ M →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          s < (v : ℝ) → (v : ℝ) < t →
          q ≤ metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) →
          H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime v
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))) →
        metricScalarAt (H.stageMetric (H.activeStage t) t) p ≤ M →
        Ctime * M * ((t : ℝ) - s) ≤ 1 / 2 →
        ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
          (hl : e.succ ≤ H.activeStage t), s ≤ H.time e.succ →
          ∀ b, 4 * M < ((records e).static b).neck.scale →
          A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
            ((records e).static b).window ''
              {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
                ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {p : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hacc : params.modelAccuracy ≤ ε₀) (hm : 2 ≤ params.modelOrder)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
    (hCE : ∀ (e : Fin H.eventCount) (pm : (H.stage e.castSucc).Carrier)
      (pp : (H.stage e.succ).Carrier), (H.event e).RegularCrossing pm pp →
      ∀ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
        ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd → ((records e).static b).window z ≠ pp)
    {ε C1 C2 q M s : ℝ} {Ctime : ℝ≥0} (hM : 0 < M) (hqM : q ≤ M)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      s < (v : ℝ) → (v : ℝ) < t →
      q ≤ metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) →
      H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime v
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)))
    (hscalar : metricScalarAt (H.stageMetric (H.activeStage t) t) p ≤ M)
    (htime : Ctime * M * ((t : ℝ) - s) ≤ 1 / 2)
    (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
    (hl : e.succ ≤ H.activeStage t) (hse : s ≤ H.time e.succ) :
    (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉ ((records e).static b).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∨
    ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
      DifferentialGeometry.Geometry.Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
      ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
      ((records e).static b).neck.scale ≤ 4 * M := by
  by_cases hin : ∃ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∈
      ((records e).static b).window ''
        {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}
  · obtain ⟨b, z, hz, hzeq⟩ := hin
    refine Or.inr ⟨b, z, ?_, hz, hzeq, ?_⟩
    · by_contra hle
      exact hCE e _ _ (A.crossing e hf hl) b z (le_of_not_gt hle) hzeq
    · by_contra hlt
      exact hprotect hat A records hacc hm hcan hD hM hqM hgood hscalar htime e hf hl hse b
        (lt_of_not_ge hlt) ⟨z, hz, hzeq⟩
  · exact Or.inl fun b hb => hin ⟨b, hb⟩

theorem exists_pair_firstExit_native :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
        {p q : (H.stageAt t).Carrier}
        (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) p)
        (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) q)
        {params : CutoffParameters}
        (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
        (_hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
        (_hacc : params.modelAccuracy ≤ ε₀) (_hm : 2 ≤ params.modelOrder)
        (_hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
        (_hCE : ∀ (e : Fin H.eventCount) (pm : (H.stage e.castSucc).Carrier)
          (pp : (H.stage e.succ).Carrier), (H.event e).RegularCrossing pm pp →
          ∀ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd → ((records e).static b).window z ≠ pp)
        (n₀ : ℕ) {Cb : ℝ}
        (_hCb : Cb = max (1 + 4 * (22 / min (1 / (2 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11)))
          ((params.modelRadius - (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)) /
            (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) ^ 2)))
          (4 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) * (DifferentialGeometry.Geometry.Neck.transitionEnd + 13)))
        {ε C1 C2 qcan M Q a₀ K : ℝ} {Ctime Cgrad : ℝ≥0} (_hM : 0 < M) (_hqM : qcan ≤ M)
        (_hscalarA : metricScalarAt (H.stageMetric (H.activeStage t) t) p ≤ M)
        (_hscalarB : metricScalarAt (H.stageMetric (H.activeStage t) t) q ≤ M)
        (_htime : Ctime * M * ((t : ℝ) - a) ≤ 1 / 2)
        (_hcount : ∀ (a' : Icc (0 : ℝ) H.horizon) (_haa' : a ≤ a') (ha't : a' ≤ t)
          (y : (H.stageAt t).Carrier)
          (A' : BackwardPointTrace H (H.activeStage a') (H.activeStage t)
            (H.activeStage_mono ha't) y),
          (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a' ≤ v) (hvt : v ≤ t),
            metricScalarAt (H.stageMetric (H.activeStage v) v)
              (A'.point (H.activeStage v) (H.activeStage_mono hav)
                (H.activeStage_mono hvt)) ≤ 2 * M) →
          Set.ncard {e : Fin H.eventCount | ∃ (hf : H.activeStage a' ≤ e.castSucc)
            (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
            (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            DifferentialGeometry.Geometry.Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
            ((records e).static b).window z =
              A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records e).static b).neck.scale ≤ 4 * M} ≤ n₀)
        {ℓ : ℝ} (_hℓ : 0 < ℓ) {X : ℝ≥0∞}
        (_ha₀ : 0 ≤ a₀) (_hQ : 0 < Q) (_hlate : 1 ≤ Q * (a : ℝ))
        (_hspace : (Cgrad : ℝ) * ℓ * Real.sqrt (2 * M) ≤ 1 / 4)
        (_hKℓ : K * ℓ ^ 2 ≤ 1)
        (_hK : 2 * Real.sqrt 3 * (4 * M / Q + max (8 * M / Q) (2 * Real.exp 4)) * Q ≤ K)
        (_hmargin : ENNReal.ofReal Cb * (ENNReal.ofReal Cb ^ (2 * n₀) *
          (A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - a)))) < X)
        (_hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → ∀ z : (H.stageAt w).Carrier,
            (z = A.point (H.activeStage w) (H.activeStage_mono haw)
                (H.activeStage_mono hwt) ∨
              z = B.point (H.activeStage w) (H.activeStage_mono haw)
                (H.activeStage_mono hwt)) →
            qcan ≤ metricScalarAt (H.stageMetric (H.activeStage w) w) z →
            H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime w z)
        (_hgrad : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → H.time (H.activeStage w) < (w : ℝ) →
            ∀ z : (H.stageAt w).Carrier,
            (z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (A.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) (2 * ℓ) ∨
              z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (B.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) (2 * ℓ)) →
            qcan < metricScalarAt (H.stageMetric (H.activeStage w) w) z →
            ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ)
                (metricScalarAt (H.stageMetric (H.activeStage w) w)) z ξ)| ≤
                Cgrad * metricScalarAt (H.stageMetric (H.activeStage w) w) z *
                  Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage w) w) z) *
                  Real.sqrt ((H.stageMetric (H.activeStage w) w).inner z ξ ξ))
        (_hpin : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → H.time (H.activeStage w) < (w : ℝ) →
            ∀ z : (H.stageAt w).Carrier,
            (z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (A.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) ℓ ∨
              z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (B.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) ℓ) →
            InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage w) w) (a₀ + w) z),
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          A.pairEDist (hat := hat) B v hav hvt < X ∧
            A.pairEDist (hat := hat) B v hav hvt ≤
              ENNReal.ofReal Cb ^ (2 * n₀) * (A.pairEDist (hat := hat) B t hat le_rfl +
                ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v))) := by
  obtain ⟨εcap, hεcap, hprotect⟩ :=
    BackwardPointTrace.exists_trace_protection_of_good_suffix.{u}
  refine ⟨min εcap (1 / 2), lt_min hεcap (by norm_num), ?_⟩
  intro H a t hat p q A B params records hcan hacc hm hD hCE n₀ Cb hCb ε C1 C2 qcan M Q a₀ K
    Ctime Cgrad hM hqM hscalarA hscalarB htime hcount ℓ hℓ X ha₀ hQ hlate hspace hKℓ hK
    hmargin hgood hgrad hpin
  have haccCap : params.modelAccuracy ≤ εcap := hacc.trans (min_le_left _ _)
  have haccHalf : params.modelAccuracy ≤ 1 / 2 := hacc.trans (min_le_right _ _)
  have hCb1 : (1 : ℝ) ≤ Cb := hCb ▸ one_le_cbuf params.modelRadius
  have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Cb := by
    rw [← _root_.ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hCb1
  have hK1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Cb ^ (2 * n₀) := one_le_pow₀ hc
  have hΛ : (0 : ℝ) ≤ 8 / ℓ := div_nonneg (by norm_num) hℓ.le
  have htimeV (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) :
      Ctime * M * ((t : ℝ) - v) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ v from hav) (t : ℝ))
      (mul_nonneg Ctime.coe_nonneg hM.le)).trans htime
  have hdt : A.pairEDist (hat := hat) B t hat le_rfl < X := by
    refine lt_of_le_of_lt ?_ hmargin
    exact le_self_add.trans ((le_mul_of_one_le_left zero_le hK1).trans
      (le_mul_of_one_le_left zero_le hc))
  have hRicJ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (hstay : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X)
      (j : Fin (H.eventCount + 1)) (hf : H.activeStage a ≤ j)
      (hl : j ≤ H.activeStage t) (s : ℝ) (hvs : (v : ℝ) < s) (hjs : H.time j < s)
      (hst : s < t) (hnext : ∀ e : Fin H.eventCount, j = e.castSucc → s < H.time e.succ)
      (z : (H.stage j).Carrier) (ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z)
      (hz : riemannianEDistOf (H.stageMetric j s) (A.point j hf hl) z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (H.stageMetric j s) (B.point j hf hl) z < ENNReal.ofReal ℓ) :
      ricciTensor (H.stageMetric j s) z ξ ξ ≤ (3 / ℓ ^ 2) * (H.stageMetric j s).inner z ξ ξ := by
    let w : Icc (0 : ℝ) H.horizon := ⟨s, v.2.1.trans hvs.le, hst.le.trans t.2.2⟩
    have haw : a ≤ w := (show (a : ℝ) ≤ v from hav).trans hvs.le
    have hwt : w ≤ t := hst.le
    have hact : H.activeStage w = j :=
      H.activeStage_eq_of_regular_stage w j hjs.le hnext
    subst j
    have hlateW : 1 ≤ Q * (w : ℝ) :=
      hlate.trans (mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ w from haw) hQ.le)
    rcases hz with hz | hz
    · exact A.ricci_on_ball_of_good_suffix hat hM hqM
        (fun u hau hut hvu hutlt hR =>
          hgood v hav hvt hstay u hau hut hvu hutlt _ (Or.inl rfl) hR)
        hscalarA (htimeV v hav) w haw hvs hwt hjs
        (fun y hy hR η => hgrad v hav hvt hstay w haw hwt hvs hst hjs y (Or.inl hy) hR η)
        ha₀ hQ hlateW hℓ hspace hKℓ hK z
        (hpin v hav hvt hstay w haw hwt hvs hst hjs z (Or.inl hz)) hz ξ
    · exact B.ricci_on_ball_of_good_suffix hat hM hqM
        (fun u hau hut hvu hutlt hR =>
          hgood v hav hvt hstay u hau hut hvu hutlt _ (Or.inr rfl) hR)
        hscalarB (htimeV v hav) w haw hvs hwt hjs
        (fun y hy hR η => hgrad v hav hvt hstay w haw hwt hvs hst hjs y (Or.inr hy) hR η)
        ha₀ hQ hlateW hℓ hspace hKℓ hK z
        (hpin v hav hvt hstay w haw hwt hvs hst hjs z (Or.inr hz)) hz ξ
  have hslabAB (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (hstay : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X)
      (v₁ w : Icc (0 : ℝ) H.horizon) (hav₁ : a ≤ v₁) (hv₁t : v₁ ≤ t) (haw : a ≤ w)
      (hwt : w ≤ t) (hvv₁ : v ≤ v₁) (hv₁w : v₁ ≤ w)
      (hsame : H.activeStage v₁ = H.activeStage w) :
      A.pairEDist (hat := hat) B v₁ hav₁ hv₁t ≤
        A.pairEDist (hat := hat) B w haw hwt +
          ENNReal.ofReal ((8 / ℓ) * ((w : ℝ) - v₁)) := by
    rw [pairEDist_eq_of_activeStage A B v₁ hav₁ hv₁t (H.activeStage w) hsame
      (H.activeStage_mono haw) (H.activeStage_mono hwt)]
    have hk : H.time (H.activeStage w) ≤ v₁ := hsame ▸ H.activeStage_time_le v₁
    exact H.smooth_distance_distortion (H.activeStage w) hℓ hv₁w hk
      (H.lt_time_succ_of_activeStage_eq w) w.2.2 _ _
      (fun s hs z ξ hz => hRicJ v hav hvt hstay (H.activeStage w)
        (H.activeStage_mono haw) (H.activeStage_mono hwt) s
        ((show (v : ℝ) ≤ v₁ from hvv₁).trans_lt hs.1) (hk.trans_lt hs.1)
        (hs.2.trans_le hwt)
        (fun e he => hs.2.trans (H.lt_time_succ_of_activeStage_eq w e he)) z ξ hz)
  have hgoodA (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (hstay : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) :
      ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        (v : ℝ) < w → (w : ℝ) < t →
        qcan ≤ metricScalarAt (H.stageMetric (H.activeStage w) w)
          (A.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwt)) →
        H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime w
          (A.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwt)) :=
    fun w haw hwt hvw hwtlt hR => hgood v hav hvt hstay w haw hwt hvw hwtlt _ (Or.inl rfl) hR
  have hgoodB (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (hstay : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) :
      ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        (v : ℝ) < w → (w : ℝ) < t →
        qcan ≤ metricScalarAt (H.stageMetric (H.activeStage w) w)
          (B.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwt)) →
        H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime w
          (B.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwt)) :=
    fun w haw hwt hvw hwtlt hR => hgood v hav hvt hstay w haw hwt hvw hwtlt _ (Or.inr rfl) hR
  have hev : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a < v) (_hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t), H.time e.succ = (v : ℝ) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[<] H.time e.succ,
        riemannianEDistOf (H.stageMetric e.castSucc s)
            (A.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl))
            (B.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl)) ≤
          ENNReal.ofReal Cb * riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
            (A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl)
            (B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl) + ENNReal.ofReal δ := by
    intro v hav hvt hstay e hf hl he δ hδ
    have hclA := crossing_class_of_good_suffix hprotect hat A records haccCap hm hcan hD
      hCE hM hqM (hgoodA v hav.le hvt hstay) hscalarA (htimeV v hav.le) e hf hl he.ge
    have hclB := crossing_class_of_good_suffix hprotect hat B records haccCap hm hcan hD
      hCE hM hqM (hgoodB v hav.le hvt hstay) hscalarB (htimeV v hav.le) e hf hl he.ge
    have hpb : (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
        {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∨
        ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
          DifferentialGeometry.Geometry.Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
          ((records e).static b₀).window x = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl :=
      hclA.imp id fun ⟨b, z, h1, h2, h3, _⟩ => ⟨b, z, h1, h2, h3⟩
    have hqb : (∀ b, B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
        {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∨
        ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
          DifferentialGeometry.Geometry.Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
          ((records e).static b₀).window x = B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl :=
      hclB.imp id fun ⟨b, z, h1, h2, h3, _⟩ => ⟨b, z, h1, h2, h3⟩
    have h := EventData.ObservedHistory.surgery_no_shortcut_buffer_of_record H e (records e)
      (hcan e) haccHalf hD (A.crossing e hf hl) (B.crossing e hf hl) hpb hqb hδ
    rw [← hCb] at h
    exact h
  have hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        ENNReal.ofReal Cb ^ (2 * n₀) * (A.pairEDist (hat := hat) B t hat le_rfl +
          ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v))) := by
    intro v hav hvt hstay
    rcases eq_or_lt_of_le hvt with hveq | hvlt
    · have hv : v = t := hveq
      subst hv
      exact le_self_add.trans (le_mul_of_one_le_left zero_le hK1)
    obtain ⟨v', hvv', hv't, hstage⟩ := exists_right_sameStage v t hvlt
    have hav' : a ≤ v' := hav.trans hvv'.le
    let A' := A.restrictFirst (H.activeStage_mono hav') (H.activeStage_mono hv't.le)
    let B' := B.restrictFirst (H.activeStage_mono hav') (H.activeStage_mono hv't.le)
    have hRA : ∀ (w : Icc (0 : ℝ) H.horizon) (hv'w : v' ≤ w) (hwt : w ≤ t),
        metricScalarAt (H.stageMetric (H.activeStage w) w)
          (A'.point (H.activeStage w) (H.activeStage_mono hv'w) (H.activeStage_mono hwt)) ≤
            2 * M := fun w hv'w hwt =>
      A.scalar_le_two_mul_of_good_suffix hat hM hqM (hgoodA v hav hvt hstay) hscalarA
        (htimeV v hav) w (hav'.trans hv'w) (hvv'.trans_le hv'w) hwt
    have hRB : ∀ (w : Icc (0 : ℝ) H.horizon) (hv'w : v' ≤ w) (hwt : w ≤ t),
        metricScalarAt (H.stageMetric (H.activeStage w) w)
          (B'.point (H.activeStage w) (H.activeStage_mono hv'w) (H.activeStage_mono hwt)) ≤
            2 * M := fun w hv'w hwt =>
      B.scalar_le_two_mul_of_good_suffix hat hM hqM (hgoodB v hav hvt hstay) hscalarB
        (htimeV v hav) w (hav'.trans hv'w) (hvv'.trans_le hv'w) hwt
    have hclassA : ∀ (e : Fin H.eventCount) (hf : H.activeStage v' ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t),
        (∀ b, A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
          {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∨
        ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
          DifferentialGeometry.Geometry.Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
          ((records e).static b).window z = A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
          ((records e).static b).neck.scale ≤ 4 * M := fun e hf hl =>
      crossing_class_of_good_suffix hprotect hat A records haccCap hm hcan hD hCE hM hqM
        (hgoodA v hav hvt hstay) hscalarA (htimeV v hav) e
        ((H.activeStage_mono hav').trans hf) hl
        ((show (v : ℝ) ≤ v' from hvv'.le).trans
          (lt_time_succ_of_activeStage_le H v' e hf).le)
    have hclassB : ∀ (e : Fin H.eventCount) (hf : H.activeStage v' ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t),
        (∀ b, B'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
          {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∨
        ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
          DifferentialGeometry.Geometry.Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
          ((records e).static b).window z = B'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
          ((records e).static b).neck.scale ≤ 4 * M := fun e hf hl =>
      crossing_class_of_good_suffix hprotect hat B records haccCap hm hcan hD hCE hM hqM
        (hgoodB v hav hvt hstay) hscalarB (htimeV v hav) e
        ((H.activeStage_mono hav').trans hf) hl
        ((show (v : ℝ) ≤ v' from hvv'.le).trans
          (lt_time_succ_of_activeStage_le H v' e hf).le)
    have hstay' : ∀ (s : Icc (0 : ℝ) H.horizon) (has : v' ≤ s) (hst : s ≤ t), v' < s →
        A'.pairEDist (hat := hv't.le) B' s has hst < X := by
      intro s has hst hvs
      rcases eq_or_lt_of_le hst with hseq | hslt
      · have hs : s = t := hseq
        subst hs
        exact hdt
      · exact hstay s (hav'.trans has) hst (hvv'.trans hvs) hslt
    have hchain := pairEDist_window_of_largeCap_count_record records hcan haccHalf hD
      A' B' hΛ n₀ hclassA hclassB (hcount v' hav' hv't.le p A' hRA)
      (hcount v' hav' hv't.le q B' hRB)
      (fun v₁ w hv'v₁ hv₁t hv'w hwt hv₁w hsame _ =>
        hslabAB v hav hvt hstay v₁ w (hav'.trans hv'v₁) hv₁t (hav'.trans hv'w) hwt
          (hvv'.le.trans hv'v₁) hv₁w hsame)
      v' le_rfl hv't.le hstay'
    rw [← hCb] at hchain
    have hstep := hslabAB v hav hvt hstay v v' hav hvt hav' hv't.le le_rfl hvv'.le
      hstage.symm
    have hsplit : ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v)) =
        ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v')) +
          ENNReal.ofReal ((8 / ℓ) * ((v' : ℝ) - v)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hΛ (sub_nonneg.mpr hv't.le))
        (mul_nonneg hΛ (sub_nonneg.mpr hvv'.le))]
      congr 1
      ring
    calc A.pairEDist (hat := hat) B v hav hvt
        ≤ A.pairEDist (hat := hat) B v' hav' hv't.le +
            ENNReal.ofReal ((8 / ℓ) * ((v' : ℝ) - v)) := hstep
      _ ≤ ENNReal.ofReal Cb ^ (2 * n₀) * (A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v'))) +
            ENNReal.ofReal Cb ^ (2 * n₀) * ENNReal.ofReal ((8 / ℓ) * ((v' : ℝ) - v)) :=
          add_le_add hchain (le_mul_of_one_le_left zero_le hK1)
      _ = ENNReal.ofReal Cb ^ (2 * n₀) * (A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v))) := by
          rw [hsplit, ← mul_add, add_assoc]
  exact pair_distance_of_unexited_suffix_mul A B hc hΛ hev hmargin hbound

end DifferentialGeometry.RicciFlow.LongTime

end
end

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem trace_window_of_crossing_control (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hCC : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (θbar : ℝ) (n₀ : ℕ), 0 < θbar ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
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
            (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            DifferentialGeometry.Geometry.Neck.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)} ≤ n₀)
    (hCE : ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        F.tower = S.tower → ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        ∀ (n : ℕ) (e : Fin (F.tower.history n).eventCount)
          (pm : ((F.tower.history n).toHistory.stage e.castSucc).Carrier)
          (pp : ((F.tower.history n).toHistory.stage e.succ).Carrier),
          ((F.tower.history n).toHistory.event e).RegularCrossing pm pp →
          ∀ (b : ((F.tower.history n).toHistory.event e).RetainedBoundaryIndex)
            (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd → ((records n e).static b).window z ≠ pp) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ n₀ : ℕ,
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        CanonicalLateTimeCore F ε C1 C2 Ctime →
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
      let Cbuf : ℝ := max (1 + 4 * (22 / min (1 / (2 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11)))
          ((params.modelRadius - (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)) /
            (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) ^ 2)))
        (4 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) * (DifferentialGeometry.Geometry.Neck.transitionEnd + 13))
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 : ℝ, 4 ≤ H0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ lam0 β0 : ℝ, 0 < lam0 ∧ 0 < β0 ∧
        ∀ m : ℝ, 1 / 2 ≤ m → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        let Q := H0 * (r ^ 2)⁻¹
        let ell := (lam0 / (m + 1)) / Real.sqrt Q
        let β := β0 / (m + 1)
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        r < q.neckRadius t →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ x : (H.stageAt t).Carrier,
          metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ m * Q →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x ≤ ENNReal.ofReal (d0 * r) →
        (∃ (a : Icc (0 : ℝ) H.horizon) (haa : aSeed ≤ a) (hat : a ≤ t),
          (a : ℝ) = (t : ℝ) - β / Q ∧ Q * ((t : ℝ) - a) = β ∧
          ∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
            (H.activeStage_mono hat) x,
          let A := seedTrace.restrictFirst (H.activeStage_mono haa) (H.activeStage_mono hat)
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hat) B v hav hvt <
                ENNReal.ofReal (Cbuf ^ (2 * n₀) * ((d0 + Δ) * r)) ∧
              A.pairEDist (hat := hat) B v hav hvt ≤
                ENNReal.ofReal Cbuf ^ (2 * n₀) *
                  (A.pairEDist (hat := hat) B t hat le_rfl +
                    ENNReal.ofReal ((8 / ell) * ((t : ℝ) - v)))) ∨
        ∃ (u : Icc (0 : ℝ) H.horizon) (hau : aSeed ≤ u) (hut : u ≤ t),
          (t : ℝ) - β / Q < u ∧
          ∃ e : Fin H.eventCount, H.time e.succ = (u : ℝ) ∧ e.succ = H.activeStage u ∧
          ∃ B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
            (H.activeStage_mono hut) x,
          (let A := seedTrace.restrictFirst (H.activeStage_mono hau) (H.activeStage_mono hut)
           ∀ (v : Icc (0 : ℝ) H.horizon) (huv : u ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hut) B v huv hvt <
              ENNReal.ofReal (Cbuf ^ (2 * n₀) * ((d0 + Δ) * r))) ∧
          ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
            HEq (((records n e).static b).window z)
              (B.point (H.activeStage u) le_rfl (H.activeStage_mono hut)) ∧
            ((records n e).static b).neck.scale ≤ 4 * (m * Q) := by
  obtain ⟨εC, hεC, θbar, n₀, hθbar, hCCm⟩ := hCC
  obtain ⟨εF, hεF, hfirst⟩ := exists_pair_firstExit_native.{u}
  obtain ⟨εL, hεL, hlow⟩ := LongTime.Dist.exists_capWindow_scalar_lower.{u}
  obtain ⟨a₀, ha₀, hHI⟩ := exists_history_pinching_of_records P g
  refine ⟨min εC (min εF εL), lt_min hεC (lt_min hεF hεL), n₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb params records hmR hmO hmA
    hpar hcan hOld hdecay hrecent Cbuf Afac hA
  have haccC : pBase.modelAccuracy ≤ εC := hacc.trans (min_le_left _ _)
  have haccF : params.modelAccuracy ≤ εF := by
    rw [hmA]
    exact hacc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haccL : params.modelAccuracy ≤ εL := by
    rw [hmA]
    exact hacc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hord' : 2 ≤ params.modelOrder := by rwa [hmO]
  have hrad' : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius := by
    rw [hmR]
    unfold capWindowRadius at hrad
    linarith only [hrad, DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  have hCb1 : (1 : ℝ) ≤ Cbuf := one_le_cbuf params.modelRadius
  have hCb0 : (0 : ℝ) < Cbuf := zero_lt_one.trans_le hCb1
  have hCN1 : (1 : ℝ) ≤ Cbuf ^ (2 * n₀ + 1) := one_le_pow₀ hCb1
  have hA0 : 0 < Afac := zero_lt_one.trans hA
  have hA' : 0 < Cbuf ^ (2 * n₀ + 1) * Afac := mul_pos (by positivity) hA0
  obtain ⟨KG, TG, _hKG, hTG, hGood⟩ := seedGoodWindow_of_timeCore hb hA'
  let Kwin := max 4 (10000 * KG)
  let H0 := max 4 (2 * Kwin)
  have hH0 : 4 ≤ H0 := le_max_left _ _
  have hKw : 2 * Kwin ≤ H0 := le_max_right _ _
  refine ⟨H0, hH0, ?_⟩
  intro d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨k0, lam0, β0, _hk0, hlam0, hβ0, hscale⟩ :=
    exists_uniform_seed_window_scale hH0 Ctime C2.toNNReal hΔ hγ
  refine ⟨lam0, min β0 θbar, hlam0, lt_min hβ0 hθbar, ?_⟩
  intro m hm
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  obtain ⟨TC, hTC, hcc⟩ := hCCm S F hTower q hdiag haccC hrad hord params records hmR hmO hmA
    hpar hcan hOld hdecay hrecent m hmpos
  refine ⟨max (2 * TG) TC, (mul_pos (by norm_num) hTG).trans_le (le_max_left _ _), ?_⟩
  intro n H t p r Q ell β ht htime hsmall hvol hguard aSeed haT hclock seedTrace x
    hscalar hdist
  have hr : 0 < r := hsmall.1
  have hi : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
  obtain ⟨hQ, _hML, hqlo, hqM, hHIeq⟩ := seed_survival_thresholds hH0 hKw hm hr
  obtain ⟨hell, htau0, htauR0, hage0, _hellR, hellγ, hgrad, hKell, _hKr, hHI0, hbudget0,
    hdrift0⟩ := hscale m hm r t hr htime
  have hm1 : 0 < m + 1 := by linarith only [hmpos]
  have hβ : 0 < β := div_pos (lt_min hβ0 hθbar) hm1
  have hββ : β ≤ β0 / (m + 1) := div_le_div_of_nonneg_right (min_le_left _ _) hm1.le
  have hβθ : β * m ≤ θbar := by
    have h1 : β * m ≤ min β0 θbar := by
      change min β0 θbar / (m + 1) * m ≤ min β0 θbar
      rw [div_mul_eq_mul_div, div_le_iff₀ hm1]
      exact mul_le_mul_of_nonneg_left (lt_add_one m).le (lt_min hβ0 hθbar).le
    exact h1.trans (min_le_right _ _)
  let tau := β / Q
  have htau : 0 < tau := div_pos hβ hQ
  have htt : tau ≤ (β0 / (m + 1)) / Q := div_le_div_of_nonneg_right hββ hQ.le
  have htauR : tau ≤ r ^ 2 / 4 := htt.trans htauR0
  have hbudget : (Ctime : ℝ) * (m * Q) * tau ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left htt (mul_nonneg Ctime.coe_nonneg (by positivity))).trans hbudget0
  have hdrift : 8 * tau / ell < Δ * r :=
    (div_le_div_of_nonneg_right (by linarith only [htt]) hell.le).trans_lt hdrift0
  let a : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) - tau,
    ⟨by nlinarith only [htime, htauR, sq_nonneg r],
      (sub_le_self _ htau.le).trans t.2.2⟩⟩
  have hage : 1 ≤ Q * (a : ℝ) :=
    hage0.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left htt _) hQ.le)
  have haa : aSeed ≤ a := by
    change (aSeed : ℝ) ≤ (t : ℝ) - tau
    rw [hclock]
    nlinarith only [htauR, sq_nonneg r]
  have hat : a ≤ t := sub_le_self _ htau.le
  have hhalf : (t : ℝ) - r ^ 2 / 2 ≤ (a : ℝ) := by
    change (t : ℝ) - r ^ 2 / 2 ≤ (t : ℝ) - tau
    nlinarith only [htauR, sq_nonneg r]
  have hta : (t : ℝ) - a = tau := sub_sub_cancel _ _
  have hdepth : Q * ((t : ℝ) - a) = β := by
    rw [hta]
    exact mul_div_cancel₀ _ hQ.ne'
  obtain ⟨hregion, hmargin⟩ := seed_survival_margin hd0 hΔ hr hell htau.le
    hbuffer hellγ hdrift hdist
  have hregion' : Cbuf ^ (2 * n₀ + 1) * ((d0 + Δ) * r) + 2 * ell ≤
      Cbuf ^ (2 * n₀ + 1) * Afac * r := by
    have h1 : Cbuf ^ (2 * n₀ + 1) * ((d0 + Δ) * r) + 2 * ell ≤
        Cbuf ^ (2 * n₀ + 1) * ((d0 + Δ) * r + 2 * ell) := by nlinarith only [hCN1, hell]
    have h2 := mul_le_mul_of_nonneg_left hregion (zero_le_one.trans hCN1)
    linarith only [h1, h2]
  have hQnr : (q.neckRadius t ^ 2)⁻¹ < Q := by
    have hnr : 0 < q.neckRadius t := hr.trans hguard
    have h1 : (q.neckRadius t ^ 2)⁻¹ < (r ^ 2)⁻¹ :=
      inv_strictAnti₀ (sq_pos_of_pos hr) (pow_lt_pow_left₀ hguard hr.le two_ne_zero)
    exact h1.trans_le (le_mul_of_one_le_left hi.le (by linarith only [hH0]))
  have hseedQ : 3 / r ^ 2 < Q / 2 := by
    have h4 : 4 * (r ^ 2)⁻¹ ≤ Q / 2 :=
      (mul_le_mul_of_nonneg_right (le_max_left 4 (10000 * KG)) hi.le).trans hqlo
    rw [div_eq_mul_inv]
    exact (mul_lt_mul_of_pos_right (by norm_num : (3 : ℝ) < 4) hi).trans_le h4
  have hqG : (10000 * KG) * (r ^ 2)⁻¹ ≤ Q / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right 4 (10000 * KG)) hi.le).trans hqlo
  have hMpos : 0 < m * Q := mul_pos hmpos hQ
  have hvol' : ENNReal.ofReal ((Cbuf ^ (2 * n₀ + 1) * Afac)⁻¹ * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hvol
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact inv_anti₀ hA0 (le_mul_of_one_le_left hA0.le hCN1)
  have hTGt : 2 * TG ≤ (t : ℝ) := (le_max_left _ _).trans ht
  have hTCt : TC ≤ (t : ℝ) := (le_max_right _ _).trans ht
  have hwin (u : Icc (0 : ℝ) H.horizon) (hau : a ≤ u) (hut : u ≤ t)
      (B : BackwardPointTrace H (H.activeStage u) (H.activeStage t) (H.activeStage_mono hut) x) :
      let A := seedTrace.restrictFirst (H.activeStage_mono (haa.trans hau))
        (H.activeStage_mono hut)
      ∀ (v : Icc (0 : ℝ) H.horizon) (huv : u ≤ v) (hvt : v ≤ t),
        A.pairEDist (hat := hut) B v huv hvt <
            ENNReal.ofReal (Cbuf ^ (2 * n₀ + 1) * ((d0 + Δ) * r)) ∧
          A.pairEDist (hat := hut) B v huv hvt ≤
            ENNReal.ofReal Cbuf ^ (2 * n₀) * (A.pairEDist (hat := hut) B t hut le_rfl +
              ENNReal.ofReal ((8 / ell) * ((t : ℝ) - v))) := by
    intro A
    have hseed (w : Icc (0 : ℝ) H.horizon) (huw : u ≤ w) (hwt : w ≤ t) :
        metricScalarAt (H.stageMetric (H.activeStage w) w)
          (A.point (H.activeStage w) (H.activeStage_mono huw) (H.activeStage_mono hwt)) ≤
            3 / r ^ 2 :=
      H.seed_scalar_le_of_smallParabolic haT hsmall hclock seedTrace w
        (haa.trans (hau.trans huw)) hwt _ rfl _ _
    have hscalarA : metricScalarAt (H.stageMetric (H.activeStage t) t) p ≤ m * Q := by
      have hs := hseed t hut le_rfl
      rw [A.endpoint_eq] at hs
      exact hs.trans (hseedQ.le.trans hqM)
    have hdt : A.pairEDist (hat := hut) B t hut le_rfl =
        riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x := by
      unfold BackwardPointTrace.pairEDist
      rw [A.endpoint_eq, B.endpoint_eq]
    have hmarginU : A.pairEDist (hat := hut) B t hut le_rfl +
        ENNReal.ofReal ((8 / ell) * ((t : ℝ) - u)) < ENNReal.ofReal ((d0 + Δ) * r) := by
      rw [hdt]
      refine lt_of_le_of_lt (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hmargin
      rw [← hta]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ u from hau) _)
        (div_nonneg (by norm_num) hell.le)
    have hgoodAt (w : Icc (0 : ℝ) H.horizon) (huw : u ≤ w) (hwt : w ≤ t)
        (z : (H.stageAt w).Carrier)
        (hz : z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
          (A.point (H.activeStage w) (H.activeStage_mono huw) (H.activeStage_mono hwt))
          (Cbuf ^ (2 * n₀ + 1) * Afac * r))
        (hR : Q / 2 ≤ metricScalarAt (H.stageMetric (H.activeStage w) w) z) :
        H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime w z :=
      hGood n t p r hTGt htime hsmall hvol' aSeed haT hclock seedTrace w
        (haa.trans (hau.trans huw)) hwt (hhalf.trans (hau.trans huw)) z hz (hqG.trans hR)
    have hXle : ENNReal.ofReal (Cbuf ^ (2 * n₀ + 1) * ((d0 + Δ) * r)) ≤
        ENNReal.ofReal (Cbuf ^ (2 * n₀ + 1) * Afac * r) :=
      ENNReal.ofReal_le_ofReal (by linarith only [hregion', hell])
    have hres := hfirst hut A B (records n) (hcan n) haccF hord' hrad'
      (hCE S F hTower params records hcan n) n₀ (Cb := Cbuf) rfl
      (qcan := Q / 2) (M := m * Q) (Q := Q) (a₀ := a₀) (K := (k0 * (m + 1)) * Q)
      (ε := ε) (C1 := C1) (C2 := C2) (Ctime := Ctime) (Cgrad := C2.toNNReal)
      hMpos hqM hscalarA hscalar
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ u from hau) _)
        (mul_nonneg Ctime.coe_nonneg hMpos.le)).trans (hta ▸ hbudget))
      (fun a' hua' ha't y A' hR => hcc n β hβ hβθ t hTCt Q hQnr a' ha't
        (by
          have h1 : (t : ℝ) - a' ≤ (t : ℝ) - a :=
            sub_le_sub_left (show (a : ℝ) ≤ a' from hau.trans hua') _
          rw [hta] at h1
          exact h1)
        y A' (fun v hav hvt => (hR v hav hvt).trans_eq (by ring)))
      hell (X := ENNReal.ofReal (Cbuf ^ (2 * n₀ + 1) * ((d0 + Δ) * r))) ha₀.le hQ
      (hage.trans (mul_le_mul_of_nonneg_left hau hQ.le)) hgrad hKell
      (hHIeq.trans_le hHI0)
      (by
        have h := DifferentialGeometry.Analysis.Estimates.ofReal_pow_mul_lt_ofReal hCb1 (2 * n₀ + 1) hmarginU
        refine lt_of_eq_of_lt ?_ h
        rw [pow_succ' (ENNReal.ofReal Cbuf) (2 * n₀), mul_assoc])
      (fun v _ _ hstay w haw hwt hvw hwtlt z hz hR => by
        rcases hz with rfl | rfl
        · exact False.elim ((not_le_of_gt ((hseed w haw hwt).trans_lt hseedQ)) hR)
        · exact hgoodAt w haw hwt _ ((hstay w haw hwt hvw hwtlt).trans_le hXle) hR)
      (fun v _ _ hstay w haw hwt hvw hwtlt _hage z hz hR ξ =>
        pair_ball_gradient_of_spatial (H.stageMetric (H.activeStage w) w) _ _ hell
          (hstay w haw hwt hvw hwtlt) hregion'
          (fun y hy hyR => by
            obtain ⟨W, _hchart⟩ := (hgoodAt w haw hwt y hy hyR).1
            exact ⟨W⟩) z hz hR ξ)
      (fun _v _ _ _ w _ _ _ _ _ z _ => hHI F n (records n) w z)
    exact hres
  have hline1 (u : Icc (0 : ℝ) H.horizon) (hau : a ≤ u) (hut : u ≤ t)
      (B : BackwardPointTrace H (H.activeStage u) (H.activeStage t) (H.activeStage_mono hut) x)
      (v : Icc (0 : ℝ) H.horizon) (huv : u ≤ v) (hvt : v ≤ t) :
      (seedTrace.restrictFirst (H.activeStage_mono (haa.trans hau))
        (H.activeStage_mono hut)).pairEDist (hat := hut) B v huv hvt <
        ENNReal.ofReal (Cbuf ^ (2 * n₀) * ((d0 + Δ) * r)) := by
    let A := seedTrace.restrictFirst (H.activeStage_mono (haa.trans hau)) (H.activeStage_mono hut)
    have h2 := (hwin u hau hut B v huv hvt).2
    have hdt : A.pairEDist (hat := hut) B t hut le_rfl =
        riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x := by
      unfold BackwardPointTrace.pairEDist
      rw [A.endpoint_eq, B.endpoint_eq]
    have hy : A.pairEDist (hat := hut) B t hut le_rfl +
        ENNReal.ofReal ((8 / ell) * ((t : ℝ) - v)) < ENNReal.ofReal ((d0 + Δ) * r) := by
      rw [hdt]
      refine lt_of_le_of_lt (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hmargin
      rw [← hta]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left ((show (a : ℝ) ≤ u from hau).trans huv) _)
        (div_nonneg (by norm_num) hell.le)
    exact h2.trans_lt (DifferentialGeometry.Analysis.Estimates.ofReal_pow_mul_lt_ofReal hCb1 (2 * n₀) hy)
  by_cases hex : Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) x)
  · obtain ⟨B⟩ := hex
    refine Or.inl ⟨a, haa, hat, rfl, hdepth, B, ?_⟩
    intro _A v hav hvt
    exact ⟨hline1 a le_rfl hat B v hav hvt, (hwin a le_rfl hat B v hav hvt).2⟩
  · have hempty := not_nonempty_iff.mp hex
    obtain ⟨j, hf, hl, Bj, b, _z0, z, _hno, _hcap, hnorm, hpoint⟩ :=
      H.exists_cap_capture (records n) (hcan n) (H.activeStage_mono hat) x hempty
    let u := H.stageTime j.succ
    have hact : H.activeStage u = j.succ := H.activeStage_stageTime _
    have hau : a ≤ u := (lt_time_succ_of_activeStage_le H a j hf).le
    have hut : u ≤ t :=
      (H.time_strictMono.monotone hl).trans (H.activeStage_time_le t)
    let B' := Bj.restrictFirst (le_of_eq hact.symm) (H.activeStage_mono hut)
    have hwinU := hwin u hau hut B'
    refine Or.inr ⟨u, haa.trans hau, hut, ?_, j, rfl, hact.symm, B', ?_, b, z,
      hnorm.trans (le_add_of_nonneg_right (by norm_num)), ?_, ?_⟩
    · have h1 := lt_time_succ_of_activeStage_le H a j hf
      change (t : ℝ) - β / Q < H.time j.succ
      have h2 : (a : ℝ) = (t : ℝ) - β / Q := rfl
      linarith only [h1, h2]
    · intro _A v huv hvt
      exact hline1 u hau hut B' v huv hvt
    · exact (heq_of_eq hpoint.symm).trans
        (DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq Bj hact.symm le_rfl hl _ _)
    · have hRb := B'.scalar_at_stage_time_le_two_mul (s := (u : ℝ)) hut hMpos hqM
        (fun w huw hwt _huwl _hwtl hR =>
          hGood n t p r hTGt htime hsmall hvol' aSeed haT hclock seedTrace w
            (haa.trans (hau.trans huw)) hwt (hhalf.trans (hau.trans huw))
            (B'.point (H.activeStage w) (H.activeStage_mono huw) (H.activeStage_mono hwt))
            (((hwinU w huw hwt).1).trans_le
              (ENNReal.ofReal_le_ofReal (by linarith only [hregion', hell])))
            (hqG.trans hR)) hscalar
        ((mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ u from hau) _)
          (mul_nonneg Ctime.coe_nonneg hMpos.le)).trans (hta ▸ hbudget))
        j.succ hact.le hl le_rfl le_rfl
      have hR2 : metricScalarAt (H.stageMetric j.succ (H.time j.succ))
          (Bj.point j.succ le_rfl hl) ≤ 2 * (m * Q) := hRb
      rw [H.stageMetric_succ_time, hpoint] at hR2
      have hRlow := hlow (H.event j) haccL hord' ((records n j).static b) (hcan n j b) z
        (hnorm.trans_lt (by linarith only [hrad']))
      linarith only [hR2, hRlow]

end DifferentialGeometry.RicciFlow.LongTime
