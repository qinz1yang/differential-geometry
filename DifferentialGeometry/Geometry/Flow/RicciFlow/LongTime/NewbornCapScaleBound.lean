module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceCapAvoidance

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_bornCap_scale_le_four_mul :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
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
          ∀ b (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 →
            ((records e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl →
            ((records e).static b).neck.scale ≤ 4 * M := by
  obtain ⟨ε₀, hε₀, hprot⟩ := BackwardPointTrace.exists_trace_protection_of_good_suffix.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H a t hat p A params records hacc hm hcan hD ε C1 C2 q M s Ctime hM hqM hgood
    hscalar htime e hf hl hse b z hz hzEq
  by_contra hlt
  exact hprot hat A records hacc hm hcan hD hM hqM hgood hscalar htime e hf hl hse b
    (lt_of_not_ge hlt) ⟨z, hz, hzEq⟩

theorem bornCap_jets_normalized_le {X C qcap m Q : ℝ} (j : ℕ)
    (hq0 : 0 ≤ qcap) (hq : qcap ≤ 4 * (m * Q))
    (hX : X ≤ C ^ 2 * qcap ^ (j + 2)) :
    X ≤ C ^ 2 * (4 * m) ^ (j + 2) * Q ^ (j + 2) := by
  have hpow : qcap ^ (j + 2) ≤ (4 * (m * Q)) ^ (j + 2) := pow_le_pow_left₀ hq0 hq _
  calc X ≤ C ^ 2 * qcap ^ (j + 2) := hX
    _ ≤ C ^ 2 * (4 * (m * Q)) ^ (j + 2) :=
        mul_le_mul_of_nonneg_left hpow (sq_nonneg C)
    _ = C ^ 2 * (4 * m) ^ (j + 2) * Q ^ (j + 2) := by
        rw [← mul_assoc 4 m Q, mul_pow, mul_assoc]

end DifferentialGeometry.RicciFlow.LongTime
