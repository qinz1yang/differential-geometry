import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6NativeJetsC11SP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6TracedInnerJetsCXSP

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem innerJets_or_born_of_dichotomy_C11SP (Rr Rwide θ K0 : ℝ) (hRr : 0 ≤ Rr)
    (hRR : Rr < Rwide) (hθ : 0 < θ) (hK0 : 0 < K0) :
    ∃ J : ℕ → ℝ, (∀ k, 1 ≤ J k) ∧
      ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (y : (H.stageAt t).Carrier)
        (Q : ℝ) (hQ : 0 < Q) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
        (a : ℝ) = (t : ℝ) - θ / Q →
      ∀ Born : (H.stageAt t).Carrier → Prop,
        (∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y (Rwide / Real.sqrt Q),
          (∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
              (H.activeStage_mono hat) x, B.isRmBoundedBy (hat := hat) (K0 * Q)) ∨ Born x) →
        (∃ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y (Rwide / Real.sqrt Q),
          Born x) ∨
        ∀ k : ℕ, ∀ z ∈ riemannianClosedBallOf
            (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) y Rr,
          curvDerivNorm k (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) z ≤ J k := by
  obtain ⟨J, hJ, hin⟩ := exists_inner_jets_of_traced_region_CXSP Rr Rwide θ K0 hRr hRR hθ hK0
  refine ⟨J, hJ, ?_⟩
  intro H t y Q hQ a hat ha Born hdich
  by_cases hb : ∃ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y
      (Rwide / Real.sqrt Q), Born x
  · exact Or.inl hb
  · refine Or.inr ?_
    have hRw : 0 < Rwide := lt_of_le_of_lt hRr hRR
    have htr : H.isTracedRegion t y (Rwide / Real.sqrt Q) (θ / Q) (K0 * Q) :=
      ⟨div_pos hRw (Real.sqrt_pos.mpr hQ), div_pos hθ hQ, a, hat, ha, fun x hx =>
        (hdich x hx).resolve_right fun hB => hb ⟨x, hx, hB⟩⟩
    exact hin H t y Q hQ htr

end DifferentialGeometry.RicciFlow.LongTime
