module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction

@[expose] public section

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
namespace RetainedCoreHistory
variable {P₀ : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u})

theorem volume_ball_ge_of_noncollapsedBefore {κ ρ t₀ : ℝ} (hH : H.NoncollapsedBefore κ ρ t₀)
    (τ : Icc (0 : ℝ) H.toHistory.horizon) (hτ : (τ : ℝ) ≤ t₀)
    (last : Fin (H.eventCount + 1)) (hlast : H.toHistory.activeStage τ = last)
    (p : (H.stage last).Carrier) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (a : Icc (0 : ℝ) H.toHistory.horizon) (hat : a ≤ τ) (ha : (a : ℝ) = (τ : ℝ) - r ^ 2)
    (first : Fin (H.eventCount + 1)) (hfirst : first ≤ H.toHistory.activeStage a)
    (hf : first ≤ last)
    (htrace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric last τ) p r,
      ∃ B : BackwardPointTrace H.toHistory first last hf x,
        (∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ τ),
          r ^ 4 * normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            (B.point (H.toHistory.activeStage v) (hfirst.trans (H.toHistory.activeStage_mono hav))
              ((H.toHistory.activeStage_mono hvt).trans hlast.le)) 4
            (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
              (B.point (H.toHistory.activeStage v)
                (hfirst.trans (H.toHistory.activeStage_mono hav))
                ((H.toHistory.activeStage_mono hvt).trans hlast.le))) ≤ 1) ∧
        ∀ (i : Fin H.eventCount) (hi : H.toHistory.activeStage a ≤ i.castSucc)
          (hil : i.succ ≤ last),
          let y : (H.toHistory.event i).incoming.terminalRegularOpen :=
            ⟨B.point i.castSucc (hfirst.trans hi) (i.castSucc_lt_succ.le.trans hil),
              (B.crossing i (hfirst.trans hi) hil).mem_terminalRegularRegion
                (H.toHistory.event i)⟩;
          r ^ 4 * normSq0S (H.toHistory.event i).terminal.metric y 4
            (metricRm04At (H.toHistory.event i).terminal.metric y) ≤ 1) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure ThreeModel (H.stage last).Carrier
        (H.toHistory.stageMetric last τ)
        (riemannianBallOf (H.toHistory.stageMetric last τ) p r) := by
  subst hlast
  refine hH τ p r hτ hrρ ⟨hr, a, hat, ha, fun x hx => ?_⟩
  obtain ⟨B, hobs, hseam⟩ := htrace x hx
  exact ⟨B.restrictFirst hfirst (H.toHistory.activeStage_mono hat), hobs,
    fun i hi hil => hseam i hi hil⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
