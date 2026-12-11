module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CanonicalTimeControlSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedBallSurvival

public section


set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

theorem exists_trace_of_eq_first (H : EventData.ObservedHistory.{u})
    {f f' l : Fin (H.eventCount + 1)} (h : f = f') (hle : f ≤ l) (hle' : f' ≤ l)
    {x : (H.stage l).Carrier} (A : Surgery.Topology.BackwardPointTrace H f l hle x) :
    ∃ A' : Surgery.Topology.BackwardPointTrace H f' l hle' x,
      HEq (A'.point f' le_rfl hle') (A.point f le_rfl hle) := by
  subst h
  exact ⟨A, HEq.rfl⟩

theorem seed_trace_edist_le_of_traced_ball_survival (H : EventData.ObservedHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (y : (H.stageAt σ).Carrier) {R L ρ θ K r ℓ : ℝ}
    (htr : H.isTracedRegion σ y ρ θ K) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (hrad : r + Real.exp (9 * K * θ) * ℓ ≤ ρ)
    (hdist : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y ρ,
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ), (σ : ℝ) - θ ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage σ) (H.activeStage_mono hvs) x,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT)))
            (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R))
    (x₁ : (H.stageAt σ).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y r)
    (j : Fin H.eventCount) (hjσ : j.castSucc ≤ H.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace H j.castSucc (H.activeStage σ) hjσ x₁)
    (v : ℝ) (hvθ : (σ : ℝ) - θ ≤ v) (hvσ : v ≤ σ) (hv1 : H.time j.castSucc ≤ v)
    (hv2 : v < H.time j.succ) (x : (H.stage j.castSucc).Carrier)
    (hx : riemannianEDistOf ((H.event j).incoming.flow.metric v)
      (tr.point j.castSucc le_rfl hjσ) x < ENNReal.ofReal ℓ)
    (τ : ℝ) (hτθ : (σ : ℝ) - θ ≤ τ) (hτσ : τ ≤ σ) (hτ1 : H.time j.castSucc < τ)
    (hτ2 : τ < H.time j.succ) (haτ : (aSeed : ℝ) ≤ τ)
    (h1 : H.activeStage aSeed ≤ j.castSucc) (h2 : j.castSucc ≤ H.activeStage Tn) :
    riemannianEDistOf ((H.event j).incoming.flow.metric τ)
        (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / Real.sqrt R) := by
  have hdom : v ∈ H.stageDomain j.castSucc := by
    simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
      (show v ∈ Ico (H.time j.castSucc) (H.time j.succ) from ⟨hv1, hv2⟩)
  have hz : riemannianEDistOf (H.stageMetric j.castSucc v) (tr.point j.castSucc le_rfl hjσ) x <
      ENNReal.ofReal ℓ := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hx
  obtain ⟨x', hx', -, A, hA, -⟩ := H.exists_traced_ball_survival σ y htr hK hℓ hrad x₁ hx₁
    j.castSucc hjσ tr v hvθ hvσ hdom x hz
  have h0 : (0 : ℝ) ≤ τ := (H.time_nonneg _).trans hτ1.le
  let τI : Icc (0 : ℝ) H.horizon := ⟨τ, h0, hτσ.trans σ.2.2⟩
  have hact : H.activeStage τI = j.castSucc := H.activeStage_eq_castSucc j τI hτ1.le hτ2
  have hav : aSeed ≤ τI := haτ
  have hvs : τI ≤ σ := hτσ
  obtain ⟨A', hA'⟩ := exists_trace_of_eq_first H hact.symm hjσ (H.activeStage_mono hvs) A
  have hs := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedTrace hact (H.activeStage_mono hav)
    (H.activeStage_mono (hvs.trans hsT)) h1 h2
  have hpt : HEq (A'.point (H.activeStage τI) le_rfl (H.activeStage_mono hvs)) x :=
    hA'.trans (heq_of_eq hA)
  have h := hdist x' hx' τI hav hvs hτθ A'
  rw [edist_stage_eq j hact τ _ _ _ x hs hpt] at h
  exact h

end DifferentialGeometry.RicciFlow.LongTime.Local
