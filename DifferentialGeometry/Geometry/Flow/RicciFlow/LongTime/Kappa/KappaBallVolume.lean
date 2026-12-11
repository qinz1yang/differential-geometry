module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaContracts
public import DifferentialGeometry.Analysis.Integration.Measure.RadiusScaling

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private local instance instMeasurableCarrier (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) :
    MeasurableSpace P.Carrier := borel P.Carrier

private local instance instBorelCarrier (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) :
    BorelSpace P.Carrier := ⟨rfl⟩

theorem controlledBallVolumeFromReducedVolume_holds (θ : ℝ) (hθ : 0 < θ) :
    ControlledBallVolumeFromReducedVolume.{u} θ := by
  obtain ⟨C₀, hC₀, hupper⟩ := Surgery.ReducedVolume.historyReducedVolumeLocalUpperBound_holds.{u}
  intro η hη
  obtain ⟨σ, hσ, hσ1, hU⟩ := hupper η hη
  let lam : ℝ := min 1 (Real.sqrt θ)
  have hlam0 : 0 < lam := lt_min one_pos (Real.sqrt_pos.2 hθ)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlamθ : lam ^ 2 ≤ θ := by
    have h := pow_le_pow_left₀ hlam0.le (min_le_right 1 (Real.sqrt θ)) 2
    rwa [Real.sq_sqrt hθ.le] at h
  let C : ℝ := C₀ / σ ^ 3
  have hC : 0 < C := div_pos hC₀ (pow_pos hσ 3)
  have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
  have hσ2le : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
  refine ⟨(σ * lam) ^ 2, C / lam ^ 3, by positivity, div_pos hC (pow_pos hlam0 3), ?_⟩
  intro R t x ϱ r hϱ hϱr hball
  let μ : Measure (R.toHistory.stageAt t).Carrier :=
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (R.toHistory.stageAt t).Carrier
      (R.toHistory.stageMetric (R.toHistory.activeStage t) t)
  let V : ℝ → ℝ≥0∞ := fun τ => redVolTau R t x τ
  let ball : (R.toHistory.stageAt t).Carrier → ℝ → Set (R.toHistory.stageAt t).Carrier :=
    fun _ s => riemannianBallOf (R.toHistory.stageMetric (R.toHistory.activeStage t) t) x s
  let P : (R.toHistory.stageAt t).Carrier → ℝ → Prop :=
    fun _ s => R.toHistory.isParabolicallyRmControlledBall t x s
  have hmono : ∀ u : (R.toHistory.stageAt t).Carrier, ∀ {s s' : ℝ}, s ≤ s' → ball u s ⊆ ball u s' := by
    intro u s s' hss'
    dsimp [ball]
    exact riemannianBallOf_mono _ x hss'
  have hP : ∀ u : (R.toHistory.stageAt t).Carrier,
      ∀ {s s' : ℝ}, 0 < s → s ≤ s' → P u s' → P u s := by
    intro u s s' hs hss' hPs
    dsimp [P] at hPs ⊢
    exact EventData.ObservedHistory.isParabolicallyRmControlledBall.mono_radius _ hPs hs hss'
  have h : ∀ u : (R.toHistory.stageAt t).Carrier, ∀ s : ℝ, 0 < s → P u s →
      V (σ ^ 2 * s ^ 2) ≤
        ENNReal.ofReal (C / s ^ 3) * μ (ball u s) + ENNReal.ofReal η := by
    intro u s hs hPs
    have hU' := hU R t x s hPs
    have harg : σ ^ 2 * s ^ 2 = (σ * s) ^ 2 := by ring
    change redVolTau R t x (σ ^ 2 * s ^ 2) ≤
      ENNReal.ofReal (C / s ^ 3) * μ (ball u s) + ENNReal.ofReal η
    rw [harg]
    have hsqrt : Real.sqrt ((σ * s) ^ 2) = σ * s :=
      Real.sqrt_sq (mul_nonneg hσ.le hs.le)
    unfold redVolTau
    rw [hsqrt]
    have hcoef : C₀ / (σ * s) ^ 3 = C / s ^ 3 := by
      dsimp [C]
      field_simp
    rw [hcoef] at hU'
    exact hU'
  obtain ⟨σx, Cx, hσx, hCx, hσeq, hCeq, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_scaled_radius_volume_bound
      (μ := μ) (V := V) (ball := ball) (P := P) hmono hP hθ hσ2 hσ2le hC h
  have hσeq' : σx = (σ * lam) ^ 2 := by
    rw [hσeq]
    dsimp [lam]
    ring
  have hCeq' : Cx = C / lam ^ 3 := by
    simpa only [lam] using hCeq
  rw [hσeq', hCeq'] at hbound
  simpa only [V, μ, ball, P, DifferentialGeometry.Geometry.Measure.ballVolume] using hbound x ϱ r hϱ hϱr hball

theorem localKappaWide_of_seedReducedVolume {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr v : ℝ → ℝ}
    (hK5 : SeedReducedVolumeLower F δ α nr v) :
    LocalKappaWideSupply F δ α nr :=
  localKappaWide_of_reducedVolume hK5 controlledBallVolumeFromReducedVolume_holds

theorem localKappa_of_reducedVolumeChain {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C₂ Λ C₄ v : ℝ → ℝ}
    (hK0 : SeedPatchTransport.{u})
    (hK1 : ∀ n, AdmissibleLCalculus (F.tower.history n))
    (hK2 : (∀ n, AdmissibleLCalculus (F.tower.history n)) →
      LocalizedLCutoffInequality F nr C₂)
    (hK3 : SurgeryActionBarrier F δ α nr Λ)
    (hK4 : LocalizedLCutoffInequality F nr C₂ → SurgeryActionBarrier F δ α nr Λ →
      BoundedReducedLengthNearSeed F δ α nr C₄)
    (hK5 : SeedPatchTransport.{u} → (∀ n, AdmissibleLCalculus (F.tower.history n)) →
      BoundedReducedLengthNearSeed F δ α nr C₄ → SeedReducedVolumeLower F δ α nr v) :
    LocalKappaWideSupply F δ α nr :=
  localKappa_of_reducedVolumeChain_of_controlledBallVolume hK0 hK1 hK2 hK3 hK4 hK5
    controlledBallVolumeFromReducedVolume_holds

end DifferentialGeometry.RicciFlow.LongTime
