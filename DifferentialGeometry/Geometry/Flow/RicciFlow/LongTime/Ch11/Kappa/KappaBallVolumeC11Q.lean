import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaContractsC11Q

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem controlledBallVolumeFromReducedVolume_holds_C11Q (θ : ℝ) (hθ : 0 < θ) :
    ControlledBallVolumeFromReducedVolume_C11Q.{u} θ := by
  obtain ⟨C₀, hC₀, hupper⟩ := historyReducedVolumeLocalUpperBound_holds.{u}
  intro η hη
  obtain ⟨σ, hσ, hσ1, hU⟩ := hupper η hη
  set lam : ℝ := min 1 (Real.sqrt θ) with hlam
  have hlam0 : 0 < lam := lt_min one_pos (Real.sqrt_pos.2 hθ)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlamθ : lam ^ 2 ≤ θ := by
    have h := pow_le_pow_left₀ hlam0.le (min_le_right 1 (Real.sqrt θ)) 2
    rwa [Real.sq_sqrt hθ.le] at h
  refine ⟨(σ * lam) ^ 2, C₀ / (σ * lam) ^ 3, by positivity, by positivity, ?_⟩
  intro R t x ϱ r hϱ hϱr hball
  have hsmall : R.toHistory.isParabolicallyRmControlledBall t x (lam * ϱ) :=
    hball.mono_radius R.toHistory (mul_pos hlam0 hϱ) (mul_le_of_le_one_left hϱ.le hlam1)
  have h := hU R t x (lam * ϱ) hsmall
  have hprod : 0 ≤ σ * (lam * ϱ) := by positivity
  have hsqrt : Real.sqrt ((σ * lam) ^ 2 * ϱ ^ 2) = σ * (lam * ϱ) := by
    rw [show (σ * lam) ^ 2 * ϱ ^ 2 = (σ * (lam * ϱ)) ^ 2 by ring]
    exact Real.sqrt_sq hprod
  constructor
  · unfold redVolTau_C11Q
    rw [hsqrt]
    refine h.trans ?_
    have hcoef : C₀ / (σ * (lam * ϱ)) ^ 3 = C₀ / (σ * lam) ^ 3 / ϱ ^ 3 := by
      field_simp
    rw [hcoef]
    gcongr
    exact measure_mono (riemannianBallOf_mono _ _ (mul_le_of_le_one_left hϱ.le hlam1))
  · calc
      (σ * lam) ^ 2 * ϱ ^ 2 ≤ 1 * θ * r ^ 2 := by
        have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
        have hϱ2 : ϱ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hϱ.le hϱr 2
        calc
          (σ * lam) ^ 2 * ϱ ^ 2 = σ ^ 2 * lam ^ 2 * ϱ ^ 2 := by ring
          _ ≤ 1 * θ * r ^ 2 := by gcongr
      _ = θ * r ^ 2 := by ring

theorem localKappaWide_of_seedReducedVolume_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr v : ℝ → ℝ}
    (hK5 : SeedReducedVolumeLower_C11Q F δ α nr v) :
    LocalKappaWideSupply_C11Q F δ α nr :=
  localKappaWide_of_reducedVolume_C11Q hK5 controlledBallVolumeFromReducedVolume_holds_C11Q

theorem localKappa_of_K0_to_K5_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C₂ Λ C₄ v : ℝ → ℝ}
    (hK0 : SeedPatchTransport_C11Q.{u})
    (hK1 : ∀ n, AdmissibleLCalculus_C11Q (F.tower.history n))
    (hK2 : (∀ n, AdmissibleLCalculus_C11Q (F.tower.history n)) →
      LocalizedLCutoffInequality_C11Q F nr C₂)
    (hK3 : SurgeryActionBarrier_C11Q F δ α nr Λ)
    (hK4 : LocalizedLCutoffInequality_C11Q F nr C₂ → SurgeryActionBarrier_C11Q F δ α nr Λ →
      BoundedReducedLengthNearSeed_C11Q F δ α nr C₄)
    (hK5 : SeedPatchTransport_C11Q.{u} → (∀ n, AdmissibleLCalculus_C11Q (F.tower.history n)) →
      BoundedReducedLengthNearSeed_C11Q F δ α nr C₄ → SeedReducedVolumeLower_C11Q F δ α nr v) :
    LocalKappaWideSupply_C11Q F δ α nr :=
  localKappa_of_K0_to_K6_C11Q hK0 hK1 hK2 hK3 hK4 hK5
    controlledBallVolumeFromReducedVolume_holds_C11Q

end DifferentialGeometry.RicciFlow.LongTime
