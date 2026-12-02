module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedTraceVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParabolicSeedVolumePort
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem earlier_seed_on_half_depth
    {H : ObservedHistory.{u}} {T aSeed : Icc (0 : ℝ) H.horizon}
    (haT : aSeed ≤ T) (p : (H.stageAt T).Carrier) (r A : ℝ)
    (htime : 2 * r ^ 2 < (T : ℝ)) (hclock : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (hseed : hasSmallParabolicCurvature H T p r)
    (hvolume : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      ballVolume (H.stageMetric (H.activeStage T) T) p r)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvT : v ≤ T)
    (hv : (T : ℝ) - r ^ 2 / 2 ≤ (v : ℝ)) :
    let O := seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
      (H.activeStage_mono hvT)
    let R := r / 100
    ∃ (a' : Icc (0 : ℝ) H.horizon) (haa' : aSeed ≤ a') (hav' : a' ≤ v)
      (seedTrace' : BackwardPointTrace H (H.activeStage a') (H.activeStage v)
        (H.activeStage_mono hav') O),
      (a' : ℝ) = (v : ℝ) - R ^ 2 ∧
      hasSmallParabolicCurvature H v O R ∧
      ENNReal.ofReal ((A⁻¹ * Real.exp (-57) / 512) * R ^ 3) ≤
        ballVolume (H.stageMetric (H.activeStage v) v) O R ∧
      2 * R ^ 2 < (v : ℝ) ∧
      ∀ (u : Icc (0 : ℝ) H.horizon) (hau : a' ≤ u) (huv : u ≤ v),
        seedTrace'.point (H.activeStage u) (H.activeStage_mono hau) (H.activeStage_mono huv) =
          seedTrace.point (H.activeStage u) (H.activeStage_mono (haa'.trans hau))
            (H.activeStage_mono (huv.trans hvT)) := by
  intro O R
  have h : hasSmallParabolicCurvature H v O R ∧
      ENNReal.ofReal ((A⁻¹ * Real.exp (-57) / 512) * R ^ 3) ≤
        ballVolume (H.stageMetric (H.activeStage v) v) O R ∧ 2 * R ^ 2 < (v : ℝ) :=
    hasSmallParabolicCurvature.earlier_seed_on_half_depth haT p r A htime hclock hseed hvolume seedTrace v hav hvT hv
  obtain ⟨hsmall, hvol, hR2⟩ := h
  have : 0 < r := hseed.1
  have hRsq : R ^ 2 = r ^ 2 / 10000 := by
    dsimp only [R]
    ring
  have hv0 : 0 ≤ (v : ℝ) - R ^ 2 := by
    have := sq_nonneg R
    linarith
  let a' : Icc (0 : ℝ) H.horizon :=
    ⟨(v : ℝ) - R ^ 2, hv0, (sub_le_self _ (sq_nonneg R)).trans v.2.2⟩
  have haa' : aSeed ≤ a' := by
    change (aSeed : ℝ) ≤ (v : ℝ) - R ^ 2
    rw [hclock, hRsq]
    nlinarith [sq_nonneg r]
  have hav' : a' ≤ v := sub_le_self _ (sq_nonneg R)
  exact ⟨a', haa', hav', (seedTrace.restrictFirst (H.activeStage_mono haa')
      (H.activeStage_mono (hav'.trans hvT))).restrictLast (H.activeStage_mono hav')
      (H.activeStage_mono hvT), rfl, hsmall, hvol, hR2, fun u hau huv => rfl⟩

theorem earlier_seed_small_on_half_depth
    {H : ObservedHistory.{u}} {T aSeed : Icc (0 : ℝ) H.horizon}
    (haT : aSeed ≤ T) (p : (H.stageAt T).Carrier) (r : ℝ)
    (htime : 2 * r ^ 2 < (T : ℝ)) (hclock : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (hseed : hasSmallParabolicCurvature H T p r)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvT : v ≤ T)
    (hv : (T : ℝ) - r ^ 2 / 2 ≤ (v : ℝ)) :
    let O := seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
      (H.activeStage_mono hvT)
    let R := r / 100
    ∃ (a' : Icc (0 : ℝ) H.horizon) (haa' : aSeed ≤ a') (hav' : a' ≤ v)
      (seedTrace' : BackwardPointTrace H (H.activeStage a') (H.activeStage v)
        (H.activeStage_mono hav') O),
      (a' : ℝ) = (v : ℝ) - R ^ 2 ∧ hasSmallParabolicCurvature H v O R ∧
      2 * R ^ 2 < (v : ℝ) ∧
      ∀ (u : Icc (0 : ℝ) H.horizon) (hau : a' ≤ u) (huv : u ≤ v),
        seedTrace'.point (H.activeStage u) (H.activeStage_mono hau) (H.activeStage_mono huv) =
          seedTrace.point (H.activeStage u) (H.activeStage_mono (haa'.trans hau))
            (H.activeStage_mono (huv.trans hvT)) := by
  intro O R
  obtain ⟨a', haa', hav', tr, hclk, hsmall, -, hR2, hpt⟩ :=
    earlier_seed_on_half_depth haT p r 0 htime hclock hseed (by simp) seedTrace v hav hvT hv
  exact ⟨a', haa', hav', tr, hclk, hsmall, hR2, hpt⟩

end DifferentialGeometry.RicciFlow.LongTime
