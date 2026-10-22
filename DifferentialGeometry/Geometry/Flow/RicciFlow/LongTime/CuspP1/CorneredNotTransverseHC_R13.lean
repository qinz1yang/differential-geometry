import DifferentialGeometry.Analysis.Calculus.Hadamard.Within
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ClosedRankHC_KP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterImportedDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterOwnDisk
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CorneredNotTransverseR13
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PairedSubdiskReplacement
import DifferentialGeometry.Geometry.MinimalSurface.Variation.CompactDiskMetricIntegral

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology NNReal ENNReal ComplexConjugate

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem not_transverse_cornered_of_schoenflies_HC2_R13
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth_P2A a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric_P2A (postMetric F.observation t) hδ U hU
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)), IsMorreyDisk G γU q →
    ∀ {Uext : ℂ → U}, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Uext →
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) z)) →
    ∀ {Ω₁ Ω₂ : Set ℂ} {c₁ c₂ : ℝ → ℂ} {C₁ C₂ : Finset ℝ},
    IsCorneredJordanDisk_R13 Ω₁ c₁ C₁ → IsCorneredJordanDisk_R13 Ω₂ c₂ C₂ →
    Ω₁ ⊆ Metric.ball (0 : ℂ) 1 → Ω₂ ⊆ Metric.ball (0 : ℂ) 1 →
    ∀ {b : ℂ → ℂ}, BijOn b (frontier Ω₂) (frontier Ω₁) →
    (∀ w ∈ frontier Ω₂, diskExtension q (b w) = diskExtension q w) →
    ∀ {t₀ : ℝ}, (∀ s ∈ C₂, ∀ m : ℤ, t₀ ≠ s + m) →
    ∀ {B : ℂ → ℂ}, BilipschitzOn_R13 B Ω₂ → BijOn B Ω₂ Ω₁ → EqOn B b (frontier Ω₂) →
    ∀ {δ' : ℝ}, 0 < δ' → ContDiffOn ℝ ∞ B (Metric.ball (c₂ t₀) δ' ∩ Ω₂) →
    (∀ z ∈ Metric.ball (c₂ t₀) δ' ∩ Ω₂, Function.Injective (fderivWithin ℝ B Ω₂ z)) →
    ¬ Function.Surjective
      ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) (b (c₂ t₀))).coprod
        (-(show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) (c₂ t₀)))) := by
  intro U δ hδ hU G γU q hq Uext hUext hiU Ω₁ Ω₂ c₁ c₂ C₁ C₂ h₁ h₂ hsub₁ hsub₂ b hbij hfb t₀
    ht₀ B hB hBK hBb δ' hδ' hBs hBi
  exact hq.not_transverse_cornered_of_schoenflies_R13 hUext hiU finrank_euclideanSpace_fin h₁ h₂
    hsub₁ hsub₂ hbij hfb ht₀ hB hBK hBb hδ' hBs hBi

end DifferentialGeometry.RicciFlow.LongTime
