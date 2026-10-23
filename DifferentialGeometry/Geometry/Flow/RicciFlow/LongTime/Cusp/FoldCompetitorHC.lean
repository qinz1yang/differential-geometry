import DifferentialGeometry.Analysis.Calculus.Hadamard.Within
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersionHC
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.ProfileClosedRank
import DifferentialGeometry.Geometry.Metric.Conformal.P2AdapterImportedDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.P2AdapterOwnDisk
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.FoldCompetitorR4B
import DifferentialGeometry.Geometry.MinimalSurface.Variation.CompactDiskMetricIntegral
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ClosedRankHC_KP

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology NNReal ENNReal ComplexConjugate

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_better_competitor_of_fold_HC2_R4B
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
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0},
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∀ {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f) (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f ∘ conj) (openHalfDisk p R) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f ∘ conj) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f) z = 0) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f ∘ conj) z = 0) →
      inwardConormalWithin G (diskExtension f) (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast (𝓡 3) ((diskExtension f ∘ conj) (p : ℂ)) (diskExtension f (p : ℂ))
          (inwardConormalWithin G (diskExtension f ∘ conj) (closedHalfDisk p R) (p : ℂ)) ≠ 0 →
    ∃ (v : C(closedDisk, U)) (K : ℝ≥0) (S : Set ℂ),
      IsCompact S ∧ S ⊆ Metric.ball (0 : ℂ) 1 ∧
      (∃ r : ℝ, 0 < r ∧ r ≤ R ∧ S = Metric.closedBall (p : ℂ) r) ∧
      (∀ z : closedDisk, (z : ℂ) ∉ S → v z = f z) ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → v z = f z) ∧
      (∀ z w, riemannianEDistOf G (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) ∧
      diskTrace v = diskTrace f ∧
      riemannianDiskArea G v < riemannianDiskArea G f := by
  intro U δ hδ hU G f L hfLip p R hR hpR hsh hshr hi hir hshi hshri hconf hconfr htension
    htensionr hfold
  obtain ⟨v, K, S, hS, hSD, hSr, hout, hbd, hvLip, hvtrace, -, hvarea⟩ :=
    exists_better_competitor_of_fold_R4B G f hfLip (W := Set.univ) (Set.subset_univ _) hR hpR
      hsh hshr hi hir hshi hshri hconf hconfr htension htensionr
      (by rw [interior_univ]; exact Set.mem_univ _) hfold
  exact ⟨v, K, S, hS, hSD, hSr, hout, hbd, hvLip, hvtrace, hvarea⟩

theorem fold_conormal_sum_eq_zero_of_minimal_HC2_R4B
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
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0},
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      (∀ v : C(closedDisk, U), diskTrace v = diskTrace f →
        (∃ K : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) →
          riemannianDiskArea G f ≤ riemannianDiskArea G v) →
      ∀ {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f) (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f ∘ conj) (openHalfDisk p R) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f ∘ conj) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f) z = 0) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f ∘ conj) z = 0) →
    inwardConormalWithin G (diskExtension f) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast (𝓡 3) ((diskExtension f ∘ conj) (p : ℂ)) (diskExtension f (p : ℂ))
        (inwardConormalWithin G (diskExtension f ∘ conj) (closedHalfDisk p R) (p : ℂ)) = 0 := by
  intro U δ hδ hU G f L hfLip hmin p R hR hpR hsh hshr hi hir hshi hshri hconf hconfr htension
    htensionr
  by_contra hfold
  obtain ⟨v, K, -, -, -, -, -, -, hvLip, hvtrace, hvarea⟩ :=
    exists_better_competitor_of_fold_HC2_R4B t a ha ρ hρ f hfLip hR hpR hsh hshr hi hir hshi
      hshri hconf hconfr htension htensionr hfold
  exact absurd (hmin v hvtrace ⟨K, hvLip⟩) (not_le.mpr hvarea)

theorem fold_area_gt_morrey_HC2_R4B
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
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0}, DiskWeakJordanTrace γU f →
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∀ {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f) (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f ∘ conj) (openHalfDisk p R) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f ∘ conj) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f) z = 0) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f ∘ conj) z = 0) →
      inwardConormalWithin G (diskExtension f) (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast (𝓡 3) ((diskExtension f ∘ conj) (p : ℂ)) (diskExtension f (p : ℂ))
          (inwardConormalWithin G (diskExtension f ∘ conj) (closedHalfDisk p R) (p : ℂ)) ≠ 0 →
    riemannianDiskArea G q < riemannianDiskArea G f := by
  intro U δ hδ hU G γU q hq f L hftr hfLip p R hR hpR hsh hshr hi hir hshi hshri hconf hconfr
    htension htensionr hfold
  obtain ⟨v, K, -, -, -, -, -, -, hvLip, hvtrace, hvarea⟩ :=
    exists_better_competitor_of_fold_HC2_R4B t a ha ρ hρ f hfLip hR hpR hsh hshr hi hir hshi
      hshri hconf hconfr htension htensionr hfold
  obtain ⟨σ, hσ, hσf⟩ := hftr
  exact (hq.minimizesLipschitz v ⟨σ, hσ, hvtrace.trans hσf⟩ ⟨K, hvLip⟩).trans_lt hvarea

theorem cap_conormal_sum_eq_zero_of_area_sum_le_HC2_R4B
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
    ∀ (f f' : C(closedDisk, U)) {L L' : ℝ≥0}, DiskWeakJordanTrace γU f →
      DiskWeakJordanTrace γU f' →
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      (∀ z w, riemannianEDistOf G (f' z) (f' w) ≤ (L' : ℝ≥0∞) * edist z w) →
      riemannianDiskArea G f + riemannianDiskArea G f' ≤ 2 * riemannianDiskArea G q →
      ∀ {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f) (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diskExtension f ∘ conj) (openHalfDisk p R) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt G (diskExtension f ∘ conj) z) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f) z = 0) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension G (diskExtension f ∘ conj) z = 0) →
    inwardConormalWithin G (diskExtension f) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast (𝓡 3) ((diskExtension f ∘ conj) (p : ℂ)) (diskExtension f (p : ℂ))
        (inwardConormalWithin G (diskExtension f ∘ conj) (closedHalfDisk p R) (p : ℂ)) = 0 := by
  intro U δ hδ hU G γU q hq f f' L L' hftr hftr' hfLip hfLip' hsum p R hR hpR hsh hshr hi hir
    hshi hshri hconf hconfr htension htensionr
  by_contra hfold
  have hgt := fold_area_gt_morrey_HC2_R4B t a ha ρ hρ γU q hq f hftr hfLip hR hpR hsh hshr hi hir
    hshi hshri hconf hconfr htension htensionr hfold
  have hle := hq.minimizesLipschitz f' hftr' ⟨L', hfLip'⟩
  linarith

end DifferentialGeometry.RicciFlow.LongTime
