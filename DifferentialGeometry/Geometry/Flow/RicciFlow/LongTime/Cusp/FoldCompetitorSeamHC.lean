import DifferentialGeometry.Analysis.Calculus.Hadamard.Within
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersionHC
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.ProfileClosedRank
import DifferentialGeometry.Geometry.Metric.Conformal.P2AdapterImportedDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.P2AdapterOwnDisk
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.FoldCompetitorSeamR4C
import DifferentialGeometry.Geometry.MinimalSurface.Variation.CompactDiskMetricIntegral
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ClosedRankHC_KP
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.FoldCompetitor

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

theorem exists_better_competitor_of_fold_seam
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0},
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∀ (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞),
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source →
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ (U₀ : ℂ → U),
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ U₀ (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt G U₀ z) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension G U₀ z = 0) →
      ∀ (ψ₁ ψ₂ : ℂ → ℂ) {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₁ (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₂ (openHalfDisk p R) →
      MapsTo ψ₁ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      MapsTo ψ₂ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ z)) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₂ z)) →
      EqOn (diskExtension f ∘ χ) (U₀ ∘ ψ₁) (openHalfDisk p R) →
      EqOn (diskExtension f ∘ χ ∘ conj) (U₀ ∘ ψ₂) (openHalfDisk p R) →
      inwardConormalWithin G (diskExtension f ∘ χ) (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast (𝓡 3) ((diskExtension f ∘ χ ∘ conj) (p : ℂ))
          ((diskExtension f ∘ χ) (p : ℂ))
          (inwardConormalWithin G (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R)
            (p : ℂ)) ≠ 0 →
    ∃ (v : C(closedDisk, U)) (K : ℝ≥0) (S : Set ℂ),
      IsCompact S ∧ S ⊆ Metric.ball (0 : ℂ) 1 ∧
      (∃ r : ℝ, 0 < r ∧ r ≤ R ∧ S = χ '' Metric.closedBall (p : ℂ) r) ∧
      (∀ z : closedDisk, (z : ℂ) ∉ S → v z = f z) ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → v z = f z) ∧
      (∀ z w, riemannianEDistOf G (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) ∧
      diskTrace v = diskTrace f ∧
      riemannianDiskArea G v < riemannianDiskArea G f := by
  intro U δ hδ hU G f L hfLip χ hsrc hinside U₀ hU₀ hconf₀ htension₀ ψ₁ ψ₂ p R hR hpR hsh hshr hi
    hir hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂ hfold
  obtain ⟨v, K, S, hS, hSD, hSr, hout, hbd, hvLip, hvtrace, -, hvarea⟩ :=
    Geometry.exists_better_competitor_of_fold_seam G f hfLip (W := Set.univ) (Set.subset_univ _) χ
      hsrc hinside U₀ ψ₁ ψ₂ hU₀ hconf₀ htension₀ hR hpR hsh hshr hi hir hψ₁ hψ₂ hmaps₁ hmaps₂
      hbij₁ hbij₂ heq₁ heq₂ (by rw [interior_univ]; exact Set.mem_univ _) hfold
  exact ⟨v, K, S, hS, hSD, hSr, hout, hbd, hvLip, hvtrace, hvarea⟩

theorem fold_seam_conormal_sum_eq_zero_of_minimal
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0},
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      (∀ v : C(closedDisk, U), diskTrace v = diskTrace f →
        (∃ K : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) →
          riemannianDiskArea G f ≤ riemannianDiskArea G v) →
      ∀ (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞),
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source →
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ (U₀ : ℂ → U),
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ U₀ (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt G U₀ z) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension G U₀ z = 0) →
      ∀ (ψ₁ ψ₂ : ℂ → ℂ) {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₁ (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₂ (openHalfDisk p R) →
      MapsTo ψ₁ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      MapsTo ψ₂ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ z)) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₂ z)) →
      EqOn (diskExtension f ∘ χ) (U₀ ∘ ψ₁) (openHalfDisk p R) →
      EqOn (diskExtension f ∘ χ ∘ conj) (U₀ ∘ ψ₂) (openHalfDisk p R) →
      inwardConormalWithin G (diskExtension f ∘ χ) (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast (𝓡 3) ((diskExtension f ∘ χ ∘ conj) (p : ℂ))
          ((diskExtension f ∘ χ) (p : ℂ))
          (inwardConormalWithin G (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R)
            (p : ℂ)) = 0 := by
  intro U δ hδ hU G f L hfLip hmin χ hsrc hinside U₀ hU₀ hconf₀ htension₀ ψ₁ ψ₂ p R hR hpR hsh hshr
    hi hir hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂
  refine fold_conormal_sum_eq_zero_of_competitor G (U := diskExtension f ∘ χ)
    (Ur := diskExtension f ∘ χ ∘ conj) (f := f) hmin ?_
  intro hfold
  obtain ⟨v, K, -, -, -, -, -, -, hvLip, hvtrace, hvarea⟩ :=
    exists_better_competitor_of_fold_seam t a ha ρ hρ f hfLip χ hsrc hinside U₀ hU₀ hconf₀
      htension₀ ψ₁ ψ₂ hR hpR hsh hshr hi hir hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂ hfold
  exact ⟨v, hvtrace, ⟨K, hvLip⟩, hvarea⟩

theorem fold_seam_area_gt_morrey
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)), IsMorreyDisk G γU q →
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0}, DiskWeakJordanTrace γU f →
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∀ (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞),
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source →
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ (ψ₁ ψ₂ : ℂ → ℂ) {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₁ (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₂ (openHalfDisk p R) →
      MapsTo ψ₁ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      MapsTo ψ₂ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ z)) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₂ z)) →
      EqOn (diskExtension f ∘ χ) (diskExtension q ∘ ψ₁) (openHalfDisk p R) →
      EqOn (diskExtension f ∘ χ ∘ conj) (diskExtension q ∘ ψ₂) (openHalfDisk p R) →
      inwardConormalWithin G (diskExtension f ∘ χ) (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast (𝓡 3) ((diskExtension f ∘ χ ∘ conj) (p : ℂ))
          ((diskExtension f ∘ χ) (p : ℂ))
          (inwardConormalWithin G (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R)
            (p : ℂ)) ≠ 0 →
    riemannianDiskArea G q < riemannianDiskArea G f := by
  intro U δ hδ hU G γU q hq f L hftr hfLip χ hsrc hinside ψ₁ ψ₂ p R hR hpR hsh hshr hi hir
    hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂ hfold
  obtain ⟨v, K, -, -, -, -, -, -, hvLip, hvtrace, hvarea⟩ :=
    exists_better_competitor_of_fold_seam t a ha ρ hρ f hfLip χ hsrc hinside
      (diskExtension q) hq.smoothInterior hq.conformal hq.harmonic ψ₁ ψ₂ hR hpR hsh hshr hi hir
      hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂ hfold
  obtain ⟨σ, hσ, hσf⟩ := hftr
  exact (hq.minimizesLipschitz v ⟨σ, hσ, hvtrace.trans hσf⟩ ⟨K, hvLip⟩).trans_lt hvarea

theorem exchange_seam_conormal_sum_eq_zero
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)), IsMorreyDisk G γU q →
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0}, DiskWeakJordanTrace γU f →
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      riemannianDiskArea G f ≤ riemannianDiskArea G q →
      ∀ (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞),
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source →
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ (ψ₁ ψ₂ : ℂ → ℂ) {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₁ (openHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₂ (openHalfDisk p R) →
      MapsTo ψ₁ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      MapsTo ψ₂ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ z)) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₂ z)) →
      EqOn (diskExtension f ∘ χ) (diskExtension q ∘ ψ₁) (openHalfDisk p R) →
      EqOn (diskExtension f ∘ χ ∘ conj) (diskExtension q ∘ ψ₂) (openHalfDisk p R) →
      inwardConormalWithin G (diskExtension f ∘ χ) (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast (𝓡 3) ((diskExtension f ∘ χ ∘ conj) (p : ℂ))
          ((diskExtension f ∘ χ) (p : ℂ))
          (inwardConormalWithin G (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R)
            (p : ℂ)) = 0 := by
  intro U δ hδ hU G γU q hq f L hftr hfLip hfa χ hsrc hinside ψ₁ ψ₂ p R hR hpR hsh hshr hi hir
    hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂
  refine fold_conormal_sum_eq_zero_of_competitor G (U := diskExtension f ∘ χ)
    (Ur := diskExtension f ∘ χ ∘ conj) (f := f) ?_ ?_
  · intro v hvt hvLip
    obtain ⟨σ, hσ, hσf⟩ := hftr
    exact hfa.trans (hq.minimizesLipschitz v ⟨σ, hσ, hvt.trans hσf⟩ hvLip)
  · intro hfold
    obtain ⟨v, K, -, -, -, -, -, -, hvLip, hvtrace, hvarea⟩ :=
      exists_better_competitor_of_fold_seam t a ha ρ hρ f hfLip χ hsrc hinside
          (diskExtension q) hq.smoothInterior hq.conformal hq.harmonic ψ₁ ψ₂
          hR hpR hsh hshr hi hir hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂ hfold
    exact ⟨v, hvtrace, ⟨K, hvLip⟩, hvarea⟩

theorem exchange_seam_conormal_sum_eq_zero_of_pairing
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)), IsMorreyDisk G γU q →
    ∀ (f : C(closedDisk, U)) {L : ℝ≥0}, DiskWeakJordanTrace γU f →
      (∀ z w, riemannianEDistOf G (f z) (f w) ≤ (L : ℝ≥0∞) * edist z w) →
      riemannianDiskArea G f ≤ riemannianDiskArea G q →
      ∀ (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞),
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source →
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ (B : ℂ → ℂ) (N : Set ℂ), IsOpen N → ∀ {p R : ℝ}, 0 < R → ‖(p : ℂ)‖ + R < 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ) (closedHalfDisk p R) →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) 1 (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ) (closedHalfDisk p R) z)) →
      (∀ z ∈ closedHalfDisk p R, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R) z)) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B N →
      (∀ x ∈ N, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B x)) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ),
        χ (conj z) ∈ N ∧ B (χ (conj z)) ∈ Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ), diskExtension f (χ z) = diskExtension q (χ z)) →
      (∀ z ∈ (openHalfDisk p R : Set ℂ),
        diskExtension f (χ (conj z)) = diskExtension q (B (χ (conj z)))) →
      inwardConormalWithin G (diskExtension f ∘ χ) (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast (𝓡 3) ((diskExtension f ∘ χ ∘ conj) (p : ℂ))
          ((diskExtension f ∘ χ) (p : ℂ))
          (inwardConormalWithin G (diskExtension f ∘ χ ∘ conj) (closedHalfDisk p R)
            (p : ℂ)) = 0 := by
  intro U δ hδ hU G γU q hq f L hftr hfLip hfa χ hsrc hinside B N hN p R hR hpR hsh hshr hi hir hB
    hBbij hBN hf₁ hf₂
  have hopenClosed : (openHalfDisk p R : Set ℂ) ⊆ closedHalfDisk p R :=
    fun z hz => ⟨(show 0 < z.im from hz.1).le, Metric.ball_subset_closedBall hz.2⟩
  have hHB : ∀ z ∈ Metric.closedBall (p : ℂ) R, z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn : ‖z‖ ≤ dist z (p : ℂ) + ‖(p : ℂ)‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - (p : ℂ)) (p : ℂ)
    have hd := Metric.mem_closedBall.mp hz
    linarith
  have hbarunit : ∀ z ∈ (openHalfDisk p R : Set ℂ), conj z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    apply hHB
    rw [Metric.mem_closedBall, Complex.dist_conj_comm, Complex.conj_ofReal]
    exact (Metric.mem_ball.mp hz.2).le
  let χr := Complex.conjCLE.toDiffeomorph.toPartialDiffeomorph.trans χ
  have hχsrc : ∀ z ∈ (openHalfDisk p R : Set ℂ), z ∈ χ.source :=
    fun z hz => hsrc (hHB z (Metric.ball_subset_closedBall hz.2))
  have hχrsrc : ∀ z ∈ (openHalfDisk p R : Set ℂ), z ∈ χr.source :=
    fun z hz => ⟨mem_univ _, hsrc (hbarunit z hz)⟩
  have hψ₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (χ : ℂ → ℂ) (openHalfDisk p R) :=
    χ.contMDiffOn_toFun.mono hχsrc
  have hmaps₁ : MapsTo (χ : ℂ → ℂ) (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) :=
    fun z hz => hinside ⟨z, hHB z (Metric.ball_subset_closedBall hz.2), rfl⟩
  have hbij₁ : ∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (χ : ℂ → ℂ) z) :=
    fun z hz => ((χ.isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (hsrc (hHB z
      (Metric.ball_subset_closedBall hz.2)))).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hmapsN : MapsTo χr (openHalfDisk p R) N := fun z hz => (hBN z hz).1
  have hψ₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (B ∘ χr) (openHalfDisk p R) :=
    hB.comp (χr.contMDiffOn_toFun.mono hχrsrc) hmapsN
  have hmaps₂ : MapsTo (B ∘ χr) (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) :=
    fun z hz => (hBN z hz).2
  have hbij₂ : ∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (B ∘ χr) z) := by
    intro z hz
    have hdB : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B (χr z) :=
      (hB.contMDiffAt (hN.mem_nhds (hmapsN hz))).mdifferentiableAt (by simp)
    have hdχr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χr z :=
      (χr.contMDiffOn_toFun.contMDiffAt (χr.open_source.mem_nhds (hχrsrc z hz))).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp z hdB hdχr]
    exact (hBbij _ (hmapsN hz)).comp ((χr.isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (hχrsrc z hz)).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact exchange_seam_conormal_sum_eq_zero t a ha ρ hρ γU q hq f hftr hfLip hfa χ hsrc
    hinside (χ : ℂ → ℂ) (B ∘ χr) hR hpR hsh hshr hi hir hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂
    (fun z hz => hf₁ z hz) (fun z hz => hf₂ z hz)

end DifferentialGeometry.RicciFlow.LongTime
