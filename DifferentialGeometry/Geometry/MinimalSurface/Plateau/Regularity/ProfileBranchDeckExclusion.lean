/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.HarmonicMap.BranchedDeckGerms
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.RegularValueNoCoincidentGerms

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set Metric TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.BarrierProfile
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

theorem IsMorreyDisk.not_branched_height_zero_germ_of_finite_restriction
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {q : C(closedDisk, M)}
    (hq : IsMorreyDisk g γ q) (S : Set M)
    (hfinite : (q ⁻¹' S).Finite)
    (hno : coincidentGermPairs ((Sᶜ).restrictPreimage (q : closedDisk → M)) = ∅)
    {a : ℂ} (m : ℕ) (b : Fin (Module.finrank ℝ E) → ℂ)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hae : a ∈ e.source) (hea : e a = 0)
    (heinterior : e.source ⊆ Metric.ball (0 : ℂ) 1)
    (hechart : ∀ z ∈ e.source,
      diskExtension q z ∈ (chartAt E (diskExtension q a)).source) :
    let U : ℂ → M := diskExtension q
    let p := U a
    let GramQ := chartGramBilin g p p
    let P := chartLeadingPlaneProjection g p p b
    let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U z)
    let F : ℂ → ℂ := P ∘ X
    (∀ z ∈ e.source, z ≠ a → (fderiv ℝ F z).IsInvertible) →
    (∀ w ∈ e.target,
      F (e.symm w) = F a + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) →
    ∀ (N : E) (lift : ℂ → E),
      (∀ v : E, v = lift (P v) + (GramQ N v) • N) →
      let H : ℂ → ℝ := fun w => GramQ N (X (e.symm w) - X a)
      ∀ ζ : ℂ, ζ ^ (m + 1) = 1 → ζ ≠ 1 →
        ¬ (∀ᶠ w in 𝓝 (0 : ℂ), H w - H (ζ * w) = 0) := by
  exact IsMorreyDisk.not_eventually_eq_zero_of_branched_height_difference
    hq S hfinite hno m b e hae hea heinterior hechart

end DifferentialGeometry.Geometry

namespace DiskRegularity

theorem profile_branched_height_not_zero_germ
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (hd3 : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : ℝ) (ha : 0 < a)
    (ρ : M → ℝ) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
    (hbase : ∀ x : M, 0 < ρ x → ρ x < a →
      ∀ v : TangentSpace 𝓘(ℝ, E) x, 0 ≤ hessFun g ρ x v v)
    (hcontact : ∀ x : M, ρ x = 0 → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      v ≠ 0 → 0 < hessFun g ρ x v v) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => cutoff a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric g hδ U hU
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := E) γU → IsMorreyDisk G γU q →
      (∀ θ : loopCircle, ρ (γU θ : M) = 0) →
      ∀ (Q : ℂ → U), SmoothDiskExtension (E := E) q Q →
      ∀ {z₀ : ℂ} (m : ℕ) (b : Fin (Module.finrank ℝ E) → ℂ)
        (e : OpenPartialHomeomorph ℂ ℂ),
        z₀ ∈ e.source → e z₀ = 0 →
        e.source ⊆ Metric.ball (0 : ℂ) 1 →
        (∀ z ∈ e.source,
          diskExtension q z ∈ (chartAt E (diskExtension q z₀)).source) →
        let u : ℂ → U := diskExtension q
        let p := u z₀
        let GramQ := chartGramBilin G p p
        let P := chartLeadingPlaneProjection G p p b
        let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (u z)
        let F : ℂ → ℂ := P ∘ X
        (∀ z ∈ e.source, z ≠ z₀ → (fderiv ℝ F z).IsInvertible) →
        (∀ w ∈ e.target,
          F (e.symm w) = F z₀ + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) →
        ∀ (N : E) (lift : ℂ → E),
          (∀ v : E, v = lift (P v) + (GramQ N v) • N) →
          let H : ℂ → ℝ := fun w => GramQ N (X (e.symm w) - X z₀)
          ∀ ζ : ℂ, ζ ^ (m + 1) = 1 → ζ ≠ 1 →
            ¬ (∀ᶠ w in 𝓝 (0 : ℂ), H w - H (ζ * w) = 0) := by
  classical
  dsimp only
  intro γU q hγ hq hγzero Q hQ z₀ m b e hae hea heinterior hechart
  let B : Set closedDisk := {z | ¬ Function.Injective
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)}
  have hprofile := profile_regular_value_restriction_no_coincident_germs
    hd3 g a ha ρ hρ hbase hcontact γU q hγ hq hγzero Q hQ
  exact hq.not_eventually_eq_zero_of_branched_height_difference
    (q '' B) hprofile.1 hprofile.2.2 m b e hae hea heinterior hechart

end DiskRegularity
