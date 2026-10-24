import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.HMYOfHNT_MYN
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.NoSheetCoincidenceR3B
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem coincidentGermPairs_eq_empty_of_HC2_R3B
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ)
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a →
      mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
          0 < hessFun (postMetric F.observation t) ρ x v v) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    let ι : C(U, (postStage F.observation t).Carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) →
      (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
      coincidentGermPairs (q : closedDisk → U) = ∅ ∧
        ¬ ∃ V₁ V₂ : Set ℂ, IsOpen V₁ ∧ IsOpen V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty ∧
          Disjoint V₁ V₂ ∧ V₁ ⊆ Metric.ball 0 1 ∧ V₂ ⊆ Metric.ball 0 1 ∧
          InjOn (diskExtension q) V₁ ∧ InjOn (diskExtension q) V₂ ∧
          diskExtension q '' V₁ = diskExtension q '' V₂ := by
  intro U δ hδ hU G ι γU q hsm hMor hneg hbd
  obtain ⟨⟨Q, hQ⟩, hall⟩ := closed_rank_of_HC_clauses t a ha ρ hρ hcvx γU q hsm hMor hbd
  have hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := fun z hz => ((hall Q hQ).2 z hz).1
  have hsep := hseparate_of_HC2_MYN (fun x : U => ρ (x : (postStage F.observation t).Carrier))
    hMor.trace hbd hneg
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hcgp := coincidentGermPairs_eq_empty hMor hsm hd3 hQ hrank hsep
  exact ⟨hcgp, no_open_sheet_coincidence_of_coincidentGermPairs_eq_empty hcgp⟩

theorem diskBoundary_injective_R3B :
    Function.Injective (diskBoundary : loopCircle → closedDisk) := by
  intro θ θ' h
  have hval : ((diskBoundary θ : closedDisk) : ℂ) = ((diskBoundary θ' : closedDisk) : ℂ) :=
    congrArg Subtype.val h
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  apply Circle.ext
  exact hval

theorem no_open_sheet_coincidence_of_HC2_via_contract_R3B
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ)
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a →
      mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
          0 < hessFun (postMetric F.observation t) ρ x v v) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    let ι : C(U, (postStage F.observation t).Carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) →
      (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
        ¬ ∃ V₁ V₂ : Set ℂ, IsOpen V₁ ∧ IsOpen V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty ∧
          Disjoint V₁ V₂ ∧ V₁ ⊆ Metric.ball 0 1 ∧ V₂ ⊆ Metric.ball 0 1 ∧
          InjOn (diskExtension q) V₁ ∧ InjOn (diskExtension q) V₂ ∧
          diskExtension q '' V₁ = diskExtension q '' V₂ := by
  intro U δ hδ hU G ι γU q hsm hMor hneg hbd
  obtain ⟨⟨Q, hQ⟩, hall⟩ := closed_rank_of_HC_clauses t a ha ρ hρ hcvx γU q hsm hMor hbd
  have hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := fun z hz => ((hall Q hQ).2 z hz).1
  have hsep := hseparate_of_HC2_MYN (fun x : U => ρ (x : (postStage F.observation t).Carrier))
    hMor.trace hbd hneg
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨σ, hσ, htrace⟩ := hMor.trace
  have hboundary := hQ.boundary_fiber_eq hsm hσ htrace
    (fun z hz => hrank z (Metric.sphere_subset_closedBall hz)) hsep
  have hbdry : ∀ θ θ' : loopCircle, q (diskBoundary θ) = q (diskBoundary θ') → θ = θ' :=
    fun θ θ' h => diskBoundary_injective_R3B (hboundary θ' (diskBoundary θ) h)
  have hsep' : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle,
      q z ≠ q (diskBoundary θ) := by
    intro z hz θ h
    have hθ : q (diskBoundary θ) = γU (σ θ) := congrArg (fun η : freeLoop U => η θ) htrace
    exact hsep z hz (σ θ) (h.trans hθ)
  exact no_open_sheet_coincidence hd3 hQ hrank hMor.conformal hMor.harmonic hbdry hsep'

end DifferentialGeometry.RicciFlow.LongTime
