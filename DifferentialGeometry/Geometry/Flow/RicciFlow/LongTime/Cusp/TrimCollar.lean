import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersion
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.ProfileClosedRank
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TrimCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ClosedRank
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

theorem exists_trim_collar_of_convex_profile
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
      (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) →
      (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧
        (∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → q z = q w → z = w) ∧
        (∀ r : ℝ, ρ₀ < r → r < 1 →
          IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3))
            (diskTrace (affineSubdisk q 0 r)) ∧
          IsMorreyDisk G (diskTrace (affineSubdisk q 0 r)) (affineSubdisk q 0 r) ∧
          Disjoint (affineSubdisk q 0 r '' {z : closedDisk | ‖(z : ℂ)‖ < 1})
            (affineSubdisk q 0 r '' {z : closedDisk | ‖(z : ℂ)‖ = 1})) ∧
        (∃ ε : ℝ, 0 < ε ∧
          ∀ x y : closedDisk, x ≠ y → q x = q y → ε ≤ dist (x : ℂ) (y : ℂ)) ∧
        ∃ m : ℕ, ∀ p : U, (q ⁻¹' {p}).Finite ∧ (q ⁻¹' {p}).ncard ≤ m) ∧
      (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧
        (∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → (ι.comp q) z = (ι.comp q) w → z = w) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ x y : closedDisk, x ≠ y → (ι.comp q) x = (ι.comp q) y →
          ε ≤ dist (x : ℂ) (y : ℂ)) ∧
        ∃ m : ℕ, ∀ p : (postStage F.observation t).Carrier,
          ((ι.comp q) ⁻¹' {p}).Finite ∧ ((ι.comp q) ⁻¹' {p}).ncard ≤ m) := by
  intro U δ hδ hU G ι γU q hsm hMor hbd hneg
  obtain ⟨⟨Q, hQ⟩, hall⟩ := closedDisk_immersion_of_strictly_convex_barrier t a ha ρ hρ hcvx γU q hsm hMor hbd
  obtain ⟨hQι, hrank⟩ := hall Q hQ
  have hγzero : ∀ θ : loopCircle, ρ (γU θ : (postStage F.observation t).Carrier) = 0 :=
    fun θ => boundary_zero_of_weak_trace
      (fun x : U => ρ (x : (postStage F.observation t).Carrier)) hMor.trace hbd θ
  have hsep : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle, q z ≠ γU θ := by
    intro z hz θ hqz
    have h1 := hneg z hz
    have h2 : ρ ((ι.comp q) z) = ρ (γU θ : (postStage F.observation t).Carrier) :=
      congrArg (fun x : U => ρ (x : (postStage F.observation t).Carrier)) hqz
    rw [hγzero θ] at h2
    exact absurd h2 (ne_of_lt h1)
  have hrankU : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := fun z hz => (hrank z hz).1
  have hrankA : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Subtype.val ∘ Q) z) := fun z hz => (hrank z hz).2
  have hsingle := hQ.boundary_singleton hsm hMor.trace
    (fun z hz => hrankU z (Metric.sphere_subset_closedBall hz)) hsep
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ₀, hρ₀, hρ₀1, hcol, htrim, hε, hm⟩ :=
      exists_collar_trim_radius hMor hsm hQ hrankU hsep
    exact ⟨ρ₀, hρ₀, hρ₀1, hcol, htrim, hε, hm⟩
  · have hsingleA : ∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → ∀ w, (ι.comp q) w = (ι.comp q) z → w = z :=
      fun z hz w hw => hsingle z hz w (Subtype.val_injective hw)
    obtain ⟨ρ₀, hρ₀, hρ₀1, hcol⟩ := hQι.exists_singleton_collar hsingleA hrankA
    exact ⟨ρ₀, hρ₀, hρ₀1, hcol, hQι.collision_separation hrankA,
      hQι.fiber_card_le hrankA⟩

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

end DifferentialGeometry.RicciFlow.LongTime
