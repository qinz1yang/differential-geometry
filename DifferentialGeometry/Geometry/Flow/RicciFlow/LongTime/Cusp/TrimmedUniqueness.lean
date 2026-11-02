import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersion
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.ProfileClosedRank
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.RegularDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.TrimmedUniquenessR5
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.DiskEmbedding
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace ComplexConjugate
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem trimmed_morrey_disk_unique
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
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ r₂ : ℝ, ρ₀ < r₂ → r₂ < 1 →
        ∀ v : C(closedDisk, U), IsMorreyDisk G (diskTrace (affineSubdisk q 0 r₂)) v →
          (∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
            ((∀ z : closedDisk, v z = diskExtension (affineSubdisk q 0 r₂) (diskMobius a c z)) ∨
              (∀ z : closedDisk, v z =
                diskExtension (affineSubdisk q 0 r₂) (diskMobius a c (conj (z : ℂ)))))) ∧
          ∀ θ : Fin 3 → loopCircle, Function.Injective θ →
            (∀ j, diskTrace v (θ j) = diskTrace (affineSubdisk q 0 r₂) (θ j)) →
            v = affineSubdisk q 0 r₂ := by
  intro U δ hδ hU G ι γU q hsm hMor hneg hbd
  obtain ⟨⟨Q, hQ⟩, hall⟩ := closedDisk_immersion_of_strictly_convex_barrier t a ha ρ hρ hcvx γU q hsm hMor hbd
  have hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := fun z hz => ((hall Q hQ).2 z hz).1
  have hsep := interior_disjoint_trace_of_negative (fun x : U => ρ (x : (postStage F.observation t).Carrier))
    hMor.trace hbd hneg
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨σ, hσ, htrace⟩ := hMor.trace
  have hboundary := hQ.boundary_fiber_eq hsm hσ htrace
    (fun z hz => hrank z (Metric.sphere_subset_closedBall hz)) hsep
  have hsingle : ∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → ∀ w, q w = q z → w = z := by
    intro z hz w hw
    obtain ⟨θ, hθ⟩ := exists_diskBoundary_eq_of_norm_eq_one hz
    have hzθ : z = diskBoundary θ := Subtype.ext hθ.symm
    rw [hzθ] at hw ⊢
    exact hboundary θ w hw
  obtain ⟨ρ₀, hρ₀, hρ₀1, hcol, -⟩ := trimmed_disk hMor hQ hsingle hrank
  refine ⟨ρ₀, hρ₀, hρ₀1, fun r₂ hr hr1 v hv => ?_⟩
  exact trimmed_morrey_disk_unique_up_to_mobius hd3 hMor hQ hrank hρ₀ hcol hr hr1 hv

end DifferentialGeometry.RicciFlow.LongTime
