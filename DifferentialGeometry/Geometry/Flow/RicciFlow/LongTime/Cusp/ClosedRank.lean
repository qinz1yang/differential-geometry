module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersion
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.ProfileClosedRank
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.BoundaryRegularity
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Boundary.Compactness

@[expose] public section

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

theorem closedDisk_immersion_of_strictly_convex_barrier
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ)
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a →
      mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
          0 < hessFun (postMetric F.observation t) ρ x v v) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    let ι : C(U, (postStage F.observation t).Carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
      (∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) ∧
        ∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
          SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) (ι.comp q) (Subtype.val ∘ Q) ∧
          ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
            Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) ∧
            Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Subtype.val ∘ Q) z) := by
  intro U δ hδ hU G ι γU q hsm hMor hbd
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨hbase, hcontact⟩ := hessian_clauses_of_hcvx t a ha ρ hcvx
  have hγzero : ∀ θ : loopCircle, ρ (γU θ : (postStage F.observation t).Carrier) = 0 :=
    fun θ => DifferentialGeometry.Geometry.DiskWeakJordanTrace.boundary_eq_zero_of_trace
      (fun x : U => ρ (x : (postStage F.observation t).Carrier)) hMor.trace hbd θ
  have key := closed_disk_immersion_of_completed_profile hd3 (postMetric F.observation t) a ha ρ hρ
    hbase hcontact
  refine ⟨?_, fun Q hQ => key γU q hsm hMor hγzero Q hQ⟩
  obtain ⟨Q, hQ⟩ := IsMorreyDisk.exists_smooth_extension G hd3 hsm hMor
  exact ⟨Q, hQ⟩

end DifferentialGeometry.RicciFlow.LongTime
