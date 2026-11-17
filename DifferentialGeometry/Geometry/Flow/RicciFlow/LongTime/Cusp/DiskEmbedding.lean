module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ClosedRank
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.RegularDisk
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

theorem interior_disjoint_trace_of_negative {M : Type*} [TopologicalSpace M] (ρ : M → ℝ)
    {γ : freeLoop M} {q : C(closedDisk, M)} (htr : DiskWeakJordanTrace γ q)
    (hbd : ∀ θ : loopCircle, ρ (q (diskBoundary θ)) = 0)
    (hneg : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ (q z) < 0) :
    ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle, q z ≠ γ θ := by
  intro z hz θ h
  have h1 : ρ (q z) < 0 := hneg z hz
  rw [h, DifferentialGeometry.Geometry.DiskWeakJordanTrace.boundary_eq_zero_of_trace ρ htr hbd θ] at h1
  exact lt_irrefl 0 h1

theorem diskEmbedding_of_no_transverse_self_intersection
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
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) →
      (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
        x ≠ y → diskExtension q x = diskExtension q y →
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x) →
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y) →
        ¬ Function.Surjective
          ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
              mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x).coprod
            (-(show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
              mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y)))) →
      Function.Injective q ∧
        ∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q ∧
          ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
            Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := by
  intro U δ hδ hU G ι γU q hsm hMor hneg hbd hNT
  obtain ⟨⟨Q, hQ⟩, hall⟩ := closedDisk_immersion_of_strictly_convex_barrier t a ha ρ hρ hcvx γU q hsm hMor hbd
  have hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := fun z hz => ((hall Q hQ).2 z hz).1
  have hsep := interior_disjoint_trace_of_negative (fun x : U => ρ (x : (postStage F.observation t).Carrier))
    hMor.trace hbd hneg
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  exact ⟨(hMor.isEmbedding_of_no_transverse hsm hd3 hQ hrank hsep hNT).injective, Q, hQ, hrank⟩

theorem noTransverse_of_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {q : C(closedDisk, M)} (hq : Function.Injective q) :
    ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      x ≠ y → diskExtension q x = diskExtension q y →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x).coprod
          (-(show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y))) := by
  intro x hx y hy hxy hext
  exfalso
  refine hxy ?_
  have hx' := diskExtension_coe q ⟨x, Metric.ball_subset_closedBall hx⟩
  have hy' := diskExtension_coe q ⟨y, Metric.ball_subset_closedBall hy⟩
  exact congrArg Subtype.val (hq ((hx'.symm.trans hext).trans hy'))

end DifferentialGeometry.RicciFlow.LongTime
