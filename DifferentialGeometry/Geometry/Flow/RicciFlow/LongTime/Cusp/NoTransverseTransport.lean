module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.DiskEmbedding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.TrimCollar
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.NoTransverseTransport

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

theorem exists_radius_forall_noTransverse_of_trimmed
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
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ r : ℝ, ρ₀ < r → r < 1 →
        (∀ u ∈ Metric.ball (0 : ℂ) 1, ∀ v ∈ Metric.ball (0 : ℂ) 1,
          u ≠ v → diskExtension (affineSubdisk q 0 r) u = diskExtension (affineSubdisk q 0 r) v →
          Function.Injective
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) u) →
          Function.Injective
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) v) →
          ¬ Function.Surjective
            ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
                mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) u).coprod
              (-(show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
                mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) v)))) →
        ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
          x ≠ y → diskExtension q x = diskExtension q y →
          Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x) →
          Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y) →
          ¬ Function.Surjective
            ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
                mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x).coprod
              (-(show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
                mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y))) := by
  intro U δ hδ hU G ι γU q hsm hMor hneg hbd
  obtain ⟨⟨ρ₀, hρ₀, hρ₀1, hcol, -⟩, -⟩ :=
    exists_trim_collar_of_convex_profile t a ha ρ hρ hcvx γU q hsm hMor hbd hneg
  exact ⟨ρ₀, hρ₀, hρ₀1, fun r hr _ htrim =>
    noTransverse_of_trimmed hcol (hρ₀.trans hr) hr htrim⟩

theorem exists_radius_forall_injective_and_immersion_extension_of_trimmed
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
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ r : ℝ, ρ₀ < r → r < 1 →
        (∀ u ∈ Metric.ball (0 : ℂ) 1, ∀ v ∈ Metric.ball (0 : ℂ) 1,
          u ≠ v → diskExtension (affineSubdisk q 0 r) u = diskExtension (affineSubdisk q 0 r) v →
          Function.Injective
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) u) →
          Function.Injective
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) v) →
          ¬ Function.Surjective
            ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
                mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) u).coprod
              (-(show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
                mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension (affineSubdisk q 0 r)) v)))) →
        Function.Injective q ∧
          ∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q ∧
            ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
              Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := by
  intro U δ hδ hU G ι γU q hsm hMor hneg hbd
  obtain ⟨ρ₀, hρ₀, hρ₀1, hr⟩ :=
    exists_radius_forall_noTransverse_of_trimmed t a ha ρ hρ hcvx γU q hsm hMor hneg hbd
  exact ⟨ρ₀, hρ₀, hρ₀1, fun r hr0 hr1 htrim =>
    diskEmbedding_of_no_transverse_self_intersection t a ha ρ hρ hcvx γU q hsm hMor hneg hbd (hr r hr0 hr1 htrim)⟩

theorem exists_radius_forall_injective_and_immersion_extension_of_c1_limit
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
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ r : ℝ, ρ₀ < r → r < 1 →
        ∀ v : ℕ → ℂ → U,
          (∀ᶠ n in atTop,
            MDifferentiableOn 𝓘(ℝ, ℂ) (𝓡 3) (v n) (Metric.ball (0 : ℂ) 1)) →
          (∀ᶠ n in atTop, InjOn (v n) (Metric.ball (0 : ℂ) 1)) →
          (∀ p : U, ∀ x ∈ Metric.ball (0 : ℂ) 1,
            diskExtension (affineSubdisk q 0 r) x ∈ (extChartAt (𝓡 3) p).source →
            Tendsto (fun n => extChartAt (𝓡 3) p (v n x)) atTop
              (𝓝 (extChartAt (𝓡 3) p (diskExtension (affineSubdisk q 0 r) x)))) →
          (∀ p : U, ∀ K : Set ℂ, IsCompact K →
            K ⊆ Metric.ball (0 : ℂ) 1 ∩
              diskExtension (affineSubdisk q 0 r) ⁻¹' (extChartAt (𝓡 3) p).source →
            ∀ᶠ n in atTop, MapsTo (v n) K (extChartAt (𝓡 3) p).source) →
          (∀ p : U, ∀ K : Set ℂ, IsCompact K →
            K ⊆ Metric.ball (0 : ℂ) 1 ∩
              diskExtension (affineSubdisk q 0 r) ⁻¹' (extChartAt (𝓡 3) p).source →
            TendstoUniformlyOn
              (fun n x => fderiv ℝ (fun z => extChartAt (𝓡 3) p (v n z)) x)
              (fun x => fderiv ℝ
                (fun z => extChartAt (𝓡 3) p (diskExtension (affineSubdisk q 0 r) z)) x)
              atTop K) →
          Function.Injective q ∧
            ∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q ∧
              ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
                Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := by
  intro U δ hδ hU G ι γU q hsm hMor hneg hbd
  obtain ⟨⟨ρ₀, hρ₀, hρ₀1, hcol, -⟩, -⟩ :=
    exists_trim_collar_of_convex_profile (P := P) (g := g) (F := F)
      t a ha ρ hρ hcvx γU q hsm hMor hbd hneg
  obtain ⟨⟨Q, hQ⟩, -⟩ :=
    closedDisk_immersion_of_strictly_convex_barrier (P := P) (g := g) (F := F)
      t a ha ρ hρ hcvx γU q hsm hMor hbd
  refine ⟨ρ₀, hρ₀, hρ₀1, ?_⟩
  intro r hr hr1 v hv hinj hval hchart hder
  refine diskEmbedding_of_no_transverse_self_intersection (P := P) (g := g) (F := F)
    t a ha ρ hρ hcvx γU q hsm hMor hneg hbd ?_
  exact noTransverse_of_c1_limit_trimmed
    (E := EuclideanSpace ℝ (Fin 3)) (M := U)
    (q := q) (Q := Q) (r := r) (ρ₀ := ρ₀) (v := v)
    hQ hcol (hρ₀.trans hr) hr hr1.le hv hinj hval hchart hder

end DifferentialGeometry.RicciFlow.LongTime
