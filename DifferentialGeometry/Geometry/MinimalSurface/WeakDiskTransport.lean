module

public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskAreaComparison
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

theorem DiskWeakJordanTrace.map {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {γ₁ : freeLoop M₁} {γ₂ : freeLoop M₂} {φ : M₁ → M₂} (hγ : ∀ θ, φ (γ₁ θ) = γ₂ θ)
    {v : C(closedDisk, M₁)} {w : C(closedDisk, M₂)} (hw : ∀ z, w z = φ (v z))
    (hv : DiskWeakJordanTrace γ₁ v) : DiskWeakJordanTrace γ₂ w := by
  obtain ⟨σ, hσ, htr⟩ := hv
  refine ⟨σ, hσ, ?_⟩
  ext θ
  have h1 : v (diskBoundary θ) = γ₁ (σ θ) := congrArg (fun f : freeLoop M₁ => f θ) htr
  change w (diskBoundary θ) = γ₂ (σ θ)
  rw [hw, h1, hγ]

theorem range_map_subset {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {φ : M₁ → M₂} {S : Set M₁} {W₂ : Set M₂}
    {v : C(closedDisk, M₁)} {w : C(closedDisk, M₂)} (hw : ∀ z, w z = φ (v z))
    (hvS : range v ⊆ S) (hW : MapsTo φ S W₂) : range w ⊆ W₂ := by
  rintro _ ⟨z, rfl⟩
  rw [hw z]
  exact hW (hvS ⟨z, rfl⟩)

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℝ, E) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold 𝓘(ℝ, E) ∞ M₂]

omit [IsManifold 𝓘(ℝ, E) ∞ M₁] [IsManifold 𝓘(ℝ, E) ∞ M₂] in
theorem SmoothDiskExtension.map_contMDiffOn {v : C(closedDisk, M₁)} {U : ℂ → M₁}
    (hU : SmoothDiskExtension (E := E) v U) {φ : M₁ → M₂} {V : Set M₁} (hV : IsOpen V)
    (hrange : range v ⊆ V) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ V)
    {w : C(closedDisk, M₂)} (hw : ∀ z, w z = φ (v z)) :
    SmoothDiskExtension (E := E) w (φ ∘ U) := by
  obtain ⟨heq, N, hN, hDN, hUN⟩ := hU
  have hN' : IsOpen (N ∩ U ⁻¹' V) := hUN.continuousOn.isOpen_inter_preimage hN hV
  refine ⟨fun z => by rw [hw z, Function.comp_apply, heq z], N ∩ U ⁻¹' V, hN', fun z hz => ?_,
    hφ.comp (hUN.mono inter_subset_left) (fun z hz => hz.2)⟩
  refine ⟨hDN hz, hrange ⟨⟨z, hz⟩, ?_⟩⟩
  exact (heq ⟨z, hz⟩).symm

variable [CompleteSpace E]

theorem exists_smoothCompetitor_map
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ, E) M₁) (g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) M₂)
    {W₂ : Set M₂} {γ₁ : freeLoop M₁} {γ₂ : freeLoop M₂} {φ : M₁ → M₂}
    (hγ : ∀ θ, φ (γ₁ θ) = γ₂ θ) {v : C(closedDisk, M₁)}
    (hvs : DiskSmoothUpToBoundary (E := E) v) (hv : DiskWeakJordanTrace γ₁ v)
    {V : Set M₁} (hV : IsOpen V) (hrange : range v ⊆ V)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ V)
    {S : Set M₁} (hS : range v ⊆ S) (hW : MapsTo φ S W₂) {c : ℝ} (hc : 0 < c)
    (hmetric : ∀ p ∈ S, ∀ w : TangentSpace 𝓘(ℝ, E) p,
      g₂.inner (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) ≤
        c * g₁.inner p w w) :
    ∃ w : C(closedDisk, M₂), (∀ z, w z = φ (v z)) ∧
      (DiskSmoothUpToBoundary (E := E) w ∧ DiskWeakJordanTrace γ₂ w ∧ range w ⊆ W₂) ∧
      riemannianDiskArea g₂ w ≤ c * riemannianDiskArea g₁ v := by
  obtain ⟨U, hU⟩ := exists_smoothDiskExtension_of_diskSmoothUpToBoundary hvs
  have hcont : Continuous (fun z => φ (v z)) :=
    hφ.continuousOn.comp_continuous v.continuous (fun z => hrange ⟨z, rfl⟩)
  have hw : ∀ z, (⟨fun z => φ (v z), hcont⟩ : C(closedDisk, M₂)) z = φ (v z) := fun z => rfl
  exact ⟨⟨fun z => φ (v z), hcont⟩, hw,
    ⟨(hU.map_contMDiffOn hV hrange hφ hw).smoothUpToBoundary,
      DiskWeakJordanTrace.map hγ hw hv, range_map_subset hw hS hW⟩,
    riemannianDiskArea_map_le g₁ g₂ hU hV hrange hφ hS hc hmetric _ hw⟩

end Local

section Frozen

variable {M₀ M₁ : Type*}
  [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]

theorem smoothCompetitor_transport
    (g₀ : SmoothRiemannianMetric (𝓡 3) M₀) (g₁ : SmoothRiemannianMetric (𝓡 3) M₁)
    {W₀ : Set M₀} {W₁ : Set M₁} {γ₀ : freeLoop M₀} {γ₁ : freeLoop M₁} {φ : M₀ → M₁}
    {K : Set M₀} {c : ℝ} (hc : 0 < c) (hK : IsOpen K)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K) (hW : MapsTo φ (K ∩ W₀) W₁)
    (hγ : ∀ θ, φ (γ₀ θ) = γ₁ θ)
    (hmetric : ∀ p ∈ K, ∀ w : TangentSpace (𝓡 3) p,
      g₁.inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
        c * g₀.inner p w w)
    {v : C(closedDisk, M₀)} (hvs : DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v)
    (hv : DiskWeakJordanTrace γ₀ v) (hvW : range v ⊆ W₀) (hvK : range v ⊆ K) :
    ∃ w : C(closedDisk, M₁), (∀ z, w z = φ (v z)) ∧
      (DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) w ∧ DiskWeakJordanTrace γ₁ w ∧
        range w ⊆ W₁) ∧
      riemannianDiskArea g₁ w ≤ c * riemannianDiskArea g₀ v :=
  exists_smoothCompetitor_map g₀ g₁ hγ hvs hv hK hvK hφ (S := K ∩ W₀)
    (fun _ hx => ⟨hvK hx, hvW hx⟩) hW hc (fun p hp => hmetric p hp.1)

end Frozen

end DifferentialGeometry.Geometry

end
