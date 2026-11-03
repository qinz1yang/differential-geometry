module

public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskAreaComparison
public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskTransport

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.MinimalSurface

section OneStep

variable {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [IsManifold (𝓡 3) ∞ M₂]
  [T2Space M₂]

theorem exists_isExteriorSpanningDisk_area_le
    (g₁ : SmoothRiemannianMetric (𝓡 3) M₁) (g₂ : SmoothRiemannianMetric (𝓡 3) M₂)
    {W₁ : Set M₁} {W₂ : Set M₂} {γ₁ : freeLoop M₁} {γ₂ : freeLoop M₂}
    {φ : M₁ → M₂} {V : Set M₁} (hV : IsOpen V) (hWV : W₁ ⊆ V)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V)
    (hinj : InjOn φ W₁)
    (himm : ∀ p ∈ W₁, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ p))
    (hW : MapsTo φ W₁ W₂) (hint : MapsTo φ (interior W₁) (interior W₂))
    (hfr : MapsTo φ (frontier W₁) (frontier W₂))
    (hγ : ∀ θ, φ (γ₁ θ) = γ₂ θ) {c : ℝ} (hc : 0 < c)
    (hmetric : ∀ p ∈ W₁, ∀ w : TangentSpace (𝓡 3) p,
      g₂.inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
        c * g₁.inner p w w)
    {u : C(closedDisk, M₁)} (hu : isExteriorSpanningDisk W₁ γ₁ u) :
    ∃ v : C(closedDisk, M₂), isExteriorSpanningDisk W₂ γ₂ v ∧
      riemannianDiskArea g₂ v ≤ c * riemannianDiskArea g₁ u := by
  obtain ⟨v, hv, hext⟩ := exists_isExteriorSpanningDisk_map hu hV hWV hφ hinj himm hW hint hfr hγ
  obtain ⟨_, _, _, hrange, _, U, hUext, _⟩ := hu
  exact ⟨v, hext, riemannianDiskArea_map_le g₁ g₂ hUext hV (hrange.trans hWV) hφ hrange hc
    hmetric v hv⟩

end OneStep

section Family

variable (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
  [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)] [∀ t, IsManifold (𝓡 3) ∞ (M t)]
  [∀ t, T2Space (M t)]

theorem hcomparison_of_transport
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t₀ : ℝ) (ht₀ : T ≤ t₀) (ε δ : ℝ)
    (hforward : ∀ (t : ℝ) (ht : T ≤ t), |t - t₀| < δ →
      ∃ (φ : M t₀ → M t) (V : Set (M t₀)), IsOpen V ∧ W t₀ ⊆ V ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧ InjOn φ (W t₀) ∧
        (∀ p ∈ W t₀, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ p)) ∧
        MapsTo φ (W t₀) (W t) ∧ MapsTo φ (interior (W t₀)) (interior (W t)) ∧
        MapsTo φ (frontier (W t₀)) (frontier (W t)) ∧
        (∀ θ, φ (γ t₀ ht₀ θ) = γ t ht θ) ∧
        ∀ p ∈ W t₀, ∀ w : TangentSpace (𝓡 3) p,
          (g t).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
            Real.exp ε * (g t₀).inner p w w)
    (hbackward : ∀ (t : ℝ) (ht : T ≤ t), |t - t₀| < δ →
      ∃ (ψ : M t → M t₀) (V : Set (M t)), IsOpen V ∧ W t ⊆ V ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ V ∧ InjOn ψ (W t) ∧
        (∀ p ∈ W t, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ p)) ∧
        MapsTo ψ (W t) (W t₀) ∧ MapsTo ψ (interior (W t)) (interior (W t₀)) ∧
        MapsTo ψ (frontier (W t)) (frontier (W t₀)) ∧
        (∀ θ, ψ (γ t ht θ) = γ t₀ ht₀ θ) ∧
        ∀ p ∈ W t, ∀ w : TangentSpace (𝓡 3) p,
          (g t₀).inner (ψ p) (mfderiv (𝓡 3) (𝓡 3) ψ p w) (mfderiv (𝓡 3) (𝓡 3) ψ p w) ≤
            Real.exp ε * (g t).inner p w w) :
    ∀ (t : ℝ) (ht : T ≤ t), |t - t₀| < δ →
      (∀ u : C(closedDisk, M t₀), isExteriorSpanningDisk (W t₀) (γ t₀ ht₀) u →
        riemannianDiskArea (g t₀) u = leastExteriorDiskArea (g t₀) (W t₀) (γ t₀ ht₀) →
        ∃ v : C(closedDisk, M t), isExteriorSpanningDisk (W t) (γ t ht) v ∧
          riemannianDiskArea (g t) v ≤ Real.exp ε * riemannianDiskArea (g t₀) u) ∧
      (∀ v : C(closedDisk, M t), isExteriorSpanningDisk (W t) (γ t ht) v →
        riemannianDiskArea (g t) v = leastExteriorDiskArea (g t) (W t) (γ t ht) →
        ∃ u : C(closedDisk, M t₀), isExteriorSpanningDisk (W t₀) (γ t₀ ht₀) u ∧
          riemannianDiskArea (g t₀) u ≤ Real.exp ε * riemannianDiskArea (g t) v) := by
  intro t ht hd
  constructor
  · intro u hu _
    obtain ⟨φ, V, hV, hWV, hφ, hinj, himm, hW, hint, hfr, hγ, hmet⟩ := hforward t ht hd
    exact exists_isExteriorSpanningDisk_area_le (g t₀) (g t) hV hWV hφ hinj himm hW hint hfr
      hγ (Real.exp_pos ε) hmet hu
  · intro v hv _
    obtain ⟨ψ, V, hV, hWV, hψ, hinj, himm, hW, hint, hfr, hγ, hmet⟩ := hbackward t ht hd
    exact exists_isExteriorSpanningDisk_area_le (g t) (g t₀) hV hWV hψ hinj himm hW hint hfr
      hγ (Real.exp_pos ε) hmet hv

end Family

end DifferentialGeometry.Geometry.MinimalSurface

end
