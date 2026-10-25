import DifferentialGeometry.Topology.PiecewiseLinear.AnnularCollarExtensionSupport
import DifferentialGeometry.Topology.PiecewiseLinear.SeamAnnulusExtensionComplement
import DifferentialGeometry.Topology.PiecewiseLinear.Collar
import DifferentialGeometry.Topology.Compactness.Tube

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_annulus_complement_of_rim_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ (z, c) = z)
    (hWA : W ⊆ A) (hWtop : Disjoint W (φ '' (stdSimplexBoundary 2 ×ˢ {1}))) :
    ∃ η : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (closure (A \ W)) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {0}) =
        ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {d}) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {1}) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      closure (A \ W) ∩ W = ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {d}) ∧
      W ∪ closure (A \ W) = A :=
  exists_collar_complement_of_rim_collar (by norm_num : (0 : ℝ) < 1) hcd hφ hρ hzero hWA hWtop

theorem IsPLHomeomorphOn.exists_short_rim_collar_annulus_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ (z, c) = z)
    (hWA : W ⊆ A) :
    ∃ e : ℝ, c < e ∧ e ≤ d ∧
      let W' := ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c e)
      ∃ η : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (closure (A \ W')) ∧
        η '' (stdSimplexBoundary 2 ×ˢ {0}) =
          ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {e}) ∧
        η '' (stdSimplexBoundary 2 ×ˢ {1}) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
        closure (A \ W') ∩ W' = ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {e}) ∧
        W' ∪ closure (A \ W') = A := by
  let J₀ := φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})
  let J₁ := φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})
  have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsPolyhedron (φ '' (stdSimplexBoundary 2 ×ˢ {t})) := by
    have hpoly := hbd.prod (isHPolytope_singleton t).isPolyhedron
    have hsub : stdSimplexBoundary 2 ×ˢ {t} ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
      fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩
    exact hpoly.image_of_isPiecewiseAffineOn
      (hφ.isPiecewiseAffineOn.mono_of_isPolyhedron hpoly hsub) (hφ.bijOn.injOn.mono hsub)
  have hdis : Disjoint J₀ J₁ := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have heq := hφ.bijOn.injOn
      (show x ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩)
      (show y ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hy.1, hy.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩) (hxz.trans hyz.symm)
    exact zero_ne_one (hx.2.symm.trans ((congrArg Prod.snd heq).trans hy.2))
  have hO : J₁ᶜ ∈ 𝓝ˢ[A] J₀ := mem_nhdsSetWithin.mpr
    ⟨J₁ᶜ, (hJ 1 (by norm_num)).isClosed.isOpen_compl,
      fun z hz => fun hz' => disjoint_left.mp hdis hz hz', inter_subset_left⟩
  obtain ⟨e, hce, hed, he⟩ := IsCompact.exists_image_prod_Icc_subset
    (hJ 0 (by norm_num)).isCompact hcd hρ.isPiecewiseAffineOn.continuousOn
    (hρ.bijOn.mapsTo.mono_right hWA) (fun z hz => by rw [hzero z hz]; exact hz) hO
  have hsub : J₀ ×ˢ Icc c e ⊆ J₀ ×ˢ Icc c d :=
    prod_mono_right (Icc_subset_Icc le_rfl hed)
  have hρ' := hρ.restrict ((hJ 0 (by norm_num)).prod isHPolytope_Icc.isPolyhedron) hsub
  refine ⟨e, hce, hed, exists_collar_complement_of_rim_collar (by norm_num : (0 : ℝ) < 1) hce hφ hρ' hzero
    ((image_mono hsub).trans hρ.image_eq.subset |>.trans hWA) ?_⟩
  exact disjoint_left.mpr fun z hz hz' => he hz hz'

end DifferentialGeometry.Topology.PiecewiseLinear
