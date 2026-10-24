import DifferentialGeometry.Topology.Embedding.AmbientIsotopy
import DifferentialGeometry.Topology.Manifold.SphereAnnulusBoundaryMatching
import DifferentialGeometry.Topology.Embedding.AnnulusAmbientIsotopy

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

open private injective_mfderiv_of_smooth_partial_equiv from DifferentialGeometry.Topology.Manifold.SphereAnnulusBoundaryMatching

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev CI := (𝓡 2).prod (𝓡∂ 1)

private theorem isSmoothEmbedding_annulus_slice
    (e : PartialEquiv (S2 × unitInterval) E3) (hes : e.source = univ)
    (he : ContMDiff CI (𝓡 3) ∞ e) (hei : ContMDiffOn (𝓡 3) CI ∞ e.symm e.target)
    (t : unitInterval) : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p : S2 => e (p,t)) := by
  have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun p : S2 => e (p,t)) :=
    he.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨isImmersion_of_injective_mfderiv (by decide) hs ?_,
    hs.continuous.isClosedEmbedding (fun p q h => congrArg Prod.fst (e.injective_of_source_eq_univ hes h))
      |>.isEmbedding⟩
  intro p
  have hinc : ContMDiff (𝓡 2) CI ∞ (fun q : S2 => (q,t)) := contMDiff_id.prodMk contMDiff_const
  change Injective (mfderiv (𝓡 2) (𝓡 3) (e ∘ fun q : S2 => (q,t)) p)
  rw [mfderiv_comp p (he.mdifferentiableAt (by decide)) (hinc.mdifferentiableAt (by decide)),mfderiv_prod_left]
  exact (injective_mfderiv_of_smooth_partial_equiv e hes he hei (p,t)).comp
    (fun _ _ h => congrArg Prod.fst h)

theorem exists_supported_diffeomorph_matching_annulus_ends
    (e : PartialEquiv (S2 × unitInterval) E3) (hes : e.source = univ)
    (he : ContMDiff CI (𝓡 3) ∞ e) (hei : ContMDiffOn (𝓡 3) CI ∞ e.symm e.target)
    {U : Set E3} (hU : IsOpen U) (hetU : e.target ⊆ U) :
    ∃ F : E3 ≃ₘ[ℝ] E3,
      (∀ p : S2, F (e (p,0)) = e (p,1)) ∧
      ∃ K : Set E3, IsCompact K ∧ K ⊆ U ∧ EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  let e' : S2 × unitInterval → E3 := fun q => e q
  have he' : ContMDiff CI (𝓡 3) ∞ e' := he
  have hemb : ∀ t : unitInterval,
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p : S2 => e' (p, t)) :=
    fun t => isSmoothEmbedding_annulus_slice e hes he hei t
  have heU : e' '' univ ⊆ U := by
    rintro z ⟨q, -, rfl⟩
    exact hetU (e.map_source (hes ▸ mem_univ q))
  exact _root_.Manifold.exists_supported_diffeomorph_matching_annulus_ends he' hemb hU heU

end DifferentialGeometry.Topology.Manifold
