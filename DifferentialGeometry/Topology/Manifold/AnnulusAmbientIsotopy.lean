module

public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary
public import DifferentialGeometry.Topology.Manifold.SphereAnnulusBoundaryMatching
public import DifferentialGeometry.Topology.Embedding.AnnulusAmbientIsotopy
import all DifferentialGeometry.Topology.Manifold.SphereAnnulusBoundaryMatching
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Topology.Manifold (injective_mfderiv_of_smooth_partial_equiv)

abbrev AnnulusAmbientIsotopy.E3 := EuclideanSpace ℝ (Fin 3)
abbrev AnnulusAmbientIsotopy.S2 := Metric.sphere (0 : AnnulusAmbientIsotopy.E3) 1

private theorem isSmoothEmbedding_annulus_slice
    (e : PartialEquiv (AnnulusAmbientIsotopy.S2 × unitInterval) AnnulusAmbientIsotopy.E3) (hes : e.source = univ)
    (he : ContMDiff ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) ∞ e) (hei : ContMDiffOn (𝓡 3) ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ e.symm e.target)
    (t : unitInterval) : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p : AnnulusAmbientIsotopy.S2 => e (p,t)) := by
  have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun p : AnnulusAmbientIsotopy.S2 => e (p,t)) :=
    he.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨isImmersion_of_injective_mfderiv (by decide) hs ?_,
    hs.continuous.isClosedEmbedding (fun p q h => congrArg Prod.fst (e.injective_of_source_eq_univ hes h))
      |>.isEmbedding⟩
  intro p
  have hinc : ContMDiff (𝓡 2) ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ (fun q : AnnulusAmbientIsotopy.S2 => (q,t)) := contMDiff_id.prodMk contMDiff_const
  change Injective (mfderiv (𝓡 2) (𝓡 3) (e ∘ fun q : AnnulusAmbientIsotopy.S2 => (q,t)) p)
  rw [mfderiv_comp p (he.mdifferentiableAt (by decide)) (hinc.mdifferentiableAt (by decide)),mfderiv_prod_left]
  exact (injective_mfderiv_of_smooth_partial_equiv e hes he hei (p,t)).comp
    (fun _ _ h => congrArg Prod.fst h)

theorem exists_supported_diffeomorph_matching_annulus_ends
    (e : PartialEquiv (AnnulusAmbientIsotopy.S2 × unitInterval) AnnulusAmbientIsotopy.E3) (hes : e.source = univ)
    (he : ContMDiff ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) ∞ e) (hei : ContMDiffOn (𝓡 3) ProductHalfSpaceBoundary.SphereHalfSpaceModel ∞ e.symm e.target)
    {U : Set AnnulusAmbientIsotopy.E3} (hU : IsOpen U) (hetU : e.target ⊆ U) :
    ∃ F : AnnulusAmbientIsotopy.E3 ≃ₘ[ℝ] AnnulusAmbientIsotopy.E3,
      (∀ p : AnnulusAmbientIsotopy.S2, F (e (p,0)) = e (p,1)) ∧
      ∃ K : Set AnnulusAmbientIsotopy.E3, IsCompact K ∧ K ⊆ U ∧ EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  exact _root_.Manifold.exists_supported_diffeomorph_matching_annulus_ends
    (S := AnnulusAmbientIsotopy.S2) (E := AnnulusAmbientIsotopy.E3) (F := EuclideanSpace ℝ (Fin 2)) (H := EuclideanSpace ℝ (Fin 2))
    (I := 𝓡 2) he
    (fun t => isSmoothEmbedding_annulus_slice e hes he hei t) hU (by
      rintro z ⟨q, -, rfl⟩
      exact hetU (e.map_source (hes ▸ mem_univ q)))

end DifferentialGeometry.Topology.Manifold
