module

public import DifferentialGeometry.Topology.Manifold.AddCircle
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
public import DifferentialGeometry.Topology.Manifold.OneManifold.CircleConsequences
public import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology

theorem exists_addCircle_fibre_embedding {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [T2Space S] (p : S → Circle) (hp : ContMDiff (𝓡 2) (𝓡 1) ∞ p)
    (hsub : ∀ x, Surjective (mfderiv (𝓡 2) (𝓡 1) p x)) (hconn : IsConnected (p ⁻¹' {1})) :
    ∃ f : AddCircle (1 : ℝ) → S, IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ f ∧ range f = p ⁻¹' {1} := by
  let _ := DifferentialGeometry.Topology.Manifold.regularFiberChartedSpace p 1 hp
    (fun x _ => hsub x)
  have hman := DifferentialGeometry.Topology.Manifold.regularFiberIsManifold p 1 hp
    (fun x _ => hsub x)
  obtain ⟨c⟩ :=
    DifferentialGeometry.Topology.Manifold.OneManifold.nonempty_circle_diffeomorph_regularFiber
      p 1 hp (fun x _ => hsub x) (by simp)
      (isClosed_singleton.preimage hp.continuous).isCompact hconn
  let dC := AddCircle.diffeomorphCircle
  let f : AddCircle (1 : ℝ) → S := fun t => (c (dC t)).val
  have hval := DifferentialGeometry.Topology.Manifold.contMDiff_regularFiberInclusion p 1 hp
    (fun x _ => hsub x)
  have hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f := (hval.comp c.contMDiff).comp dC.contMDiff
  have hinj : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t) := by
    intro t
    have h1 := DifferentialGeometry.Topology.Manifold.mfderiv_regularFiberInclusion_injective
      p 1 hp (fun x _ => hsub x) (c (dC t))
    have hc1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t =
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) -
            Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) → ℝ) (𝓡 2) Subtype.val (c (dC t))).comp
          ((mfderiv (𝓡 1) 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) -
            Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) → ℝ) c (dC t)).comp
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) dC t)) := by
      have hcd := mfderiv_comp t ((c.contMDiff.mdifferentiable (by simp)) (dC t))
        ((dC.contMDiff.mdifferentiable (by simp)) t)
      have hvc := mfderiv_comp t ((hval.mdifferentiable (by simp)) (c (dC t)))
        (((c.contMDiff.comp dC.contMDiff).mdifferentiable (by simp)) t)
      rw [← hcd]
      exact hvc
    rw [hc1, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact h1.comp ((c.mfderivToContinuousLinearEquiv (by simp) (dC t)).injective.comp
      (dC.mfderivToContinuousLinearEquiv (by simp) t).injective)
  refine ⟨f, ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp)
    hf hinj, Topology.IsEmbedding.subtypeVal.comp (c.toHomeomorph.isEmbedding.comp
      dC.toHomeomorph.isEmbedding)⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (c (dC t)).2
  · intro hx
    refine ⟨dC.symm (c.symm ⟨x, hx⟩), ?_⟩
    change (c (dC (dC.symm (c.symm ⟨x, hx⟩)))).val = x
    rw [dC.apply_symm_apply, c.apply_symm_apply]

end DifferentialGeometry.Topology
