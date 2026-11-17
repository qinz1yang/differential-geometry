module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedModel
public import DifferentialGeometry.Topology.Ehresmann.CircleFibreTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_circleCut_of_boundary_eq_empty (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [Nonempty F]
    (f : F → W.Carrier) (hf : IsSmoothEmbedding IF W.model ∞ f) (hr : range f = p ⁻¹' {1}) :
    ∃ (Ψ : F × ℝ → W.Carrier) (φ : F ≃ₘ⟮IF, IF⟯ F),
      ContMDiff (IF.prod 𝓘(ℝ, ℝ)) W.model ∞ Ψ ∧
      (∀ z, Ψ (z, 0) = f z) ∧
      (∀ z s, Ψ (z, s + 1) = Ψ (φ z, s)) ∧
      (∀ α, InjOn Ψ (univ ×ˢ Ico α (α + 1))) ∧
      (∀ α x, ∃ z, ∃ t ∈ Ico α (α + 1), Ψ (z, t) = x) ∧
      ∀ a b u v : ℝ, 0 < b → b * (v - u) ≤ 1 →
        ∃ d : PartialDiffeomorph (IF.prod 𝓘(ℝ, ℝ)) W.model (F × ℝ) W.Carrier ∞,
          d.source = univ ×ˢ Ioo u v ∧ (d : F × ℝ → W.Carrier) = fun q => Ψ (q.1, a + b * q.2) := by
  obtain ⟨Q, e, -⟩ := GraphManifold.exists_closedModel_of_boundary_eq_empty W hW
  have hp' : ContMDiff (𝓡 3) (𝓡 1) ∞ (p ∘ e.symm) := hp.comp e.symm.contMDiff
  have hsub' : ∀ y, Surjective (mfderiv (𝓡 3) (𝓡 1) (p ∘ e.symm) y) := by
    intro y
    rw [mfderiv_comp y (hp.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp))]
    obtain ⟨L, hL⟩ := e.symm.isInvertible_mfderiv (x := y) (by simp)
    rw [ContinuousLinearMap.coe_comp, ← hL]
    exact (hsub _).comp L.surjective
  have hfc : ContMDiff IF (𝓡 3) ∞ (e ∘ f) := e.contMDiff.comp hf.isImmersion.contMDiff
  have hf' : IsSmoothEmbedding IF (𝓡 3) ∞ (e ∘ f) := by
    refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp) hfc
      fun z => ?_, e.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
    rw [mfderiv_comp z (e.contMDiff.mdifferentiableAt (by simp))
      (hf.isImmersion.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    obtain ⟨L, hL⟩ := e.isInvertible_mfderiv (x := f z) (by simp)
    rw [← hL]
    exact L.injective.comp ((hf.isImmersion.isImmersionAt z).mfderiv_injective (by simp))
  have hr' : range (e ∘ f) = (p ∘ e.symm) ⁻¹' {1} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have h : f z ∈ p ⁻¹' {1} := hr ▸ mem_range_self z
      change p (e.symm (e (f z))) = 1
      rw [e.symm_apply_apply]
      exact h
    · intro hy
      have h : e.symm y ∈ range f := by
        rw [hr]
        exact hy
      obtain ⟨w, hw⟩ := h
      exact ⟨w, by change e (f w) = y; rw [hw, e.apply_symm_apply]⟩
  obtain ⟨Ψ, φ, hΨ, h0, -, hper, hinj, hsurj, hchart⟩ :=
    Ehresmann.CircleFibre.exists_circleCut (p ∘ e.symm) hp' hsub' (e ∘ f) hf' hr'
  refine ⟨fun q => e.symm (Ψ q), φ, e.symm.contMDiff.comp hΨ, fun z => ?_, fun z s => ?_,
    fun α => ?_, fun α x => ?_, fun a b u v hb hbv => ?_⟩
  · change e.symm (Ψ (z, 0)) = f z
    rw [h0]
    exact e.symm_apply_apply (f z)
  · change e.symm (Ψ (z, s + 1)) = e.symm (Ψ (φ z, s))
    rw [hper]
  · exact e.symm.injective.comp_injOn (hinj α)
  · obtain ⟨z, t, ht, hzt⟩ := hsurj α (e x)
    exact ⟨z, t, ht, by change e.symm (Ψ (z, t)) = x; rw [hzt, e.symm_apply_apply]⟩
  · obtain ⟨d, hds, hdf⟩ := hchart a b u v hb hbv
    refine ⟨d.trans e.symm.toPartialDiffeomorph, ?_, ?_⟩
    · rw [PartialDiffeomorph.trans_source, hds]
      exact inter_eq_left.mpr fun q _ => trivial
    · funext q
      change e.symm (d q) = e.symm (Ψ (q.1, a + b * q.2))
      rw [hdf]

end DifferentialGeometry.Topology.ThreeManifold
