module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

universe u

variable {E F G H H' H'' M P N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace H' P]
  [TopologicalSpace N] [ChartedSpace H'' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {Z : ModelWithCorners ℝ G H''} [IsManifold J ∞ P]

theorem is_immersion_at_of_comp_partial_diffeomorph_of_continuousAt
    (e : PartialDiffeomorph I J M P ∞) (f : P → N) {p : M}
    (hf : ContinuousAt f (e p)) (θ : H ≃ₘ⟮I, J⟯ H') (L : E ≃L[ℝ] F)
    (hθ : ∀ y, J (θ y) = L (I y)) (hp : p ∈ e.source)
    (h : IsImmersionAtOfComplement PUnit.{1} I Z ∞ (f ∘ e) p) :
    IsImmersionAtOfComplement PUnit.{1} J Z ∞ f (e p) := by
  let α := (e.symm.toOpenPartialHomeomorph.trans h.domChart).trans
    θ.toHomeomorph.toOpenPartialHomeomorph
  have hαsource : α.source = e.target ∩ e.symm ⁻¹' h.domChart.source := by
    simp [α]
  have hαmax : α ∈ IsManifold.maximalAtlas J ∞ P := by
    apply α.mem_maximalAtlas_of_contMDiffOn
    · change ContMDiffOn J J ∞ (θ ∘ h.domChart ∘ e.symm) α.source
      rw [hαsource]
      exact θ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
          (e.symm.contMDiffOn.mono inter_subset_left) inter_subset_right)
    · change ContMDiffOn J J ∞ (e ∘ h.domChart.symm ∘ θ.symm) α.target
      have ht : α.target = θ.symm ⁻¹'
          (h.domChart.target ∩ h.domChart.symm ⁻¹' e.source) := by simp [α]
      rw [ht]
      exact (e.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono
          inter_subset_left) inter_subset_right).comp θ.symm.contMDiff.contMDiffOn
            (fun y hy => hy)
  have hleft : e.symm.toPartialEquiv (e.toPartialEquiv p) = p := e.left_inv hp
  have hxα : e p ∈ α.source := by
    rw [hαsource]
    refine ⟨e.map_source hp, ?_⟩
    change e.symm (e p) ∈ h.domChart.source
    rw [hleft]
    exact h.mem_domChart_source
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf
    (((L.symm).prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1})).trans h.equiv)
    α h.codChart hxα h.mem_codChart_source hαmax h.codChart_mem_maximalAtlas ?_
  intro v hv
  have hy := (α.extend J).map_target hv
  rw [OpenPartialHomeomorph.extend_source, hαsource] at hy
  let y := (α.extend J).symm v
  have hye : y ∈ e.target := hy.1
  have hym : e.symm y ∈ h.domChart.source := hy.2
  have hvα : (α.extend J) y = v := (α.extend J).right_inv hv
  have hvL : (h.domChart.extend I) (e.symm y) = L.symm v := by
    apply L.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (hθ (h.domChart (e.symm y))).symm.trans hvα
  have hvt : L.symm v ∈ (h.domChart.extend I).target := by
    rw [← hvL]
    exact (h.domChart.extend I).map_source
      (by rwa [OpenPartialHomeomorph.extend_source])
  have hinv : (h.domChart.extend I).symm (L.symm v) = e.symm y := by
    rw [← hvL]
    exact (h.domChart.extend I).left_inv
      (by rwa [OpenPartialHomeomorph.extend_source])
  have hright : e.toPartialEquiv (e.symm.toPartialEquiv y) = y := e.right_inv hye
  have hw := h.writtenInCharts hvt
  change (h.codChart.extend Z) (f (e ((h.domChart.extend I).symm (L.symm v)))) =
    h.equiv (L.symm v, 0) at hw
  rw [hinv, hright] at hw
  exact hw

theorem is_immersion_at_of_comp_partial_diffeomorph
    (e : PartialDiffeomorph I J M P ∞) (f : P → N)
    (hf : ContMDiff J Z ∞ f) (θ : H ≃ₘ⟮I, J⟯ H') (L : E ≃L[ℝ] F)
    (hθ : ∀ y, J (θ y) = L (I y)) {p : M} (hp : p ∈ e.source)
    (h : IsImmersionAtOfComplement PUnit.{1} I Z ∞ (f ∘ e) p) :
    IsImmersionAtOfComplement PUnit.{1} J Z ∞ f (e p) :=
  is_immersion_at_of_comp_partial_diffeomorph_of_continuousAt
    e f (p := p) (hf (e p)).continuousAt θ L hθ hp h

end DifferentialGeometry.Geometry.Manifold

end
