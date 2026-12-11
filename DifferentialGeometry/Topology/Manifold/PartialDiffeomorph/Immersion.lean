module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenPartialHomeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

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

theorem isImmersionAt_of_comp
    (e : PartialDiffeomorph I J M P ∞) (f : P → N)
    (hf : ContMDiff J Z ∞ f) (θ : H ≃ₘ⟮I, J⟯ H') (L : E ≃L[ℝ] F)
    (hθ : ∀ y, J (θ y) = L (I y)) {p : M} (hp : p ∈ e.source)
    (h : Manifold.IsImmersionAtOfComplement PUnit.{1} I Z ∞ (f ∘ e) p) :
    Manifold.IsImmersionAtOfComplement PUnit.{1} J Z ∞ f (e p) := by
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
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (hf (e p)).continuousAt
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

section LocalInverse

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y]

theorem isImmersionAtOfComplement_of_localInverse (ι : X → Y)
    (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι) (hinj : Injective ι) (x : X) {U : Set Y}
    (hU : IsOpen U) (hxU : ι x ∈ U) {g : Y → X} (hg : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ g U)
    (hιg : ∀ y ∈ U, ι (g y) = y) :
    Manifold.IsImmersionAtOfComplement PUnit.{1} (𝓡∂ 2) (𝓡∂ 2) ∞ ι x := by
  let R := OpenPartialHomeomorph.localInverse ι hι.continuous hinj hU hg.continuousOn hιg
  let ψ := chartAt (EuclideanHalfSpace 2) (ι x)
  let φ := R.trans ψ
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact contMDiffOn_chart.comp (hι.contMDiffOn.mono Set.inter_subset_left)
        (fun _ hy => hy.2)
    · exact hg.comp (contMDiffOn_chart_symm.mono Set.inter_subset_left)
        (fun _ hy => hy.2)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hι.continuous.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 2)) PUnit.{1}) φ ψ
    ⟨hxU, mem_chart_source _ _⟩ (mem_chart_source _ _) hφ (IsManifold.chart_mem_maximalAtlas _) ?_
  intro u hu
  rw [OpenPartialHomeomorph.extend_target] at hu
  obtain ⟨hφt, hrange⟩ := hu
  have hψt : (𝓡∂ 2).symm u ∈ ψ.target := hφt.1
  have hU' : ψ.symm ((𝓡∂ 2).symm u) ∈ U := hφt.2
  change (𝓡∂ 2) (ψ (ι (g (ψ.symm ((𝓡∂ 2).symm u))))) = u
  rw [hιg _ hU', ψ.right_inv hψt, (𝓡∂ 2).right_inv hrange]

end LocalInverse

end DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
