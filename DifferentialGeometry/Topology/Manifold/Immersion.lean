module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E E' E'' H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {K : ModelWithCorners ℝ E'' H''}

theorem mfderiv_injective_of_comp_eq_of_injective {f : M → N} {g : N → P} {h : M → P} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J K g (f x))
    (hgh : g ∘ f =ᶠ[𝓝 x] h)
    (hhi : Function.Injective (mfderiv I K h x)) :
    Function.Injective (mfderiv I J f x) := by
  have hcomp_inj : Function.Injective (mfderiv I K (g ∘ f) x) := by
    rw [hgh.mfderiv_eq]
    exact (tangentSpaceCast K (h x) ((g ∘ f) x)).injective.comp hhi
  intro v w hvw
  apply hcomp_inj
  rw [mfderiv_comp x hg hf]
  exact congrArg (fun z => mfderiv J K g (f x) z) hvw

theorem mfderiv_injective_of_leftInverse {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (hgf : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv I J f x) := by
  intro v w h
  have h1 := mfderiv_comp x hg hf
  rw [hgf.mfderiv_eq, mfderiv_id] at h1
  have hv := DFunLike.congr_fun h1 v
  have hw := DFunLike.congr_fun h1 w
  change v = mfderiv J I g (f x) (mfderiv I J f x v) at hv
  change w = mfderiv J I g (f x) (mfderiv I J f x w) at hw
  rw [hv, hw, h]

section PartialDiffeomorphComp

variable {E₁ E₂ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {H₁ G₁ : Type*} [TopologicalSpace H₁] [TopologicalSpace G₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {J₁ : ModelWithCorners ℝ E₂ G₁}
  {W₁ W₂ M₁ N₁ : Type*} [TopologicalSpace W₁] [ChartedSpace H₁ W₁]
  [TopologicalSpace W₂] [ChartedSpace H₁ W₂]
  [TopologicalSpace M₁] [ChartedSpace G₁ M₁]
  [TopologicalSpace N₁] [ChartedSpace G₁ N₁]

theorem isImmersionAtOfComplement_partialDiffeomorph_comp [IsManifold J₁ ∞ N₁]
    (Φ : PartialDiffeomorph J₁ J₁ M₁ N₁ ∞) {f : W₁ → M₁} {x : W₁}
    (hf : IsImmersionAtOfComplement F₁ I₁ J₁ ∞ f x) (hfc : ContinuousAt f x)
    (hx : f x ∈ Φ.source) :
    IsImmersionAtOfComplement F₁ I₁ J₁ ∞ (Φ ∘ f) x := by
  classical
  let U : Set W₁ := interior (f ⁻¹' Φ.source)
  have hU : IsOpen U := isOpen_interior
  have hxU : x ∈ U :=
    mem_interior_iff_mem_nhds.mpr (hfc.preimage_mem_nhds (Φ.open_source.mem_nhds hx))
  let φ := hf.domChart.restr U
  let ψ := Φ.symm.toOpenPartialHomeomorph.trans hf.codChart
  have hψ : ψ ∈ IsManifold.maximalAtlas J₁ ∞ N₁ := by
    apply ψ.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).comp
        (Φ.symm.contMDiffOn_toFun.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
    · exact Φ.symm.contMDiffOn_invFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).mono
          (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hφ : φ ∈ IsManifold.maximalAtlas I₁ ∞ W₁ :=
    restr_mem_maximalAtlas _ hf.domChart_mem_maximalAtlas hU
  have hfx : (Φ ∘ f) x ∈ ψ.source := by
    refine ⟨Φ.map_source hx, ?_⟩
    have hl : Φ.symm.toPartialEquiv (Φ.toPartialEquiv (f x)) = f x := Φ.toPartialEquiv.left_inv hx
    change Φ.symm.toPartialEquiv (Φ.toPartialEquiv (f x)) ∈ hf.codChart.source
    rw [hl]
    exact hf.mem_codChart_source
  have hcont : ContinuousAt (Φ ∘ f) x :=
    (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hx)).comp hfc
  apply IsImmersionAtOfComplement.mk_of_continuousAt hcont hf.equiv φ ψ
    (by change x ∈ hf.domChart.source ∩ interior U
        rw [hU.interior_eq]
        exact ⟨hf.mem_domChart_source, hxU⟩) hfx hφ hψ
  intro z hz
  have hm : (hf.domChart.extend I₁).symm z ∈ hf.domChart.source ∩ U := by
    simpa only [OpenPartialHomeomorph.extend_source, φ,
      OpenPartialHomeomorph.restr_source, hU.interior_eq,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      OpenPartialHomeomorph.restr_symm_apply] using (φ.extend I₁).map_target hz
  have hz' : z ∈ (hf.domChart.extend I₁).target := by
    have hz₁ := hz
    simp only [φ, OpenPartialHomeomorph.extend_target,
      OpenPartialHomeomorph.restr_target, hU.interior_eq] at hz₁ ⊢
    exact ⟨hz₁.1.1, hz₁.2⟩
  have hleft : Φ.symm.toPartialEquiv (Φ.toPartialEquiv
      (f ((hf.domChart.extend I₁).symm z))) =
      f ((hf.domChart.extend I₁).symm z) :=
    Φ.toPartialEquiv.left_inv (interior_subset (s := f ⁻¹' Φ.source) hm.2)
  change J₁ (hf.codChart (Φ.symm.toPartialEquiv
    (Φ.toPartialEquiv (f ((hf.domChart.extend I₁).symm z))))) = _
  rw [hleft]
  exact hf.writtenInCharts hz'

theorem isImmersionAtOfComplement_comp_partialDiffeomorph [IsManifold I₁ ∞ W₂]
    (Φ : PartialDiffeomorph I₁ I₁ W₂ W₁ ∞) {f : W₁ → M₁} {x : W₂} (hx : x ∈ Φ.source)
    (hf : IsImmersionAtOfComplement F₁ I₁ J₁ ∞ f (Φ x)) :
    IsImmersionAtOfComplement F₁ I₁ J₁ ∞ (f ∘ Φ) x := by
  classical
  let ψ := Φ.toOpenPartialHomeomorph.trans hf.domChart
  have hψ : ψ ∈ IsManifold.maximalAtlas I₁ ∞ W₂ := by
    apply ψ.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas hf.domChart_mem_maximalAtlas).comp
        (Φ.contMDiffOn_toFun.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
    · exact Φ.contMDiffOn_invFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hf.domChart_mem_maximalAtlas).mono
          (fun _ hz => hz.1)) (fun _ hz => hz.2)
  apply IsImmersionAtOfComplement.mk_of_charts hf.equiv ψ hf.codChart
    ⟨hx, hf.mem_domChart_source⟩ hf.mem_codChart_source hψ hf.codChart_mem_maximalAtlas
  · intro y hy
    exact hf.source_subset_preimage_source hy.2
  · intro z hz
    have hz₁ := hz
    simp only [ψ, OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.trans_target,
      mem_inter_iff, mem_preimage] at hz₁
    have hz' : z ∈ (hf.domChart.extend I₁).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨hz₁.1.1, hz₁.2⟩
    have hright : Φ.toPartialEquiv (Φ.symm.toPartialEquiv (hf.domChart.symm (I₁.symm z))) =
        hf.domChart.symm (I₁.symm z) :=
      Φ.toPartialEquiv.right_inv hz₁.1.2
    change J₁ (hf.codChart (f (Φ.toPartialEquiv (Φ.symm.toPartialEquiv
      (hf.domChart.symm (I₁.symm z)))))) = _
    rw [hright]
    exact hf.writtenInCharts hz'

end PartialDiffeomorphComp

end DifferentialGeometry.Topology.Manifold
