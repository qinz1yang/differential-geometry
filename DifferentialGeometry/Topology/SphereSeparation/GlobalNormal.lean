module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Topology.SphereSeparation.LocalNormalForm
public import DifferentialGeometry.Topology.Embedding.LocalRetraction

@[expose] public section

set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.SphereSeparation

variable {e : SphereTwo → EuclideanThree} {x : SphereTwo}

noncomputable def sphereImmersionLocalRetraction
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    EuclideanThree → SphereTwo :=
  fun y ↦ h.domChart.symm ((h.equiv.symm (h.codChart y)).1)

private theorem immersion_normal_form_at_base
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    h.codChart (e x) = h.equiv (h.domChart x, 0) := by
  have hxTarget : h.domChart x ∈ h.domChart.target :=
    h.domChart.map_source h.mem_domChart_source
  have hxNormal := writtenInCharts_sphereTwo h hxTarget
  simpa [Function.comp_apply,
    h.domChart.left_inv h.mem_domChart_source] using hxNormal

theorem contMDiffAt_sphereImmersionLocalRetraction
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
      (sphereImmersionLocalRetraction h) (e x) := by
  have hfun : sphereImmersionLocalRetraction h =
      Manifold.IsImmersionAtOfComplement.localRetraction h := by
    funext y
    simp [sphereImmersionLocalRetraction,
      Manifold.IsImmersionAtOfComplement.localRetraction]
  rw [hfun]
  exact h.contMDiffAt_localRetraction

theorem sphereImmersionLocalRetraction_comp_eventuallyEq
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    sphereImmersionLocalRetraction h ∘ e =ᶠ[nhds x] id := by
  have hfun : sphereImmersionLocalRetraction h =
      Manifold.IsImmersionAtOfComplement.localRetraction h := by
    funext y
    simp [sphereImmersionLocalRetraction,
      Manifold.IsImmersionAtOfComplement.localRetraction]
  rw [hfun]
  exact h.localRetraction_comp_eventuallyEq

theorem injective_mfderiv_of_isImmersionAtOfComplement_real
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    Function.Injective
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (modelWithCornersSelf ℝ EuclideanThree) e x) :=
  h.injective_mfderiv_localRetraction

theorem injective_mvfderiv_of_isImmersionAtOfComplement_real
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    Function.Injective (mvfderiv
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e x) :=
  h.injective_mvfderiv_localRetraction

noncomputable def embeddedSphereTangentPlane
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) :
    Submodule ℝ EuclideanThree :=
  LinearMap.range
    (mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e x).toLinearMap

noncomputable def embeddedSphereNormalLine
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) :
    Submodule ℝ EuclideanThree :=
  (embeddedSphereTangentPlane e x)ᗮ

theorem finrank_embeddedSphereTangentPlane
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    Module.finrank ℝ (embeddedSphereTangentPlane e x) = 2 := by
  rw [embeddedSphereTangentPlane,
    (isImmersionAtOfComplement_real_of_isSmoothEmbedding he x).finrank_range_mvfderiv_localRetraction]
  norm_num [Module.finrank_fin_fun]

theorem finrank_embeddedSphereNormalLine
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    Module.finrank ℝ (embeddedSphereNormalLine e x) = 1 := by
  rw [embeddedSphereNormalLine, embeddedSphereTangentPlane,
    Manifold.finrank_orthogonal_range_mvfderiv_of_injective
      (isImmersionAtOfComplement_real_of_isSmoothEmbedding he x).injective_mvfderiv_localRetraction]
  norm_num [EuclideanThree, Module.finrank_fin_fun]

theorem isCompl_embeddedSphereTangentPlane_normalLine
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) :
    IsCompl (embeddedSphereTangentPlane e x) (embeddedSphereNormalLine e x) := by
  exact (embeddedSphereTangentPlane e x).isCompl_orthogonal

theorem mem_embeddedSphereNormalLine_iff
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) (v : EuclideanThree) :
    v ∈ embeddedSphereNormalLine e x ↔
      ∀ w ∈ embeddedSphereTangentPlane e x, inner ℝ w v = 0 := by
  rw [embeddedSphereNormalLine, Submodule.mem_orthogonal]

theorem exists_nonzero_mem_embeddedSphereNormalLine
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    ∃ v : EuclideanThree, v ≠ 0 ∧ v ∈ embeddedSphereNormalLine e x := by
  have hne : embeddedSphereNormalLine e x ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank ℝ (embeddedSphereNormalLine e x) = 0 := by
      rw [hbot]
      simp
    rw [finrank_embeddedSphereNormalLine he] at hzero
    omega
  obtain ⟨v, hv, hvne⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨v, hvne, hv⟩

theorem EmbeddedSphereNormalChart.contMDiffOn_normalCoordinate
    {e : SphereTwo → EuclideanThree} {x : SphereTwo}
    (c : EmbeddedSphereNormalChart e x) :
    ContMDiffOn (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ ℝ) ∞
      c.normalCoordinate c.neighborhood := by
  change ContMDiffOn (modelWithCornersSelf ℝ EuclideanThree)
    (modelWithCornersSelf ℝ ℝ) ∞
    (fun y ↦ (c.normalForm.equiv.symm (c.normalForm.codChart y)).2)
    c.neighborhood
  intro y hy
  have hcod : ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ c.normalForm.codChart y :=
    contMDiffAt_of_mem_maximalAtlas c.normalForm.codChart_mem_maximalAtlas
      (c.neighborhood_subset_codChart_source hy)
  have hlinear : ContDiff ℝ ∞ (fun z : EuclideanThree ↦
      (c.normalForm.equiv.symm z).2) :=
    contDiff_snd.comp c.normalForm.equiv.symm.contDiff
  exact (hlinear.contDiffAt.contMDiffAt.comp y hcod).contMDiffWithinAt

end DifferentialGeometry.Topology.SphereSeparation
