module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Normalize
public import DifferentialGeometry.Topology.SphereSeparation.GlobalNormal
public import DifferentialGeometry.Analysis.InnerProductSpace.CofactorNormal

@[expose] public section

open Function Set Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

open DifferentialGeometry.Analysis.InnerProductSpace

namespace DifferentialGeometry.Topology.SphereSeparation

abbrev R3 := Fin 3 → ℝ

noncomputable def matrixAdjugateNormal
    (A : Matrix (Fin 3) (Fin 3) ℝ) (x : R3) : R3 :=
  A.adjugateᵀ *ᵥ x

theorem continuous_matrixAdjugateNormal :
    Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
      matrixAdjugateNormal p.1 p.2 := by
  exact (continuous_fst.matrix_adjugate.matrix_transpose).matrix_mulVec continuous_snd

theorem contDiff_matrixAdjugateNormal :
    ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
      matrixAdjugateNormal p.1 p.2 := by
  have hentry : ∀ i j : Fin 3,
      ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦ p.1 i j := by
    intro i j
    fun_prop
  have hadj : ∀ i j : Fin 3,
      ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
        p.1.adjugate i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 1 1).mul (hentry 2 2) |>.sub ((hentry 1 2).mul (hentry 2 1))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 0 1).mul (hentry 2 2)).neg.add ((hentry 0 2).mul (hentry 2 1))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 0 1).mul (hentry 1 2) |>.sub ((hentry 0 2).mul (hentry 1 1))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 1 0).mul (hentry 2 2)).neg.add ((hentry 1 2).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 0 0).mul (hentry 2 2) |>.sub ((hentry 0 2).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 0 0).mul (hentry 1 2)).neg.add ((hentry 0 2).mul (hentry 1 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 1 0).mul (hentry 2 1) |>.sub ((hentry 1 1).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 0 0).mul (hentry 2 1)).neg.add ((hentry 0 1).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 0 0).mul (hentry 1 1) |>.sub ((hentry 0 1).mul (hentry 1 0))
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
    ∑ j, p.1.adjugate j i * p.2 j
  exact ContDiff.sum fun j _ ↦
    (hadj j i).mul ((contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_snd)

noncomputable def adjugateNormal (A : R3 →ₗ[ℝ] R3) (x : R3) : R3 :=
  matrixAdjugateNormal (LinearMap.toMatrix' A) x

theorem rank_le_one_of_adjugate_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hadj : A.adjugate = 0) : A.rank ≤ 1 := by
  have h := (Matrix.adjugate_eq_zero_iff_rank_le_sub_two (K := ℝ) (n := Fin 3)
    (by norm_num) A).mp hadj
  simpa using h

theorem adjugate_ne_zero_of_rank_eq_two (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hrank : A.rank = 2) : A.adjugate ≠ 0 := by
  intro h
  have hle := (Matrix.adjugate_eq_zero_iff_rank_le_sub_two (K := ℝ) (n := Fin 3)
    (by norm_num) A).mp h
  have hle' : A.rank ≤ 1 := by simpa using hle
  omega

theorem adjugateNormal_orthogonal (A : R3 →ₗ[ℝ] R3) (x w : R3)
    (hdet : (LinearMap.toMatrix' A).det = 0) :
    A w ⬝ᵥ adjugateNormal A x = 0 := by
  rw [← LinearMap.toMatrix'_mulVec A w]
  simpa [adjugateNormal, matrixAdjugateNormal] using
    matrix_adjugate_transpose_mulVec_mem_orthogonal_range (LinearMap.toMatrix' A) x hdet w

theorem adjugateNormal_ne_zero_of_rank_two_of_mem_ker
    (A : R3 →ₗ[ℝ] R3) (x : R3) (hx : x ≠ 0)
    (hxker : A x = 0)
    (hrank : Module.finrank ℝ (LinearMap.range A) = 2) :
    adjugateNormal A x ≠ 0 := by
  let M := LinearMap.toMatrix' A
  have hrankM : M.rank = 2 := by
    rw [Matrix.rank, ← Matrix.toLin'_apply']
    change Module.finrank ℝ
      (LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' A))) = 2
    rw [Matrix.toLin'_toMatrix']
    exact hrank
  have hxker' : M *ᵥ x = 0 := by
    rw [LinearMap.toMatrix'_mulVec]
    exact hxker
  have hrank' : M.rank + 1 = Fintype.card (Fin 3) := by
    rw [Fintype.card_fin, hrankM]
  have hne := matrix_adjugate_transpose_mulVec_ne_zero_of_rank M x hx hxker' hrank'
  simpa [adjugateNormal, matrixAdjugateNormal, M] using hne

noncomputable abbrev e3coord :
    EuclideanThree ≃L[ℝ] R3 :=
  EuclideanSpace.equiv (Fin 3) ℝ

noncomputable def coordinateLinearMap
    (A : EuclideanThree →L[ℝ]
      EuclideanThree) : R3 →ₗ[ℝ] R3 :=
  e3coord.toLinearMap.comp (A.toLinearMap.comp e3coord.symm.toLinearMap)

theorem finrank_range_coordinateLinearMap
    (A : EuclideanThree →L[ℝ]
      EuclideanThree) :
    Module.finrank ℝ (LinearMap.range (coordinateLinearMap A)) =
      Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
  rw [coordinateLinearMap, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e3coord.symm.toLinearEquiv),
    LinearEquiv.finrank_map_eq]

noncomputable def euclideanAdjugateNormal
    (A : EuclideanThree →L[ℝ]
      EuclideanThree)
    (x : EuclideanThree) :
      EuclideanThree :=
  e3coord.symm (adjugateNormal (coordinateLinearMap A) (e3coord x))

theorem euclideanAdjugateNormal_ne_zero
    (A : EuclideanThree →L[ℝ]
      EuclideanThree)
    (x : EuclideanThree)
    (hx : x ≠ 0) (hxker : A x = 0)
    (hrank : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 2) :
    euclideanAdjugateNormal A x ≠ 0 := by
  apply e3coord.symm.injective.ne
  apply adjugateNormal_ne_zero_of_rank_two_of_mem_ker
  · exact e3coord.injective.ne hx
  · simp [coordinateLinearMap, hxker]
  · rw [finrank_range_coordinateLinearMap]
    exact hrank

theorem euclideanAdjugateNormal_mem_orthogonal_range
    (A : EuclideanThree →L[ℝ]
      EuclideanThree)
    (x : EuclideanThree)
    (hxker : A x = 0) :
    euclideanAdjugateNormal A x ∈
      Submodule.orthogonal (LinearMap.range A.toLinearMap) := by
  by_cases hx : x = 0
  · subst x
    simp [euclideanAdjugateNormal, adjugateNormal, matrixAdjugateNormal]
  rw [Submodule.mem_orthogonal]
  rintro w ⟨u, rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [euclideanAdjugateNormal, e3coord,
    PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, star_trivial]
  rw [dotProduct_comm]
  change coordinateLinearMap A (e3coord u) ⬝ᵥ
    adjugateNormal (coordinateLinearMap A) (e3coord x) = 0
  apply adjugateNormal_orthogonal
  by_contra hdet
  let M := LinearMap.toMatrix' (coordinateLinearMap A)
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero hdet
  have hcoordker : M *ᵥ e3coord x = 0 := by
    rw [LinearMap.toMatrix'_mulVec]
    simp [coordinateLinearMap, hxker]
  have hxzero : e3coord x = 0 := hinj (by simpa using hcoordker)
  exact hx (e3coord.injective (by simpa using hxzero))

noncomputable def sphereTwoBasepoint :
  SphereTwo :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    simp⟩

noncomputable def radialProjection
    (y : EuclideanThree) :
    SphereTwo :=
    if hy : y = 0 then sphereTwoBasepoint else
    ⟨NormedSpace.normalize y,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hy)⟩

@[simp] theorem coe_radialProjection_of_ne_zero
    (y : EuclideanThree) (hy : y ≠ 0) :
    (radialProjection y : EuclideanThree) =
      NormedSpace.normalize y := by
  simp [radialProjection, hy]

@[simp] theorem radialProjection_coe_sphere
    (x : SphereTwo) :
    radialProjection x = x := by
  apply Subtype.ext
  rw [coe_radialProjection_of_ne_zero x (ne_zero_of_mem_unit_sphere x)]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (norm_eq_of_mem_sphere x)

theorem contDiffAt_normalize
    (y : EuclideanThree) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ NormedSpace.normalize y := by
  change ContDiffAt ℝ ∞ (fun z ↦ ‖z‖⁻¹ • z) y
  exact ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul
    contDiffAt_id

theorem contDiffAt_coe_radialProjection
    (y : EuclideanThree) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞
      (fun z ↦ (radialProjection z :
        EuclideanThree)) y := by
  apply (contDiffAt_normalize y hy).congr_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton hy] with z hz
  exact coe_radialProjection_of_ne_zero z hz

noncomputable def puncturedEuclideanThree : TopologicalSpace.Opens
    EuclideanThree :=
  ⟨{y | y ≠ 0}, isOpen_compl_singleton⟩

noncomputable def puncturedRadialProjection
    (y : puncturedEuclideanThree) :
    SphereTwo :=
  ⟨NormedSpace.normalize (y :
      EuclideanThree),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize y.property)⟩

theorem contMDiff_punctured_normalize :
    ContMDiff (modelWithCornersSelf ℝ
      EuclideanThree)
      (modelWithCornersSelf ℝ
        EuclideanThree) ∞
      (fun y : puncturedEuclideanThree ↦
        NormedSpace.normalize (y :
          EuclideanThree)) := by
  intro y
  exact (contDiffAt_normalize y y.property).contMDiffAt.comp y
    (contMDiff_subtype_val.contMDiffAt)

theorem contMDiff_puncturedRadialProjection :
    ContMDiff (modelWithCornersSelf ℝ
      EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) ∞
      puncturedRadialProjection := by
  let _ : Fact (Module.finrank ℝ
      EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree,
      Module.finrank_fin_fun]⟩
  exact contMDiff_punctured_normalize.codRestrict_sphere _

noncomputable def puncturedRadialExtension
    (e : SphereTwo →
      EuclideanThree) :
    puncturedEuclideanThree →
      EuclideanThree :=
  e ∘ puncturedRadialProjection

theorem contMDiff_puncturedRadialExtension
    {e : SphereTwo →
      EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ
        EuclideanThree) ∞ e) :
    ContMDiff (modelWithCornersSelf ℝ
      EuclideanThree)
      (modelWithCornersSelf ℝ
        EuclideanThree) ∞
      (puncturedRadialExtension e) := by
  exact he.contMDiff.comp contMDiff_puncturedRadialProjection

noncomputable def spherePointInPunctured
    (x : SphereTwo) :
    puncturedEuclideanThree :=
  ⟨x, ne_zero_of_mem_unit_sphere x⟩

@[simp] theorem puncturedRadialExtension_spherePoint
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo) :
    puncturedRadialExtension e (spherePointInPunctured x) = e x := by
  simp [puncturedRadialExtension, puncturedRadialProjection,
    spherePointInPunctured, NormedSpace.normalize_eq_self_of_norm_eq_one,
    norm_eq_of_mem_sphere]

noncomputable def radialExtensionDerivative
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo) :
    EuclideanThree →L[ℝ]
      EuclideanThree :=
  mvfderiv (modelWithCornersSelf ℝ
    EuclideanThree)
    (puncturedRadialExtension e) (spherePointInPunctured x)

noncomputable def embeddedSphereAdjugateNormal
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo) :
    EuclideanThree :=
  euclideanAdjugateNormal (radialExtensionDerivative e x) x

theorem embeddedSphereAdjugateNormal_spec
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo)
    (hker : radialExtensionDerivative e x x = 0)
    (hrank : Module.finrank ℝ
      (LinearMap.range (radialExtensionDerivative e x).toLinearMap) = 2)
    (hrange : LinearMap.range (radialExtensionDerivative e x).toLinearMap =
      embeddedSphereTangentPlane e x) :
    embeddedSphereAdjugateNormal e x ≠ 0 ∧
      embeddedSphereAdjugateNormal e x ∈
        embeddedSphereNormalLine e x := by
  constructor
  · exact euclideanAdjugateNormal_ne_zero _ _
      (ne_zero_of_mem_unit_sphere x) hker hrank
  · rw [embeddedSphereNormalLine, ← hrange]
    exact euclideanAdjugateNormal_mem_orthogonal_range _ _ hker

end DifferentialGeometry.Topology.SphereSeparation
