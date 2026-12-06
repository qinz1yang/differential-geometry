module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Metric Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Submanifold

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev puncturedUnitSphere (E : Type*) [NormedAddCommGroup E] :
    TopologicalSpace.Opens E :=
  ⟨{y | y ≠ 0}, isOpen_compl_singleton⟩

noncomputable def puncturedRadialProjection
    (y : puncturedUnitSphere E) : Metric.sphere (0 : E) 1 :=
  ⟨NormedSpace.normalize (y : E),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize y.property)⟩

noncomputable def puncturedPoint
    (x : Metric.sphere (0 : E) 1) : puncturedUnitSphere E :=
  ⟨x, ne_zero_of_mem_unit_sphere x⟩

theorem puncturedRadialProjection_puncturedPoint
    (x : Metric.sphere (0 : E) 1) :
    puncturedRadialProjection (E := E) (puncturedPoint x) = x := by
  apply Subtype.ext
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)

theorem contDiffAt_normalize (y : E) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : E => ‖z‖⁻¹ • z) y := by
  exact ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id

theorem contMDiff_punctured_normalize :
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞
      (fun y : puncturedUnitSphere E => NormedSpace.normalize (y : E)) := by
  intro y
  exact (contDiffAt_normalize (E := E) y y.property).contMDiffAt.comp y
    (contMDiff_subtype_val.contMDiffAt)

theorem contMDiff_puncturedRadialProjection {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiff (modelWithCornersSelf ℝ E) (𝓡 n) ∞
      (puncturedRadialProjection (E := E)) := by
  exact (contMDiff_punctured_normalize (E := E)).codRestrict_sphere _

noncomputable def puncturedRadialExtension (e : Metric.sphere (0 : E) 1 → F) :
    puncturedUnitSphere E → F :=
  e ∘ puncturedRadialProjection

theorem contMDiff_puncturedRadialExtension {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {e : Metric.sphere (0 : E) 1 → F}
    (he : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, F) ∞ e) :
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ∞
      (puncturedRadialExtension e) := by
  exact he.contMDiff.comp (contMDiff_puncturedRadialProjection (E := E) (n := n))

noncomputable def radialExtension (e : Metric.sphere (0 : E) 1 → F) (z : E) : F := by
  classical
  exact if hz : z = 0 then 0 else
    e ⟨NormedSpace.normalize z,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩

omit [NormedSpace ℝ F] in
theorem radialExtension_of_ne_zero (e : Metric.sphere (0 : E) 1 → F) {z : E} (hz : z ≠ 0) :
    radialExtension e z =
      e ⟨NormedSpace.normalize z,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩ := by
  classical
  exact dite_eq_right hz

noncomputable def radialExtensionDerivative (e : Metric.sphere (0 : E) 1 → F)
    (x : Metric.sphere (0 : E) 1) : E →L[ℝ] F :=
  mvfderiv (modelWithCornersSelf ℝ E) (puncturedRadialExtension e) (puncturedPoint x)

theorem radialExtensionDerivative_eq_comp {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {e : Metric.sphere (0 : E) 1 → F}
    (he : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, F) ∞ e)
    (x : Metric.sphere (0 : E) 1) :
    radialExtensionDerivative e x =
      (mvfderiv (𝓡 n) e x).comp
        (mfderiv (modelWithCornersSelf ℝ E) (𝓡 n)
          puncturedRadialProjection (puncturedPoint x)) := by
  let y := puncturedPoint x
  have he' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) e (puncturedRadialProjection y) :=
    he.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (modelWithCornersSelf ℝ E) (𝓡 n)
      puncturedRadialProjection y :=
    (contMDiff_puncturedRadialProjection (E := E) (n := n)).contMDiffAt.mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp y he' hp
  rw [puncturedRadialProjection_puncturedPoint] at hcomp
  rw [radialExtensionDerivative, puncturedRadialExtension]
  rw [mvfderiv, hcomp]
  rfl

theorem radialExtensionDerivative_eq_fderiv {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {e : Metric.sphere (0 : E) 1 → F}
    (he : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, F) ∞ e)
    (x : Metric.sphere (0 : E) 1) :
    radialExtensionDerivative e x = fderiv ℝ (radialExtension e) (x : E) := by
  let y := puncturedPoint x
  have hdiff : MDifferentiableAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F)
      (puncturedRadialExtension e) y :=
    (contMDiff_puncturedRadialExtension he).contMDiffAt.mdifferentiableAt (by simp)
  rw [radialExtensionDerivative]
  change mvfderiv (modelWithCornersSelf ℝ E) (puncturedRadialExtension e) y = _
  rw [hdiff.mvfderiv]
  simp only [writtenInExtChartAt, extChartAt,
    OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph,
    PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    chartAt_self_eq]
  change fderiv ℝ
      (puncturedRadialExtension e ∘ ⇑(chartAt E y).symm) (x : E) =
        fderiv ℝ (radialExtension e) (x : E)
  have hchart :
      (Subtype.val ∘ ⇑(chartAt E y).symm) =ᶠ[𝓝 (x : E)] id := by
    have hraw :=
      (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
        (H := E) (puncturedUnitSphere E) (x := y)).symm
    have hamb : chartAt E (y : E) = OpenPartialHomeomorph.refl E :=
      @chartAt_self_eq E _ (y : E)
    rw [hamb] at hraw
    simpa [OpenPartialHomeomorph.refl_apply, Function.comp_def, y, puncturedPoint] using hraw
  have heq :
      (puncturedRadialExtension e ∘ ⇑(chartAt E y).symm) =ᶠ[𝓝 (x : E)]
        radialExtension e := by
    filter_upwards [hchart] with z hz
    have hz' : (((chartAt E y).symm z : puncturedUnitSphere E) : E) = z := by
      simpa [Function.comp_def] using hz
    have hz0 : z ≠ 0 := by
      rw [← hz']
      exact (chartAt E y).symm z |>.property
    change e (puncturedRadialProjection ((chartAt E y).symm z)) = radialExtension e z
    rw [radialExtension_of_ne_zero e hz0]
    congr 1
    apply Subtype.ext
    exact congrArg NormedSpace.normalize hz'
  exact heq.fderiv_eq

theorem radialExtension_fderiv_eq_tangentProjection {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {e : Metric.sphere (0 : E) 1 → F}
    (he : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, F) ∞ e)
    (x : Metric.sphere (0 : E) 1) :
    fderiv ℝ (radialExtension e) (x : E) =
      (mvfderiv (𝓡 n) e x).comp
        (mfderiv (modelWithCornersSelf ℝ E) (𝓡 n)
          puncturedRadialProjection (puncturedPoint x)) := by
  rw [← radialExtensionDerivative_eq_fderiv he x]
  exact radialExtensionDerivative_eq_comp he x

end DifferentialGeometry.Geometry.Submanifold
