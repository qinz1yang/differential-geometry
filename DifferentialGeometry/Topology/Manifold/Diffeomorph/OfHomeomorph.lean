module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseRegularity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold

section Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffOn_one_of_leftInverse_of_isInvertible {S : Set E} {T : Set F}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) {f : E → F} {g : F → E}
    (hf : ContDiffOn ℝ 1 f S) (hg : ContinuousOn g T) (hgT : MapsTo g T S)
    (hfg : ∀ y ∈ T, f (g y) = y) (hinv : ∀ y ∈ T, (fderivWithin ℝ f S (g y)).IsInvertible) :
    ContDiffOn ℝ 1 g T := by
  simpa using DifferentialGeometry.Analysis.contDiffOn_rightInverse_of_invertible_fderivWithin
    1 hS hT hf hg hgT hfg hinv

end Euclidean

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

omit [CompleteSpace E] in
theorem isInvertible_fderivWithin_extChartAt_comp {f : M → N} (hf : ContMDiff I J 1 f)
    {x₀ : M} {y₀ : N} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hfz : f ((extChartAt I x₀).symm z) ∈ (extChartAt J y₀).source)
    (hinv : (mfderiv I J f ((extChartAt I x₀).symm z)).IsInvertible) :
    (fderivWithin ℝ (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (range I) z).IsInvertible := by
  set x := (extChartAt I x₀).symm z with hx
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z :=
    mdifferentiableWithinAt_extChartAt_symm hz
  have h2 : MDifferentiableAt I J f x := hf.mdifferentiableAt one_ne_zero
  have h3 : MDifferentiableAt J 𝓘(ℝ, E') (extChartAt J y₀) (f x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hfz)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) z :=
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).mpr
      (I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz))
  have hc : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm)
      (range I) z = (mfderiv J 𝓘(ℝ, E') (extChartAt J y₀) (f x)).comp
        ((mfderiv I J f x).comp (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z)) := by
    have h23 : MDifferentiableAt I 𝓘(ℝ, E') (extChartAt J y₀ ∘ f) x := h3.comp x h2
    rw [show extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm =
      (extChartAt J y₀ ∘ f) ∘ (extChartAt I x₀).symm from rfl,
      mfderiv_comp_mfderivWithin z h23 h1 hu, mfderiv_comp x h3 h2]
    rfl
  have hmi : (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm)
      (range I) z).IsInvertible := by
    rw [hc]
    exact (isInvertible_mfderiv_extChartAt (by simpa only [extChartAt_source] using hfz)).comp
      (hinv.comp (isInvertible_mfderivWithin_extChartAt_symm hz))
  obtain ⟨e, he⟩ := hmi
  have hm := mfderivWithin_eq_fderivWithin (𝕜 := ℝ)
    (f := extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (s := range I) (x := z)
  refine ⟨((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.trans e).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) z)), ?_⟩
  ext v
  have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) (he.trans hm)
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, h]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).apply_symm_apply _

theorem contMDiff_symm_of_isInvertible_mfderiv (f : M ≃ₜ N) (hf : ContMDiff I J 1 f)
    (hinv : ∀ x, (mfderiv I J f x).IsInvertible) : ContMDiff J I 1 f.symm := by
  let d : OpenPartialHomeomorph M N := f.toOpenPartialHomeomorph
  let : IsManifold I ((1 : ℕ) : ℕ∞ω) M := ‹IsManifold I 1 M›
  let : IsManifold J ((1 : ℕ) : ℕ∞ω) N := ‹IsManifold J 1 N›
  have hd : ContMDiffOn I J 1 d d.source := by
    simpa [d] using hf.contMDiffOn
  have hinvd : ∀ x ∈ d.source, (mfderiv I J d x).IsInvertible := by
    intro x hx
    change (mfderiv I J (f : M → N) x).IsInvertible
    exact hinv x
  have hsymm :=
    _root_.DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
      1 le_rfl d hd hinvd
  exact contMDiffOn_univ.mp (by simpa [d] using hsymm)

def _root_.Homeomorph.toDiffeomorphOfIsInvertibleMFDeriv (f : M ≃ₜ N) (hf : ContMDiff I J 1 f)
    (hinv : ∀ x, (mfderiv I J f x).IsInvertible) : M ≃ₘ^1⟮I, J⟯ N where
  toEquiv := f.toEquiv
  contMDiff_toFun := hf
  contMDiff_invFun := contMDiff_symm_of_isInvertible_mfderiv f hf hinv

@[simp]
theorem _root_.Homeomorph.coe_toDiffeomorphOfIsInvertibleMFDeriv (f : M ≃ₜ N)
    (hf : ContMDiff I J 1 f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible) :
    ⇑(f.toDiffeomorphOfIsInvertibleMFDeriv hf hinv) = f :=
  rfl

end Manifold

theorem nonempty_diffeomorph_two_mul :
    ∃ Φ : ℝ ≃ₘ^1⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, ∀ x, Φ x = 2 * x := by
  let f : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f := (contDiff_const.mul contDiff_id).contMDiff
  have hinv : ∀ x, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x).IsInvertible := by
    intro x
    have hd : HasFDerivAt (fun y : ℝ => 2 * y) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
      simpa using (hasFDerivAt_id x).const_mul (2 : ℝ)
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
      hd.hasMFDerivAt.mfderiv
    rw [hm]
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) two_ne_zero).toContinuousLinearEquiv, ?_⟩
    ext
    rfl
  exact ⟨f.toDiffeomorphOfIsInvertibleMFDeriv hf hinv, fun x => rfl⟩

end DifferentialGeometry.Topology.Manifold
