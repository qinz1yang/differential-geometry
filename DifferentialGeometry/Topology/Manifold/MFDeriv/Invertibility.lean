module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E E' E'' H H' H'' M M' M'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace M''] [ChartedSpace H'' M'']

theorem bijective_mfderiv_comp_of_mdifferentiableAt {f : M → M'} {g : M' → M''} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I'' g (f x))
    (hbf : Bijective (mfderiv I I' f x)) (hbg : Bijective (mfderiv I' I'' g (f x))) :
    Bijective (mfderiv I I'' (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf]
  exact hbg.comp hbf

theorem mfderiv_ne_zero_of_comp {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {f : M → ℝ} {s : N → M} {y : N} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (s y))
    (hs : MDifferentiableAt J I s y) (h : mfderiv J 𝓘(ℝ, ℝ) (f ∘ s) y ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) f (s y) ≠ 0 := by
  intro h0
  apply h
  rw [mfderiv_comp y hf hs, h0]
  exact ContinuousLinearMap.zero_comp _

theorem PartialDiffeomorph.bijective_mfderiv_of_mem_source
    (φ : PartialDiffeomorph I I' M M' ∞) {x : M}
    (hx : x ∈ φ.source) : Bijective (mfderiv I I' φ x) := by
  have h := φ.isLocalDiffeomorphAt _ _ _ hx
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

theorem Diffeomorph.bijective_mfderiv (Φ : M ≃ₘ⟮I, I'⟯ M') (x : M) :
    Bijective (mfderiv I I' Φ x) :=
  PartialDiffeomorph.bijective_mfderiv_of_mem_source Φ.toPartialDiffeomorph (mem_univ x)

theorem Diffeomorph.injective_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E ≃ₘ[ℝ] E) (q : E) : Function.Injective (fderiv ℝ Φ q) := by
  have hΦd : DifferentiableAt ℝ Φ q :=
    ((contMDiff_iff_contDiff.mp Φ.contMDiff).differentiable (by simp)) q
  have hΨd : DifferentiableAt ℝ Φ.symm (Φ q) :=
    ((contMDiff_iff_contDiff.mp Φ.symm.contMDiff).differentiable (by simp)) _
  have hcomp : HasFDerivAt (Φ.symm ∘ Φ) ((fderiv ℝ Φ.symm (Φ q)).comp (fderiv ℝ Φ q)) q :=
    hΨd.hasFDerivAt.comp q hΦd.hasFDerivAt
  have hid : (Φ.symm ∘ Φ : E → E) = id := funext fun p => Φ.symm_apply_apply p
  rw [hid] at hcomp
  have hu := hcomp.unique (hasFDerivAt_id q)
  intro v w hvw
  have h1 := congrArg (fun L : E →L[ℝ] E => L v) hu
  have h2 := congrArg (fun L : E →L[ℝ] E => L w) hu
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hvw]

theorem IsLocalDiffeomorphAt.bijective_mfderiv {f : M → M'} {x : M}
    (h : IsLocalDiffeomorphAt I I' ∞ f x) : Bijective (mfderiv I I' f x) := by
  rw [← h.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

end DifferentialGeometry.Topology.Manifold
