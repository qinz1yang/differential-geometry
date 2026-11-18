module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open Set Function Filter
open scoped ContDiff Manifold Topology

namespace Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}

theorem isLocalDiffeomorphAt_symm (h : M ≃ₜ N) {x : M}
    (hx : IsLocalDiffeomorphAt I J n h x) :
    IsLocalDiffeomorphAt J I n h.symm (h x) := by
  obtain ⟨e, hxe, he⟩ := hx
  refine ⟨e.symm, ?_, ?_⟩
  · change h x ∈ e.target
    rw [he hxe]
    exact e.map_source hxe
  · intro y hy
    apply h.injective
    rw [h.apply_symm_apply]
    have hy' : y ∈ e.target := hy
    exact ((he (e.map_target hy')).trans (e.right_inv hy')).symm

theorem isLocalDiffeomorphAt_symm_iff (h : M ≃ₜ N) {y : N} :
    IsLocalDiffeomorphAt J I n h.symm y ↔
      IsLocalDiffeomorphAt I J n h (h.symm y) := by
  constructor
  · intro hy
    exact h.symm.isLocalDiffeomorphAt_symm hy
  · intro hx
    simpa only [h.apply_symm_apply] using h.isLocalDiffeomorphAt_symm hx

end Homeomorph

namespace DifferentialGeometry.Topology.Manifold

theorem bijective_mfderiv_of_leftInverse {E H M F G N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : M → N} {g : N → M} {x : M} (hf : MDifferentiableAt I J f x)
    (hg : MDifferentiableAt J I g (f x)) (hgf : g ∘ f =ᶠ[𝓝 x] id)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : Bijective (mfderiv I J f x) := by
  have hcomp := mfderiv_comp x hg hf
  rw [hgf.mfderiv_eq, mfderiv_id] at hcomp
  have hinj : Injective (mfderiv I J f x) := by
    intro v w hvw
    have hv := congrArg (fun L => L v) hcomp
    have hw := congrArg (fun L => L w) hcomp
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    change v = _ at hv
    change w = _ at hw
    rw [hv, hw, hvw]
  have hdim' : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (TangentSpace J (f x)) :=
    hdim
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim'
    (f := (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)))).mp hinj⟩

theorem injective_mfderiv_of_leftInverse {EM HM M EN HN N : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {f : M → N} {g : N → M} {x : M} (hf : MDifferentiableAt I J f x)
    (hg : MDifferentiableAt J I g (f x)) (hgf : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv I J f x) := by
  intro v w h
  have h1 := mfderiv_comp x hg hf
  rw [hgf.mfderiv_eq, mfderiv_id] at h1
  have hv := DFunLike.congr_fun h1 v
  have hw := DFunLike.congr_fun h1 w
  change v = mfderiv J I g (f x) (mfderiv I J f x v) at hv
  change w = mfderiv J I g (f x) (mfderiv I J f x w) at hw
  rw [hv, hw, h]

section BijectiveMFDeriv

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

theorem bijective_mfderiv_of_isLocalDiffeomorphAt {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) : Bijective (mfderiv I J f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv (by simp)
  rw [← he, ContinuousLinearEquiv.coe_coe]
  exact e.bijective

variable {E' H'' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E' H''}
  [TopologicalSpace P] [ChartedSpace H'' P]

theorem bijective_mfderiv_comp_diffeomorph_symm {f : M → N} (Φ : P ≃ₘ⟮K, I⟯ M)
    (hf : ContMDiff I J ∞ f) (q : P) (hb : Bijective (mfderiv I J f (Φ q))) :
    Bijective (mfderiv K J (f ∘ Φ) q) := by
  have hΦ : Bijective (mfderiv K I Φ q) :=
    (Φ.isInvertible_mfderiv (x := q) (by simp)).bijective
  have hcomp : mfderiv K J (f ∘ Φ) q =
      (mfderiv I J f (Φ q)).comp (mfderiv K I Φ q) :=
    mfderiv_comp q (hf.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
  exact hcomp.symm ▸ hb.comp hΦ

end BijectiveMFDeriv

end DifferentialGeometry.Topology.Manifold
