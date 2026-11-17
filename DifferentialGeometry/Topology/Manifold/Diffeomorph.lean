module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

open scoped Manifold ContDiff
open TopologicalSpace Filter

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {n : WithTop ℕ∞}

theorem mdifferentiableAt_comp_iff (Φ : N ≃ₘ^n⟮J, K⟯ P) (hn : n ≠ 0)
    {f : M → N} {x : M} :
    MDifferentiableAt I K (Φ ∘ f) x ↔ MDifferentiableAt I J f x := by
  constructor
  · intro h
    have hback := (Φ.symm.contMDiff.mdifferentiableAt hn).comp x h
    have heq : (Φ.symm : P → N) ∘ (Φ ∘ f) = f :=
      funext fun y => Φ.symm_apply_apply (f y)
    rw [heq] at hback
    exact hback
  · exact fun h => (Φ.contMDiff.mdifferentiableAt hn).comp x h

theorem mfderiv_comp (Φ : N ≃ₘ^n⟮J, K⟯ P) (hn : n ≠ 0)
    (f : M → N) (x : M) :
    mfderiv I K (Φ ∘ f) x =
      (mfderiv J K Φ (f x)).comp (mfderiv I J f x) := by
  by_cases hf : MDifferentiableAt I J f x
  · exact _root_.mfderiv_comp x (Φ.contMDiff.mdifferentiableAt hn) hf
  · have hcomp := mt (Φ.mdifferentiableAt_comp_iff hn).mp hf
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp,
      mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.comp_zero]

section RealCase

variable {Eℝ : Type*} [NormedAddCommGroup Eℝ] [NormedSpace ℝ Eℝ]
  {Hℝ : Type*} [TopologicalSpace Hℝ] {Iℝ : ModelWithCorners ℝ Eℝ Hℝ}
  {Mℝ : Type*} [TopologicalSpace Mℝ] [ChartedSpace Hℝ Mℝ]
  {Qℝ : Type*} [TopologicalSpace Qℝ] [ChartedSpace Hℝ Qℝ]

theorem mfderiv_symm_apply
    (Φ : Mℝ ≃ₘ⟮Iℝ, Iℝ⟯ Qℝ) (y : Mℝ) (v : TangentSpace Iℝ (Φ y)) :
    (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y).symm v
      = mfderiv Iℝ Iℝ (Φ.symm : Qℝ → Mℝ) (Φ y) v := by
  have he : mfderiv Iℝ Iℝ (Φ : Mℝ → Qℝ) y
      = ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y :
          TangentSpace Iℝ y →L[ℝ] TangentSpace Iℝ (Φ y))) :=
    (Φ.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (x := y)).symm
  have heq : ((Φ.symm : Qℝ → Mℝ) ∘ (Φ : Mℝ → Qℝ)) =ᶠ[nhds y] id :=
    Filter.Eventually.of_forall (fun z => Φ.symm_apply_apply z)
  have hli : (mfderiv Iℝ Iℝ (Φ.symm : Qℝ → Mℝ) (Φ y)
      (mfderiv Iℝ Iℝ (Φ : Mℝ → Qℝ) y ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y).symm v))
        : TangentSpace Iℝ y)
      = (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y).symm v := by
    rw [← ContinuousLinearMap.comp_apply,
      ← _root_.mfderiv_comp (I := Iℝ) (I' := Iℝ) (I'' := Iℝ) y
        (Φ.symm.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
        (Φ.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)),
      heq.mfderiv_eq, mfderiv_id]
    exact ContinuousLinearMap.id_apply
      ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y).symm v)
  have h2 : mfderiv Iℝ Iℝ (Φ : Mℝ → Qℝ) y
      ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y).symm v) = v := by
    rw [he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [h2] at hli
  exact hli.symm

end RealCase

theorem contMDiffOn_comp (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) (f : N → P)
    (hf : ContMDiffOn J K ∞ f (e '' (U : Set M))) :
    ContMDiffOn I K ∞ (f ∘ e) U :=
  hf.comp e.contMDiff.contMDiffOn (fun x hx => ⟨x, hx, rfl⟩)

theorem injective_mfderiv (e : M ≃ₘ⟮I, J⟯ N) (x : M) :
    Function.Injective (mfderiv I J (e : M → N) x) := by
  have hchain := Diffeomorph.mfderiv_comp (I := I) (J := J) (K := I) (n := ∞) e.symm (by simp) (e : M → N) x
  have hcomp : ((e.symm : N → M) ∘ (e : M → N)) = id :=
    funext fun z => e.symm_apply_apply z
  rw [hcomp, mfderiv_id] at hchain
  intro v w hvw
  have hv := congrArg (fun A => A v) hchain.symm
  have hw := congrArg (fun A => A w) hchain.symm
  simp only [ContinuousLinearMap.id_apply] at hv hw
  have hv' : mfderiv J I (e.symm : N → M) (e x) (mfderiv I J (e : M → N) x v) = v := hv
  have hw' : mfderiv J I (e.symm : N → M) (e x) (mfderiv I J (e : M → N) x w) = w := hw
  exact hv'.symm.trans (by rw [hvw]; exact hw')

theorem injective_mfderiv_comp (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) (f : N → P)
    (hf : ContMDiffOn J K ∞ f (e '' (U : Set M)))
    (hinj : ∀ y ∈ e '' (U : Set M), Function.Injective (mfderiv J K f y)) :
    ∀ y ∈ (U : Set M), Function.Injective (mfderiv I K (f ∘ e) y) := by
  intro y hy v w hvw
  have hf' : MDifferentiableAt J K f (e y) :=
    (hf.contMDiffAt ((e.toHomeomorph.isOpenMap U U.isOpen).mem_nhds ⟨y, hy, rfl⟩)).mdifferentiableAt
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have he' : MDifferentiableAt I J (e : M → N) y :=
    e.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have h1 := mfderiv_comp_apply (I := I) (I' := J) (I'' := K) (x := y) hf' he' (v := v)
  have h2 := mfderiv_comp_apply (I := I) (I' := J) (I'' := K) (x := y) hf' he' (v := w)
  exact injective_mfderiv e y (hinj (e y) ⟨y, hy, rfl⟩ (h1.symm.trans (hvw.trans h2)))

end Diffeomorph
