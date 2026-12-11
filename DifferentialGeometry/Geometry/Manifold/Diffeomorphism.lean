module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.InverseFamilySmooth

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

theorem mfderiv_comp_symm (ψ : M ≃ₘ⟮I, J⟯ N) (f : X → N) (x : X)
    (a : TangentSpace I' x) :
    mfderiv I J ψ ((ψ.symm ∘ f) x) (mfderiv I' I (ψ.symm ∘ f) x a) = mfderiv I' J f x a := by
  by_cases hd : MDifferentiableAt I' I (ψ.symm ∘ f) x
  · have hc := mfderiv_comp x (ψ.contMDiff.mdifferentiableAt (by simp)) hd
    have hfun : (ψ : M → N) ∘ (ψ.symm ∘ f) = f := by
      funext y
      simp
    rw [hfun] at hc
    rw [hc]
    rfl
  · have hf : ¬ MDifferentiableAt I' J f x := fun h =>
      hd ((ψ.symm.contMDiff.mdifferentiableAt (by simp)).comp x h)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hf]
    simp only [zero_apply, map_zero]
    rfl

theorem mfderiv_injective (ψ : M ≃ₘ⟮I, J⟯ N) (x : M) :
    Function.Injective (mfderiv I J ψ x) := by
  have h1 : MDifferentiableAt I J ψ x := ψ.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt J I ψ.symm (ψ x) := ψ.symm.contMDiff.mdifferentiableAt (by simp)
  have hid : mfderiv I I (ψ.symm ∘ ψ) x = mfderiv I I (@id M) x := by
    congr 1
    funext y
    exact ψ.symm_apply_apply y
  rw [mfderiv_comp x h2 h1, mfderiv_id] at hid
  intro v w hvw
  have := congrArg (mfderiv J I ψ.symm (ψ x)) hvw
  have h3 := congrArg (fun L => L v) hid
  have h4 := congrArg (fun L => L w) hid
  simp only [ContinuousLinearMap.comp_apply] at h3 h4
  exact h3.symm.trans (this.trans h4)

theorem contMDiff_comp_symm (ψ : M ≃ₘ⟮I, J⟯ N) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : ContMDiff J 𝓘(ℝ, ℝ) ∞ (f ∘ ψ.symm) :=
  hf.comp ψ.symm.contMDiff

theorem contMDiffOn_comp_symm (ψ : M ≃ₘ⟮I, J⟯ N) {O : Set M} {f : M → X}
    (hf : ContMDiffOn I I' ∞ f O) :
    ContMDiffOn J I' ∞ (f ∘ ψ.symm) (ψ '' O) :=
  hf.comp ψ.symm.contMDiff.contMDiffOn (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx)

theorem joint_symm_smooth
    (Ψ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hlocal : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Ψ_fam q.1 : M → M) q.2))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Ψ_fam q.1).symm : M → M) q.2) := by
  have hlocalOn : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Ψ_fam q.1 : M → M) q.2))
      (Set.univ ×ˢ (Set.univ : Set M)) := by
    simpa only [Set.univ_prod_univ] using hlocal.isLocalDiffeomorphOn Set.univ
  intro q
  have hOn := DifferentialGeometry.Analysis.ODE.contMDiffOn_inverseFamily
    (Φ := Ψ_fam) (U := Set.univ) hlocalOn q ⟨Set.mem_univ _, Set.mem_univ _⟩
  exact hOn.contMDiffAt (by simpa only [Set.univ_prod_univ] using Filter.univ_mem)

theorem joint_symm_smoothOn
    (Ψ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (T : ℝ)
    (hlocal : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Ψ_fam q.1 : M → M) q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Ψ_fam q.1).symm : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  exact DifferentialGeometry.Analysis.ODE.contMDiffOn_inverseFamily
    (Φ := Ψ_fam) (U := Set.Ioo (0 : ℝ) T) hlocal

theorem nonempty_diffeomorph_sphereThree_sphereThree :
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :=
  ⟨Diffeomorph.refl (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞⟩

section Generic

open TopologicalSpace

variable {EN HN EN' HN' : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN']
  {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'} {N N' : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace N'] [ChartedSpace HN' N']

def imageOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N) : Opens N' :=
  ⟨Φ '' U, Φ.toHomeomorph.isOpenMap _ U.isOpen⟩

def restrictOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N) :
    Φ.imageOpens U ≃ₘ⟮I', I⟯ U where
  toFun y := ⟨Φ.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, Φ.symm_apply_apply]
    exact hx⟩
  invFun x := ⟨Φ x.1, ⟨x.1, x.2, rfl⟩⟩
  left_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  right_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).mp
    (Φ.symm.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (Φ.imageOpens U) _).mp
    (Φ.contMDiff.comp contMDiff_subtype_val)

def restrictPreimage (Φ : N ≃ₘ⟮I, I'⟯ N') (V : Opens N') :
    Opens.comap ⟨Φ, Φ.continuous⟩ V ≃ₘ⟮I, I'⟯ V where
  toFun x := ⟨Φ x.1, x.2⟩
  invFun y := ⟨Φ.symm y.1, by
    change Φ (Φ.symm y.1) ∈ V
    rw [Φ.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V _).mp
    (Φ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (Opens.comap ⟨Φ, Φ.continuous⟩ V) _).mp
    (Φ.symm.contMDiff.comp contMDiff_subtype_val)

theorem image_restrictOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N)
    (Q : U → Prop) :
    Subtype.val '' {x : Φ.imageOpens U | Q (Φ.restrictOpens U x)} =
      Φ '' (Subtype.val '' {y : U | Q y}) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ.restrictOpens U x, ⟨_, hx, rfl⟩, Φ.apply_symm_apply x.1⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(Φ.restrictOpens U).symm y, ?_, rfl⟩
    change Q (Φ.restrictOpens U ((Φ.restrictOpens U).symm y))
    rw [Diffeomorph.apply_symm_apply]
    exact hy

theorem image_setOf {α : Type*} (Φ : N ≃ₘ⟮I, I'⟯ N') (S : Set N) (f : N → α)
    (Q : α → Prop) :
    {x | x ∈ Φ '' S ∧ Q ((f ∘ Φ.symm) x)} = Φ '' {y | y ∈ S ∧ Q (f y)} := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hq⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    change Q (f (Φ.symm (Φ y))) at hq
    rwa [Φ.symm_apply_apply] at hq
  · rintro ⟨y, ⟨hy, hq⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    change Q (f (Φ.symm (Φ y)))
    rwa [Φ.symm_apply_apply]

end Generic

end Diffeomorph
