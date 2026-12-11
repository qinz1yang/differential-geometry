module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.Basic
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

private lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by decide

noncomputable def Geometry.Metric.Pullback.Diffeomorph.pullbackInner
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let step1 : TangentSpace I x →L[ℝ] TangentSpace I (Φ x) →L[ℝ] ℝ :=
    (g.inner (Φ x)).comp (mfderiv I I Φ x)
  let precompOp : (TangentSpace I (Φ x) →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ (mfderiv I I Φ x)
  precompOp.comp step1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem Geometry.Metric.Pullback.Diffeomorph.pullbackInner_symm
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (x : M) (v w : TangentSpace I x) :
    Diffeomorph.pullbackInner g Φ x v w
      = Diffeomorph.pullbackInner g Φ x w v := by
  unfold Diffeomorph.pullbackInner
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  exact g.symm (Φ x) _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem Geometry.Metric.Pullback.Diffeomorph.pullbackInner_pos
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < Diffeomorph.pullbackInner g Φ x v v := by
  unfold Diffeomorph.pullbackInner
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  set hΦeq : TangentSpace I x ≃L[ℝ] TangentSpace I (Φ x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv Φ infty_ne_zero x with hΦeq_def
  have hvImage : mfderiv I I Φ x v ≠ 0 := by
    have h1 : hΦeq v ≠ 0 := (hΦeq.map_ne_zero_iff).mpr hv
    have h2 : (hΦeq : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) v
        = mfderiv I I Φ x v := by
      rw [hΦeq_def]
      have heq := Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) (x := x) infty_ne_zero
      exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I (Φ x) => f v) heq
    have hcoe : (hΦeq : TangentSpace I x → TangentSpace I (Φ x)) v = hΦeq v := rfl
    rw [← h2]; exact fun h => h1 (by simpa [hcoe] using h)
  exact g.pos (Φ x) _ hvImage

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem pullbackInner_eval
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (x : M) (v w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner g Φ x v w
      = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  unfold DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
private theorem mfderiv_eq_mfderivCLE_apply
    (Φ : M ≃ₘ⟮I, I⟯ N) (x : M) (v : TangentSpace I x) :
    Diffeomorph.mfderivToContinuousLinearEquiv Φ infty_ne_zero x v
      = mfderiv I I Φ x v := by
  have h := Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) (x := x) infty_ne_zero
  exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I (Φ x) => f v) h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem Geometry.Metric.Pullback.Diffeomorph.pullbackInner_isVonNBounded
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) :
    ∀ x : M, Bornology.IsVonNBounded ℝ
      {v : TangentSpace I x | Diffeomorph.pullbackInner g Φ x v v < 1} := by
  intro x
  set hΦeq := Diffeomorph.mfderivToContinuousLinearEquiv Φ infty_ne_zero x with hΦeq_def
  have hg := g.isVonNBounded (Φ x)
  have himg := hg.image (hΦeq.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x)
  have hseteq :
      {v : TangentSpace I x | Diffeomorph.pullbackInner g Φ x v v < 1}
        = ((hΦeq.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x) : _ → _)
            '' {w : TangentSpace I (Φ x) | g.inner (Φ x) w w < 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hv => ⟨hΦeq v, ?_, ?_⟩, ?_⟩
    · have h1 := pullbackInner_eval (g := g) (Φ := Φ) x v v
      rw [h1] at hv
      have h2 := mfderiv_eq_mfderivCLE_apply (Φ := Φ) (x := x) v
      rw [← h2] at hv
      exact hv
    · change (hΦeq.symm : TangentSpace I (Φ x) → TangentSpace I x) (hΦeq v) = v
      exact hΦeq.symm_apply_apply v
    · rintro ⟨w, hw, rfl⟩
      have hsym : ((hΦeq.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x) :
            TangentSpace I (Φ x) → TangentSpace I x) w = hΦeq.symm w := rfl
      rw [hsym]
      rw [pullbackInner_eval]
      have hImage : mfderiv I I Φ x (hΦeq.symm w) = w := by
        have hmap := mfderiv_eq_mfderivCLE_apply (Φ := Φ) (x := x) (hΦeq.symm w)
        rw [← hmap]
        exact hΦeq.apply_symm_apply w
      rw [hImage]; exact hw
  rw [hseteq]
  exact himg

omit [FiniteDimensional ℝ E] in
private theorem mfderiv_apply_section_smooth_along_diffeo
    (Φ : M ≃ₘ⟮I, I⟯ N)
    (Y : ∀ x : M, TangentSpace I x)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (Y x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := (TangentSpace I : N → Type _))
        (Φ x) (mfderiv I I (Φ : M → N) x (Y x))) := by
  have h_tangentMap : ContMDiff I.tangent I.tangent ∞ (tangentMap I I (Φ : M → N)) :=
    Φ.contMDiff.contMDiff_tangentMap (le_refl _)
  have h := h_tangentMap.comp hY
  exact h

noncomputable def Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
    [T2Space M]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) :
    SmoothRiemannianMetric I M where
  inner x := Diffeomorph.pullbackInner g Φ x
  symm x v w := Diffeomorph.pullbackInner_symm g Φ x v w
  pos x v hv := Diffeomorph.pullbackInner_pos g Φ x v hv
  isVonNBounded x := Diffeomorph.pullbackInner_isVonNBounded g Φ x
  contMDiff := by
    classical
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (φ := fun x : M => Diffeomorph.pullbackInner g Φ x)
    intro Y
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun _ : M => ℝ)
      (φ := fun x : M => Diffeomorph.pullbackInner g Φ x (Y x))
    intro W
    have hv := mfderiv_apply_section_smooth_along_diffeo Φ (fun x => Y x) Y.contMDiff
    have hw := mfderiv_apply_section_smooth_along_diffeo Φ (fun x => W x) W.contMDiff
    have hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk'
          (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun b : N => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
          (Φ x) (g.inner (Φ x))) :=
      g.contMDiff.comp Φ.contMDiff
    have h_total : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : M => TotalSpace.mk' ℝ
          (E := Bundle.Trivial N ℝ)
          (Φ x)
          (g.inner (Φ x) (mfderiv I I (Φ : M → N) x (Y x))
            (mfderiv I I (Φ : M → N) x (W x)))) :=
      ContMDiff.clm_bundle_apply₂
        (E₁ := fun b : N => TangentSpace I b)
        (E₂ := fun b : N => TangentSpace I b)
        (E₃ := fun _ : N => ℝ)
        (b := fun x : M => Φ x)
        (ψ := fun x : M => g.inner (Φ x))
        (v := fun x : M => mfderiv I I (Φ : M → N) x (Y x))
        (w := fun x : M => mfderiv I I (Φ : M → N) x (W x))
        hg hv hw
    have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => g.inner (Φ x) (mfderiv I I (Φ : M → N) x (Y x))
            (mfderiv I I (Φ : M → N) x (W x))) := by
      intro x
      have h_at := h_total x
      rw [contMDiffAt_totalSpace_iff] at h_at
      simpa using h_at.2
    have h_pullback_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => Diffeomorph.pullbackInner g Φ x (Y x) (W x)) := by
      have h_eq : (fun x : M => Diffeomorph.pullbackInner g Φ x (Y x) (W x))
          = fun x : M => g.inner (Φ x) (mfderiv I I (Φ : M → N) x (Y x))
              (mfderiv I I (Φ : M → N) x (W x)) := by
        funext x; exact pullbackInner_eval g Φ x (Y x) (W x)
      rw [h_eq]; exact h_scalar
    intro x
    rw [contMDiffAt_section_iff]
    refine (h_pullback_smooth.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards with y
    change Diffeomorph.pullbackInner g Φ y (Y y) (W y) =
      (trivializationAt ℝ (Bundle.Trivial M ℝ) x
        ⟨y, Diffeomorph.pullbackInner g Φ y (Y y) (W y)⟩).2
    rfl

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner
    [T2Space M]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (x : M) (v w : TangentSpace I x) :
    (Diffeomorph.pullbackMetric g Φ).inner x v w
      = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) :=
  pullbackInner_eval g Φ x v w

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Diffeomorph.pullbackMetric g (_root_.Diffeomorph.refl I M ∞) = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner, Diffeomorph.coe_refl, mfderiv_id]
  rfl

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_trans
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I P) (Φ : M ≃ₘ⟮I, I⟯ N) (Ψ : N ≃ₘ⟮I, I⟯ P) :
    Diffeomorph.pullbackMetric (Diffeomorph.pullbackMetric g Ψ) Φ =
      Diffeomorph.pullbackMetric g (Φ.trans Ψ) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner, Diffeomorph.pullbackMetric_inner,
    Diffeomorph.pullbackMetric_inner]
  have hcomp : mfderiv I I (Φ.trans Ψ : M → P) x =
      (mfderiv I I (Ψ : N → P) (Φ x)).comp (mfderiv I I (Φ : M → N) x) :=
    mfderiv_comp x
      (Ψ.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
      (Φ.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
  rw [hcomp]
  rfl

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_pullbackMetric_symm
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M) :
    Diffeomorph.pullbackMetric
        (Diffeomorph.pullbackMetric g Φ) Φ.symm = g := by
  rw [Diffeomorph.pullbackMetric_trans, Φ.symm_trans_self,
    Diffeomorph.pullbackMetric_refl]

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_symm_eq
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (γ : M ≃ₘ⟮I, I⟯ M)
    (hγ : Diffeomorph.pullbackMetric g γ = g) :
    Diffeomorph.pullbackMetric g γ.symm = g := by
  conv_lhs => rw [← hγ]
  rw [Diffeomorph.pullbackMetric_trans]
  have h : γ.symm.trans γ = Diffeomorph.refl I M ∞ := by
    ext x
    exact γ.apply_symm_apply x
  rw [h, Diffeomorph.pullbackMetric_refl]

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_trans_eq_of_isometry
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (γ γ' : M ≃ₘ⟮I, I⟯ M)
    (hγ : Diffeomorph.pullbackMetric g γ = g)
    (hγ' : Diffeomorph.pullbackMetric g γ' = g) :
    Diffeomorph.pullbackMetric g (γ.trans γ') = g := by
  rw [← Diffeomorph.pullbackMetric_trans, hγ', hγ]

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackInner_contMDiff
    [T2Space M]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((Diffeomorph.pullbackInner g Φ x : E →L[ℝ] E →L[ℝ] ℝ))) :=
  (Diffeomorph.pullbackMetric g Φ).contMDiff

omit [FiniteDimensional ℝ E] in
theorem bilinear_comp_self_contMDiff :
    ContMDiff
      (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ).prod 𝓘(ℝ, E →L[ℝ] E))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
        ContinuousLinearMap.bilinearComp p.1 p.2 p.2) := by
  have hfst : ContMDiff
      (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ).prod 𝓘(ℝ, E →L[ℝ] E))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => p.1) :=
    contMDiff_fst
  have hsnd : ContMDiff
      (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ).prod 𝓘(ℝ, E →L[ℝ] E))
      𝓘(ℝ, E →L[ℝ] E) ∞
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => p.2) :=
    contMDiff_snd
  have hflipDiff : ContDiff ℝ ∞
      ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ) :
        (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ)) :=
    by fun_prop
  have h1 : ContMDiff
      (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ).prod 𝓘(ℝ, E →L[ℝ] E))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => p.1.comp p.2) :=
    hfst.clm_comp hsnd
  have h2 : ContMDiff
      (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ).prod 𝓘(ℝ, E →L[ℝ] E))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => (p.1.comp p.2).flip) := by
    have hcomp := hflipDiff.comp_contMDiff h1
    simpa [ContinuousLinearMap.coe_flipₗᵢ, Function.comp_def] using hcomp
  have h3 : ContMDiff
      (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ).prod 𝓘(ℝ, E →L[ℝ] E))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
        (p.1.comp p.2).flip.comp p.2) := h2.clm_comp hsnd
  have h4 : ContMDiff
      (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ).prod 𝓘(ℝ, E →L[ℝ] E))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
        ((p.1.comp p.2).flip.comp p.2).flip) := by
    have hcomp := hflipDiff.comp_contMDiff h3
    simpa [ContinuousLinearMap.coe_flipₗᵢ, Function.comp_def] using hcomp
  exact h4


section RestrictIsometry

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
variable {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
variable {G₂ : Type*} [TopologicalSpace G₂] {J₂ : ModelWithCorners ℝ F₂ G₂}
variable {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂] [T2Space N₂]
variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace G₂ M₂] [IsManifold J₂ ∞ M₂] [T2Space M₂]

omit [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F₂] [T2Space N₂] [T2Space M₂] in
theorem Geometry.Metric.restrict_isometry (g₁ : SmoothRiemannianMetric I₂ N₂)
    (h₁ : SmoothRiemannianMetric J₂ M₂) (Φ : PartialDiffeomorph I₂ J₂ N₂ M₂ ∞) {S : Set N₂}
    (hS : IsOpen S)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I₂ x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I₂ J₂ Φ x v) (mfderiv I₂ J₂ Φ x w)) :
    ∀ x ∈ (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS).source,
      ∀ v w : TangentSpace I₂ x,
        g₁.inner x v w = h₁.inner (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS x)
          (mfderiv I₂ J₂ (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS) x v)
          (mfderiv I₂ J₂ (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS) x w) :=
  fun x hx v w => hiso x hx.2 v w

end RestrictIsometry

end DifferentialGeometry
