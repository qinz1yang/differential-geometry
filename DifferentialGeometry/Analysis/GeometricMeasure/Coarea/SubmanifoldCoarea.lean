/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.TangentSpace
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Weighted
public import DifferentialGeometry.Analysis.Calculus.Sard
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

namespace DifferentialGeometry.Analysis.GeometricMeasure.Coarea

noncomputable def coareaJacobian {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (M : Set E) (f : E → F) (x : E) (hxM : x ∈ M) : ℝ :=
  let L : tangentSpace M x hxM →L[ℝ] F := (fderiv ℝ f x).comp (tangentSpace M x hxM).subtypeL
  Real.sqrt ((L ∘L ContinuousLinearMap.adjoint L).det)

theorem coareaJacobian_eq_normDet_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (M : Set E) (f : E → F) (x : E) (hxM : x ∈ M) :
    coareaJacobian M f x hxM =
      (LinearMap.adjoint
        ((fderiv ℝ f x).comp (tangentSpace M x hxM).subtypeL).toLinearMap).normDet := by
  have hsq :=
    (LinearMap.adjoint ((fderiv ℝ f x).comp (tangentSpace M x hxM).subtypeL).toLinearMap).normDet_sq
  rw [LinearMap.adjoint_adjoint] at hsq
  rw [← Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  exact congrArg Real.sqrt hsq.symm

theorem coareaJacobian_eq_zero_iff_not_surjective {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {M : Set E₂} {f : E₂ → F} {x : E₂} (hxM : x ∈ M)
    (A : E₁ →L[ℝ] E₂)
    (hT : tangentSpace M x hxM = LinearMap.range A.toLinearMap) :
    coareaJacobian M f x hxM = 0 ↔ ¬ Surjective ((fderiv ℝ f x).comp A) := by
  rw [coareaJacobian_eq_normDet_adjoint, LinearMap.normDet_eq_zero_iff_ker_ne_bot,
    ← LinearMap.orthogonal_range, ne_eq, Submodule.orthogonal_eq_bot_iff, LinearMap.range_eq_top]
  refine not_congr ⟨fun hs y ↦ ?_, fun hs y ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hs y
    obtain ⟨z, hz⟩ : (t : E₂) ∈ LinearMap.range A.toLinearMap := hT ▸ t.2
    exact ⟨z, congrArg (fderiv ℝ f x) hz⟩
  · obtain ⟨z, rfl⟩ := hs y
    exact ⟨⟨A z, hT ▸ LinearMap.mem_range_self A.toLinearMap z⟩, rfl⟩

private theorem straightening_submersion_chart
    {m k : ℕ} {V : Set (EuclideanSpace ℝ (Fin (m + k)))}
    {G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin (m + k))}
    (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G V) (ha : a ∈ V)
    (hsurj : Surjective (fderiv ℝ G a)) :
    ∃ (Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))))
      (Λ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
        EuclideanSpace ℝ (Fin (m + k))),
      IsOpen Ω ∧ ContDiffOn ℝ 1 Λ Ω ∧ InjOn Λ Ω ∧ IsOpen (Λ '' Ω) ∧ a ∈ Λ '' Ω ∧
      Λ '' Ω ⊆ V ∧ (∀ p ∈ Ω, Bijective (fderiv ℝ Λ p)) ∧
      ∀ p ∈ Ω, G (Λ p) = WithLp.fst p := by
  set A : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ G a
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k))) :=
    LinearMap.ker (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) with hK
  have hrange :
      LinearMap.range (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hKdim : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← hK] at h
    rw [finrank_euclideanSpace_fin]
    omega
  let e : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) := LinearEquiv.ofFinrankEq K _ hKdim
  let π : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (e.toContinuousLinearEquiv : K →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L K.orthogonalProjectionOnto
  have hπK : ∀ v : K, π v = e v := by
    intro v
    simp [π]
  let T : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin k))).symm
  let Φ : EuclideanSpace ℝ (Fin (m + k)) →
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    fun x ↦ T (G x, π (x - a))
  have hπaff : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (m + k)) ↦ π (x - a)) :=
    π.contDiff.comp (contDiff_id.sub contDiff_const)
  have hΦC : ContDiffOn ℝ 1 Φ V := T.contDiff.comp_contDiffOn (hG.prodMk hπaff.contDiffOn)
  have hΦCA : ∀ x ∈ V, ContDiffAt ℝ 1 Φ x := fun x hx ↦ hΦC.contDiffAt (hV.mem_nhds hx)
  have hπd : ∀ x, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m + k)) ↦ π (x - a)) π x := by
    intro x
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m + k)) ↦ x - a)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + k)))) x :=
      (hasFDerivAt_id x).sub_const a
    have h2 := (π.hasFDerivAt (x := x - a)).comp x h1
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2
  have hΦd : ∀ x ∈ V, HasFDerivAt Φ
      ((T : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).comp
        ((fderiv ℝ G x).prod π)) x := by
    intro x hx
    have hGx : HasFDerivAt G (fderiv ℝ G x) x :=
      ((hG.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hx)).hasFDerivAt
    exact T.hasFDerivAt.comp x (hGx.prodMk (hπd x))
  have hinj : Injective (A.prod π) := by
    intro v w hvw
    have h1 : A v = A w := congrArg Prod.fst hvw
    have h2 : π v = π w := congrArg Prod.snd hvw
    have hmem : v - w ∈ K := by
      change A (v - w) = 0
      rw [map_sub, h1, sub_self]
    have h3 : e ⟨v - w, hmem⟩ = e 0 := by
      rw [← hπK, map_zero]
      change π (v - w) = 0
      rw [map_sub, h2, sub_self]
    have := congrArg Subtype.val (e.injective h3)
    simpa [sub_eq_zero] using this
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  have hsurjA : Surjective (A.prod π) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let Φ' : EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (LinearEquiv.ofBijective ((A.prod π : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
      EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) ⟨hinj, hsurjA⟩).toContinuousLinearEquiv.trans T
  have hΦ'd : HasFDerivAt Φ (Φ' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) a := by
    have : (Φ' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) =
        (T : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
          WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).comp (A.prod π) := by
      ext1 v; rfl
    rw [this]; exact hΦd a ha
  set V' : Set (EuclideanSpace ℝ (Fin (m + k))) := V ∩ (fderiv ℝ Φ) ⁻¹'
    (range ((↑) : (EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) →
      EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))))
  have hV'o : IsOpen V' :=
    (hΦC.continuousOn_fderiv_of_isOpen hV le_rfl).isOpen_inter_preimage hV
      ContinuousLinearEquiv.isOpen
  have haV' : a ∈ V' := ⟨ha, Φ', hΦ'd.fderiv.symm⟩
  have hΦs : HasStrictFDerivAt Φ (Φ' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) a :=
    (hΦCA a ha).hasStrictFDerivAt' hΦ'd one_ne_zero
  let h := hΦs.toOpenPartialHomeomorph Φ
  set V₁ : Set (EuclideanSpace ℝ (Fin (m + k))) := h.source ∩ V'
  have hV₁o : IsOpen V₁ := h.open_source.inter hV'o
  have haV₁ : a ∈ V₁ := ⟨hΦs.mem_toOpenPartialHomeomorph_source, haV'⟩
  have hV₁V : V₁ ⊆ V := fun x hx ↦ hx.2.1
  set Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) :=
    h.target ∩ h.symm ⁻¹' V₁
  have himage : h.symm '' Ω = V₁ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.2
    · intro hx
      refine ⟨h x, ⟨h.map_source hx.1, ?_⟩, h.left_inv hx.1⟩
      rw [Set.mem_preimage, h.left_inv hx.1]
      exact hx
  have hsymm : ∀ p ∈ Ω, ∃ φ : EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)),
      HasFDerivAt h.symm (φ.symm : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + k))) p ∧ ContDiffAt ℝ 1 h.symm p := by
    intro p hp
    obtain ⟨φ, hφ⟩ := hp.2.2.2
    have hxV : h.symm p ∈ V := hp.2.2.1
    have hd : HasFDerivAt h (φ : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) (h.symm p) := by
      rw [hφ]; exact ((hΦCA _ hxV).differentiableAt one_ne_zero).hasFDerivAt
    exact ⟨φ, h.hasFDerivAt_symm hp.1 hd, h.contDiffAt_symm hp.1 hd (hΦCA _ hxV)⟩
  refine ⟨Ω, h.symm, h.isOpen_inter_preimage_symm hV₁o, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨φ, -, hcd⟩ := hsymm p hp
    exact hcd.contDiffWithinAt
  · exact h.symm.injOn.mono inter_subset_left
  · rw [himage]; exact hV₁o
  · rw [himage]; exact haV₁
  · rw [himage]; exact hV₁V
  · intro p hp
    obtain ⟨φ, hd, -⟩ := hsymm p hp
    rw [hd.fderiv]
    exact φ.symm.bijective
  · intro p hp
    exact congrArg WithLp.fst (h.right_inv hp.1)

private theorem straightening_reparametrize_chart
    {N m k : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    {V : Set (EuclideanSpace ℝ (Fin (m + k)))} {W : Set (EuclideanSpace ℝ (Fin N))}
    {ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))}
    {Λ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
      EuclideanSpace ℝ (Fin (m + k))}
    (hψ : IsLocalParametrization 1 M V W ψ)
    (hΩ : IsOpen Ω) (hΛC : ContDiffOn ℝ 1 Λ Ω) (hΛinj : InjOn Λ Ω)
    (hV₁ : IsOpen (Λ '' Ω)) (hV₁V : Λ '' Ω ⊆ V)
    (hΛbij : ∀ p ∈ Ω, Bijective (fderiv ℝ Λ p)) :
    ∃ O : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen O ∧ (ψ ∘ Λ) '' Ω = O ∩ M ∧ ContDiffOn ℝ 1 (ψ ∘ Λ) Ω ∧
      InjOn (ψ ∘ Λ) Ω ∧ (∀ p ∈ Ω, Injective (fderiv ℝ (ψ ∘ Λ) p)) ∧
      (∀ p ∈ Ω, (ψ ∘ Λ) p ∈ M) ∧
      ∀ p (hp : p ∈ Ω),
        tangentSpace M ((ψ ∘ Λ) p) ((hψ.image_eq.subset ⟨Λ p, hV₁V ⟨p, hp, rfl⟩, rfl⟩).2) =
          LinearMap.range (fderiv ℝ (ψ ∘ Λ) p).toLinearMap := by
  have hT : ∀ x (hx : x ∈ V),
      tangentSpace M (ψ x) ((hψ.image_eq.subset (mem_image_of_mem ψ hx)).2) =
        LinearMap.range (fderiv ℝ ψ x).toLinearMap :=
    fun _ hx ↦ hψ.tangentSpace_eq_range_fderiv le_rfl hx _
  obtain ⟨hV, hW, hψC, hψinj, hψimg, hψprop, hψder⟩ := hψ
  have hΛV : MapsTo Λ Ω V := fun p hp ↦ hV₁V ⟨p, hp, rfl⟩
  have hrel : ∀ y ∈ W, y ∈ closure (ψ '' (V \ Λ '' Ω)) → y ∈ ψ '' (V \ Λ '' Ω) := by
    intro y hyW hycl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW y hyW
    have hQW : closedBall y (r / 2) ⊆ W := (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hK : IsCompact (ψ '' (V ∩ ψ ⁻¹' closedBall y (r / 2) ∩ (Λ '' Ω)ᶜ)) :=
      ((hψprop _ (isCompact_closedBall y (r / 2)) hQW).inter_right
        hV₁.isClosed_compl).image_of_continuousOn (hψC.continuousOn.mono fun x hx ↦ hx.1.1)
    have hsub : ball y (r / 2) ∩ ψ '' (V \ Λ '' Ω) ⊆
        ψ '' (V ∩ ψ ⁻¹' closedBall y (r / 2) ∩ (Λ '' Ω)ᶜ) := by
      rintro _ ⟨hyb, x, ⟨hxV, hxV₁⟩, rfl⟩
      exact ⟨x, ⟨⟨hxV, ball_subset_closedBall hyb⟩, hxV₁⟩, rfl⟩
    obtain ⟨x, ⟨⟨hxV, -⟩, hxV₁⟩, hxy⟩ := closure_minimal hsub hK.isClosed
      (isOpen_ball.inter_closure ⟨mem_ball_self (half_pos hr), hycl⟩)
    exact ⟨x, ⟨hxV, hxV₁⟩, hxy⟩
  have hD : ∀ p ∈ Ω, fderiv ℝ (ψ ∘ Λ) p = (fderiv ℝ ψ (Λ p)).comp (fderiv ℝ Λ p) := fun p hp ↦
    fderiv_comp p ((hψC.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hΛV hp)))
      ((hΛC.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hp))
  refine ⟨W \ closure (ψ '' (V \ Λ '' Ω)), hW.sdiff isClosed_closure, ?_, hψC.comp hΛC hΛV,
    hψinj.comp hΛinj hΛV, fun p hp ↦ ?_,
    fun p hp ↦ (hψimg.subset ⟨Λ p, hΛV hp, rfl⟩).2, fun p hp ↦ ?_⟩
  · rw [image_comp]
    ext y
    constructor
    · rintro ⟨x, hxV₁, rfl⟩
      have hxM : ψ x ∈ W ∩ M := by rw [← hψimg]; exact ⟨x, hV₁V hxV₁, rfl⟩
      refine ⟨⟨hxM.1, fun hcl ↦ ?_⟩, hxM.2⟩
      obtain ⟨x', ⟨hx'V, hx'V₁⟩, hx'⟩ := hrel _ hxM.1 hcl
      rw [hψinj hx'V (hV₁V hxV₁) hx'] at hx'V₁
      exact hx'V₁ hxV₁
    · rintro ⟨⟨hyW, hycl⟩, hyM⟩
      obtain ⟨x, hxV, rfl⟩ : y ∈ ψ '' V := by rw [hψimg]; exact ⟨hyW, hyM⟩
      by_cases hx : x ∈ Λ '' Ω
      · exact ⟨x, hx, rfl⟩
      · exact (hycl (subset_closure ⟨x, ⟨hxV, hx⟩, rfl⟩)).elim
  · rw [hD p hp, ContinuousLinearMap.coe_comp]
    exact (hψder (Λ p) (hΛV hp)).comp (hΛbij p hp).1
  · refine (hT (Λ p) (hΛV hp)).trans ?_
    rw [hD p hp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr (hΛbij p hp).2

private theorem normDet_block_triangular
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (G : WithLp 2 (E₁ × E₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂))
    (G₁₁ : E₁ →ₗ[ℝ] F₁) (G₂₂ : E₂ →ₗ[ℝ] F₂)
    (h₁ : Module.finrank ℝ E₁ = Module.finrank ℝ F₁)
    (h₂ : Module.finrank ℝ E₂ = Module.finrank ℝ F₂)
    (h0 : ∀ b : E₂, WithLp.fst (G (WithLp.toLp 2 (0, b))) = 0)
    (hG₁₁ : ∀ a : E₁, G₁₁ a = WithLp.fst (G (WithLp.toLp 2 (a, 0))))
    (hG₂₂ : ∀ b : E₂, G₂₂ b = WithLp.snd (G (WithLp.toLp 2 (0, b)))) :
    G.normDet = G₁₁.normDet * G₂₂.normDet := by
  classical
  let bE₁ := stdOrthonormalBasis ℝ E₁
  let bE₂ := stdOrthonormalBasis ℝ E₂
  let bF₁ := (stdOrthonormalBasis ℝ F₁).reindex (finCongr h₁.symm)
  let bF₂ := (stdOrthonormalBasis ℝ F₂).reindex (finCongr h₂.symm)
  let bE := bE₁.prod bE₂
  let bF := bF₁.prod bF₂
  have hrepr₁ : ∀ (v : WithLp 2 (F₁ × F₂)) i, bF.repr v (Sum.inl i) = bF₁.repr (WithLp.fst v) i := by
    intro v i
    simp [bF, OrthonormalBasis.repr_apply_apply]
  have hrepr₂ : ∀ (v : WithLp 2 (F₁ × F₂)) i, bF.repr v (Sum.inr i) = bF₂.repr (WithLp.snd v) i := by
    intro v i
    simp [bF, OrthonormalBasis.repr_apply_apply]
  have hmat : LinearMap.toMatrix bE.toBasis bF.toBasis G =
      Matrix.fromBlocks (LinearMap.toMatrix bE₁.toBasis bF₁.toBasis G₁₁) 0
        (Matrix.of fun i j ↦ bF₂.repr (WithLp.snd (G (WithLp.toLp 2 (bE₁ j, 0)))) i)
        (LinearMap.toMatrix bE₂.toBasis bF₂.toBasis G₂₂) := by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix_apply, hrepr₁, bE, hG₁₁]
    · simp [LinearMap.toMatrix_apply, hrepr₁, bE, h0]
    · simp [LinearMap.toMatrix_apply, hrepr₂, bE]
    · simp [LinearMap.toMatrix_apply, hrepr₂, bE, hG₂₂]
  rw [G.normDet_eq_norm_det_toMatrix bE bF, G₁₁.normDet_eq_norm_det_toMatrix bE₁ bF₁,
    G₂₂.normDet_eq_norm_det_toMatrix bE₂ bF₂, hmat, Matrix.det_fromBlocks_zero₁₂, norm_mul]

private theorem normDet_adjoint_mul_normDet_chart
    {m k : ℕ} {T : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (L : T →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ] T)
    (Ψ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] T)
    (hΦ : Bijective Φ) (hL : ∀ p, L (Φ p) = WithLp.fst p)
    (hΨ : ∀ b, Ψ b = Φ (WithLp.toLp 2 (0, b))) :
    (LinearMap.adjoint L).normDet * Φ.normDet = Ψ.normDet := by
  have hsurj : Surjective L := fun a ↦ ⟨Φ (WithLp.toLp 2 (a, 0)), by rw [hL]; rfl⟩
  have hP : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) =
      m + k := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).finrank_eq,
      Module.finrank_prod]
    simp
  have hT : Module.finrank ℝ T = m + k := by
    rw [← (LinearEquiv.ofBijective Φ hΦ).finrank_eq, hP]
  have hQ : Module.finrank ℝ (LinearMap.ker L) = k := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hT, finrank_euclideanSpace_fin] at h
    omega
  have hQperp : Module.finrank ℝ (LinearMap.ker L)ᗮ = m := by
    have := (LinearMap.ker L).finrank_add_finrank_orthogonal
    omega
  let C : T ≃ₗᵢ[ℝ] WithLp 2 ((LinearMap.ker L)ᗮ × LinearMap.ker L) :=
    (LinearMap.ker L).orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _)
  have hC : ∀ t, C t = WithLp.toLp 2 ((LinearMap.ker L)ᗮ.orthogonalProjectionOnto t,
      (LinearMap.ker L).orthogonalProjectionOnto t) := by
    intro t
    simp [C, Submodule.orthogonalDecomposition_apply, LinearIsometryEquiv.withLpProdComm_apply]
  let G : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
      WithLp 2 ((LinearMap.ker L)ᗮ × LinearMap.ker L) :=
    C.toLinearEquiv.toLinearMap ∘ₗ Φ
  have hGΦ : G.normDet = Φ.normDet := by
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ (by rw [hP, hT])]
    have : (C.toLinearEquiv.toLinearMap).normDet = 1 := C.toLinearIsometry.normDet_eq_one
    rw [this, one_mul]
  have hΨmem : ∀ b, Ψ b ∈ LinearMap.ker L := by
    intro b; rw [LinearMap.mem_ker, hΨ, hL]; rfl
  have h0 : ∀ b, WithLp.fst (G (WithLp.toLp 2 (0, b))) = 0 := by
    intro b
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [← hΨ, hC]
    simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      ((LinearMap.ker L).le_orthogonal_orthogonal (hΨmem b))]
  let inl : EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).symm.toLinearMap ∘ₗ
      LinearMap.inl ℝ _ _
  let inr : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).symm.toLinearMap ∘ₗ
      LinearMap.inr ℝ _ _
  let G₁₁ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (LinearMap.ker L)ᗮ :=
    (WithLp.fstL 2 ℝ _ _).toLinearMap ∘ₗ G ∘ₗ inl
  let G₂₂ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] LinearMap.ker L :=
    (WithLp.sndL 2 ℝ _ _).toLinearMap ∘ₗ G ∘ₗ inr
  have hG₂₂ : G₂₂ = Ψ.codRestrict (LinearMap.ker L) hΨmem := by
    refine LinearMap.ext fun b ↦ ?_
    apply Subtype.ext
    simp only [G₂₂, G, inr, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.codRestrict_apply]
    have : (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).symm
        (LinearMap.inr ℝ _ _ b) = WithLp.toLp 2 (0, b) := rfl
    rw [this, ← hΨ, hC]
    simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨Ψ b, hΨmem b⟩]
  have hG := normDet_block_triangular G G₁₁ G₂₂ (by simp [hQperp]) (by simp [hQ])
    h0 (fun a ↦ rfl) (fun b ↦ rfl)
  let lam : (LinearMap.ker L)ᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := L.domRestrict (LinearMap.ker L)ᗮ
  have hproj : ∀ t, L ((LinearMap.ker L)ᗮ.orthogonalProjectionOnto t) = L t := by
    intro t
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      map_sub, LinearMap.mem_ker.mp ((LinearMap.ker L).starProjection_apply_mem t), sub_zero]
  have hlam : lam ∘ₗ G₁₁ = LinearMap.id := by
    refine LinearMap.ext fun a ↦ ?_
    have hα : G₁₁ a = WithLp.fst (C (Φ (WithLp.toLp 2 (a, 0)))) := rfl
    change L (G₁₁ a : T) = a
    rw [hα, hC]
    change L ((LinearMap.ker L)ᗮ.orthogonalProjectionOnto (Φ (WithLp.toLp 2 (a, 0))) : T) = a
    rw [hproj, hL]
    rfl
  have h1 : lam.normDet * G₁₁.normDet = 1 := by
    rw [← LinearMap.normDet_comp_of_finrank_eq _ _ (by simp [hQperp]), hlam, LinearMap.normDet_id]
  have hm : ∀ y, (LinearMap.adjoint L) y ∈ (LinearMap.ker L)ᗮ := by
    intro y
    rw [LinearMap.orthogonal_ker]
    exact LinearMap.mem_range_self _ y
  have ha : (LinearMap.adjoint L).codRestrict (LinearMap.ker L)ᗮ hm = LinearMap.adjoint lam := by
    refine (LinearMap.eq_adjoint_iff _ _).mpr fun y q ↦ ?_
    exact LinearMap.adjoint_inner_left L q y
  have hlamJ : lam.normDet = (LinearMap.adjoint L).normDet := by
    let bQ := (stdOrthonormalBasis ℝ (LinearMap.ker L)ᗮ).reindex (finCongr hQperp)
    let bR := EuclideanSpace.basisFun (Fin m) ℝ
    rw [← LinearMap.normDet_codRestrict hm, ha,
      (LinearMap.adjoint lam).normDet_eq_norm_det_toMatrix bR bQ,
      lam.normDet_eq_norm_det_toMatrix bQ bR, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
    simp
  rw [← hGΦ, hG, hG₂₂, LinearMap.normDet_codRestrict, ← hlamJ, ← mul_assoc, h1, one_mul]

private theorem coareaJacobian_mul_normDet_chart
    {N m k : ℕ} (M : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin N))
    (hxM : x ∈ M)
    (A : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin N))
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hA : Injective A) (hT : tangentSpace M x hxM = LinearMap.range A.toLinearMap)
    (hD : ∀ p, fderiv ℝ f x (A p) = WithLp.fst p)
    (hB : ∀ b, B b = A (WithLp.toLp 2 (0, b))) :
    coareaJacobian M f x hxM * A.toLinearMap.normDet = B.toLinearMap.normDet := by
  have hAT : ∀ p, A.toLinearMap p ∈ tangentSpace M x hxM := fun p ↦
    hT ▸ LinearMap.mem_range_self A.toLinearMap p
  have hBT : ∀ b, B.toLinearMap b ∈ tangentSpace M x hxM := fun b ↦ by
    simpa only [ContinuousLinearMap.coe_coe, hB] using hAT (WithLp.toLp 2 (0, b))
  let Φ := A.toLinearMap.codRestrict (tangentSpace M x hxM) hAT
  let Ψ := B.toLinearMap.codRestrict (tangentSpace M x hxM) hBT
  have hΦ : Bijective Φ := by
    refine ⟨fun p q hpq ↦ hA (congrArg Subtype.val hpq), fun t ↦ ?_⟩
    obtain ⟨p, hp⟩ : (t : EuclideanSpace ℝ (Fin N)) ∈ LinearMap.range A.toLinearMap := hT ▸ t.2
    exact ⟨p, Subtype.ext hp⟩
  have key := normDet_adjoint_mul_normDet_chart
    ((fderiv ℝ f x).comp (tangentSpace M x hxM).subtypeL).toLinearMap Φ Ψ hΦ hD
    fun b ↦ Subtype.ext (hB b)
  rw [coareaJacobian_eq_normDet_adjoint, ← LinearMap.normDet_codRestrict hAT,
    ← LinearMap.normDet_codRestrict hBT]
  exact key

open Classical in
private theorem chart_area_pullback
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    (hMU : M ⊆ U) (hfdU : ∀ x ∈ U, DifferentiableAt ℝ f x)
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))}
    {Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
      EuclideanSpace ℝ (Fin N)}
    {S : Set (EuclideanSpace ℝ (Fin N))} (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω) (hΨinj : InjOn Ψ Ω)
    (hreg : ∀ p ∈ Ω, Injective (fderiv ℝ Ψ p))
    (hfΨ : ∀ p ∈ Ω, f (Ψ p) = WithLp.fst p)
    (hΨM : ∀ p ∈ Ω, Ψ p ∈ M)
    (hT : ∀ p (hp : p ∈ Ω),
      tangentSpace M (Ψ p) (hΨM p hp) = LinearMap.range (fderiv ℝ Ψ p).toLinearMap)
    (hS : MeasurableSet S) (hSΨ : S ⊆ Ψ '' Ω) :
    ∫⁻ x in S,
        (if hx : x ∈ M then g x * ENNReal.ofReal (coareaJacobian M f x hx)
        else 0) ∂μHE[m + k] =
      ∫⁻ p in Ω ∩ Ψ ⁻¹' S,
        ENNReal.ofReal (((fderiv ℝ Ψ p).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
            (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m))
              (EuclideanSpace ℝ (Fin k))))).toLinearMap.normDet) * g (Ψ p) := by
  classical
  have hdiff : ∀ p ∈ Ω, DifferentiableAt ℝ Ψ p := fun p hp ↦
    (hΨ.differentiableOn one_ne_zero p hp).differentiableAt (hΩ.mem_nhds hp)
  have hS'meas : MeasurableSet (Ω ∩ Ψ ⁻¹' S) := by
    have hm : Measurable (Ω.piecewise Ψ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)))) :=
      hΨ.continuousOn.measurable_piecewise continuousOn_const hΩ.measurableSet
    have heq : Ω ∩ Ψ ⁻¹' S = Ω ∩ (Ω.piecewise Ψ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)))) ⁻¹' S := by
      ext p
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hp, h⟩
        exact ⟨hp, by rwa [Set.piecewise_eq_of_mem _ _ _ hp]⟩
      · rintro ⟨hp, h⟩
        exact ⟨hp, by rwa [Set.piecewise_eq_of_mem _ _ _ hp] at h⟩
    rw [heq]
    exact hΩ.measurableSet.inter (hm hS)
  have himS : Ψ '' (Ω ∩ Ψ ⁻¹' S) = S := by
    ext x
    constructor
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩
      exact hp
    · intro hx
      obtain ⟨p, hp, rfl⟩ := hSΨ hx
      exact ⟨p, ⟨hp, hx⟩, rfl⟩
  have hfin : Module.finrank ℝ
      (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) = m + k := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have key := weighted_area_formula_volume_of_injective_derivative
    (s := Ω ∩ Ψ ⁻¹' S) (f := Ψ) hS'meas (fun p hp ↦ hdiff p hp.1)
    (fun p hp ↦ hreg p hp.1) (hΨinj.mono inter_subset_left)
    (fun x ↦ if hx : x ∈ M then
      g x * ENNReal.ofReal (coareaJacobian M f x hx) else 0)
  rw [himS, hfin] at key
  rw [key]
  have hchain : ∀ p ∈ Ω, ∀ v, fderiv ℝ f (Ψ p) (fderiv ℝ Ψ p v) = WithLp.fst v := by
    intro p hp v
    have h1 : HasFDerivAt (f ∘ Ψ) ((fderiv ℝ f (Ψ p)).comp (fderiv ℝ Ψ p)) p :=
      (hfdU (Ψ p) (hMU (hΨM p hp))).hasFDerivAt.comp p (hdiff p hp).hasFDerivAt
    have h2 : HasFDerivAt (f ∘ Ψ)
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))) p := by
      apply (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact hfΨ q hq
    have h3 := congrArg (fun T : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
        EuclideanSpace ℝ (Fin m) ↦ T v) (h1.unique h2)
    simpa using h3
  apply setLIntegral_congr_fun hS'meas
  intro p hp
  have hpM : Ψ p ∈ M := hΨM p hp.1
  have hjac := coareaJacobian_mul_normDet_chart M f (Ψ p) hpM
    (fderiv ℝ Ψ p)
    ((fderiv ℝ Ψ p).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)))))
    (hreg p hp.1) (hT p hp.1) (hchain p hp.1) (fun _ ↦ rfl)
  have hnn : 0 ≤ coareaJacobian M f (Ψ p) hpM := Real.sqrt_nonneg _
  dsimp only
  split_ifs
  change ENNReal.ofReal (areaJacobian Ψ p) *
    (g (Ψ p) * ENNReal.ofReal (coareaJacobian M f (Ψ p) hpM)) = _
  dsimp only [areaJacobian]
  rw [← hjac, ENNReal.ofReal_mul hnn]
  ring

private theorem chart_fiber_disintegration
    {N m k : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m))
    (Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))))
    (Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
      EuclideanSpace ℝ (Fin N))
    (S : Set (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω) (hinj : InjOn Ψ Ω)
    (hreg : ∀ p ∈ Ω, Injective (fderiv ℝ Ψ p))
    (hfΨ : ∀ p ∈ Ω, f (Ψ p) = WithLp.fst p)
    (hS : MeasurableSet S) (hSΨ : S ⊆ Ψ '' Ω) (hg : Measurable g) :
    Measurable (fun y ↦ ∫⁻ x in S ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∧
      ∫⁻ p in Ω ∩ Ψ ⁻¹' S,
        ENNReal.ofReal (((fderiv ℝ Ψ p).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
            (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m))
              (EuclideanSpace ℝ (Fin k))))).toLinearMap.normDet) * g (Ψ p) =
        ∫⁻ y, ∫⁻ x in S ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume := by
  classical
  have hcont_nd : Continuous (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦
      L.toLinearMap.normDet) := by
    have heq : (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦
        L.toLinearMap.normDet) = fun L ↦ Real.sqrt ((ContinuousLinearMap.adjoint L ∘L L).det) := by
      funext L
      rw [← L.normDet_sq]
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        (Real.sqrt_sq L.toLinearMap.normDet_nonneg).symm
    rw [heq]
    exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
      (Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id))
  set j : EuclideanSpace ℝ (Fin k) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)))
  have hj_inj : Injective j := fun b b' h ↦ congrArg WithLp.snd h
  classical
  have hdiff : ∀ p ∈ Ω, DifferentiableAt ℝ Ψ p := fun p hp ↦
    (hΨ.differentiableOn one_ne_zero p hp).differentiableAt (hΩ.mem_nhds hp)
  have hΨt_meas : Measurable (Ω.piecewise Ψ (fun _ ↦ 0)) :=
    hΨ.continuousOn.measurable_piecewise continuousOn_const hΩ.measurableSet
  have hΨt_eq : ∀ p ∈ Ω, Ω.piecewise Ψ (fun _ ↦ 0) p = Ψ p :=
    fun p hp ↦ Set.piecewise_eq_of_mem _ _ _ hp
  have hS'_meas : MeasurableSet (Ω ∩ Ψ ⁻¹' S) := by
    have hS'_eq : Ω ∩ Ψ ⁻¹' S = Ω ∩ Ω.piecewise Ψ (fun _ ↦ 0) ⁻¹' S := by
      ext p
      constructor
      · rintro ⟨hp, hpS⟩
        exact ⟨hp, by simpa only [mem_preimage, hΨt_eq p hp] using hpS⟩
      · rintro ⟨hp, hpS⟩
        exact ⟨hp, by simpa only [mem_preimage, hΨt_eq p hp] using hpS⟩
    rw [hS'_eq]
    exact hΩ.measurableSet.inter (hΨt_meas hS)
  have hJ_meas : Measurable (fun p ↦ ENNReal.ofReal ((fderiv ℝ Ψ p).comp j).toLinearMap.normDet) :=
    ((hcont_nd.comp (continuous_id.clm_comp continuous_const)).measurable.comp
      (measurable_fderiv ℝ Ψ)).ennreal_ofReal
  set H : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) → ℝ≥0∞ :=
    (Ω ∩ Ψ ⁻¹' S).indicator
      (fun p ↦ ENNReal.ofReal ((fderiv ℝ Ψ p).comp j).toLinearMap.normDet * g (Ψ p)) with hH_def
  have hH_meas : Measurable H := by
    have hH_eq : H = (Ω ∩ Ψ ⁻¹' S).indicator (fun p ↦
        ENNReal.ofReal ((fderiv ℝ Ψ p).comp j).toLinearMap.normDet *
          g (Ω.piecewise Ψ (fun _ ↦ 0) p)) := by
      apply Set.indicator_congr
      intro p hp
      simp only [hΨt_eq p hp.1]
    rw [hH_eq]
    exact (hJ_meas.mul (hg.comp hΨt_meas)).indicator hS'_meas
  have hHT_meas : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
      H (WithLp.toLp 2 q)) :=
    hH_meas.comp (WithLp.measurable_toLp 2 _)
  have hTonelli : ∫⁻ p in Ω ∩ Ψ ⁻¹' S,
      ENNReal.ofReal ((fderiv ℝ Ψ p).comp j).toLinearMap.normDet * g (Ψ p) =
        ∫⁻ a, ∫⁻ b, H (WithLp.toLp 2 (a, b)) := by
    rw [← lintegral_indicator hS'_meas, ← hH_def,
      ← (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin k))).lintegral_comp hH_meas,
      Measure.volume_eq_prod, lintegral_prod _ hHT_meas.aemeasurable]
  have hfiber : ∀ a : EuclideanSpace ℝ (Fin m),
      ∫⁻ x in S ∩ f ⁻¹' {a}, g x ∂μHE[k] = ∫⁻ b, H (WithLp.toLp 2 (a, b)) := by
    intro a
    have hι_cont : Continuous (fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) :=
      (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin k))).comp (continuous_const.prodMk continuous_id)
    have hSa_meas : MeasurableSet
        ((fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) ⁻¹' (Ω ∩ Ψ ⁻¹' S)) :=
      hS'_meas.preimage hι_cont.measurable
    have hψ_deriv : ∀ b ∈ (fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) ⁻¹'
        (Ω ∩ Ψ ⁻¹' S),
        HasFDerivAt (fun b : EuclideanSpace ℝ (Fin k) ↦ Ψ (WithLp.toLp 2 (a, b)))
          ((fderiv ℝ Ψ (WithLp.toLp 2 (a, b))).comp j) b := by
      intro b hb
      have hι : HasFDerivAt (fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) j b :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace ℝ (Fin k))).symm.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
      exact (hdiff _ hb.1).hasFDerivAt.comp b hι
    have hψ_reg : ∀ b ∈ (fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) ⁻¹'
        (Ω ∩ Ψ ⁻¹' S),
        Injective (fderiv ℝ (fun b : EuclideanSpace ℝ (Fin k) ↦ Ψ (WithLp.toLp 2 (a, b))) b) :=
      fun b hb ↦ by rw [(hψ_deriv b hb).fderiv]; exact (hreg _ hb.1).comp hj_inj
    have hψ_inj : InjOn (fun b : EuclideanSpace ℝ (Fin k) ↦ Ψ (WithLp.toLp 2 (a, b)))
        ((fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) ⁻¹' (Ω ∩ Ψ ⁻¹' S)) := by
      intro b hb b' hb' h
      exact congrArg WithLp.snd (hinj hb.1 hb'.1 h)
    have hψ_image : (fun b : EuclideanSpace ℝ (Fin k) ↦ Ψ (WithLp.toLp 2 (a, b))) ''
        ((fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) ⁻¹' (Ω ∩ Ψ ⁻¹' S)) =
        S ∩ f ⁻¹' {a} := by
      ext x
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨hb.2, (hfΨ _ hb.1).trans rfl⟩
      · rintro ⟨hxS, hxa⟩
        obtain ⟨p, hp, rfl⟩ := hSΨ hxS
        have hpa : WithLp.fst p = a := (hfΨ p hp).symm.trans hxa
        have hp_eq : WithLp.toLp 2 (a, WithLp.snd p) = p := by
          rw [← hpa]
          rfl
        refine ⟨WithLp.snd p, ?_, ?_⟩
        · change WithLp.toLp 2 (a, WithLp.snd p) ∈ Ω ∩ Ψ ⁻¹' S
          rw [hp_eq]
          exact ⟨hp, hxS⟩
        · change Ψ (WithLp.toLp 2 (a, WithLp.snd p)) = Ψ p
          rw [hp_eq]
    have hWAF := weighted_area_formula_volume_of_injective_derivative
      (s := (fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) ⁻¹' (Ω ∩ Ψ ⁻¹' S))
      (f := fun b : EuclideanSpace ℝ (Fin k) ↦ Ψ (WithLp.toLp 2 (a, b)))
      hSa_meas (fun b hb ↦ (hψ_deriv b hb).differentiableAt) hψ_reg hψ_inj g
    rw [finrank_euclideanSpace_fin, hψ_image] at hWAF
    rw [hWAF, ← lintegral_indicator hSa_meas]
    refine lintegral_congr_ae ?_
    refine Eventually.of_forall fun b ↦ ?_
    by_cases hb : b ∈ (fun b : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (a, b)) ⁻¹' (Ω ∩ Ψ ⁻¹' S)
    · dsimp only
      rw [indicator_of_mem hb, hH_def, indicator_of_mem (Set.mem_preimage.1 hb)]
      dsimp only [areaJacobian]
      rw [(hψ_deriv b hb).fderiv]
    · dsimp only
      rw [indicator_of_notMem hb, hH_def, indicator_of_notMem (Set.mem_preimage.not.1 hb)]
  have hfun : (fun y ↦ ∫⁻ x in S ∩ f ⁻¹' {y}, g x ∂μHE[k]) =
      fun a ↦ ∫⁻ b, H (WithLp.toLp 2 (a, b)) := funext hfiber
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hHT_meas.lintegral_prod_right'
  · rw [hTonelli, hfun]

private theorem volume_image_closedBall_le_of_fderiv_not_surjective
    {n m : ℕ} (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {r η L : ℝ} (hr : 0 ≤ r)
    (hdiff : ∀ z ∈ closedBall x r, DifferentiableAt ℝ G z)
    (hbound : ∀ z ∈ closedBall x r, ‖fderiv ℝ G z - fderiv ℝ G x‖ ≤ η)
    (hL : ‖fderiv ℝ G x‖ ≤ L) (hns : ¬ Surjective (fderiv ℝ G x)) :
    volume (G '' closedBall x r) ≤
      ENNReal.ofReal (2 * (η * r) * (2 * ((L + η) * r)) ^ (m - 1)) := by
  set A := fderiv ℝ G x
  have hx : x ∈ closedBall x r := mem_closedBall_self hr
  have hη : 0 ≤ η := (norm_nonneg _).trans (hbound x hx)
  have hL0 : 0 ≤ L := (norm_nonneg A).trans hL
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearMap.range (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
  have hV : V ≠ ⊤ := fun htop ↦ hns (LinearMap.range_eq_top.mp htop)
  have h1 : ∀ y ∈ G '' closedBall x r, ‖y - G x‖ ≤ (L + η) * r := by
    rintro _ ⟨z, hz, rfl⟩
    have hzx : ‖z - x‖ ≤ r := mem_closedBall_iff_norm.1 hz
    have hd : ‖G z - G x - A (z - x)‖ ≤ η * r :=
      ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' hdiff hbound hx hz).trans
        (mul_le_mul_of_nonneg_left hzx hη)
    calc
      ‖G z - G x‖ = ‖A (z - x) + (G z - G x - A (z - x))‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ * ‖z - x‖ + η * r := (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) hd)
      _ ≤ L * r + η * r := add_le_add (mul_le_mul hL hzx (norm_nonneg _) hL0) le_rfl
      _ = (L + η) * r := (add_mul L η r).symm
  have h2 : ∀ y ∈ G '' closedBall x r, ∃ v ∈ V, ∃ w, ‖w‖ ≤ η * r ∧ y - G x = v + w := by
    rintro _ ⟨z, hz, rfl⟩
    have hzx : ‖z - x‖ ≤ r := mem_closedBall_iff_norm.1 hz
    have hd : ‖G z - G x - A (z - x)‖ ≤ η * r :=
      ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' hdiff hbound hx hz).trans
        (mul_le_mul_of_nonneg_left hzx hη)
    exact ⟨A (z - x), LinearMap.mem_range_self _ (z - x), G z - G x - A (z - x), hd,
      (add_sub_cancel _ _).symm⟩
  have hvol := volume_le_of_subset_slab V hV (G x) (mul_nonneg (add_nonneg hL0 hη) hr) h1 h2
  rwa [mul_comm ((2 * ((L + η) * r)) ^ (m - 1)) (2 * (η * r))] at hvol

private theorem bounded_set_separated_finset_card_mul_pow_le
    (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : Finset (EuclideanSpace ℝ (Fin n)),
      (↑F : Set (EuclideanSpace ℝ (Fin n))) ⊆ K →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < dist x y) →
      (F.card : ℝ) * r ^ n ≤ C := by
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening 1 K
  have hUfin : volume U ≠ ⊤ := hK.thickening.measure_lt_top.ne
  set A : ℝ := (volume U).toReal
  set b : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hb : 0 < b := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨2 ^ n * A / b, fun r hr _ F hFK hsep ↦ ?_⟩
  have hr2 : 0 < r / 2 := by positivity
  have hball : ∀ z : EuclideanSpace ℝ (Fin n), volume (Metric.ball z (r / 2)) =
      ENNReal.ofReal ((r / 2) ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro z
    rw [Measure.addHaar_ball_of_pos volume z hr2, finrank_euclideanSpace_fin]
  have hdisj : (↑F : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      (fun x ↦ Metric.ball x (r / 2)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hzx hzy ↦ ?_
    rw [Metric.mem_ball] at hzx hzy
    have h1 := hsep x hx y hy hxy
    have h2 := dist_triangle_left x y z
    linarith
  have hsub : (⋃ x ∈ F, Metric.ball x (r / 2)) ⊆ U := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hxF, hzx⟩ := hz
    rw [Metric.mem_ball] at hzx
    exact Metric.mem_thickening_iff.2 ⟨x, hFK hxF, by linarith⟩
  have hle : (F.card : ℝ≥0∞) *
      (ENNReal.ofReal ((r / 2) ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
      volume U := by
    calc
      (F.card : ℝ≥0∞) *
          (ENNReal.ofReal ((r / 2) ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
          = ∑ x ∈ F, volume (Metric.ball x (r / 2)) := by
            rw [Finset.sum_congr rfl fun x _ ↦ hball x, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ x ∈ F, Metric.ball x (r / 2)) :=
            (measure_biUnion_finset hdisj fun x _ ↦ Metric.isOpen_ball.measurableSet).symm
      _ ≤ volume U := measure_mono hsub
  have hreal : (F.card : ℝ) * ((r / 2) ^ n * b) ≤ A := by
    have h := ENNReal.toReal_mono hUfin hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at h
  have hpow : (2 : ℝ) ^ n * (r / 2) ^ n = r ^ n := by
    rw [← mul_pow, mul_div_cancel₀ r two_ne_zero]
  rw [le_div_iff₀ hb]
  calc
    (F.card : ℝ) * r ^ n * b = 2 ^ n * ((F.card : ℝ) * ((r / 2) ^ n * b)) := by
        rw [← hpow]; ring
    _ ≤ 2 ^ n * A := mul_le_mul_of_nonneg_left hreal (by positivity)

private theorem exists_separated_finset_subset_cover_closedBall
    {X : Type*} [PseudoMetricSpace X] (K : Set X) (r : ℝ) (N : ℕ) (hr : 0 ≤ r)
    (hN : ∀ F : Finset X, (↑F : Set X) ⊆ K →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < dist x y) → F.card ≤ N) :
    ∃ F : Finset X, (↑F : Set X) ⊆ K ∧ (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < dist x y) ∧
      K ⊆ ⋃ x ∈ F, closedBall x r := by
  classical
  let P : ℕ → Prop := fun c ↦ ∃ F : Finset X, (↑F : Set X) ⊆ K ∧
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < dist x y) ∧ F.card = c
  have hPN : ∀ c, P c → c ≤ N := fun c ⟨F, hFK, hFr, hFc⟩ ↦ hFc ▸ hN F hFK hFr
  obtain ⟨F, hFK, hFr, hFc⟩ : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec (Nat.zero_le N) ⟨∅, by simp, by simp, rfl⟩
  have hsucc : ¬ P (Nat.findGreatest P N + 1) := fun h ↦
    Nat.findGreatest_is_greatest (Nat.lt_add_one _) (hPN _ h) h
  refine ⟨F, hFK, hFr, fun a ha ↦ ?_⟩
  by_contra hcov
  have haF : ∀ x ∈ F, r < dist a x := fun x hx ↦
    lt_of_not_ge fun h ↦ hcov (mem_iUnion₂.2 ⟨x, hx, mem_closedBall.2 h⟩)
  have ha' : a ∉ F := fun h ↦ (haF a h).not_ge (by rw [dist_self]; exact hr)
  refine hsucc ⟨insert a F, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset ha hFK
  · intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with rfl | hxF <;> rcases Finset.mem_insert.1 hy with rfl | hyF
    · exact (hxy rfl).elim
    · exact haF y hyF
    · rw [dist_comm]
      exact haF x hxF
    · exact hFr x hxF y hyF hxy
  · rw [Finset.card_insert_of_notMem ha', hFc]

private theorem bounded_set_closedBall_cover_card_mul_pow_le
    (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ s : Finset (EuclideanSpace ℝ (Fin n)), (↑s : Set (EuclideanSpace ℝ (Fin n))) ⊆ K ∧
        K ⊆ ⋃ x ∈ s, closedBall x r ∧ (s.card : ℝ) * r ^ n ≤ C := by
  obtain ⟨C, hC⟩ := bounded_set_separated_finset_card_mul_pow_le n K hK
  refine ⟨C, fun r hr hr1 ↦ ?_⟩
  have hN : ∀ F : Finset (EuclideanSpace ℝ (Fin n)),
      (↑F : Set (EuclideanSpace ℝ (Fin n))) ⊆ K →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < dist x y) → F.card ≤ ⌊C / r ^ n⌋₊ :=
    fun F hFK hFr ↦ Nat.le_floor ((le_div_iff₀ (pow_pos hr n)).2 (hC r hr hr1 F hFK hFr))
  obtain ⟨F, hFK, _, hcov⟩ :=
    exists_separated_finset_subset_cover_closedBall K r ⌊C / r ^ n⌋₊ hr.le hN
  exact ⟨F, hFK, hcov, hC r hr hr1 F hFK ‹_›⟩

private theorem ae_hausdorffMeasure_fiber_eq_zero_of_small_ball_covers
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (k : ℕ) (K : Set X) (G : X → Y)
    (h : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ (s : Finset X) (r : ℝ),
      0 < r ∧ 2 * r ≤ δ ∧ K ⊆ ⋃ x ∈ s, closedBall x r ∧
      ∑ x ∈ s, ENNReal.ofReal ((2 * r) ^ k) * ν (G '' closedBall x r) ≤ ENNReal.ofReal ε) :
    ∀ᵐ y ∂ν, μH[k] (K ∩ G ⁻¹' {y}) = 0 := by
  classical
  choose s r hr hrd hcov hsum using fun j : ℕ ↦
    h (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hd : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  have hdiam : ∀ j (x : X), ediam (closedBall x (r j)) ≤ ENNReal.ofReal (2 * r j) := fun j x ↦
    ediam_le_of_forall_dist_le fun a ha b hb ↦ by
      linarith [dist_triangle_right a b x, mem_closedBall.1 ha, mem_closedBall.1 hb]
  have hpow : ∀ j (x : X),
      ediam (closedBall x (r j)) ^ (k : ℝ) ≤ ENNReal.ofReal ((2 * r j) ^ k) := by
    intro j x
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (mul_pos two_pos (hr j)).le]
    exact pow_le_pow_left₀ zero_le (hdiam j x) k
  obtain ⟨S, hSm, hSi, hSy⟩ : ∃ S : ℕ → Y → ℝ≥0∞, (∀ j, Measurable (S j)) ∧
      (∀ j, ∫⁻ y, S j y ∂ν ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))) ∧
      ∀ j y, ∑ x ∈ s j with y ∈ G '' closedBall x (r j), ENNReal.ofReal ((2 * r j) ^ k) ≤
        S j y := by
    have hm : ∀ j x, Measurable ((toMeasurable ν (G '' closedBall x (r j))).indicator
        fun _ : Y ↦ ENNReal.ofReal ((2 * r j) ^ k)) := fun j x ↦
      measurable_const.indicator (measurableSet_toMeasurable _ _)
    refine ⟨fun j y ↦ ∑ x ∈ s j, (toMeasurable ν (G '' closedBall x (r j))).indicator
      (fun _ ↦ ENNReal.ofReal ((2 * r j) ^ k)) y, fun j ↦ Finset.measurable_sum _ fun x _ ↦ hm j x,
      fun j ↦ ?_, fun j y ↦ ?_⟩
    · rw [lintegral_finsetSum _ fun x _ ↦ hm j x]
      simp_rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact hsum j
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hy
      · rw [indicator_of_mem (subset_toMeasurable _ _ hy)]
      · exact zero_le
  have hae : ∀ᵐ y ∂ν, liminf (fun j ↦ S j y) atTop = 0 := by
    refine (lintegral_eq_zero_iff (Measurable.liminf hSm)).1 (le_antisymm ?_ zero_le)
    calc
      ∫⁻ y, liminf (fun j ↦ S j y) atTop ∂ν
          ≤ liminf (fun j ↦ ∫⁻ y, S j y ∂ν) atTop := lintegral_liminf_le hSm
      _ ≤ liminf (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop :=
          liminf_le_liminf (Eventually.of_forall hSi)
      _ = 0 := hd.liminf_eq
  filter_upwards [hae] with y hy
  set F : ℕ → Finset X := fun j ↦ {x ∈ s j | y ∈ G '' closedBall x (r j)}
  refine le_antisymm ?_ zero_le
  calc
    μH[k] (K ∩ G ⁻¹' {y})
        ≤ liminf (fun j ↦ ∑ i : F j, ediam (closedBall (i : X) (r j)) ^ (k : ℝ)) atTop :=
          Measure.hausdorffMeasure_le_liminf_sum (ι := fun j ↦ ↥(F j)) _ _ _ hd
            (fun j i ↦ closedBall (i : X) (r j))
            (Eventually.of_forall fun j i ↦ (hdiam j i).trans (ENNReal.ofReal_le_ofReal (hrd j)))
            (Eventually.of_forall fun j a ha ↦ by
              obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hcov j ha.1)
              exact mem_iUnion.2 ⟨⟨x, Finset.mem_filter.2 ⟨hx, a, hax, ha.2⟩⟩, hax⟩)
    _ ≤ liminf (fun j ↦ S j y) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
        calc
          ∑ i : F j, ediam (closedBall (i : X) (r j)) ^ (k : ℝ)
              ≤ ∑ _i : F j, ENNReal.ofReal ((2 * r j) ^ k) := Finset.sum_le_sum fun i _ ↦ hpow j i
          _ = ∑ _x ∈ F j, ENNReal.ofReal ((2 * r j) ^ k) :=
              Finset.sum_coe_sort (s := F j) (f := fun _ ↦ ENNReal.ofReal ((2 * r j) ^ k))
          _ ≤ S j y := hSy j y
    _ = 0 := hy

private theorem critical_set_small_ball_covers_of_isCompact
    (m k : ℕ) (V Q : Set (EuclideanSpace ℝ (Fin (m + k))))
    (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m))
    (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G V) (hQ : IsCompact Q) (hQV : Q ⊆ V)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin (m + k)))) (r : ℝ),
      0 < r ∧ 2 * r ≤ δ ∧
      {x | x ∈ Q ∧ ¬ Surjective (fderiv ℝ G x)} ⊆ ⋃ x ∈ s, closedBall x r ∧
      ∑ x ∈ s, ENNReal.ofReal ((2 * r) ^ k) * volume (G '' closedBall x r) ≤ ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm
  · refine ⟨∅, δ / 4, by positivity, by linarith, ?_, by simp⟩
    rintro x ⟨-, hx⟩
    exact (hx fun y ↦ ⟨0, Subsingleton.elim _ y⟩).elim
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨ρ₀, hρ₀, hK₁V⟩ := hQ.exists_cthickening_subset_open hV hQV
  have hK₁ : IsCompact (cthickening ρ₀ Q) := hQ.cthickening
  have hdiff : ∀ z ∈ V, DifferentiableAt ℝ G z := fun z hz ↦
    (hG.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hz)
  have hcont : ContinuousOn (fderiv ℝ G) (cthickening ρ₀ Q) :=
    (hG.continuousOn_fderiv_of_isOpen hV le_rfl).mono hK₁V
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ cthickening ρ₀ Q, ‖fderiv ℝ G z‖ ≤ L := by
    obtain ⟨L, hL⟩ := hK₁.exists_bound_of_continuousOn hcont
    exact ⟨max L 0, le_max_right _ _, fun z hz ↦ (hL z hz).trans (le_max_left _ _)⟩
  have hUC := Metric.uniformContinuousOn_iff.1 (hK₁.uniformContinuousOn_of_continuous hcont)
  have hKb : Bornology.IsBounded {x | x ∈ Q ∧ ¬ Surjective (fderiv ℝ G x)} :=
    hQ.isBounded.subset fun x hx ↦ hx.1
  obtain ⟨C, hC⟩ := bounded_set_closedBall_cover_card_mul_pow_le (m' + 1 + k) _ hKb
  obtain ⟨C', _, hCC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ C ≤ C' :=
    ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨η, hη, _, hDη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      2 ^ (k + (m' + 1)) * (L + 1) ^ m' * C' * η ≤ ε := by
    have hD : 0 ≤ 2 ^ (k + (m' + 1)) * (L + 1) ^ m' * C' := by positivity
    generalize 2 ^ (k + (m' + 1)) * (L + 1) ^ m' * C' = D at hD ⊢
    refine ⟨min 1 (ε / (D + 1)), lt_min one_pos (div_pos hε (by linarith)), min_le_left _ _, ?_⟩
    calc
      D * min 1 (ε / (D + 1)) ≤ D * (ε / (D + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hD
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  obtain ⟨ρ, hρ, hρUC⟩ := hUC η hη
  obtain ⟨r, hr, hrρ₀, hrδ, hrρ, hr1⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ ρ₀ ∧ 2 * r ≤ δ ∧ r < ρ ∧ r ≤ 1 :=
    ⟨min (min ρ₀ (δ / 2)) (min (ρ / 2) 1),
      lt_min (lt_min hρ₀ (by linarith)) (lt_min (by linarith) one_pos),
      (min_le_left _ _).trans (min_le_left _ _),
      by linarith [min_le_left (min ρ₀ (δ / 2)) (min (ρ / 2) 1), min_le_right ρ₀ (δ / 2)],
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨s, hsK, hKs, hcard⟩ := hC r hr hr1
  refine ⟨s, r, hr, hrδ, hKs, ?_⟩
  have hball : ∀ x ∈ s, volume (G '' closedBall x r) ≤
      ENNReal.ofReal (2 * (η * r) * (2 * ((L + η) * r)) ^ m') := by
    intro x hx
    obtain ⟨hxQ, hxs⟩ := hsK (Finset.mem_coe.2 hx)
    have hxK₁ : x ∈ cthickening ρ₀ Q := self_subset_cthickening Q hxQ
    have hsub : closedBall x r ⊆ cthickening ρ₀ Q := fun z hz ↦
      mem_cthickening_of_dist_le z x ρ₀ Q hxQ ((mem_closedBall.1 hz).trans hrρ₀)
    have h := volume_image_closedBall_le_of_fderiv_not_surjective
      G x hr.le (fun z hz ↦ hdiff z (hK₁V (hsub hz)))
      (fun z hz ↦ by
        rw [← dist_eq_norm]
        exact (hρUC z (hsub hz) x hxK₁ ((mem_closedBall.1 hz).trans_lt hrρ)).le)
      (hL x hxK₁) hxs
    rwa [Nat.add_sub_cancel] at h
  have hk : 0 ≤ (2 * r) ^ k := by positivity
  calc
    ∑ x ∈ s, ENNReal.ofReal ((2 * r) ^ k) * volume (G '' closedBall x r)
        ≤ ∑ _x ∈ s, ENNReal.ofReal ((2 * r) ^ k) *
            ENNReal.ofReal (2 * (η * r) * (2 * ((L + η) * r)) ^ m') :=
          Finset.sum_le_sum fun x hx ↦ by gcongr; exact hball x hx
    _ = ENNReal.ofReal ((s.card : ℝ) *
          ((2 * r) ^ k * (2 * (η * r) * (2 * ((L + η) * r)) ^ m'))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (2 ^ (k + (m' + 1)) * η * (L + η) ^ m' *
          ((s.card : ℝ) * r ^ (m' + 1 + k))) := by
        congr 1
        simp only [mul_pow]
        ring
    _ ≤ ENNReal.ofReal (2 ^ (k + (m' + 1)) * η * (L + 1) ^ m' * C') := by
        gcongr
        exact hcard.trans hCC'
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        calc
          2 ^ (k + (m' + 1)) * η * (L + 1) ^ m' * C'
              = 2 ^ (k + (m' + 1)) * (L + 1) ^ m' * C' * η := by ring
          _ ≤ ε := hDη

private theorem critical_fibers_null_euclidean
    {m k : ℕ} {V : Set (EuclideanSpace ℝ (Fin (m + k)))}
    {G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)}
    (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G V) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      μHE[k] ({x | x ∈ V ∧ ¬ Surjective (fderiv ℝ G x)} ∩ G ⁻¹' {y}) = 0 := by
  obtain ⟨Q, hQc, hQV⟩ : IsSigmaCompact V := by
    have := hV.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hpiece : ∀ n, ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      μH[k] ({x | x ∈ Q n ∧ ¬ Surjective (fderiv ℝ G x)} ∩ G ⁻¹' {y}) = 0 := fun n ↦
    ae_hausdorffMeasure_fiber_eq_zero_of_small_ball_covers volume k _ G
      (critical_set_small_ball_covers_of_isCompact m k V (Q n) G hV hG (hQc n)
        (hQV ▸ subset_iUnion Q n))
  filter_upwards [ae_all_iff.2 hpiece] with y hy
  have hH : μH[k] ({x | x ∈ V ∧ ¬ Surjective (fderiv ℝ G x)} ∩ G ⁻¹' {y}) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null hy)
    rintro x ⟨⟨hxV, hxs⟩, hxy⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hQV.symm ▸ hxV : x ∈ ⋃ n, Q n)
    exact mem_iUnion.2 ⟨n, ⟨hn, hxs⟩, hxy⟩
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hH, smul_zero]

theorem critical_fibers_null
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      μHE[k] {x | ∃ hx : x ∈ M, f x = y ∧
        coareaJacobian M f x hx = 0} = 0 := by
  have hchart : ∀ (V : Set (EuclideanSpace ℝ (Fin (m + k)))) (W : Set (EuclideanSpace ℝ (Fin N)))
      (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)),
      IsLocalParametrization 1 M V W ψ →
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
        μHE[k] (W ∩ {x | ∃ hx : x ∈ M, f x = y ∧
          coareaJacobian M f x hx = 0}) = 0 := by
    intro V W ψ hrep
    have hV : IsOpen V := hrep.isOpen_source
    have hψ : ContDiffOn ℝ 1 ψ V := hrep.contDiffOn
    have hψU : MapsTo ψ V U := fun x hx ↦ hMU (hrep.image_eq.subset (mem_image_of_mem ψ hx)).2
    choose! K t ht hKt using fun x (hx : x ∈ V) ↦
      (hψ.contDiffAt (hV.mem_nhds hx)).exists_lipschitzOnWith
    obtain ⟨T, hTV, hTc, hVT⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := t) (s := V)
      fun x hx ↦ mem_nhdsWithin_of_mem_nhds (ht x hx)
    filter_upwards [critical_fibers_null_euclidean hV (hf.comp hψ hψU)] with y hy
    refine measure_mono_null (t := ⋃ x ∈ T, ψ '' (t x ∩
      ({x | x ∈ V ∧ ¬ Surjective (fderiv ℝ (f ∘ ψ) x)} ∩ (f ∘ ψ) ⁻¹' {y}))) ?_ ?_
    · rintro p ⟨hpW, hpM, hpy, hpC⟩
      have hpV : p ∈ ψ '' V := by rw [hrep.image_eq]; exact ⟨hpW, hpM⟩
      obtain ⟨x, hx, rfl⟩ := hpV
      obtain ⟨x₀, hx₀, hxt⟩ := mem_iUnion₂.1 (hVT hx)
      refine mem_iUnion₂.2 ⟨x₀, hx₀, x, ⟨hxt, ⟨hx, ?_⟩, hpy⟩, rfl⟩
      rw [fderiv_comp x ((hf.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hψU hx))) ((hψ.differentiableOn one_ne_zero).differentiableAt
          (hV.mem_nhds hx))]
      exact (coareaJacobian_eq_zero_iff_not_surjective hpM
        (fderiv ℝ ψ x) (hrep.tangentSpace_eq_range_fderiv le_rfl hx hpM)).1 hpC
    · refine (measure_biUnion_null_iff hTc).2 fun x hx ↦ nonpos_iff_eq_zero.1 ?_
      calc
        μHE[k] (ψ '' (t x ∩
            ({x | x ∈ V ∧ ¬ Surjective (fderiv ℝ (f ∘ ψ) x)} ∩ (f ∘ ψ) ⁻¹' {y})))
            ≤ (K x : ℝ≥0∞) ^ k * μHE[k] (t x ∩
              ({x | x ∈ V ∧ ¬ Surjective (fderiv ℝ (f ∘ ψ) x)} ∩ (f ∘ ψ) ⁻¹' {y})) :=
              ((hKt x (hTV hx)).mono inter_subset_left).euclideanHausdorffMeasure_image_le k
        _ = 0 := by rw [measure_mono_null inter_subset_right hy, mul_zero]
  choose! V W ψ hzW hrep using fun z (hz : z ∈ M) ↦ hM.exists_localParametrization hz
  obtain ⟨I, hIM, hIc, hMI⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := W) (s := M)
    fun z hz ↦ mem_nhdsWithin_of_mem_nhds ((hrep z hz).isOpen_target.mem_nhds (hzW z hz))
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), ∀ z ∈ I,
      μHE[k] (W z ∩ {x | ∃ hx : x ∈ M, f x = y ∧
        coareaJacobian M f x hx = 0}) = 0 :=
    (ae_ball_iff hIc).2 fun z hz ↦ hchart _ _ _ (hrep z (hIM hz))
  filter_upwards [hae] with y hy
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hIc).2 hy)
  rintro p ⟨hpM, hpy, hpC⟩
  obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hMI hpM)
  exact mem_iUnion₂.2 ⟨z, hz, hpz, hpM, hpy, hpC⟩

private theorem exists_straightening_chart
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hx₀ : x₀ ∈ M)
    (hJ : coareaJacobian M f x₀ hx₀ ≠ 0) :
    ∃ (Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))))
      (O : Set (EuclideanSpace ℝ (Fin N)))
      (Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
        EuclideanSpace ℝ (Fin N)),
      IsOpen Ω ∧ IsOpen O ∧ x₀ ∈ O ∧ ContDiffOn ℝ 1 Ψ Ω ∧ InjOn Ψ Ω ∧
      Ψ '' Ω = O ∩ M ∧ (∀ p ∈ Ω, Injective (fderiv ℝ Ψ p)) ∧
      (∀ p ∈ Ω, f (Ψ p) = WithLp.fst p) ∧
      (∀ p ∈ Ω, Ψ p ∈ M) ∧
      ∀ p ∈ Ω, ∃ hpM : Ψ p ∈ M,
        tangentSpace M (Ψ p) hpM = LinearMap.range (fderiv ℝ Ψ p).toLinearMap := by
  obtain ⟨V, W, ψ, hx₀W, hψ⟩ := hM.exists_localParametrization hx₀
  obtain ⟨a, haV, rfl⟩ : x₀ ∈ ψ '' V := by rw [hψ.image_eq]; exact ⟨hx₀W, hx₀⟩
  have hψVU : MapsTo ψ V U := fun x hx ↦ by
    have hx' : ψ x ∈ W ∩ M := by rw [← hψ.image_eq]; exact mem_image_of_mem ψ hx
    exact hMU hx'.2
  have hGC : ContDiffOn ℝ 1 (f ∘ ψ) V := hf.comp hψ.contDiffOn hψVU
  have hDG : fderiv ℝ (f ∘ ψ) a = (fderiv ℝ f (ψ a)).comp (fderiv ℝ ψ a) :=
    fderiv_comp a ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hψVU haV)))
      ((hψ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hψ.isOpen_source.mem_nhds haV))
  have hsurj : Surjective (fderiv ℝ (f ∘ ψ) a) := by
    rw [hDG]
    by_contra hns
    exact hJ ((coareaJacobian_eq_zero_iff_not_surjective hx₀ (fderiv ℝ ψ a)
      (hψ.tangentSpace_eq_range_fderiv le_rfl haV hx₀)).2 hns)
  obtain ⟨Ω, Λ, hΩ, hΛC, hΛinj, hΛΩ, haΛ, hΛV, hΛder, hGΛ⟩ :=
    straightening_submersion_chart hψ.isOpen_source hGC haV hsurj
  obtain ⟨O, hO, hΨΩ, hΨC, hΨinj, hΨder, hΨM, hΨT⟩ :=
    straightening_reparametrize_chart hψ hΩ hΛC hΛinj hΛΩ hΛV hΛder
  refine ⟨Ω, O, ψ ∘ Λ, hΩ, hO, ?_, hΨC, hΨinj, hΨΩ, hΨder, hGΛ, hΨM, fun p hp ↦ ⟨hΨM p hp, hΨT p hp⟩⟩
  obtain ⟨p, hp, hpa⟩ := haΛ
  have hpO : ψ (Λ p) ∈ O ∩ M := by rw [← hΨΩ]; exact ⟨p, hp, rfl⟩
  rw [hpa] at hpO
  exact hpO.1

open Classical in
private theorem coarea_formula_on_straightening_chart
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    (hMU : M ⊆ U) (hfdU : ∀ x ∈ U, DifferentiableAt ℝ f x)
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))}
    {Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
      EuclideanSpace ℝ (Fin N)}
    {S : Set (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω) (hΨi : InjOn Ψ Ω)
    (hΨd : ∀ p ∈ Ω, Injective (fderiv ℝ Ψ p))
    (hfΨ : ∀ p ∈ Ω, f (Ψ p) = WithLp.fst p)
    (hΨM : ∀ p ∈ Ω, Ψ p ∈ M)
    (hT : ∀ p (hp : p ∈ Ω),
      tangentSpace M (Ψ p) (hΨM p hp) = LinearMap.range (fderiv ℝ Ψ p).toLinearMap)
    (hS : MeasurableSet S) (hSΨ : S ⊆ Ψ '' Ω) (hg : Measurable g) :
    Measurable (fun y ↦ ∫⁻ x in S ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∧
      ∫⁻ x in S,
          (if hx : x ∈ M then g x * ENNReal.ofReal (coareaJacobian M f x hx)
          else 0) ∂μHE[m + k] =
        ∫⁻ y, ∫⁻ x in S ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume := by
  have hpull := chart_area_pullback hMU hfdU g hΩ hΨ hΨi hΨd hfΨ hΨM hT hS hSΨ
  obtain ⟨hmeas, hfib⟩ := chart_fiber_disintegration f Ω Ψ S g hΩ hΨ hΨi hΨd hfΨ hS hSΨ hg
  exact ⟨hmeas, hpull.trans hfib⟩

open Classical in
private theorem coarea_formula_of_measurable_aux
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hg : Measurable g) :
    AEMeasurable (fun y ↦ ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k]) volume ∧
      ∫⁻ x in M,
          (if hx : x ∈ M then
            g x * ENNReal.ofReal (coareaJacobian M f x hx)
          else 0) ∂μHE[m + k] =
        ∫⁻ y, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume := by
  classical
  have hMm : MeasurableSet M := hM.measurableSet
  have hfd : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hfib : ∀ X ⊆ U, MeasurableSet X → ∀ y, MeasurableSet (X ∩ f ⁻¹' {y}) := by
    intro X hXU hX y
    have hopen : IsOpen (U ∩ f ⁻¹' {y}ᶜ) :=
      hf.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    have heq : X ∩ f ⁻¹' {y} = X \ (U ∩ f ⁻¹' {y}ᶜ) := by
      ext x
      have hxU : x ∈ X → x ∈ U := fun hx ↦ hXU hx
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_compl_iff]
      tauto
    rw [heq]
    exact hX.diff hopen.measurableSet
  let R : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ∃ hx : x ∈ M, coareaJacobian M f x hx ≠ 0}
  choose Ω O Ψ hΩo hOo hxO hΨc hΨi hΨim hΨd hΨf hΨM hΨt using fun x : R ↦
    exists_straightening_chart hM hU hMU hf x.2.1 x.2.2
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : R ↦ O x) hOo
  have : Countable T := hTc.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Option T)
  let Ω' : ℕ → Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) :=
    fun n ↦ (e n).elim ∅ (fun x ↦ Ω x)
  let O' : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ (e n).elim ∅ (fun x ↦ O x)
  let Ψ' : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
      EuclideanSpace ℝ (Fin N) :=
    fun n ↦ (e n).elim 0 (fun x ↦ Ψ x)
  have hchart : ∀ n, IsOpen (Ω' n) ∧ IsOpen (O' n) ∧ ContDiffOn ℝ 1 (Ψ' n) (Ω' n) ∧
      InjOn (Ψ' n) (Ω' n) ∧ Ψ' n '' Ω' n = O' n ∩ M ∧
      (∀ p ∈ Ω' n, Injective (fderiv ℝ (Ψ' n) p)) ∧
      (∀ p ∈ Ω' n, f (Ψ' n p) = WithLp.fst p) ∧
      (∀ p ∈ Ω' n, Ψ' n p ∈ M) ∧
      ∀ p (hp : p ∈ Ω' n), ∃ hpM : Ψ' n p ∈ M,
        tangentSpace M (Ψ' n p) hpM = LinearMap.range (fderiv ℝ (Ψ' n) p).toLinearMap := by
    intro n
    obtain hn | ⟨x, hx⟩ := Option.eq_none_or_eq_some (e n)
    · simp [Ω', O', Ψ', hn]
    · simp only [Ω', O', Ψ', hx, Option.elim_some]
      exact ⟨hΩo x, hOo x, hΨc x, hΨi x, hΨim x, hΨd x, hΨf x, hΨM x, hΨt x⟩
  have hcover : ∀ (x : EuclideanSpace ℝ (Fin N)) (hxM : x ∈ M),
      coareaJacobian M f x hxM ≠ 0 → ∃ n, x ∈ O' n := by
    intro x hxM hxJ
    have hx : x ∈ ⋃ i : R, O i := mem_iUnion.2 ⟨⟨x, hxM, hxJ⟩, hxO _⟩
    rw [← hTU] at hx
    obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.1 hx
    obtain ⟨n, hn⟩ := he (some ⟨i, hiT⟩)
    refine ⟨n, ?_⟩
    simp only [O', hn, Option.elim_some]
    exact hxi
  let A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ O' n ∩ M
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ (hchart n).2.1.measurableSet.inter hMm
  let S : ℕ → Set (EuclideanSpace ℝ (Fin N)) := disjointed A
  have hSm : ∀ n, MeasurableSet (S n) := MeasurableSet.disjointed hAm
  have hSd : Pairwise (Function.onFun Disjoint S) := disjoint_disjointed A
  have hSA : ∀ n, S n ⊆ A n := disjointed_subset A
  have hSM : ∀ n, S n ⊆ M := fun n ↦ (hSA n).trans inter_subset_right
  let R' : Set (EuclideanSpace ℝ (Fin N)) := ⋃ n, S n
  have hR'eq : R' = ⋃ n, A n := iUnion_disjointed
  have hR'm : MeasurableSet R' := MeasurableSet.iUnion hSm
  have hR'M : R' ⊆ M := iUnion_subset hSM
  have hC : ∀ (x : EuclideanSpace ℝ (Fin N)) (hxM : x ∈ M), x ∉ R' →
      coareaJacobian M f x hxM = 0 := by
    intro x hxM hxR'
    by_contra hJ
    obtain ⟨n, hn⟩ := hcover x hxM hJ
    exact hxR' (hR'eq ▸ mem_iUnion.2 ⟨n, hn, hxM⟩)
  have hloc : ∀ n, Measurable (fun y ↦ ∫⁻ x in S n ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∧
      ∫⁻ x in S n,
          (if hx : x ∈ M then g x * ENNReal.ofReal (coareaJacobian M f x hx)
          else 0) ∂μHE[m + k] =
        ∫⁻ y, ∫⁻ x in S n ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume := by
    intro n
    obtain ⟨hΩn, -, hΨcn, hΨin, hΨimn, hΨdn, hΨfn, hΨMn, hΨtn⟩ := hchart n
    refine coarea_formula_on_straightening_chart hMU hfd
      hΩn hΨcn hΨin hΨdn hΨfn hΨMn (fun p hp ↦ (hΨtn p hp).2) (hSm n) ?_ hg
    rw [hΨimn]
    exact hSA n
  have hLHS : ∫⁻ x in M,
      (if hx : x ∈ M then g x * ENNReal.ofReal (coareaJacobian M f x hx)
      else 0) ∂μHE[m + k] =
      ∫⁻ y, ∑' n, ∫⁻ x in S n ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume := by
    have hzero : ∫⁻ x in M \ R',
        (if hx : x ∈ M then g x * ENNReal.ofReal (coareaJacobian M f x hx)
        else 0) ∂μHE[m + k] = 0 := by
      rw [setLIntegral_congr_fun (hMm.diff hR'm) (g := fun _ ↦ 0)
        (fun x hx ↦ by simp [hx.1, hC x hx.1 hx.2])]
      simp
    rw [← lintegral_inter_add_sdiff _ M hR'm, inter_eq_right.2 hR'M, hzero, add_zero,
      lintegral_iUnion hSm hSd, lintegral_tsum (fun n ↦ (hloc n).1.aemeasurable)]
    exact tsum_congr (fun n ↦ (hloc n).2)
  have hreg : ∀ y, ∫⁻ x in R' ∩ f ⁻¹' {y}, g x ∂μHE[k] =
      ∑' n, ∫⁻ x in S n ∩ f ⁻¹' {y}, g x ∂μHE[k] := by
    intro y
    rw [show R' ∩ f ⁻¹' {y} = ⋃ n, S n ∩ f ⁻¹' {y} from iUnion_inter _ _]
    exact lintegral_iUnion (fun n ↦ hfib _ ((hSM n).trans hMU) (hSm n) y)
      (fun i j hij ↦ (hSd hij).mono inter_subset_left inter_subset_left) _
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k] = ∑' n, ∫⁻ x in S n ∩ f ⁻¹' {y}, g x ∂μHE[k] := by
    filter_upwards [critical_fibers_null hM hU hMU hf] with y hy
    have hsub : (M \ R') ∩ f ⁻¹' {y} ⊆
        {x | ∃ hx : x ∈ M, f x = y ∧ coareaJacobian M f x hx = 0} :=
      fun x hx ↦ ⟨hx.1.1, hx.2, hC x hx.1.1 hx.1.2⟩
    have hnull : μHE[k] ((M \ R') ∩ f ⁻¹' {y}) = 0 := measure_mono_null hsub hy
    have hsplit : M ∩ f ⁻¹' {y} = (R' ∩ f ⁻¹' {y}) ∪ ((M \ R') ∩ f ⁻¹' {y}) := by
      rw [← union_inter_distrib_right, union_sdiff_cancel hR'M]
    rw [hsplit, lintegral_union (hfib _ (sdiff_subset.trans hMU) (hMm.diff hR'm) y)
      (disjoint_sdiff_right.mono inter_subset_left inter_subset_left),
      setLIntegral_measure_zero _ _ hnull, add_zero, hreg y]
  have hmeas : Measurable (fun y ↦ ∑' n, ∫⁻ x in S n ∩ f ⁻¹' {y}, g x ∂μHE[k]) :=
    Measurable.tsum fun n ↦ (hloc n).1
  exact ⟨hmeas.aemeasurable.congr (hae.mono fun y hy ↦ hy.symm),
    hLHS.trans (lintegral_congr_ae hae).symm⟩

theorem aemeasurable_lintegral_fiber_of_measurable
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hg : Measurable g) :
    AEMeasurable (fun y ↦ ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k]) volume :=
  (coarea_formula_of_measurable_aux hM hU hMU hf hg).1

open Classical in
theorem coarea_formula_of_measurable
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hg : Measurable g) :
    ∫⁻ x in M,
        (if hx : x ∈ M then
          g x * ENNReal.ofReal (coareaJacobian M f x hx)
        else 0) ∂μHE[m + k] =
      ∫⁻ y, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume :=
  (coarea_formula_of_measurable_aux hM hU hMU hf hg).2

open Classical in
private theorem coarea_formula_aux
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hg : AEMeasurable g (μHE[m + k].restrict M)) :
    AEMeasurable (fun y ↦ ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k]) volume ∧
      ∫⁻ x in M,
          (if hx : x ∈ M then
            g x * ENNReal.ofReal (coareaJacobian M f x hx)
          else 0) ∂μHE[m + k] =
        ∫⁻ y, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := hg
  obtain ⟨Z, hgZ, hZ, hZnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hgg₀)
  obtain ⟨hZae, hZform⟩ :=
    coarea_formula_of_measurable_aux hM hU hMU hf (measurable_one.indicator hZ)
  have hZlhs : ∫⁻ x in M,
      (if hx : x ∈ M then
        Z.indicator 1 x * ENNReal.ofReal (coareaJacobian M f x hx)
      else 0) ∂μHE[m + k] = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZnull] with x hx
    simp [hx]
  rw [hZlhs, eq_comm, lintegral_eq_zero_iff' hZae] at hZform
  have hfib : ∀ᵐ y ∂volume,
      ∫⁻ x in M ∩ f ⁻¹' {y}, g₀ x ∂μHE[k] = ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k] := by
    filter_upwards [hZform] with y hy
    have hyZ : μHE[k].restrict (M ∩ f ⁻¹' {y}) Z = 0 := by
      rw [← lintegral_indicator_one hZ]
      exact hy
    exact lintegral_congr_ae (ae_iff.2 (measure_mono_null (fun x hx ↦ hgZ (Ne.symm hx)) hyZ))
  obtain ⟨hmeas₀, hform₀⟩ := coarea_formula_of_measurable_aux hM hU hMU hf hg₀
  refine ⟨hmeas₀.congr hfib, ?_⟩
  calc
    ∫⁻ x in M,
        (if hx : x ∈ M then
          g x * ENNReal.ofReal (coareaJacobian M f x hx)
        else 0) ∂μHE[m + k]
        = ∫⁻ x in M,
            (if hx : x ∈ M then
              g₀ x * ENNReal.ofReal (coareaJacobian M f x hx)
            else 0) ∂μHE[m + k] :=
          lintegral_congr_ae (hgg₀.mono fun x hx ↦ by simp only [hx])
    _ = ∫⁻ y, ∫⁻ x in M ∩ f ⁻¹' {y}, g₀ x ∂μHE[k] ∂volume := hform₀
    _ = ∫⁻ y, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume := lintegral_congr_ae hfib

theorem aemeasurable_lintegral_fiber
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hg : AEMeasurable g (μHE[m + k].restrict M)) :
    AEMeasurable (fun y ↦ ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k]) volume :=
  (coarea_formula_aux hM hU hMU hf hg).1

open Classical in
theorem coarea_formula
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hg : AEMeasurable g (μHE[m + k].restrict M)) :
    ∫⁻ x in M,
        (if hx : x ∈ M then
          g x * ENNReal.ofReal (coareaJacobian M f x hx)
        else 0) ∂μHE[m + k] =
      ∫⁻ y, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k] ∂volume :=
  (coarea_formula_aux hM hU hMU hf hg).2

end DifferentialGeometry.Analysis.GeometricMeasure.Coarea

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold

namespace DifferentialGeometry.Analysis.GeometricMeasure.Coarea

theorem coareaJacobian_eq_zero_iff_finrank_range_lt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (M : Set E) (f : E → F) (x : E) (hxM : x ∈ M) :
    coareaJacobian M f x hxM = 0 ↔
      Module.finrank ℝ (LinearMap.range ((fderiv ℝ f x).toLinearMap ∘ₗ (tangentSpace M x hxM).subtype)) <
        Module.finrank ℝ F := by
  set L : tangentSpace M x hxM →ₗ[ℝ] F :=
    (fderiv ℝ f x).toLinearMap ∘ₗ (tangentSpace M x hxM).subtype
  have hJ : coareaJacobian M f x hxM = Real.sqrt (L ∘ₗ L.adjoint).det := rfl
  have hdet : 0 ≤ (L ∘ₗ L.adjoint).det := by
    have hsq : L.adjoint.normDet ^ 2 = (L ∘ₗ L.adjoint).det := by
      simpa using L.adjoint.normDet_sq
    exact hsq ▸ sq_nonneg _
  rw [hJ, Real.sqrt_eq_zero hdet, LinearMap.det_eq_zero_iff_ker_ne_bot,
    LinearMap.ker_self_comp_adjoint, ← LinearMap.orthogonal_range, ne_eq,
    Submodule.orthogonal_eq_bot_iff]
  refine ⟨fun h ↦ Submodule.finrank_lt h, fun h htop ↦ ?_⟩
  rw [htop, finrank_top] at h
  exact lt_irrefl _ h

theorem coareaJacobian_continuous {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {M U : Set E} {f : E → F}
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hP : Continuous (fun x : M ↦ tangentProjection M x.1 x.2)) :
    Continuous (fun x : M ↦
      coareaJacobian M f x.1 x.2) := by
  have key : ∀ x : M,
      coareaJacobian M f x.1 x.2 =
      Real.sqrt ((fderiv ℝ f x.1 ∘L
        (tangentProjection M x.1 x.2 ∘L ContinuousLinearMap.adjoint (fderiv ℝ f x.1))).det) := by
    intro x
    simp only [coareaJacobian]
    congr 2
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL]
    rfl
  have hD : Continuous (fun x : M ↦ fderiv ℝ f x.1) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hMU).domRestrict
  have hD' : Continuous (fun x : M ↦ ContinuousLinearMap.adjoint (fderiv ℝ f x.1)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous.comp hD
  refine Continuous.congr ?_ fun x ↦ (key x).symm
  exact Real.continuous_sqrt.comp
    (ContinuousLinearMap.continuous_det.comp (hD.clm_comp (hP.clm_comp hD')))

theorem exists_isClosed_inter_eq_critical_fiber
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∃ F : Set (EuclideanSpace ℝ (Fin N)), IsClosed F ∧
      {x | ∃ hx : x ∈ M, f x = y ∧
        coareaJacobian M f x hx = 0} =
      M ∩ F := by
  classical
  have hJ := coareaJacobian_continuous hU hMU hf hM.tangentProjection_continuous
  set S : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ∃ hx : x ∈ M, f x = y ∧
      coareaJacobian M f x hx = 0}
  refine ⟨closure S, isClosed_closure, Subset.antisymm (fun x hx ↦ ⟨hx.1, subset_closure hx⟩) ?_⟩
  rintro x ⟨hxM, hxS⟩
  have hSM : S ⊆ M := fun _ hz ↦ hz.1
  have hfx : f x ∈ closure {y} :=
    (((hf.continuousOn.mono hMU) x hxM).mono hSM).mem_closure hxS fun _ hz ↦ hz.2.1
  have hJwithin : ContinuousWithinAt (fun z : EuclideanSpace ℝ (Fin N) ↦
      if hz : z ∈ M then
        coareaJacobian M f z hz
      else 0) S x := by
    have hsub : ContinuousWithinAt (fun z : EuclideanSpace ℝ (Fin N) ↦
        if hz : z ∈ M then
          coareaJacobian M f z hz
        else 0) M x := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ hxM]
      refine (hJ.continuousAt (x := ⟨x, hxM⟩)).congr (Eventually.of_forall fun z ↦ ?_)
      simp [z.2]
    exact hsub.mono hSM
  have hJx : (if hx : x ∈ M then
      coareaJacobian M f x hx
      else 0) ∈ closure ({0} : Set ℝ) := by
    refine hJwithin.mem_closure hxS fun z hz ↦ ?_
    simp [hz.1, hz.2.2]
  rw [closure_singleton] at hfx hJx
  simp only [mem_singleton_iff, hxM, ↓reduceDIte] at hJx
  exact ⟨hxM, hfx, hJx⟩

private theorem submersion_level_set_chart
    {m k : ℕ} {V : Set (EuclideanSpace ℝ (Fin (m + k)))}
    {G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin (m + k))}
    (hV : IsOpen V) (hx₀ : x₀ ∈ V) (hG : ContDiffOn ℝ 1 G V)
    (hsurj : Surjective (fderiv ℝ G x₀)) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin k))) (V₁ : Set (EuclideanSpace ℝ (Fin (m + k))))
      (l : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (m + k))),
      x₀ ∈ V₁ ∧ V₁ ⊆ V ∧ IsLocalParametrization 1 (G ⁻¹' {G x₀}) D V₁ l := by
  set A : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ G x₀
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k))) :=
    LinearMap.ker (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) with hK
  have hrange :
      LinearMap.range (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hKdim : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← hK] at h
    rw [finrank_euclideanSpace_fin]
    omega
  let e : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) := LinearEquiv.ofFinrankEq K _ hKdim
  let π : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (e.toContinuousLinearEquiv : K →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L K.orthogonalProjectionOnto
  have hπK : ∀ v : K, π v = e v := by
    intro v
    simp [π]
  let Φ : EuclideanSpace ℝ (Fin (m + k)) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
    fun x ↦ (G x, π (x - x₀))
  have hπaff : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (m + k)) ↦ π (x - x₀)) :=
    π.contDiff.comp (contDiff_id.sub contDiff_const)
  have hΦC : ContDiffOn ℝ 1 Φ V := hG.prodMk hπaff.contDiffOn
  have hΦCA : ∀ x ∈ V, ContDiffAt ℝ 1 Φ x := fun x hx ↦ hΦC.contDiffAt (hV.mem_nhds hx)
  have hπd : ∀ x, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m + k)) ↦ π (x - x₀)) π x := by
    intro x
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m + k)) ↦ x - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + k)))) x :=
      (hasFDerivAt_id x).sub_const x₀
    have h2 := (π.hasFDerivAt (x := x - x₀)).comp x h1
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2
  have hΦd : ∀ x ∈ V, HasFDerivAt Φ ((fderiv ℝ G x).prod π) x := by
    intro x hx
    have hGx : HasFDerivAt G (fderiv ℝ G x) x :=
      ((hG.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hx)).hasFDerivAt
    exact hGx.prodMk (hπd x)
  have hinj : Injective (A.prod π) := by
    intro v w hvw
    have h1 : A v = A w := congrArg Prod.fst hvw
    have h2 : π v = π w := congrArg Prod.snd hvw
    have hmem : v - w ∈ K := by
      change A (v - w) = 0
      rw [map_sub, h1, sub_self]
    have h3 : e ⟨v - w, hmem⟩ = e 0 := by
      rw [← hπK, map_zero]
      change π (v - w) = 0
      rw [map_sub, h2, sub_self]
    have := congrArg Subtype.val (e.injective h3)
    simpa [sub_eq_zero] using this
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  have hsurjΦ : Surjective (A.prod π) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let Φ' : EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
    (LinearEquiv.ofBijective ((A.prod π : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
      EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) ⟨hinj, hsurjΦ⟩).toContinuousLinearEquiv
  have hΦ'd : HasFDerivAt Φ
      (Φ' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) x₀ := by
    have : (Φ' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) = A.prod π := by ext1 v; rfl
    rw [this]; exact hΦd x₀ hx₀
  have hΦs : HasStrictFDerivAt Φ
      (Φ' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) x₀ :=
    (hΦCA x₀ hx₀).hasStrictFDerivAt' hΦ'd one_ne_zero
  let h := hΦs.toOpenPartialHomeomorph Φ
  set Vinv : Set (EuclideanSpace ℝ (Fin (m + k))) := V ∩ (fderiv ℝ Φ) ⁻¹'
    (range ((↑) : (EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
      EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))
  have hVinvo : IsOpen Vinv :=
    (hΦC.continuousOn_fderiv_of_isOpen hV le_rfl).isOpen_inter_preimage hV
      ContinuousLinearEquiv.isOpen
  have hx₀inv : x₀ ∈ Vinv := ⟨hx₀, Φ', (hΦ'd.fderiv).symm⟩
  let h' := h.restrOpen Vinv hVinvo
  have hh' : (h' : EuclideanSpace ℝ (Fin (m + k)) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) = Φ := rfl
  have hx₀src : x₀ ∈ h'.source := ⟨hΦs.mem_toOpenPartialHomeomorph_source, hx₀inv⟩
  have hsrcV : h'.source ⊆ V := fun x hx ↦ hx.2.1
  have hΦx₀ : Φ x₀ = (G x₀, 0) := by simp [Φ]
  have htgt : (G x₀, (0 : EuclideanSpace ℝ (Fin k))) ∈ h'.target := by
    rw [← hΦx₀, ← hh']; exact h'.map_source hx₀src
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h'.open_target _ htgt
  set O : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    ball (G x₀) ε ×ˢ ball (0 : EuclideanSpace ℝ (Fin k)) ε with hO
  have hOt : O ⊆ h'.target := by rw [hO, ball_prod_same]; exact hball
  have hjO : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε,
      ((G x₀, z) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) ∈ O :=
    fun z hz ↦ ⟨mem_ball_self hε, hz⟩
  have hsymm : ∀ ω ∈ h'.target, ∃ eqv : EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k),
      HasFDerivAt h'.symm
        (eqv.symm : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + k))) ω ∧ ContDiffAt ℝ 1 h'.symm ω := by
    intro ω hω
    have hxs : h'.symm ω ∈ h'.source := h'.map_target hω
    obtain ⟨eqv, heqv⟩ := hxs.2.2
    have hxV : h'.symm ω ∈ V := hxs.2.1
    have hd : HasFDerivAt h'
        (eqv : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ]
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (h'.symm ω) := by
      rw [heqv]; exact ((hΦCA _ hxV).differentiableAt one_ne_zero).hasFDerivAt
    exact ⟨eqv, h'.hasFDerivAt_symm hω hd, h'.contDiffAt_symm hω hd (hΦCA _ hxV)⟩
  refine ⟨ball (0 : EuclideanSpace ℝ (Fin k)) ε, h'.source ∩ Φ ⁻¹' O, fun z ↦ h'.symm (G x₀, z),
    ⟨hx₀src, ?_⟩, fun x hx ↦ hsrcV hx.1, ?_⟩
  · rw [Set.mem_preimage, hΦx₀]; exact ⟨mem_ball_self hε, mem_ball_self hε⟩
  refine ⟨isOpen_ball, h'.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball), ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨eqv, -, hcd⟩ := hsymm _ (hOt (hjO z hz))
    exact (hcd.comp z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro z hz z' hz' hzz
    have h1 := h'.right_inv (hOt (hjO z hz))
    have h2 := h'.right_inv (hOt (hjO z' hz'))
    have := congrArg h' hzz
    simp only at this
    rw [h1, h2] at this
    exact (Prod.mk.inj this).2
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hω := hOt (hjO z hz)
      refine ⟨⟨h'.map_target hω, ?_⟩, ?_⟩
      · change Φ (h'.symm (G x₀, z)) ∈ O
        rw [← hh', h'.right_inv hω]; exact hjO z hz
      · change G (h'.symm (G x₀, z)) = G x₀
        exact congrArg Prod.fst (h'.right_inv hω)
    · rintro ⟨⟨hxs, hxO⟩, hxG⟩
      have hxG' : G x = G x₀ := hxG
      refine ⟨π (x - x₀), hxO.2, ?_⟩
      change h'.symm (G x₀, π (x - x₀)) = x
      have : ((G x₀, π (x - x₀)) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) =
          h' x := by
        rw [hh']; simp [Φ, hxG']
      rw [this, h'.left_inv hxs]
  · intro Q hQ hQV₁
    have hΦQ : IsCompact (Φ '' Q) :=
      hQ.image_of_continuousOn (hΦC.continuousOn.mono (fun x hx ↦ hsrcV (hQV₁ hx).1))
    have heq : ball (0 : EuclideanSpace ℝ (Fin k)) ε ∩ (fun z ↦ h'.symm (G x₀, z)) ⁻¹' Q =
        (fun z : EuclideanSpace ℝ (Fin k) ↦
          ((G x₀, z) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) ⁻¹' (Φ '' Q) := by
      ext z
      constructor
      · rintro ⟨hz, hzQ⟩
        refine ⟨_, hzQ, ?_⟩
        rw [← hh', h'.right_inv (hOt (hjO z hz))]
      · rintro ⟨q, hq, hqz⟩
        have hqz' : Φ q = (G x₀, z) := hqz
        have hqO : Φ q ∈ O := (hQV₁ hq).2
        rw [hqz'] at hqO
        refine ⟨hqO.2, ?_⟩
        change h'.symm (G x₀, z) ∈ Q
        rw [← hqz', ← hh', h'.left_inv (hQV₁ hq).1]; exact hq
    rw [heq]
    refine (hΦQ.image continuous_snd).of_isClosed_subset
      (hΦQ.isClosed.preimage (continuous_const.prodMk continuous_id)) ?_
    intro z hz
    exact ⟨_, hz, rfl⟩
  · intro z hz
    obtain ⟨eqv, hd, -⟩ := hsymm _ (hOt (hjO z hz))
    have hj : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin k) ↦
          ((G x₀, z) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)))
        ((0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)))) z :=
      (hasFDerivAt_const (G x₀) z).prodMk (hasFDerivAt_id z)
    have hcomp := hd.comp z hj
    rw [show (fun z ↦ h'.symm (G x₀, z)) =
      h'.symm ∘ (fun z : EuclideanSpace ℝ (Fin k) ↦
        ((G x₀, z) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) from rfl,
      hcomp.fderiv, ContinuousLinearMap.coe_comp]
    refine eqv.symm.injective.comp ?_
    intro a b hab
    have := congrArg Prod.snd hab
    simpa using this

private theorem localParametrization_comp
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M S : Set F} {V : Set E₂} {W : Set F} {ψ : E₂ → F}
    {D : Set E₁} {V₁ : Set E₂} {l : E₁ → E₂}
    (hψ : IsLocalParametrization 1 M V W ψ) (hSM : S ⊆ M) (hV₁V : V₁ ⊆ V)
    (hl : IsLocalParametrization 1 (ψ ⁻¹' S) D V₁ l) :
    ∃ W₁ : Set F, W₁ ⊆ W ∧ ψ '' V₁ = W₁ ∩ M ∧ IsLocalParametrization 1 S D W₁ (ψ ∘ l) := by
  obtain ⟨hV, hW, hψC, hψinj, hψimg, hψprop, hψder⟩ := hψ
  obtain ⟨hD, hV₁, hlC, hlinj, hlimg, hlprop, hlder⟩ := hl
  have hrel : ∀ y ∈ W, y ∈ closure (ψ '' (V \ V₁)) → y ∈ ψ '' (V \ V₁) := by
    intro y hyW hycl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW y hyW
    have hQW : closedBall y (r / 2) ⊆ W := (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hK : IsCompact (ψ '' (V ∩ ψ ⁻¹' closedBall y (r / 2) ∩ V₁ᶜ)) :=
      ((hψprop _ (isCompact_closedBall y (r / 2)) hQW).inter_right
        hV₁.isClosed_compl).image_of_continuousOn (hψC.continuousOn.mono fun x hx ↦ hx.1.1)
    have hsub :
        ball y (r / 2) ∩ ψ '' (V \ V₁) ⊆ ψ '' (V ∩ ψ ⁻¹' closedBall y (r / 2) ∩ V₁ᶜ) := by
      rintro _ ⟨hyb, x, ⟨hxV, hxV₁⟩, rfl⟩
      exact ⟨x, ⟨⟨hxV, ball_subset_closedBall hyb⟩, hxV₁⟩, rfl⟩
    obtain ⟨x, ⟨⟨hxV, -⟩, hxV₁⟩, hxy⟩ := closure_minimal hsub hK.isClosed
      (isOpen_ball.inter_closure ⟨mem_ball_self (half_pos hr), hycl⟩)
    exact ⟨x, ⟨hxV, hxV₁⟩, hxy⟩
  obtain ⟨W₁, hW₁, hW₁W, hW₁img⟩ : ∃ W₁ : Set F, IsOpen W₁ ∧ W₁ ⊆ W ∧ ψ '' V₁ = W₁ ∩ M := by
    refine ⟨W \ closure (ψ '' (V \ V₁)), hW.sdiff isClosed_closure, sdiff_subset, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hxV₁, rfl⟩
      have hxM : ψ x ∈ W ∩ M := by rw [← hψimg]; exact ⟨x, hV₁V hxV₁, rfl⟩
      refine ⟨⟨hxM.1, fun hcl ↦ ?_⟩, hxM.2⟩
      obtain ⟨x', ⟨hx'V, hx'V₁⟩, hx'⟩ := hrel _ hxM.1 hcl
      rw [hψinj hx'V (hV₁V hxV₁) hx'] at hx'V₁
      exact hx'V₁ hxV₁
    · rintro ⟨⟨hyW, hycl⟩, hyM⟩
      obtain ⟨x, hxV, rfl⟩ : y ∈ ψ '' V := by rw [hψimg]; exact ⟨hyW, hyM⟩
      by_cases hx : x ∈ V₁
      · exact ⟨x, hx, rfl⟩
      · exact (hycl (subset_closure ⟨x, ⟨hxV, hx⟩, rfl⟩)).elim
  have hlD : MapsTo l D V₁ := fun z hz ↦ by
    have : l z ∈ l '' D := ⟨z, hz, rfl⟩
    rw [hlimg] at this; exact this.1
  refine ⟨W₁, hW₁W, hW₁img, hD, hW₁, ?_, ?_, ?_, ?_, ?_⟩
  · exact hψC.comp hlC (hlD.mono_right hV₁V)
  · exact hψinj.comp hlinj (hlD.mono_right hV₁V)
  · rw [image_comp, hlimg, image_inter_preimage, hW₁img, inter_assoc, inter_eq_right.mpr hSM]
  · intro Q hQ hQW₁
    have hK := hψprop Q hQ (hQW₁.trans hW₁W)
    have hKV₁ : V ∩ ψ ⁻¹' Q ⊆ V₁ := by
      rintro x ⟨hxV, hxQ⟩
      have hxM : ψ x ∈ W ∩ M := by rw [← hψimg]; exact ⟨x, hxV, rfl⟩
      have : ψ x ∈ ψ '' V₁ := by rw [hW₁img]; exact ⟨hQW₁ hxQ, hxM.2⟩
      obtain ⟨x', hx'V₁, hx'⟩ := this
      rw [← hψinj (hV₁V hx'V₁) hxV hx']
      exact hx'V₁
    have heq : D ∩ (ψ ∘ l) ⁻¹' Q = D ∩ l ⁻¹' (V ∩ ψ ⁻¹' Q) := by
      ext z
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨hz, hV₁V (hlD hz), hzQ⟩
      · rintro ⟨hz, _, hzQ⟩; exact ⟨hz, hzQ⟩
    rw [heq]
    exact hlprop _ hK hKV₁
  · intro z hz
    have hlz : l z ∈ V := hV₁V (hlD hz)
    have hdψ : DifferentiableAt ℝ ψ (l z) :=
      (hψC.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hlz)
    have hdl : DifferentiableAt ℝ l z :=
      (hlC.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds hz)
    rw [fderiv_comp z hdψ hdl, ContinuousLinearMap.coe_comp]
    exact (hψder (l z) hlz).comp (hlder z hz)

theorem regular_fiber_isEuclideanSubmanifold
    {N m k : ℕ} {M U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (m + k))) 1 M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (y : EuclideanSpace ℝ (Fin m)) :
    IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin k)) 1
      {x | ∃ hx : x ∈ M, f x = y ∧
        coareaJacobian M f x hx ≠ 0} := by
  classical
  have hJ := coareaJacobian_continuous hU hMU hf hM.tangentProjection_continuous
  refine ⟨le_rfl, ?_⟩
  rintro p ⟨hpM, hpy, hpZ⟩
  obtain ⟨V, W, ψ, hpW, hψ⟩ := hM.2 p hpM
  obtain ⟨xp, hxpV, rfl⟩ : p ∈ ψ '' V := by rw [hψ.image_eq]; exact ⟨hpW, hpM⟩
  obtain rfl : f (ψ xp) = y := hpy
  have hψM : MapsTo ψ V M := fun x hx ↦ (hψ.image_eq.subset (mem_image_of_mem ψ hx)).2
  have hg_cont : ContinuousOn (fun x ↦
      if hx : x ∈ V then
        coareaJacobian M f (ψ x) (hψM hx)
      else 0) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hψsub : Continuous (fun x : V ↦ (⟨ψ x.1, hψM x.2⟩ : M)) :=
      (hψ.contDiffOn.continuousOn.domRestrict).codRestrict fun x ↦ hψM x.2
    refine (hJ.comp hψsub).congr fun x ↦ ?_
    simp [x.2]
  set V' : Set (EuclideanSpace ℝ (Fin (m + k))) :=
    V ∩ (fun x ↦ if hx : x ∈ V then
      coareaJacobian M f (ψ x) (hψM hx)
      else 0) ⁻¹' {0}ᶜ
  have hV'open : IsOpen V' :=
    hg_cont.isOpen_inter_preimage hψ.isOpen_source isOpen_compl_singleton
  have hV'V : V' ⊆ V := inter_subset_left
  have hxpV' : xp ∈ V' := ⟨hxpV, by simpa [hxpV] using hpZ⟩
  have hG : ContDiffOn ℝ 1 (f ∘ ψ) V' :=
    hf.comp (hψ.contDiffOn.mono hV'V) fun x hx ↦ hMU (hψM (hV'V hx))
  have hdf : DifferentiableAt ℝ f (ψ xp) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hpM))
  have hdψ : DifferentiableAt ℝ ψ xp :=
    (hψ.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hψ.isOpen_source.mem_nhds hxpV)
  have hsurjL : LinearMap.range
      ((fderiv ℝ f (ψ xp)).toLinearMap ∘ₗ (tangentSpace M (ψ xp) hpM).subtype) = ⊤ := by
    have h1 := (coareaJacobian_eq_zero_iff_finrank_range_lt M f (ψ xp) hpM).not.mp hpZ
    rw [finrank_euclideanSpace_fin] at h1
    apply Submodule.eq_top_of_finrank_eq
    have h2 := Submodule.finrank_le
      (LinearMap.range ((fderiv ℝ f (ψ xp)).toLinearMap ∘ₗ (tangentSpace M (ψ xp) hpM).subtype))
    rw [finrank_euclideanSpace_fin] at h2 ⊢
    omega
  have hsurjG : Surjective (fderiv ℝ (f ∘ ψ) xp) := by
    intro w
    have hw : w ∈ LinearMap.range
        ((fderiv ℝ f (ψ xp)).toLinearMap ∘ₗ (tangentSpace M (ψ xp) hpM).subtype) := by
      rw [hsurjL]; trivial
    obtain ⟨t, ht⟩ := hw
    have htmem : (t : EuclideanSpace ℝ (Fin N)) ∈ LinearMap.range (fderiv ℝ ψ xp).toLinearMap := by
      rw [← hψ.tangentSpace_eq_range_fderiv le_rfl hxpV hpM]; exact t.2
    obtain ⟨v, hv⟩ := htmem
    refine ⟨v, ?_⟩
    rw [fderiv_comp xp hdf hdψ]
    have hv' : fderiv ℝ ψ xp v = t := hv
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hv']
    simpa using ht
  obtain ⟨D, V₁, l, hxpV₁, hV₁V', hl⟩ :=
    submersion_level_set_chart hV'open hxpV' hG hsurjG
  set S : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ∃ hx : x ∈ M, f x = f (ψ xp) ∧
      coareaJacobian M f x hx ≠ 0}
  have hset : V₁ ∩ (f ∘ ψ) ⁻¹' {(f ∘ ψ) xp} = V₁ ∩ ψ ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      have hxV' := hV₁V' hx1
      refine ⟨hx1, hψM hxV'.1, hx2, ?_⟩
      simpa [hxV'.1] using hxV'.2
    · rintro ⟨hx1, _, hx2, _⟩
      exact ⟨hx1, hx2⟩
  have hl' : IsLocalParametrization 1 (ψ ⁻¹' S) D V₁ l := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hl
    exact ⟨h1, h2, h3, h4, h5.trans hset, h6, h7⟩
  obtain ⟨W₁, -, hW₁img, hrep⟩ := localParametrization_comp
    hψ (fun _ hx ↦ hx.1) (hV₁V'.trans hV'V) hl'
  exact ⟨D, W₁, ψ ∘ l, (hW₁img.subset (mem_image_of_mem ψ hxpV₁)).1, hrep⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Coarea
