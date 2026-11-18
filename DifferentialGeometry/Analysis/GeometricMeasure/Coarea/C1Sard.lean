/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Coarea.SubmanifoldCoarea

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold

namespace DifferentialGeometry.Analysis.GeometricMeasure.Coarea

theorem coareaJacobian_eq_zero_iff_finrank_range_lt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (M : Set E) (f : E → F) (x : E) (hxM : x ∈ M) (hfx : DifferentiableAt ℝ f x) :
    coareaJacobian M f x hxM hfx = 0 ↔
      Module.finrank ℝ (LinearMap.range ((fderiv ℝ f x).toLinearMap ∘ₗ (tangentSpace M x hxM).subtype)) <
        Module.finrank ℝ F := by
  set L : tangentSpace M x hxM →ₗ[ℝ] F :=
    (fderiv ℝ f x).toLinearMap ∘ₗ (tangentSpace M x hxM).subtype
  have hJ : coareaJacobian M f x hxM hfx = Real.sqrt (L ∘ₗ L.adjoint).det := rfl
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
      coareaJacobian M f x.1 x.2
        ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU x.2)))) := by
  have key : ∀ x : M,
      coareaJacobian M f x.1 x.2
        ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU x.2))) =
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
    (_hk : 0 < k) (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∃ F : Set (EuclideanSpace ℝ (Fin N)), IsClosed F ∧
      {x | ∃ hx : x ∈ M, f x = y ∧
        coareaJacobian M f x hx
          ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hx))) = 0} =
      M ∩ F := by
  classical
  have hJ := coareaJacobian_continuous hU hMU hf hM.tangentProjection_continuous
  set S : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ∃ hx : x ∈ M, f x = y ∧
      coareaJacobian M f x hx
        ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hx))) = 0}
  refine ⟨closure S, isClosed_closure, Subset.antisymm (fun x hx ↦ ⟨hx.1, subset_closure hx⟩) ?_⟩
  rintro x ⟨hxM, hxS⟩
  have hSM : S ⊆ M := fun _ hz ↦ hz.1
  have hfx : f x ∈ closure {y} :=
    (((hf.continuousOn.mono hMU) x hxM).mono hSM).mem_closure hxS fun _ hz ↦ hz.2.1
  have hJwithin : ContinuousWithinAt (fun z : EuclideanSpace ℝ (Fin N) ↦
      if hz : z ∈ M then
        coareaJacobian M f z hz
          ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hz)))
      else 0) S x := by
    have hsub : ContinuousWithinAt (fun z : EuclideanSpace ℝ (Fin N) ↦
        if hz : z ∈ M then
          coareaJacobian M f z hz
            ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hz)))
        else 0) M x := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ hxM]
      refine (hJ.continuousAt (x := ⟨x, hxM⟩)).congr (Eventually.of_forall fun z ↦ ?_)
      simp [z.2]
    exact hsub.mono hSM
  have hJx : (if hx : x ∈ M then
      coareaJacobian M f x hx
        ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hx)))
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
    (_hk : 0 < k) (hU : IsOpen U) (hMU : M ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (y : EuclideanSpace ℝ (Fin m)) :
    IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin k)) 1
      {x | ∃ hx : x ∈ M, f x = y ∧
        coareaJacobian M f x hx
          ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hx))) ≠ 0} := by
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
          ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU (hψM hx))))
      else 0) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hψsub : Continuous (fun x : V ↦ (⟨ψ x.1, hψM x.2⟩ : M)) :=
      (hψ.contDiffOn.continuousOn.domRestrict).codRestrict fun x ↦ hψM x.2
    refine (hJ.comp hψsub).congr fun x ↦ ?_
    simp [x.2]
  set V' : Set (EuclideanSpace ℝ (Fin (m + k))) :=
    V ∩ (fun x ↦ if hx : x ∈ V then
      coareaJacobian M f (ψ x) (hψM hx)
        ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU (hψM hx))))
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
    have h1 := (coareaJacobian_eq_zero_iff_finrank_range_lt M f (ψ xp) hpM hdf).not.mp hpZ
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
      coareaJacobian M f x hx
        ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hMU hx))) ≠ 0}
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
