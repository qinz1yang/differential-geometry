/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

open Filter Function Metric Set Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Submanifold

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

noncomputable def tangentSpace (M : Set F) (y : F) (_hy : y ∈ M) : Submodule ℝ F :=
  Submodule.span ℝ {v : F | ∃ γ : ℝ → F, ContDiffOn ℝ 1 γ (Ioo (-1) 1) ∧
    MapsTo γ (Ioo (-1) 1) M ∧ γ 0 = y ∧ HasDerivAt γ v 0}

noncomputable def tangentProjection (M : Set F) (y : F) (hy : y ∈ M) : F →L[ℝ] F :=
  (tangentSpace M y hy).starProjection

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem range_fderiv_le_tangentSpace
    {M : Set F} {V : Set E} {ψ : E → F}
    (hV : IsOpen V) (hψ : ContDiffOn ℝ 1 ψ V) (hMaps : MapsTo ψ V M)
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    LinearMap.range (fderiv ℝ ψ x₀).toLinearMap ≤ tangentSpace M (ψ x₀) (hMaps hx₀) := by
  have hA : HasFDerivAt ψ (fderiv ℝ ψ x₀) x₀ :=
    (hψ.contDiffAt (hV.mem_nhds hx₀)).differentiableAt_one.hasFDerivAt
  rintro _ ⟨w, rfl⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  have : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set κ : ℝ := ρ / (2 * ‖w‖) with hκ
  have hκ0 : 0 < κ := div_pos hρ (by positivity)
  set ℓ : ℝ → E := fun t ↦ x₀ + (κ * t) • w with hℓ
  have hℓV : MapsTo ℓ (Ioo (-1) 1) V := by
    intro t ht
    apply hball
    have : |t| < 1 := abs_lt.mpr ht
    have hκw : κ * ‖w‖ = ρ / 2 := by rw [hκ]; field_simp
    rw [Metric.mem_ball, dist_eq_norm, hℓ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hκ0, mul_right_comm, hκw]
    nlinarith
  have hℓC : ContDiff ℝ 1 ℓ :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hγC : ContDiffOn ℝ 1 (ψ ∘ ℓ) (Ioo (-1) 1) := hψ.comp hℓC.contDiffOn hℓV
  have hγM : MapsTo (ψ ∘ ℓ) (Ioo (-1) 1) M := hMaps.comp hℓV
  have hℓ0 : ℓ 0 = x₀ := by simp [hℓ]
  have hγ0 : (ψ ∘ ℓ) 0 = ψ x₀ := by simp [Function.comp, hℓ0]
  have hℓd : HasDerivAt ℓ (κ • w) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul κ).smul_const w).const_add x₀
    rwa [mul_one] at h
  have hγd : HasDerivAt (ψ ∘ ℓ) (fderiv ℝ ψ x₀ (κ • w)) 0 :=
    hA.comp_hasDerivAt_of_eq (0 : ℝ) hℓd hℓ0.symm
  have hmem : fderiv ℝ ψ x₀ (κ • w) ∈ tangentSpace M (ψ x₀) (hMaps hx₀) :=
    Submodule.subset_span ⟨ψ ∘ ℓ, hγC, hγM, hγ0, hγd⟩
  rw [map_smul] at hmem
  have h := (tangentSpace M (ψ x₀) (hMaps hx₀)).smul_mem κ⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hκ0.ne', one_smul] at h

omit [FiniteDimensional ℝ F] in
private theorem lift_velocity_mem_range_fderiv
    (ψ : E → F) (x₀ : E) (c : ℝ → E) (γ : ℝ → F) (v : F)
    (hψ : DifferentiableAt ℝ ψ x₀) (hinj : Injective (fderiv ℝ ψ x₀))
    (hc : Tendsto c (𝓝 (0 : ℝ)) (𝓝 x₀)) (hγψ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = ψ (c t))
    (hγ : HasDerivAt γ v 0) :
    v ∈ LinearMap.range (fderiv ℝ ψ x₀).toLinearMap := by
  set A := fderiv ℝ ψ x₀
  have hc0 : c 0 = x₀ :=
    tendsto_nhds_unique (tendsto_pure_nhds c 0) (hc.mono_left (pure_le_nhds 0))
  have hγ0 : γ 0 = ψ x₀ := by rw [hγψ.self_of_nhds, hc0]
  have he : (fun t => ψ (c t) - ψ x₀ - A (c t - x₀)) =o[𝓝 0] (fun t => c t - x₀) :=
    hψ.hasFDerivAt.isLittleO.comp_tendsto hc
  obtain ⟨K, -, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hinj)
  have hu : (fun t => c t - x₀) =O[𝓝 0] (fun t => A (c t - x₀)) :=
    Asymptotics.IsBigO.of_bound (K : ℝ)
      (Eventually.of_forall fun t => A.bound_of_antilipschitz hK _)
  have hAu : (fun t => A (c t - x₀)) =O[𝓝 0] (fun t => γ t - γ 0) := by
    refine (he.trans_isBigO hu).right_isBigO_add.congr' EventuallyEq.rfl ?_
    filter_upwards [hγψ] with t ht
    rw [ht, hγ0, sub_add_cancel]
  have hγO : (fun t => γ t - γ 0) =O[𝓝 0] (fun t : ℝ => t) := by
    simpa only [sub_zero] using hγ.isBigO_sub
  have het : (fun t => ψ (c t) - ψ x₀ - A (c t - x₀)) =o[𝓝 0] (fun t : ℝ => t) :=
    he.trans_isBigO (hu.trans (hAu.trans hγO))
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (γ t - γ 0)) (𝓝[≠] 0) (𝓝 v) := by
    simpa only [zero_add] using hγ.tendsto_slope_zero
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (γ t - γ 0) - t⁻¹ • (ψ (c t) - ψ x₀ - A (c t - x₀)))
      (𝓝[≠] 0) (𝓝 (v - 0)) :=
    hslope.sub (het.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at hlim
  refine SetLike.mem_coe.mp <|
    (LinearMap.range A.toLinearMap).isClosed_of_finiteDimensional.mem_of_tendsto hlim ?_
  filter_upwards [hγψ.filter_mono nhdsWithin_le_nhds] with t ht
  have hAt : t⁻¹ • (γ t - γ 0) - t⁻¹ • (ψ (c t) - ψ x₀ - A (c t - x₀)) =
      A (t⁻¹ • (c t - x₀)) := by
    rw [ht, hγ0, ← smul_sub, map_smul, sub_sub_cancel]
  rw [hAt]
  exact LinearMap.mem_range_self A.toLinearMap _

omit [FiniteDimensional ℝ E] in
theorem IsLocalParametrization.invFunOn_continuousOn
    {r : ℕ∞} {M : Set F} {V : Set E} {W : Set F} {ψ : E → F}
    (h : IsLocalParametrization r M V W ψ) :
    ContinuousOn (invFunOn ψ V) (W ∩ M) := by
  obtain ⟨hV, hW, hψ, hinj, himg, hprop, -⟩ := h
  have hg : ∀ y ∈ W ∩ M, invFunOn ψ V y ∈ V ∧ ψ (invFunOn ψ V y) = y := by
    intro y hy
    rw [← himg] at hy
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  intro y hy
  obtain ⟨hgyV, hψgy⟩ := hg y hy
  obtain ⟨ε, hε, hQW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hy.1)
  have hK : IsCompact (V ∩ ψ ⁻¹' closedBall y ε) := hprop _ (isCompact_closedBall y ε) hQW
  have hev : ∀ᶠ z in 𝓝[W ∩ M] y, invFunOn ψ V z ∈ V ∩ ψ ⁻¹' closedBall y ε := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds y hε)]
      with z hz hzQ
    obtain ⟨hgzV, hψgz⟩ := hg z hz
    exact ⟨hgzV, by rwa [mem_preimage, hψgz]⟩
  refine hK.tendsto_nhds_of_unique_mapClusterPt hev fun x' hx' hcl ↦ ?_
  have hψx' : ContinuousAt ψ x' := hψ.continuousOn.continuousAt (hV.mem_nhds hx'.1)
  have hcl' : MapClusterPt (ψ x') (𝓝[W ∩ M] y) id := by
    refine (hcl.continuousAt_comp hψx').congrFun ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hg z hz).2
  have hψx'y : ψ x' = y :=
    eq_of_nhds_neBot (mapClusterPt_id_iff.1 hcl' |>.mono nhdsWithin_le_nhds).neBot
  exact hinj hx'.1 hgyV (hψx'y.trans hψgy.symm)

theorem continuousOn_range_starProjection (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    ContinuousOn (fun A : E →L[ℝ] F ↦ (LinearMap.range A.toLinearMap).starProjection)
      {A : E →L[ℝ] F | Injective A} := by
  have hunit : ∀ A : E →L[ℝ] F, Injective A →
      IsUnit (ContinuousLinearMap.adjoint A ∘L A) := by
    intro A hA
    have hinj : Injective (ContinuousLinearMap.adjoint A ∘L A) := by
      rw [ContinuousLinearMap.coe_comp]
      exact (ContinuousLinearMap.adjoint_comp_self_injective_iff A).2 hA
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.surjective_of_injective
        (f := (ContinuousLinearMap.adjoint A ∘L A : E →ₗ[ℝ] E)) hinj⟩
  have hF : ∀ A : E →L[ℝ] F, Injective A →
      A ∘L (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L ContinuousLinearMap.adjoint A) =
        (LinearMap.range A.toLinearMap).starProjection := by
    intro A hA
    ext1 v
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
    rintro _ ⟨w, rfl⟩
    have hfix : ContinuousLinearMap.adjoint A
        ((A ∘L (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L
          ContinuousLinearMap.adjoint A)) v) = ContinuousLinearMap.adjoint A v := by
      simpa using congrArg (fun T : E →L[ℝ] E ↦ T (ContinuousLinearMap.adjoint A v))
        (Ring.mul_inverse_cancel _ (hunit A hA))
    rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_left, map_sub, hfix,
      sub_self, inner_zero_left]
  intro A₀ hA₀
  have hadj : Continuous fun A : E →L[ℝ] F ↦ ContinuousLinearMap.adjoint A :=
    ContinuousLinearMap.adjoint.continuous
  have hinv : ContinuousAt (fun A : E →L[ℝ] F ↦
      Ring.inverse (ContinuousLinearMap.adjoint A ∘L A)) A₀ :=
    (NormedRing.inverse_continuousAt (hunit A₀ hA₀).unit).comp_of_eq
      (hadj.clm_comp continuous_id).continuousAt (hunit A₀ hA₀).unit_spec.symm
  have hcont : ContinuousAt (fun A : E →L[ℝ] F ↦
      A ∘L (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L
        ContinuousLinearMap.adjoint A)) A₀ :=
    continuousAt_id.clm_comp (hinv.clm_comp hadj.continuousAt)
  exact hcont.continuousWithinAt.congr (fun A hA ↦ (hF A hA).symm) (hF A₀ hA₀).symm

omit [FiniteDimensional ℝ E] in
theorem IsEuclideanSubmanifold.measurableSet
    [MeasurableSpace F] [BorelSpace F]
    {r : ℕ∞} {M : Set F} (hM : IsEuclideanSubmanifold (E := E) r M) :
    MeasurableSet M := by
  have hloc : ∀ (V : Set E) (W : Set F) (ψ : E → F),
      IsLocalParametrization r M V W ψ → W ∩ closure (W ∩ M) ⊆ M := by
    rintro V W ψ ⟨hV, -, hψ, -, himg, hprop, -⟩ z ⟨hzW, hz⟩
    obtain ⟨u, huWM, hu⟩ := mem_closure_iff_seq_limit.1 hz
    have hK : IsCompact (V ∩ ψ ⁻¹' insert z (range u)) :=
      hprop _ hu.isCompact_insert_range (insert_subset hzW (range_subset_iff.2 fun j ↦ (huWM j).1))
    have hpre : ∀ j, ∃ x ∈ V, ψ x = u j := fun j ↦ (mem_image ψ V (u j)).1 (himg ▸ huWM j)
    choose x hxV hψx using hpre
    obtain ⟨a, ⟨haV, -⟩, φ, hφ, hxa⟩ := hK.tendsto_subseq (x := x) fun j ↦
      ⟨hxV j, mem_insert_of_mem _ ⟨j, (hψx j).symm⟩⟩
    have hψa : Tendsto (ψ ∘ x ∘ φ) atTop (𝓝 (ψ a)) :=
      (hψ.continuousOn.continuousAt (hV.mem_nhds haV)).tendsto.comp hxa
    have hz' : Tendsto (ψ ∘ x ∘ φ) atTop (𝓝 z) := by
      have hcomp : ψ ∘ x ∘ φ = u ∘ φ := funext fun k ↦ hψx (φ k)
      rw [hcomp]
      exact hu.comp hφ.tendsto_atTop
    have hzimg : z ∈ ψ '' V := ⟨a, haV, tendsto_nhds_unique hψa hz'⟩
    exact (himg ▸ hzimg).2
  choose! V W ψ hyW hrep using hM.2
  obtain ⟨T, hTM, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_biUnion_countable M W fun y hy ↦ (hrep y hy).2.1
  have hMeq : M = ⋃ y ∈ T, (W y ∩ closure (W y ∩ M)) := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun y hy ↦ hloc _ _ _ (hrep y (hTM hy)))
    have hzT : z ∈ ⋃ y ∈ T, W y := hTU ▸ mem_biUnion hz (hyW z hz)
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzT
    exact mem_biUnion hy ⟨hzy, subset_closure ⟨hzy, hz⟩⟩
  rw [hMeq]
  exact .biUnion hTc fun y hy ↦
    (hrep y (hTM hy)).2.1.measurableSet.inter isClosed_closure.measurableSet

omit [FiniteDimensional ℝ F] in
private theorem tangentSpace_le_range_fderiv
    {r : ℕ∞} {M : Set F} {V : Set E} {W : Set F} {ψ : E → F}
    (hr : 1 ≤ r) (hψ : IsLocalParametrization r M V W ψ)
    (hcont : ContinuousOn (invFunOn ψ V) (W ∩ M)) {x₀ : E} (hx₀ : x₀ ∈ V) :
    tangentSpace M (ψ x₀) ((hψ.image_eq.subset (mem_image_of_mem ψ hx₀)).2) ≤
      LinearMap.range (fderiv ℝ ψ x₀).toLinearMap := by
  obtain ⟨hV, hW, hψC, hψinj, hψimg, -, hψder⟩ := hψ
  have hdiff : DifferentiableAt ℝ ψ x₀ :=
    ((hψC.of_le (by exact_mod_cast hr)).differentiableOn_one x₀ hx₀).differentiableAt
      (hV.mem_nhds hx₀)
  have hy₀ : ψ x₀ ∈ W ∩ M := by rw [← hψimg]; exact mem_image_of_mem ψ hx₀
  rw [tangentSpace, Submodule.span_le]
  rintro v ⟨γ, -, hγM, hγ0, hγv⟩
  have hγWM : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ W ∩ M := by
    have hγ0W : γ 0 ∈ W := by rw [hγ0]; exact hy₀.1
    filter_upwards [hγv.continuousAt.preimage_mem_nhds (hW.mem_nhds hγ0W),
      Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t htW htI
    exact ⟨htW, hγM htI⟩
  have hfac : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = ψ (invFunOn ψ V (γ t)) := by
    filter_upwards [hγWM] with t ht
    rw [← hψimg] at ht
    exact (invFunOn_eq ht).symm
  have hc : Tendsto (fun t ↦ invFunOn ψ V (γ t)) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
    have hγt : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[W ∩ M] (ψ x₀)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hγWM⟩
      rw [← hγ0]
      exact hγv.continuousAt.tendsto
    have hg := (hcont (ψ x₀) hy₀).tendsto
    rw [hψinj.leftInvOn_invFunOn hx₀] at hg
    exact hg.comp hγt
  exact lift_velocity_mem_range_fderiv ψ x₀
    (fun t ↦ invFunOn ψ V (γ t)) γ v hdiff (hψder x₀ hx₀) hc hfac hγv

theorem IsLocalParametrization.tangentSpace_eq_range_fderiv
    {r : ℕ∞} {M : Set F} {V : Set E} {W : Set F} {ψ : E → F}
    (hr : 1 ≤ r) (h : IsLocalParametrization r M V W ψ) {x : E} (hx : x ∈ V)
    (hy : ψ x ∈ M) :
    tangentSpace M (ψ x) hy = LinearMap.range (fderiv ℝ ψ x).toLinearMap := by
  have hA : LinearMap.range (fderiv ℝ ψ x).toLinearMap ≤ tangentSpace M (ψ x) hy :=
    range_fderiv_le_tangentSpace h.isOpen_source
      (h.contDiffOn.of_le (by exact_mod_cast hr))
      ((mapsTo_image ψ V).mono_right (h.image_eq.subset.trans inter_subset_right)) hx
  have hB : tangentSpace M (ψ x) hy ≤ LinearMap.range (fderiv ℝ ψ x).toLinearMap :=
    tangentSpace_le_range_fderiv hr h h.invFunOn_continuousOn hx
  exact le_antisymm hB hA

theorem IsEuclideanSubmanifold.tangentProjection_continuous
    {r : ℕ∞} {M : Set F} (hM : IsEuclideanSubmanifold (E := E) r M) :
    Continuous (fun y : M ↦ tangentProjection M y.1 y.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, hy₀⟩
  obtain ⟨V, W, ψ, hy₀W, hψ⟩ := hM.exists_localParametrization hy₀
  set g := invFunOn ψ V
  have hsurj : SurjOn ψ V (W ∩ M) := hψ.image_eq.symm.subset
  have hgV : MapsTo g (W ∩ M) V := hsurj.mapsTo_invFunOn
  have hψg : RightInvOn g ψ (W ∩ M) := hsurj.rightInvOn_invFunOn
  have hDψ : ContinuousOn (fderiv ℝ ψ) V :=
    hψ.contDiffOn.continuousOn_fderiv_of_isOpen hψ.isOpen_source (by exact_mod_cast hM.1)
  have hcont : ContinuousOn
      (fun y ↦ (LinearMap.range (fderiv ℝ ψ (g y)).toLinearMap).starProjection) (W ∩ M) :=
    (continuousOn_range_starProjection E F).comp
      (hDψ.comp hψ.invFunOn_continuousOn hgV)
      fun _ hy ↦ hψ.injective_fderiv (hgV hy)
  have hWM : (Subtype.val ⁻¹' W : Set M) ∈ 𝓝 (⟨y₀, hy₀⟩ : M) :=
    (hψ.isOpen_target.preimage continuous_subtype_val).mem_nhds hy₀W
  have hcontSub : ContinuousAt
      (fun y : M ↦ (LinearMap.range (fderiv ℝ ψ (g y.1)).toLinearMap).starProjection)
      ⟨y₀, hy₀⟩ := by
    have hcomp : ContinuousWithinAt
        ((fun y ↦ (LinearMap.range (fderiv ℝ ψ (g y)).toLinearMap).starProjection) ∘ Subtype.val)
        (Subtype.val ⁻¹' W) ⟨y₀, hy₀⟩ :=
      (hcont y₀ ⟨hy₀W, hy₀⟩).comp continuous_subtype_val.continuousWithinAt
        fun y hyW ↦ And.intro hyW y.2
    exact hcomp.continuousAt hWM
  have hEq : (fun y : M ↦ tangentProjection M y.1 y.2) =ᶠ[𝓝 (⟨y₀, hy₀⟩ : M)]
      fun y : M ↦ (LinearMap.range (fderiv ℝ ψ (g y.1)).toLinearMap).starProjection := by
    filter_upwards [hWM] with y hyW
    have hy : y.1 ∈ W ∩ M := ⟨hyW, y.2⟩
    have hxy : ψ (g y.1) = y.1 := hψg hy
    have hyM : ψ (g y.1) ∈ M := by rw [hxy]; exact y.2
    have hT' := hψ.tangentSpace_eq_range_fderiv hM.1 (hgV hy) hyM
    have hT : tangentSpace M y.1 y.2 = LinearMap.range (fderiv ℝ ψ (g y.1)).toLinearMap := by
      have hsub : ∀ {a b : F} (ha : a ∈ M) (hb : b ∈ M), a = b →
          tangentSpace M a ha = tangentSpace M b hb := fun _ _ hab ↦ by subst hab; rfl
      exact (hsub _ _ hxy).symm.trans hT'
    simp only [tangentProjection, hT]
  exact hcontSub.congr_of_eventuallyEq hEq

end

end DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
