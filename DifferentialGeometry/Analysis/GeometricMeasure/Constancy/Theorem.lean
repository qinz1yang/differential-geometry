/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.TangentCone
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.Formula
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.TangentSpace

@[expose] public section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure
open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
noncomputable section
namespace Constancy


theorem classicalTangentSpace_eq_range_fderiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℕ∞} {M : Set F} {V : Set E} {W : Set F} {φ : E → F}
    (hφ : Submanifold.IsLocalParametrization r M V W φ) (hr : 1 ≤ r) {a : E} (ha : a ∈ V) :
    Submanifold.classicalTangentSpace M (φ a)
        ((hφ.image_eq ▸ mem_image_of_mem φ ha).2) = Set.range (fderiv ℝ φ a) := by
  have hmem : φ a ∈ M := (hφ.image_eq ▸ mem_image_of_mem φ ha).2
  refine Subset.antisymm ?_ ?_
  · intro v hv
    have hspan : v ∈ (Submanifold.tangentSpace M (φ a) hmem : Set F) := Submodule.subset_span hv
    have hEq : (Submanifold.tangentSpace M (φ a) hmem : Set F) = Set.range (fderiv ℝ φ a) :=
      congrArg (fun K : Submodule ℝ F => (K : Set F))
        (Submanifold.IsLocalParametrization.tangentSpace_eq_range_fderiv hr hφ ha hmem)
    rwa [hEq] at hspan
  · rintro _ ⟨w, rfl⟩
    have hφ1 : ContDiffOn ℝ 1 φ V := hφ.contDiffOn.of_le (by exact_mod_cast hr)
    obtain ⟨r', hr', hr'V⟩ := Metric.isOpen_iff.mp hφ.isOpen_source a ha
    have hw1 : 0 < ‖w‖ + 1 := by positivity
    set ε : ℝ := r' / (‖w‖ + 1) with hε
    have hε0 : 0 < ε := div_pos hr' hw1
    have hcV : ∀ t : ℝ, a + (ε * Real.sin (t / ε)) • w ∈ V := by
      intro t
      apply hr'V
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_of_pos hε0]
      calc ε * |Real.sin (t / ε)| * ‖w‖ ≤ ε * 1 * ‖w‖ := by gcongr; exact Real.abs_sin_le_one _
        _ < r' := by
            rw [mul_one, hε, div_mul_eq_mul_div, div_lt_iff₀ hw1]
            nlinarith [norm_nonneg w]
    have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ a + (ε * Real.sin (t / ε)) • w) :=
      contDiff_const.add <|
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const ε))).smul contDiff_const
    have hcder : HasDerivAt (fun t : ℝ ↦ a + (ε * Real.sin (t / ε)) • w) w 0 := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / ε) (1 / ε) 0 :=
        (hasDerivAt_id (0 : ℝ)).div_const ε
      have hsin : HasDerivAt (fun t : ℝ ↦ ε * Real.sin (t / ε))
          (ε * (Real.cos (0 / ε) * (1 / ε))) 0 := hdiv.sin.const_mul ε
      have h1 : ε * (Real.cos (0 / ε) * (1 / ε)) = 1 := by
        rw [zero_div, Real.cos_zero]; field_simp
      rw [h1] at hsin
      simpa using (hsin.smul_const w).const_add a
    have hL : HasFDerivAt φ (fderiv ℝ φ a) a :=
      ((hφ1.contDiffAt (hφ.isOpen_source.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
    refine ⟨φ ∘ fun t : ℝ ↦ a + (ε * Real.sin (t / ε)) • w, ?_, ?_, ?_, ?_⟩
    · exact (hφ1.comp_contDiff hcd hcV).contDiffOn
    · intro t _
      exact (hφ.image_eq ▸ Set.mem_image_of_mem φ (hcV t) : φ _ ∈ W ∩ M).2
    · simp
    · have hL' : HasFDerivAt φ (fderiv ℝ φ a)
          ((fun t : ℝ ↦ a + (ε * Real.sin (t / ε)) • w) 0) := by simpa using hL
      exact hL'.comp_hasDerivAt 0 hcder

theorem exists_constant_measure_eq_map_of_stationary_of_support_subset_submanifold :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin N))),
      V.isStationary → Submanifold.IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M →
      U ∩ V.weight.support ⊆ M → IsPreconnected (M ∩ U) → M.Nonempty →
      ∃ (c : ℝ≥0∞) (T : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N))), c ≠ ∞ ∧ Measurable T ∧
        V.toMeasure = (c • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ U)).map
          (fun x ↦ (x, T x)) ∧
        (c ≠ 0 → ∀ x (hx : x ∈ M ∩ U),
          ((T x).toSubmodule : Set (EuclideanSpace ℝ (Fin N))) =
            Submanifold.classicalTangentSpace M x hx.1) := by
  intro N n U V M hV hSM hM hconn hne
  have GCut : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
      [NormedSpace ℝ Y] (k : ℕ∞) (χ : X → ℝ) (g : X → Y) (O : Set X), IsOpen O →
      ContDiff ℝ k χ → ContDiffOn ℝ k g O → tsupport χ ⊆ O → ContDiff ℝ k (fun x ↦ χ x • g x) := by
    intro X Y _ _ _ _ k χ g O hO hχ hg hs
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ O
    · exact hχ.contDiffAt.smul (hg.contDiffAt (hO.mem_nhds hx))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : Y)) ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h ↦ hx (hs h)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have GI : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (M W : Set F) (D : Set E) (φ : E → F) (hφ : Submanifold.IsLocalParametrization 2 M D W φ)
      (a : E) (ha : a ∈ D),
      ∃ (ψ : F → E) (T₀ : Set F), IsOpen T₀ ∧ φ a ∈ T₀ ∧ ContDiffOn ℝ 2 ψ T₀ ∧ MapsTo ψ T₀ D ∧
        ∀ y ∈ M ∩ T₀, φ (ψ y) = y := by
    intro E F _ _ _ _ _ _ M W D φ hφ a ha
    obtain ⟨hDo, hWo, hφc, hφi, hφim, hφp, hφd⟩ := hφ
    obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ φ a := ⟨_, rfl⟩
    obtain ⟨P', hP'⟩ := (L : E →ₗ[ℝ] F).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hL ▸ hφd a ha))
    obtain ⟨P, hPL⟩ : ∃ P : F →L[ℝ] E, ∀ x, P (L x) = x :=
      ⟨LinearMap.toContinuousLinearMap P', fun x ↦ LinearMap.congr_fun hP' x⟩
    have hφa : ContDiffAt ℝ 2 φ a := hφc.contDiffAt (hDo.mem_nhds ha)
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : F → F, Φ = fun z ↦ φ (a + P z) + (z - L (P z)) := ⟨_, rfl⟩
    have hA : HasFDerivAt (fun z : F ↦ a + P z) P 0 := (P.hasFDerivAt).const_add a
    have hφa' : ContDiffAt ℝ 2 φ (a + P 0) := by rw [map_zero, add_zero]; exact hφa
    have hΦc : ContDiffAt ℝ 2 Φ 0 := by
      rw [hΦ]
      exact (hφa'.comp (0 : F) (contDiffAt_const.add P.contDiff.contDiffAt)).add
        (contDiffAt_id.sub (L.contDiff.comp P.contDiff).contDiffAt)
    have hΦd : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F) 0 := by
      have h1 : HasFDerivAt (fun z : F ↦ φ (a + P z)) (L.comp P) 0 := by
        have : HasFDerivAt φ L (a + P 0) := by
          rw [map_zero, add_zero, hL]; exact (hφa.differentiableAt (by norm_num)).hasFDerivAt
        exact this.comp (0 : F) hA
      rw [hΦ]
      refine (h1.add ((hasFDerivAt_id (0 : F)).sub (L.comp P).hasFDerivAt)).congr_fderiv ?_
      ext z
      simp
    have hstrict := hΦc.hasStrictFDerivAt' hΦd (by norm_num)
    set e := hstrict.toOpenPartialHomeomorph Φ with he
    have h0s : (0 : F) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hΦ0 : Φ 0 = φ a := by rw [hΦ]; simp
    have hφat : φ a ∈ e.target := hΦ0 ▸ hstrict.image_mem_toOpenPartialHomeomorph_target
    have hsymm : e.symm (φ a) = 0 := by rw [← hΦ0]; exact e.left_inv h0s
    have hΨ : ContDiffAt ℝ 2 e.symm (φ a) := by
      refine e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ F) hφat ?_ ?_
      · rw [hsymm]; exact hΦd
      · rw [hsymm]; exact hΦc
    obtain ⟨O₁, hO₁, hO₁o, hφaO₁⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (hΨ.eventually (by norm_num)) (e.open_target.mem_nhds hφat))
    obtain ⟨ψ, hψ⟩ : ∃ ψ : F → E, ψ = fun y ↦ a + P (e.symm y) := ⟨_, rfl⟩
    have hψc : ContDiffOn ℝ 2 ψ O₁ := by
      rw [hψ]
      exact fun y hy ↦ (contDiffAt_const.add (P.contDiff.contDiffAt.comp y
        (show ContDiffAt ℝ 2 e.symm y from (hO₁ hy).1))).contDiffWithinAt
    obtain ⟨r, hr, hrD⟩ : ∃ r > 0, ball a r ⊆ D ∩ (fun w ↦ L (w - a)) ⁻¹' e.source := by
      refine Metric.isOpen_iff.mp (hDo.inter (e.open_source.preimage
        (L.continuous.comp (continuous_id.sub continuous_const)))) a ⟨ha, ?_⟩
      change L (a - a) ∈ e.source
      rw [sub_self, map_zero]; exact h0s
    have hψφ : ∀ w ∈ ball a r, ψ (φ w) = w := by
      intro w hw
      have hsrc := (hrD hw).2
      have hΦw : Φ (L (w - a)) = φ w := by
        rw [hΦ]; simp only [hPL, add_sub_cancel, sub_self, add_zero]
      rw [hψ, ← hΦw]
      change a + P (e.symm (e (L (w - a)))) = w
      rw [e.left_inv hsrc, hPL, add_sub_cancel]
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hWo (φ a) (hφim ▸ mem_image_of_mem φ ha).1
    have hK : IsCompact ((D ∩ φ ⁻¹' closedBall (φ a) (ρ / 2)) \ ball a r) :=
      (hφp _ (isCompact_closedBall _ _) ((closedBall_subset_ball (half_lt_self hρ)).trans hρW)).diff
        isOpen_ball
    have hKφ : φ a ∉ φ '' ((D ∩ φ ⁻¹' closedBall (φ a) (ρ / 2)) \ ball a r) := by
      rintro ⟨w, ⟨⟨hwD, _⟩, hwB⟩, hw⟩
      exact hwB (hφi hwD ha hw ▸ mem_ball_self hr)
    have hKc : IsClosed (φ '' ((D ∩ φ ⁻¹' closedBall (φ a) (ρ / 2)) \ ball a r)) :=
      (hK.image_of_continuousOn (hφc.continuousOn.mono fun w hw ↦ hw.1.1)).isClosed
    set O₂ := ball (φ a) (ρ / 2) \ φ '' ((D ∩ φ ⁻¹' closedBall (φ a) (ρ / 2)) \ ball a r)
    have hO₂ : IsOpen O₂ := isOpen_ball.sdiff hKc
    have hMO₂ : ∀ y ∈ M ∩ O₂, ∃ w ∈ ball a r, φ w = y := by
      rintro y ⟨hyM, hyB, hyK⟩
      have hyW : y ∈ W := hρW (ball_subset_ball (half_le_self hρ.le) hyB)
      obtain ⟨w, hwD, rfl⟩ : y ∈ φ '' D := hφim ▸ ⟨hyW, hyM⟩
      refine ⟨w, ?_, rfl⟩
      by_contra hwB
      exact hyK ⟨w, ⟨⟨hwD, ball_subset_closedBall hyB⟩, hwB⟩, rfl⟩
    refine ⟨ψ, O₁ ∩ O₂ ∩ ψ ⁻¹' ball a r, ?_, ⟨⟨hφaO₁, mem_ball_self (half_pos hρ), hKφ⟩,
      by rw [mem_preimage, hψφ a (mem_ball_self hr)]; exact mem_ball_self hr⟩,
      hψc.mono fun y hy ↦ hy.1.1, fun y hy ↦ (hrD hy.2).1, ?_⟩
    · exact (hψc.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hO₁o.inter hO₂)
        isOpen_ball
    · rintro y ⟨hyM, ⟨_, hyO₂⟩, _⟩
      obtain ⟨w, hw, rfl⟩ := hMO₂ y ⟨hyM, hyO₂⟩
      rw [hψφ w hw]
  have GNg : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (NJ : (E →L[ℝ] F) → ℝ) (hNJ : ∀ T, NJ T = (T : E →ₗ[ℝ] F).normDet),
      Continuous NJ ∧ ∀ T : E →L[ℝ] F, Function.Injective T → ContDiffAt ℝ 1 NJ T := by
    intro E F _ _ _ _ _ _ NJ hNJ
    set b := stdOrthonormalBasis ℝ E
    have hN : NJ = fun S ↦ Real.sqrt (Matrix.gram ℝ (fun i ↦ S (b i))).det := by
      funext S
      have h := LinearMap.normDet_sq_eq_det_gram (S : E →ₗ[ℝ] F) b
      rw [RCLike.ofReal_real_eq_id, id] at h
      simp only [ContinuousLinearMap.coe_coe] at h
      rw [hNJ, ← h, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
    have hg : ∀ i j, ContDiff ℝ 1 (fun S : E →L[ℝ] F ↦ inner ℝ (S (b i)) (S (b j))) :=
      fun i j ↦ (ContinuousLinearMap.apply ℝ F (b i)).contDiff.inner ℝ
        (ContinuousLinearMap.apply ℝ F (b j)).contDiff
    have hd : ContDiff ℝ 1 (fun S : E →L[ℝ] F ↦ (Matrix.gram ℝ (fun i ↦ S (b i))).det) := by
      simp only [Matrix.det_apply, Matrix.gram_apply]
      fun_prop
    refine ⟨hN ▸ Real.continuous_sqrt.comp hd.continuous, fun T hT ↦ ?_⟩
    rw [hN]
    refine hd.contDiffAt.sqrt fun h0 ↦ ?_
    have h1 : NJ T = 0 := by rw [hN]; change Real.sqrt _ = 0; rw [h0, Real.sqrt_zero]
    rw [hNJ] at h1
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h1) (LinearMap.ker_eq_bot.mpr hT)
  have G4wg : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
      (ϑ : Measure E) [IsFiniteMeasure ϑ] (J : E → ℝ) (a : E) (R m : ℝ) (hR : 0 < R) (hm : 0 < m)
      (hJ : Measurable J) (hJm : ∀ᵐ u ∂ϑ, m ≤ J u)
      (h : ∀ ζ : E → ℝ, ContDiff ℝ 1 ζ → tsupport ζ ⊆ ball a R → ∀ v,
        ∫ u, (1 / J u) * fderiv ℝ ζ u v ∂ϑ = 0),
      ∃ c : ℝ, ϑ.restrict (ball a (R / 2 / 2 / 2)) = ENNReal.ofReal c •
        (vol.restrict (ball a (R / 2 / 2 / 2))).withDensity (fun u ↦ ENNReal.ofReal (J u)) := by
    intro E _ _ _ _ _ vol _ ϑ _ J a R m hR hm hJ hJm h
    have P4 : ∀ (ν : Measure E) [IsFiniteMeasure ν],
        (∀ ζ : E → ℝ, ContDiff ℝ 1 ζ → tsupport ζ ⊆ ball a R → ∀ v, ∫ u, fderiv ℝ ζ u v ∂ν = 0) →
        ∃ c : ℝ, ν.restrict (ball a (R / 2 / 2 / 2)) = ENNReal.ofReal c •
            vol.restrict (ball a (R / 2 / 2 / 2)) := by
      intro ν _ h
      have h2 : 0 < R / 2 := half_pos hR
      have h4 : 0 < R / 2 / 2 := half_pos h2
      have h8 : 0 < R / 2 / 2 / 2 := half_pos h4
      have hA : ∀ ζ : E → ℝ, ContDiff ℝ 1 ζ → tsupport ζ ⊆ ball a (R / 2) →
          ∀ h₀ ∈ ball (0 : E) (R / 2), ∫ y, ζ (y - h₀) ∂ν = ∫ y, ζ y ∂ν := by
        intro ζ hζ hs
        have hc : HasCompactSupport ζ :=
          (isCompact_closedBall a (R / 2)).of_isClosed_subset (isClosed_tsupport ζ)
            (hs.trans ball_subset_closedBall)
        have hζ' := hζ.continuous_fderiv one_ne_zero
        obtain ⟨C, hC⟩ := hζ'.bounded_above_of_compact_support (hc.fderiv ℝ)
        have hD : ∀ y h : E, HasFDerivAt (fun h ↦ ζ (y - h)) (-fderiv ℝ ζ (y - h)) h := by
          intro y h
          exact ((hζ.differentiable one_ne_zero (y - h)).hasFDerivAt.comp h
            ((hasFDerivAt_id h).const_sub y)).congr_fderiv
                (by rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id])
        have hF : ∀ h₀ : E, HasFDerivAt (fun h ↦ ∫ y, ζ (y - h) ∂ν)
            (∫ y, -fderiv ℝ ζ (y - h₀) ∂ν) h₀ := fun h₀ ↦
          hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun h y ↦ ζ (y - h))
            (F' := fun h y ↦ -fderiv ℝ ζ (y - h)) (bound := fun _ ↦ C) Filter.univ_mem
            (Eventually.of_forall fun h ↦
              (hζ.continuous.comp (continuous_sub_right h)).aestronglyMeasurable)
            ((hζ.continuous.comp (continuous_sub_right h₀)).integrable_of_hasCompactSupport
              (hc.comp_homeomorph (Homeomorph.subRight h₀)))
            ((hζ'.comp (continuous_sub_right h₀)).neg.aestronglyMeasurable)
            (Eventually.of_forall fun y h _ ↦ (norm_neg _).trans_le (hC _))
            (integrable_const C) (Eventually.of_forall fun y h _ ↦ hD y h)
        have h0 : ∀ h₀ ∈ ball (0 : E) (R / 2),
            fderiv ℝ (fun h ↦ ∫ y, ζ (y - h) ∂ν) h₀ = 0 := by
          intro h₀ hh₀
          rw [(hF h₀).fderiv]
          ext v
          rw [ContinuousLinearMap.integral_apply (φ := fun y ↦ -fderiv ℝ ζ (y - h₀))
            ((hζ'.comp (continuous_sub_right h₀)).neg.integrable_of_hasCompactSupport
              ((hc.fderiv ℝ).comp_homeomorph (Homeomorph.subRight h₀)).neg) v]
          have := h (fun y ↦ ζ (y - h₀)) (hζ.comp (contDiff_id.sub contDiff_const)) ?_ v
          · simp only [fderiv_comp_sub, neg_apply, integral_neg,
              zero_apply, neg_eq_zero] at this ⊢
            exact this
          · refine (tsupport_comp_subset_preimage _ (continuous_sub_right h₀)).trans ?_
            intro y hy
            have h1 := hs hy
            rw [mem_ball, dist_eq_norm] at h1 ⊢
            rw [mem_ball, dist_zero_right] at hh₀
            calc ‖y - a‖ = ‖(y - h₀ - a) + h₀‖ := by rw [sub_right_comm, sub_add_cancel]
              _ ≤ ‖y - h₀ - a‖ + ‖h₀‖ := norm_add_le _ _
              _ < R / 2 + R / 2 := add_lt_add h1 hh₀
              _ = R := add_halves R
        intro h₀ hh₀
        have := isOpen_ball.is_const_of_fderiv_eq_zero
          (convex_ball (0 : E) (R / 2)).isPreconnected
          (fun h _ ↦ (hF h).differentiableAt.differentiableWithinAt) h0 hh₀
          (mem_ball_self (half_pos hR))
        simpa only [sub_zero] using this
      have hI : ∀ f : E × E → ℝ, Continuous f → ∀ K : Set (E),
          IsCompact K → (∀ p, p.1 ∉ K → f p = 0) → (∃ C, ∀ p, ‖f p‖ ≤ C) →
          Integrable f (vol.prod ν) := by
        intro f hf K hK hfK ⟨C, hC⟩
        have hfin : (vol.prod ν) (K ×ˢ univ) ≠ ∞ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_ne_top hK.measure_lt_top.ne (measure_ne_top _ _)
        refine (integrableOn_iff_integrable_of_support_subset (s := K ×ˢ univ) ?_).mp
          (Measure.integrableOn_of_bounded hfin hf.aestronglyMeasurable
            (Eventually.of_forall fun p ↦ hC p))
        intro p hp
        by_contra hpK
        exact hp (hfK p fun h1 ↦ hpK ⟨h1, mem_univ _⟩)
      let ρb : ContDiffBump (0 : E) := ⟨R / 2 / 2 / 2, R / 2 / 2, h8, half_lt_self h4⟩
      obtain ⟨ρ, hρdef⟩ : ∃ ρ : E → ℝ, ρ = ρb := ⟨_, rfl⟩
      have hρc : ContDiff ℝ 1 ρ := hρdef ▸ ρb.contDiff
      have hρs : tsupport ρ = closedBall 0 (R / 2 / 2) := hρdef ▸ ρb.tsupport_eq
      have hρ0 : ∀ x, 0 ≤ ρ x := fun x ↦ by rw [hρdef]; exact ρb.nonneg
      have hρcs : HasCompactSupport ρ := by
        rw [HasCompactSupport, hρs]; exact isCompact_closedBall _ _
      obtain ⟨Cρ, hCρ⟩ := hρc.continuous.bounded_above_of_compact_support hρcs
      set m := ∫ x, ρ x ∂vol with hm
      have hm0 : 0 < m := by
        rw [hm, integral_pos_iff_support_of_nonneg hρ0
          (hρc.continuous.integrable_of_hasCompactSupport hρcs), hρdef, ρb.support_eq]
        exact measure_ball_pos _ _ h4
      set c₀ := (∫ y, ρ (y - a) ∂ν) / m with hc₀
      have hρa : ∀ x ∈ ball a (R / 2 / 2), ∫ y, ρ (y - x) ∂ν = ∫ y, ρ (y - a) ∂ν := by
        intro x hx
        have hx' : x - a ∈ ball (0 : E) (R / 2) := by
          rw [mem_ball, dist_zero_right, ← dist_eq_norm]
          exact (mem_ball.mp hx).trans (half_lt_self h2)
        have := hA (fun y ↦ ρ (y - a)) (hρc.comp (contDiff_id.sub contDiff_const)) ?_ (x - a) hx'
        · simpa only [sub_sub, sub_add_cancel] using this
        · refine (tsupport_comp_subset_preimage _ (continuous_sub_right a)).trans ?_
          intro y hy
          rw [mem_preimage, hρs, mem_closedBall, dist_zero_right] at hy
          rw [mem_ball, dist_eq_norm]
          exact hy.trans_lt (half_lt_self h2)
      have hB : ∀ ζ : E → ℝ, ContDiff ℝ 1 ζ → tsupport ζ ⊆ ball a (R / 2 / 2) →
          ∫ y, ζ y ∂ν = c₀ * ∫ x, ζ x ∂vol := by
        intro ζ hζ hs
        have hc : HasCompactSupport ζ :=
          (isCompact_closedBall a (R / 2 / 2)).of_isClosed_subset (isClosed_tsupport ζ)
            (hs.trans ball_subset_closedBall)
        obtain ⟨Cζ, hCζ⟩ := hζ.continuous.bounded_above_of_compact_support hc
        have hs2 : tsupport ζ ⊆ ball a (R / 2) := hs.trans (ball_subset_ball (half_le_self h2.le))
        have hbd : ∀ (u w : E), ‖ρ u * ζ w‖ ≤ Cρ * Cζ := fun u w ↦ by
          rw [norm_mul]
          exact mul_le_mul (hCρ u) (hCζ w) (norm_nonneg _) ((norm_nonneg _).trans (hCρ u))
        have i1 : Integrable (fun p : E × E ↦ ρ p.1 * ζ (p.2 - p.1))
            (vol.prod ν) :=
          hI _ ((hρc.continuous.comp continuous_fst).mul
            (hζ.continuous.comp (continuous_snd.sub continuous_fst))) _ hρcs.isCompact
            (fun p hp ↦ by rw [image_eq_zero_of_notMem_tsupport hp, zero_mul])
            ⟨_, fun p ↦ hbd _ _⟩
        have i2 : Integrable (fun p : E × E ↦ ρ (p.2 - p.1) * ζ p.1)
            (vol.prod ν) :=
          hI _ ((hρc.continuous.comp (continuous_snd.sub continuous_fst)).mul
            (hζ.continuous.comp continuous_fst)) _ hc.isCompact
            (fun p hp ↦ by rw [image_eq_zero_of_notMem_tsupport hp, mul_zero])
            ⟨_, fun p ↦ hbd _ _⟩
        rw [hc₀, div_mul_eq_mul_div, eq_div_iff hm0.ne']
        calc (∫ y, ζ y ∂ν) * m = ∫ h, ρ h * ∫ y, ζ y ∂ν ∂vol := by rw [integral_mul_const, mul_comm]
          _ = ∫ h, ρ h * ∫ y, ζ (y - h) ∂ν ∂vol := by
              refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
              by_cases hh : ρ h = 0
              · simp only [hh, zero_mul]
              · have hh' : h ∈ ball (0 : E) (R / 2) := by
                  have := subset_tsupport ρ hh
                  rw [hρs] at this
                  exact closedBall_subset_ball (half_lt_self h2) this
                simp only
                rw [hA ζ hζ hs2 h hh']
          _ = ∫ y, ∫ h, ρ h * ζ (y - h) ∂vol ∂ν := by
              simp_rw [← integral_const_mul]
              exact integral_integral_swap i1
          _ = ∫ y, ∫ x, ρ (y - x) * ζ x ∂vol ∂ν := by
              refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
              have := integral_sub_left_eq_self (fun h ↦ ρ h * ζ (y - h)) (vol : Measure (E)) y
              simpa only [sub_sub_cancel] using this.symm
          _ = ∫ x, ∫ y, ρ (y - x) * ζ x ∂ν ∂vol := integral_integral_swap
              (f := fun y x ↦ ρ (y - x) * ζ x) i2.swap
          _ = ∫ x, (∫ y, ρ (y - a) ∂ν) * ζ x ∂vol := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              simp only
              rw [integral_mul_const]
              by_cases hx : ζ x = 0
              · rw [hx, mul_zero, mul_zero]
              · rw [hρa x (hs (subset_tsupport _ hx))]
          _ = (∫ y, ρ (y - a) ∂ν) * ∫ x, ζ x ∂vol := integral_const_mul _ _
      have hc0 : 0 ≤ c₀ := div_nonneg (integral_nonneg fun y ↦ hρ0 _) hm0.le
      have hO : ∀ O : Set E, IsOpen O → O ⊆ ball a (R / 2 / 2 / 2) →
          ν O = ENNReal.ofReal c₀ * vol O := by
        intro O hO hOs
        obtain ⟨f, hfs, hfc, hfr⟩ := hO.exists_contDiff_support_eq (n := 1)
        have hf0 : ∀ x, 0 ≤ f x := fun x ↦ (hfr ⟨x, rfl⟩).1
        set g : ℕ → E → ℝ := fun k x ↦ Real.smoothTransition ((k : ℝ) * f x) with hgdef
        have hg : ∀ k, ContDiff ℝ 1 (g k) := fun k ↦
          Real.smoothTransition.contDiff.comp (contDiff_const.mul hfc)
        have hsupp : ∀ k, Function.support (g k) ⊆ O := by
          intro k x hx
          rw [← hfs]
          intro hfx
          exact hx (by simp only [hgdef, hfx, mul_zero, Real.smoothTransition.zero])
        have hgs : ∀ k, tsupport (g k) ⊆ ball a (R / 2 / 2) := fun k ↦
          (closure_mono ((hsupp k).trans hOs)).trans (closure_ball_subset_closedBall.trans
            (closedBall_subset_ball (half_lt_self h4)))
        have hlim : ∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 (O.indicator 1 x)) := by
          intro x
          by_cases hx : x ∈ O
          · have hfx : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm (by rw [← hfs] at hx; exact hx))
            rw [indicator_of_mem hx, Pi.one_apply]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hfx).eventually_ge_atTop 1]
              with k hk
            exact (Real.smoothTransition.one_of_one_le hk).symm
          · have hfx : f x = 0 := by
              by_contra h'
              exact hx (hfs ▸ h')
            rw [indicator_of_notMem hx]
            refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
            simp only [hgdef, hfx, mul_zero, Real.smoothTransition.zero]
        have hb : ∀ k x, ‖g k x‖ ≤ 1 := fun k x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        have h1 : Tendsto (fun k ↦ ∫ x, g k x ∂ν) atTop (𝓝 (ν.real O)) := by
          rw [← integral_indicator_one hO.measurableSet]
          exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
            (fun k ↦ (hg k).continuous.aestronglyMeasurable) (integrable_const 1)
            (fun k ↦ Eventually.of_forall (hb k)) (Eventually.of_forall hlim)
        have h2 : Tendsto (fun k ↦ ∫ x, g k x ∂vol) atTop (𝓝 (vol.real O)) := by
          rw [← integral_indicator_one hO.measurableSet]
          refine tendsto_integral_of_dominated_convergence ((ball a (R / 2 / 2)).indicator 1)
            (fun k ↦ (hg k).continuous.aestronglyMeasurable)
            ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
            (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall hlim)
          by_cases hx : x ∈ ball a (R / 2 / 2)
          · rw [indicator_of_mem hx]; exact hb k x
          · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs k h),
              norm_zero]
        have h3 : ν.real O = c₀ * vol.real O := tendsto_nhds_unique h1
          ((h2.const_mul c₀).congr fun k ↦ (hB _ (hg k) (hgs k)).symm)
        have hvO : vol O ≠ ∞ := ((measure_mono (hOs.trans ball_subset_closedBall)).trans_lt
          (isCompact_closedBall a _).measure_lt_top).ne
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν O), ← measureReal_def, h3,
          ENNReal.ofReal_mul hc0, measureReal_def, ENNReal.ofReal_toReal hvO]
      refine ⟨c₀, ext_of_generate_finite {s | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
        (fun s hs ↦ ?_) ?_⟩
      · rw [Measure.restrict_apply (IsOpen.measurableSet hs), Measure.smul_apply,
          Measure.restrict_apply (IsOpen.measurableSet hs), smul_eq_mul]
        exact hO _ ((IsOpen.inter hs isOpen_ball)) inter_subset_right
      · rw [Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ,
          smul_eq_mul]
        exact hO _ isOpen_ball subset_rfl
    have hJ' : Measurable fun u ↦ ENNReal.ofReal (1 / J u) :=
        (measurable_const.div hJ).ennreal_ofReal
    have hν : IsFiniteMeasure (ϑ.withDensity fun u ↦ ENNReal.ofReal (1 / J u)) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (1 / m)) ?_).trans_lt ?_
      · filter_upwards [hJm] with u hu
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hm hu)
      · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    obtain ⟨c, hc⟩ := P4 _ fun ζ hζ hs v ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hJ' (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top)]
      refine (integral_congr_ae ?_).trans (h ζ hζ hs v)
      filter_upwards [hJm] with u hu
      rw [ENNReal.toReal_ofReal (one_div_nonneg.mpr (hm.le.trans hu)), smul_eq_mul]
    refine ⟨c, ?_⟩
    have hϑ : ϑ = (ϑ.withDensity fun u ↦ ENNReal.ofReal (1 / J u)).withDensity
        fun u ↦ ENNReal.ofReal (J u) := by
      rw [← withDensity_mul _ hJ' hJ.ennreal_ofReal]
      conv_lhs => rw [← withDensity_one (μ := ϑ)]
      refine withDensity_congr_ae ?_
      filter_upwards [hJm] with u hu
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (one_div_nonneg.mpr (hm.le.trans hu)),
        one_div_mul_cancel (hm.trans_le hu).ne', ENNReal.ofReal_one, Pi.one_apply]
    rw [hϑ, restrict_withDensity measurableSet_ball, hc, withDensity_smul_measure]
  have G5g : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (φ : E → F) (ψ : F → E) (b : E) (r : ℝ) (K : NNReal)
      (hφ : ∀ u ∈ ball b r, ContDiffAt ℝ 1 φ u)
      (hinj : ∀ u ∈ ball b r, Function.Injective (fderiv ℝ φ u))
      (hψφ : ∀ u ∈ ball b r, ψ (φ u) = u) (hK : LipschitzOnWith K φ (ball b r))
      (hm : MeasurableSet (φ '' ball b r)) (hψ : ContinuousOn ψ (φ '' ball b r)),
      ((μHE[Module.finrank ℝ E] : Measure F).restrict (φ '' ball b r)).map ψ =
        ((μHE[Module.finrank ℝ E] : Measure E).restrict (ball b r)).withDensity
          (fun u ↦ ENNReal.ofReal (fderiv ℝ φ u : E →ₗ[ℝ] F).normDet) := by
    intro E F _ _ _ _ _ _ _ _ _ _ φ ψ b r K hφ hinj hψφ hK hm hψ
    set d := Module.finrank ℝ E
    have hψm : AEMeasurable ψ ((μHE[d] : Measure F).restrict (φ '' ball b r)) := hψ.aemeasurable hm
    obtain ⟨ν, hνdef⟩ : ∃ ν, ν = ((μHE[d] : Measure F).restrict (φ '' ball b r)).map ψ := ⟨_, rfl⟩
    rw [← hνdef]
    have himg : ∀ A : Set E, ψ ⁻¹' A ∩ φ '' ball b r = φ '' (ball b r ∩ A) := by
      intro A; ext y; constructor
      · rintro ⟨hyA, u, hu, rfl⟩
        exact ⟨u, ⟨hu, by rwa [mem_preimage, hψφ u hu] at hyA⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huA⟩, rfl⟩
        exact ⟨by rwa [mem_preimage, hψφ u hu], u, hu, rfl⟩
    have hν : ∀ A, MeasurableSet A → ν A = μHE[d] (φ '' (ball b r ∩ A)) := fun A hA ↦ by
      rw [hνdef, Measure.map_apply_of_aemeasurable hψm hA, Measure.restrict_apply' hm, himg]
    have hνle : ∀ A, MeasurableSet A → ν A ≤ (K : ℝ≥0∞) ^ d * μHE[d] (ball b r ∩ A) :=
      fun A hA ↦ (hν A hA).trans_le
        (LipschitzOnWith.euclideanHausdorffMeasure_image_le d (hK.mono inter_subset_left))
    have : IsFiniteMeasure ν := ⟨(hνle univ MeasurableSet.univ).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
        ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top))⟩
    have hac : ν ≪ μHE[d] := Measure.AbsolutelyContinuous.mk fun A hA h0 ↦
      le_antisymm ((hνle A hA).trans (by rw [measure_mono_null inter_subset_right h0, mul_zero]))
        bot_le
    have hνB : ν (ball b r)ᶜ = 0 := by
      rw [hν _ measurableSet_ball.compl, inter_compl_self, image_empty, measure_empty]
    have hpt : ∀ u ∈ ball b r, ∀ D : ℝ≥0∞,
        Tendsto (fun s ↦ ν (closedBall u s) / μHE[d] (closedBall u s)) (𝓝[>] 0) (𝓝 D) →
        D = ENNReal.ofReal (fderiv ℝ φ u : E →ₗ[ℝ] F).normDet := by
      intro u hu D hD
      obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ φ u := ⟨_, rfl⟩
      rw [← hL]
      have hker : LinearMap.ker (L : E →ₗ[ℝ] F) = ⊥ := LinearMap.ker_eq_bot.mpr (hL ▸ hinj u hu)
      obtain ⟨P', hP'⟩ := (L : E →ₗ[ℝ] F).exists_leftInverse_of_injective hker
      have hPL : ∀ x, P' (L x) = x := fun x ↦ LinearMap.congr_fun hP' x
      obtain ⟨κ, -, hκ⟩ := (L : E →ₗ[ℝ] F).exists_antilipschitzWith hker
      have hxy : ∀ x y : E, ‖x - y‖ ≤ κ * ‖L x - L y‖ := fun x y ↦ by
        have h := hκ.le_mul_dist x y
        rwa [dist_eq_norm, dist_eq_norm] at h
      set J := (L : E →ₗ[ℝ] F).normDet with hJ
      have hJ0 : 0 ≤ J := LinearMap.normDet_nonneg _
      have hstrict : HasStrictFDerivAt φ L u := hL ▸ (hφ u hu).hasStrictFDerivAt one_ne_zero
      have hlin : ∀ t, μHE[d] ((L : E →ₗ[ℝ] F) '' closedBall u t) =
          ENNReal.ofReal J * μHE[d] (closedBall u t) :=
        fun t ↦ (L : E →ₗ[ℝ] F).euclideanHausdorffMeasure_image _
      have hκ1 : (0 : ℝ) < κ + 1 := add_pos_of_nonneg_of_pos κ.2 one_pos
      have key : ∀ δ : ℝ, 0 < δ → δ < 1 →
          D ≤ ENNReal.ofReal ((1 + δ) ^ d * J) ∧ ENNReal.ofReal ((1 - δ) ^ d * J) ≤ D := by
        intro δ hδ hδ1
        have h1δ : 0 < 1 + δ := add_pos one_pos hδ
        have h1δ' : 0 < 1 - δ := sub_pos.mpr hδ1
        obtain ⟨c, hc⟩ : ∃ c : NNReal, c = Real.toNNReal (δ / (κ + 1)) := ⟨_, rfl⟩
        have hc0 : 0 < c := hc ▸ Real.toNNReal_pos.mpr (div_pos hδ hκ1)
        have hcκ : (c : ℝ) * κ ≤ δ := by
          rw [hc, Real.coe_toNNReal _ (div_nonneg hδ.le hκ1.le), div_mul_eq_mul_div,
            div_le_iff₀ hκ1]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
        obtain ⟨s, hs, hA⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hc0)
        have hA' : ∀ x ∈ s, ∀ y ∈ s, ‖φ x - φ y - (L x - L y)‖ ≤ δ * ‖L x - L y‖ := by
          intro x hx y hy
          calc ‖φ x - φ y - (L x - L y)‖ = ‖φ x - φ y - L (x - y)‖ := by rw [map_sub]
            _ ≤ c * ‖x - y‖ := hA x hx y hy
            _ ≤ c * (κ * ‖L x - L y‖) := mul_le_mul_of_nonneg_left (hxy x y) c.2
            _ ≤ δ * ‖L x - L y‖ := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcκ (norm_nonneg _)
        obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (isOpen_ball.mem_nhds hu))
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ closedBall u t ⊆ s ∩ ball b r := by
          filter_upwards [Ioo_mem_nhdsGT hε] with t ht
          exact ⟨ht.1, (closedBall_subset_ball ht.2).trans hεs⟩
        have hνt : ∀ t, closedBall u t ⊆ s ∩ ball b r →
            ν (closedBall u t) = μHE[d] (φ '' closedBall u t) := fun t ht ↦ by
          rw [hν _ measurableSet_closedBall, inter_eq_right.mpr (ht.trans inter_subset_right)]
        constructor
        · refine le_of_tendsto hD ?_
          filter_upwards [hev] with t ht
          refine ENNReal.div_le_of_le_mul ?_
          rw [hνt t ht.2]
          have himg' : φ '' closedBall u t = (fun p ↦ φ (P' p)) ''
              ((L : E →ₗ[ℝ] F) '' closedBall u t) := by
            rw [image_image]
            exact image_congr fun x _ ↦ by rw [ContinuousLinearMap.coe_coe, hPL]
          rw [himg']
          refine (LipschitzOnWith.euclideanHausdorffMeasure_image_le
            (K := Real.toNNReal (1 + δ)) d ?_).trans ?_
          · refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
            obtain ⟨x, hx, rfl⟩ := hp
            obtain ⟨y, hy, rfl⟩ := hq
            rw [ContinuousLinearMap.coe_coe, hPL, hPL, dist_eq_norm, dist_eq_norm,
              Real.coe_toNNReal _ h1δ.le]
            have h1 := hA' x (ht.2 hx).1 y (ht.2 hy).1
            calc ‖φ x - φ y‖ = ‖(φ x - φ y - (L x - L y)) + (L x - L y)‖ := by rw [sub_add_cancel]
              _ ≤ ‖φ x - φ y - (L x - L y)‖ + ‖L x - L y‖ := norm_add_le _ _
              _ ≤ δ * ‖L x - L y‖ + ‖L x - L y‖ := add_le_add h1 le_rfl
              _ = (1 + δ) * ‖L x - L y‖ := by rw [add_comm, one_add_mul]
          · rw [hlin, ← mul_assoc, ENNReal.ofReal_mul (pow_pos h1δ d).le,
              ENNReal.ofReal_pow h1δ.le]
            rfl
        · refine ge_of_tendsto hD ?_
          filter_upwards [hev] with t ht
          rw [ENNReal.le_div_iff_mul_le (Or.inl (measure_closedBall_pos _ u ht.1).ne')
            (Or.inl measure_closedBall_lt_top.ne), hνt t ht.2]
          have himg' : (L : E →ₗ[ℝ] F) '' closedBall u t = (fun p ↦ L (ψ p)) ''
              (φ '' closedBall u t) := by
            rw [image_image]
            exact image_congr fun x hx ↦ by rw [hψφ x (ht.2 hx).2]; rfl
          have hle : μHE[d] ((L : E →ₗ[ℝ] F) '' closedBall u t) ≤
              (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ d * μHE[d] (φ '' closedBall u t) := by
            rw [himg']
            refine LipschitzOnWith.euclideanHausdorffMeasure_image_le d
              (LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_)
            obtain ⟨x, hx, rfl⟩ := hp
            obtain ⟨y, hy, rfl⟩ := hq
            rw [hψφ x (ht.2 hx).2, hψφ y (ht.2 hy).2, dist_eq_norm, dist_eq_norm,
              Real.coe_toNNReal _ (inv_nonneg.mpr h1δ'.le), ← div_eq_inv_mul, le_div_iff₀ h1δ',
              mul_sub, mul_one, sub_le_iff_le_add]
            have h1 := hA' x (ht.2 hx).1 y (ht.2 hy).1
            have h2 : ‖L x - L y‖ ≤ ‖φ x - φ y‖ + ‖φ x - φ y - (L x - L y)‖ := by
              calc ‖L x - L y‖ = ‖(φ x - φ y) - (φ x - φ y - (L x - L y))‖ := by rw [sub_sub_cancel]
                _ ≤ _ := norm_sub_le _ _
            exact h2.trans (add_le_add le_rfl (h1.trans_eq (mul_comm _ _)))
          rw [hlin] at hle
          calc ENNReal.ofReal ((1 - δ) ^ d * J) * μHE[d] (closedBall u t)
              = ENNReal.ofReal ((1 - δ) ^ d) * (ENNReal.ofReal J * μHE[d] (closedBall u t)) := by
                rw [ENNReal.ofReal_mul (pow_pos h1δ' d).le, mul_assoc]
            _ ≤ ENNReal.ofReal ((1 - δ) ^ d) *
                ((Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ d * μHE[d] (φ '' closedBall u t)) :=
                mul_le_mul' le_rfl hle
            _ = μHE[d] (φ '' closedBall u t) := by
                rw [← mul_assoc, show (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) =
                    ENNReal.ofReal (1 - δ)⁻¹ from rfl,
                  ← ENNReal.ofReal_pow (inv_nonneg.mpr h1δ'.le), ← ENNReal.ofReal_mul
                  (pow_pos h1δ' d).le, ← mul_pow, mul_inv_cancel₀ h1δ'.ne', one_pow,
                  ENNReal.ofReal_one, one_mul]
      apply le_antisymm
      · have ht : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((1 + δ) ^ d * J)) (𝓝[>] 0)
            (𝓝 (ENNReal.ofReal J)) := by
          have h : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ d * J) (𝓝 0) (𝓝 ((1 + 0) ^ d * J)) :=
            ((tendsto_const_nhds.add tendsto_id).pow d).mul tendsto_const_nhds
          rw [add_zero, one_pow, one_mul] at h
          exact ENNReal.tendsto_ofReal (h.mono_left nhdsWithin_le_nhds)
        refine ge_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        exact (key δ hδ.1 hδ.2).1
      · have ht : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((1 - δ) ^ d * J)) (𝓝[>] 0)
            (𝓝 (ENNReal.ofReal J)) := by
          have h : Tendsto (fun δ : ℝ ↦ (1 - δ) ^ d * J) (𝓝 0) (𝓝 ((1 - 0) ^ d * J)) :=
            ((tendsto_const_nhds.sub tendsto_id).pow d).mul tendsto_const_nhds
          rw [sub_zero, one_pow, one_mul] at h
          exact ENNReal.tendsto_ofReal (h.mono_left nhdsWithin_le_nhds)
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        exact (key δ hδ.1 hδ.2).2
    have hae : ∀ᵐ u ∂((μHE[d] : Measure E).restrict (ball b r)),
        ν.rnDeriv μHE[d] u = ENNReal.ofReal (fderiv ℝ φ u : E →ₗ[ℝ] F).normDet := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν (μHE[d] : Measure E)] with u hu hub
      exact hpt u hub _ hu
    calc ν = ν.restrict (ball b r) :=
          (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hνB)).symm
      _ = ((μHE[d] : Measure E).withDensity (ν.rnDeriv μHE[d])).restrict (ball b r) := by
          rw [Measure.withDensity_rnDeriv_eq ν _ hac]
      _ = ((μHE[d] : Measure E).restrict (ball b r)).withDensity (ν.rnDeriv μHE[d]) :=
          restrict_withDensity measurableSet_ball _
      _ = _ := withDensity_congr_ae hae
  have GPx : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (NJ : (E →L[ℝ] F) → ℝ) (φ : E → F) (ζ : E → ℝ) (u v : E) (Y : E → E)
      (hφ : ContDiffAt ℝ 2 φ u) (hN : DifferentiableAt ℝ NJ (fderiv ℝ φ u))
      (hN0 : NJ (fderiv ℝ φ u) ≠ 0) (hζ : DifferentiableAt ℝ ζ u)
      (hY : ∀ w, Y w = (ζ w / NJ (fderiv ℝ φ w)) • v),
      ∃ ℓ : E →L[ℝ] ℝ,
        HasDerivAt (fun t : ℝ ↦ NJ (fderiv ℝ φ u + t • fderiv ℝ (fun w ↦ fderiv ℝ φ w (Y w)) u))
          (fderiv ℝ ζ u v - NJ (fderiv ℝ φ u) * ℓ v +
            fderiv ℝ NJ (fderiv ℝ φ u) (ℓ.smulRight (fderiv ℝ φ u v))) 0 ∧
        HasDerivAt (fun t : ℝ ↦ NJ (fderiv ℝ φ u + t • ℓ.smulRight (fderiv ℝ φ u v)))
          (fderiv ℝ NJ (fderiv ℝ φ u) (ℓ.smulRight (fderiv ℝ φ u v))) 0 := by
    intro E F _ _ _ _ _ _ NJ φ ζ u v Y hφ hN hN0 hζ hY
    have hNd := hN.hasFDerivAt
    have hDφd := ((hφ.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt
      one_ne_zero).hasFDerivAt
    have hJd := hNd.comp u hDφd
    obtain ⟨ℓ, hgd⟩ : ∃ ℓ, HasFDerivAt (fun w ↦ ζ w / NJ (fderiv ℝ φ w)) ℓ u :=
      ⟨_, (hζ.mul (hJd.differentiableAt.inv hN0)).hasFDerivAt⟩
    refine ⟨ℓ, (hNd.hasLineDerivAt _).congr_deriv ?_, hNd.hasLineDerivAt _⟩
    have hfun : (fun w ↦ fderiv ℝ φ w (Y w)) =
        (fun w ↦ ζ w / NJ (fderiv ℝ φ w)) • fun w ↦ fderiv ℝ φ w v :=
      funext fun w ↦ by rw [hY, map_smul]; rfl
    have hsym := hφ.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le
    have hKe : fderiv ℝ (fun w ↦ fderiv ℝ φ w (Y w)) u =
        (ζ u / NJ (fderiv ℝ φ u)) • fderiv ℝ (fderiv ℝ φ) u v + ℓ.smulRight (fderiv ℝ φ u v) := by
      have hWd : HasFDerivAt (fun w ↦ fderiv ℝ φ w v)
          ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ φ) u)) u :=
        (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp u hDφd
      rw [hfun, (hgd.smul hWd).fderiv]
      congr 2
      ext w
      exact hsym w v
    have hev2 : ζ =ᶠ[𝓝 u] (fun w ↦ ζ w / NJ (fderiv ℝ φ w)) * (NJ ∘ fderiv ℝ φ) := by
      filter_upwards [hJd.continuousAt.eventually_ne hN0] with w hw
      exact (div_mul_cancel₀ _ hw).symm
    rw [hKe, map_add, map_smul, smul_eq_mul, hev2.fderiv_eq, (hgd.mul hJd).fderiv]
    exact congrArg (· + _) (add_sub_cancel_right (G := ℝ) _ _).symm
  obtain ⟨NJ, hNJ⟩ : ∃ NJ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ,
      ∀ T, NJ T = (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).normDet := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨hNc, GN⟩ := GNg _ _ NJ hNJ
  have hNpos : ∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N), Function.Injective T → 0 < NJ T := by
    intro T hT
    rw [hNJ]
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm (mt
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp (not_not.mpr (LinearMap.ker_eq_bot.mpr hT))))
  have hN0 : ∀ T, 0 ≤ NJ T := fun T ↦ by rw [hNJ]; exact LinearMap.normDet_nonneg _
  have G4w : ∀ (ϑ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ϑ] (J : EuclideanSpace ℝ (Fin n) → ℝ)
      (a : EuclideanSpace ℝ (Fin n)) (R m : ℝ), 0 < R → 0 < m → Measurable J → (∀ᵐ u ∂ϑ, m ≤ J u) →
      (∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ζ → tsupport ζ ⊆ ball a R → ∀ v,
        ∫ u, (1 / J u) * fderiv ℝ ζ u v ∂ϑ = 0) →
      ∃ c : ℝ, ϑ.restrict (ball a (R / 2 / 2 / 2)) = ENNReal.ofReal c •
        (volume.restrict (ball a (R / 2 / 2 / 2))).withDensity (fun u ↦ ENNReal.ofReal (J u)) := by
    intro ϑ _ J a R m hR hm hJ hJm h
    exact G4wg _ volume ϑ J a R m hR hm hJ hJm h
  have G5 : ∀ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
      (r : ℝ) (K : NNReal), (∀ u ∈ ball b r, ContDiffAt ℝ 1 φ u) →
      (∀ u ∈ ball b r, Function.Injective (fderiv ℝ φ u)) →
      (∀ u ∈ ball b r, ψ (φ u) = u) → LipschitzOnWith K φ (ball b r) →
      MeasurableSet (φ '' ball b r) → ContinuousOn ψ (φ '' ball b r) →
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (φ '' ball b r)).map ψ =
        (volume.restrict (ball b r)).withDensity (fun u ↦ ENNReal.ofReal (NJ (fderiv ℝ φ u))) := by
    intro φ ψ b r K hφ hinj hψφ hK hm hψ
    have h := G5g _ _ φ ψ b r K hφ hinj hψφ hK hm hψ
    rw [finrank_euclideanSpace_fin, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h
    rw [h]
    congr 1
    funext u
    rw [hNJ]
  have hU : IsOpen U := V.isOpen_domain
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = V.weight := ⟨_, rfl⟩
  rw [← hμ] at hM
  have hμU : μ Uᶜ = 0 := by rw [hμ, V.weight_apply hU.measurableSet.compl]; exact V.supported
  have hμM : μ (M ∩ U)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hμU μ.measure_compl_support)
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    exact hx ⟨hM ⟨h.1, h.2⟩, h.1⟩
  have hVM : ∀ᵐ z ∂V.toMeasure, z.1 ∈ M ∩ U :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [← Varifold.weight, ← hμ]; exact hμM)
  have hfst : ∀ z ∈ V.toMeasure.support, z.1 ∈ μ.support := fun z hz ↦
    Measure.support_subset_of_isClosed (μ.isClosed_support.preimage continuous_fst)
      (ae_of_ae_map measurable_fst.aemeasurable
        (by rw [← Varifold.weight, ← hμ]; exact μ.support_mem_ae)) hz
  have hTD : ∀ (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))),
      Varifold.tangentialDivergence X x S = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (S.starProjection.toLinearMap.comp
          (fderiv ℝ X x : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))) := by
    intro X x S
    rw [tangentialDivergence]
    exact (LinearMap.trace_comp_comm' (fderiv ℝ X x).toLinearMap
      S.starProjection.toLinearMap).symm
  have hP1 : ∀ z ∈ V.toMeasure.support, z.1 ∈ U → ∀ (D : Set (EuclideanSpace ℝ (Fin n))) (W : Set (EuclideanSpace ℝ (Fin N)))
      (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), Submanifold.IsLocalParametrization 2 M D W φ →
      ∀ a ∈ D, φ a = z.1 →
        z.2.toSubmodule = LinearMap.range (fderiv ℝ φ a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
    intro z hz hzU D W φ hφ a ha hφa
    obtain ⟨ψ, T₀, hT₀o, hφaT₀, hψc, hψD, hψM⟩ := GI _ _ M W D φ hφ a ha
    obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ φ a := ⟨_, rfl⟩
    rw [← hL]
    have hzM : z.1 ∈ M := hM ⟨hzU, hfst z hz⟩
    have hψa : ψ z.1 = a := hφ.injOn (hψD (hφa ▸ hφaT₀)) ha (by
      rw [hψM z.1 ⟨hzM, hφa ▸ hφaT₀⟩, hφa])
    have key : ∀ e ∈ (LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))ᗮ,
        z.2.starProjection e = 0 := by
      intro e he
      obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp (hT₀o.inter hU) z.1 ⟨hφa ▸ hφaT₀, hzU⟩
      let χ : ContDiffBump z.1 :=
          ⟨r / 2 / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
      have hχs : tsupport χ ⊆ T₀ ∩ U := by
        rw [χ.tsupport_eq]; exact (closedBall_subset_ball (half_lt_self hr)).trans hrT
      have hφc2 : ContDiffOn ℝ 2 φ D := hφ.contDiffOn
      have hg : ContDiffOn ℝ 2 (fun y ↦ inner ℝ e (y - φ (ψ y))) T₀ :=
        (contDiffOn_const.inner ℝ (contDiffOn_id.sub (hφc2.comp hψc hψD)))
      obtain ⟨f, hfdef⟩ : ∃ f : EuclideanSpace ℝ (Fin N) → ℝ, f = fun y ↦ χ y • inner ℝ e (y - φ (ψ y)) :=
        ⟨_, rfl⟩
      have hf : ContDiff ℝ 2 f := hfdef ▸ GCut _ _ 2 χ _ T₀ hT₀o χ.contDiff hg
        (hχs.trans inter_subset_left)
      have hfs : tsupport f ⊆ T₀ ∩ U := hfdef ▸ (tsupport_smul_subset_left _ _).trans hχs
      have hfc : HasCompactSupport f := hfdef ▸ χ.hasCompactSupport.smul_right
      have hfM : ∀ y ∈ M, f y = 0 := by
        intro y hy
        by_cases hyT : y ∈ T₀
        · rw [hfdef]; simp only [hψM y ⟨hy, hyT⟩, sub_self, inner_zero_right, smul_zero]
        · exact image_eq_zero_of_notMem_tsupport fun h ↦ hyT (hfs h).1
      obtain ⟨G, hGdef⟩ : ∃ G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
          G = fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ f y) := ⟨_, rfl⟩
      have hG : ContDiff ℝ 1 G := hGdef ▸
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
          (hf.fderiv_right one_add_one_eq_two.le)
      have hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y ↦
        (hf.differentiable two_ne_zero y).hasFDerivAt
      have hGz : G z.1 = e := by
        have hψd : DifferentiableAt ℝ ψ z.1 :=
          (hψc.contDiffAt (hT₀o.mem_nhds (hφa ▸ hφaT₀))).differentiableAt two_ne_zero
        have hφd : HasFDerivAt φ L (ψ z.1) := by
          rw [hψa, hL]
          exact ((hφc2.contDiffAt (hφ.isOpen_source.mem_nhds ha)).differentiableAt
            two_ne_zero).hasFDerivAt
        have hgd : HasFDerivAt (fun y ↦ inner ℝ e (y - φ (ψ y)))
            ((innerSL ℝ e).comp (ContinuousLinearMap.id ℝ _ - L.comp (fderiv ℝ ψ z.1))) z.1 :=
          (innerSL ℝ e).hasFDerivAt.comp z.1
            ((hasFDerivAt_id z.1).sub (hφd.comp z.1 hψd.hasFDerivAt))
        have hχd := (χ.contDiff (n := 1)).differentiable one_ne_zero z.1
        have h1 := hχd.hasFDerivAt.smul hgd
        rw [show ((χ : EuclideanSpace ℝ (Fin N) → ℝ) • fun y ↦ inner ℝ e (y - φ (ψ y))) = f from hfdef.symm]
            at h1
        have h2 : fderiv ℝ f z.1 = innerSL ℝ e := by
          rw [h1.fderiv]
          ext v
          simp only [add_apply,
            ContinuousLinearMap.comp_apply, sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
            χ.one_of_mem_closedBall (mem_closedBall_self (half_pos (half_pos hr)).le), one_smul,
            innerSL_apply_apply, hψa, hφa, sub_self, inner_zero_right, smul_eq_mul,
            mul_zero, add_zero, inner_sub_right]
          rw [show inner ℝ e (L ((fderiv ℝ ψ z.1) v)) = 0 from
            (Submodule.mem_orthogonal' _ e).mp he _
              (LinearMap.mem_range_self (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) _), sub_zero]
        rw [hGdef]
        simp only [h2]
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm_apply_apply e
      let X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U :=
        ⟨fun y ↦ f y • G y, (hf.of_le one_le_two).smul hG, hfc.smul_right,
          (tsupport_smul_subset_left _ _).trans (hfs.trans inter_subset_right)⟩
      have hdiv : ∀ (y : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), f y = 0 →
          Varifold.tangentialDivergence X y S = ‖S.starProjection (G y)‖ ^ 2 := by
        intro y S hy
        have hd := ((hfd y).smul (hG.differentiable one_ne_zero y).hasFDerivAt).fderiv
        rw [hy, zero_smul, zero_add] at hd
        change Varifold.tangentialDivergence (f • G) y S = _
        rw [hTD, hd, show S.starProjection.toLinearMap ∘ₗ
            (((fderiv ℝ f y).smulRight (G y) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
              EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
            (fderiv ℝ f y : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ).smulRight (S.starProjection (G y)) from
          LinearMap.ext fun v ↦ map_smul S.starProjection (fderiv ℝ f y v) (G y),
          LinearMap.trace_smulRight]
        have hG' : fderiv ℝ f y (S.starProjection (G y)) =
            inner ℝ (G y) (S.starProjection (G y)) := by
          rw [hGdef]; exact (InnerProductSpace.toDual_symm_apply).symm
        rw [ContinuousLinearMap.coe_coe, hG']
        calc inner ℝ (G y) (S.starProjection (G y))
            = inner ℝ (S.starProjection (G y)) (G y) := real_inner_comm _ _
          _ = ‖S.starProjection (G y)‖ ^ 2 := by
              have h := S.toSubmodule.re_inner_starProjection_eq_normSq (G y)
              rwa [RCLike.re_to_real, Submodule.starProjection_apply] at h
      have hint : ∫ z', Varifold.tangentialDivergence X z'.1 z'.2 ∂V.toMeasure = 0 := hV X
      have hnn : 0 ≤ᵐ[V.toMeasure] fun z' ↦ Varifold.tangentialDivergence X z'.1 z'.2 := by
        filter_upwards [hVM] with z' hz'
        rw [hdiv _ _ (hfM _ hz'.1)]
        exact sq_nonneg _
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
        (V.integrable_tangentialDivergence X X.contDiff X.compactSupport X.support_subset)).mp hint
      have hz0 : Varifold.tangentialDivergence X z.1 z.2 = 0 :=
        Measure.support_subset_of_isClosed
          (isClosed_eq (Varifold.continuous_tangentialDivergence X.contDiff) continuous_const)
          hae hz
      rw [hdiv _ _ (hfM _ hzM), hGz] at hz0
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz0)
    have hle : z.2.toSubmodule ≤ LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
      intro s hs
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))]
      intro e he
      have hs' : z.2.starProjection s = s := z.2.toSubmodule.starProjection_eq_self_iff.mpr hs
      calc inner ℝ e s = inner ℝ e (z.2.starProjection s) := by rw [hs']
        _ = inner ℝ (z.2.starProjection e) s := (z.2.toSubmodule.starProjection_isSymmetric e s).symm
        _ = inner ℝ 0 s := by rw [key e he]
        _ = 0 := inner_zero_left _
    exact Submodule.eq_of_le_of_finrank_eq hle (by
      rw [z.2.finrank_eq, LinearMap.finrank_range_of_inj (hL ▸ hφ.injective_fderiv ha),
        finrank_euclideanSpace_fin])
  have hGext : ∀ S₁ S₂ : Grassmannian n (EuclideanSpace ℝ (Fin N)),
      S₁.toSubmodule = S₂.toSubmodule → S₁ = S₂ := by
    intro S₁ S₂ h
    exact Grassmannian.ext h
  obtain ⟨P₀⟩ : Nonempty (Grassmannian n (EuclideanSpace ℝ (Fin N))) := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨D₀, W₀, φ₀, hxW₀, hφ₀⟩ := hSM.exists_localParametrization hx₀
    obtain ⟨a₀, ha₀, -⟩ : x₀ ∈ φ₀ '' D₀ := hφ₀.image_eq ▸ ⟨hxW₀, hx₀⟩
    exact ⟨⟨LinearMap.range (fderiv ℝ φ₀ a₀ :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)), by
        rw [LinearMap.finrank_range_of_inj (hφ₀.injective_fderiv ha₀),
          finrank_euclideanSpace_fin]⟩⟩
  have hfib : ∀ x ∈ μ.support, ∃ S, (x, S) ∈ V.toMeasure.support := by
    intro x hx
    by_contra h
    simp only [not_exists] at h
    obtain ⟨O, Q, hO, -, hxO, hQ, hOQ⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ V.toMeasure.isOpen_compl_support
      (fun p hp ↦ by
        obtain ⟨y, S⟩ := p
        obtain rfl : y = x := hp.1
        exact h S)
    refine ((Measure.mem_support_iff_forall x).mp hx O (hO.mem_nhds (hxO rfl))).ne' ?_
    rw [hμ, V.weight_apply hO.measurableSet]
    exact measure_mono_null (fun p hp ↦ hOQ ⟨hp.1, hQ (mem_univ _)⟩)
      V.toMeasure.measure_compl_support
  classical
  obtain ⟨τ, hτ⟩ : ∃ τ : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N)), ∀ x ∈ μ.support,
      (x, τ x) ∈ V.toMeasure.support :=
    ⟨fun x ↦ if h : ∃ S, (x, S) ∈ V.toMeasure.support then h.choose else P₀,
      fun x hx ↦ by simp only [dite_eq_left (hfib x hx)]; exact (hfib x hx).choose_spec⟩
  obtain ⟨T, hTdef⟩ : ∃ T : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N)),
      T = (U ∩ μ.support).piecewise τ (fun _ ↦ P₀) := ⟨_, rfl⟩
  have hTτ : ∀ x ∈ U ∩ μ.support, T x = τ x := fun x hx ↦ by
    rw [hTdef]; exact piecewise_eq_of_mem _ _ _ hx
  have hTspt : ∀ x ∈ U ∩ μ.support, (x, T x) ∈ V.toMeasure.support := fun x hx ↦
    hTτ x hx ▸ hτ x hx.2
  have hTuniq : ∀ z ∈ V.toMeasure.support, z.1 ∈ U → z.2 = T z.1 := by
    intro z hz hzU
    have hx : z.1 ∈ U ∩ μ.support := ⟨hzU, hfst z hz⟩
    obtain ⟨D, W, φ, hxW, hφ⟩ := hSM.exists_localParametrization (hM hx)
    obtain ⟨a, ha, hφa⟩ : z.1 ∈ φ '' D := hφ.image_eq ▸ ⟨hxW, hM hx⟩
    exact hGext _ _ ((hP1 z hz hzU D W φ hφ a ha hφa).trans
      (hP1 (z.1, T z.1) (hTspt z.1 hx) hzU D W φ hφ a ha hφa).symm)
  have hTc : ContinuousOn T (U ∩ μ.support) := by
    intro x hx
    rw [ContinuousWithinAt, _root_.tendsto_nhds]
    intro Q hQ hTxQ
    obtain ⟨O, Q', hO, -, hxO, hQQ', hOQ'⟩ := generalized_tube_lemma isCompact_singleton
      hQ.isClosed_compl.isCompact V.toMeasure.isOpen_compl_support (by
        rintro ⟨y, S⟩ ⟨hy, hS⟩ hyS
        obtain rfl : y = x := hy
        exact hS ((congrArg (· ∈ Q) (hTuniq (y, S) hyS hx.1)).mpr hTxQ))
    filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds (hxO rfl))] with y hy
    by_contra hyQ
    exact hOQ' (show (y, T y) ∈ O ×ˢ Q' from ⟨hy.2, hQQ' hyQ⟩) (hTspt y hy.1)
  have hTm : Measurable T := by
    have h := ContinuousOn.measurable_piecewise (f := τ) (g := fun _ ↦ P₀)
      (hTc.congr fun x hx ↦ (hTτ x hx).symm) continuousOn_const
      (hU.measurableSet.inter μ.isClosed_support.measurableSet)
    rwa [← hTdef] at h
  have hgm : Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ (x, T x) := measurable_id.prodMk hTm
  have hVT : V.toMeasure = μ.map (fun x ↦ (x, T x)) := by
    rw [hμ, Varifold.weight, Measure.map_map (show Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ (x, T x) from
      measurable_id.prodMk hTm) measurable_fst,
      Measure.map_congr (g := id) ?_, Measure.map_id]
    filter_upwards [V.toMeasure.support_mem_ae, hVM] with z hz hzM
    exact Prod.ext rfl (hTuniq z hz hzM.2).symm
  have hGE : ∀ (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N)))
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)), DifferentiableAt ℝ X x →
      S.toSubmodule = LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) →
      HasDerivAt (fun t : ℝ ↦ NJ (L + t • (fderiv ℝ X x).comp L))
        (Varifold.tangentialDivergence X x S * NJ L) 0 := by
    intro X x S L hX hS
    refine ((hasDerivAt_tangentialJacobian_id_add_smul X x S hX).mul_const
      (NJ L)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    have hd := HasFDerivAt.fderiv (f := fun y ↦ y + t • X y)
      ((hasFDerivAt_id x).add (hX.hasFDerivAt.const_smul t))
    simp only [tangentialJacobian, hd, hNJ]
    have hA : (↑(L + t • (fderiv ℝ X x).comp L) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
        (↑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • fderiv ℝ X x) :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∘ₗ
          (↑L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
      ext v
      simp
    rw [hA]
    have hdr : ∀ (g : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
        (p q : Submodule ℝ (EuclideanSpace ℝ (Fin N))), p = q →
        (g.domRestrict p).normDet = (g.domRestrict q).normDet := by rintro g p q rfl; rfl
    have hcomp := LinearMap.normDet_comp
      (f := (↑L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))
      (g := (↑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • fderiv ℝ X x) :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))
    rw [show ((↑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • fderiv ℝ X x) :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∘ₗ S.toSubmodule.subtype)
        = ((↑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • fderiv ℝ X x) :
            EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))).domRestrict S.toSubmodule
      from rfl]
    rw [hdr _ _ _ hS]
    rw [← hcomp]
  have hLC : ∀ x₀ ∈ M ∩ U, ∃ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O ∧ x₀ ∈ O ∧ O ⊆ U ∧ ∃ c : ℝ≥0∞,
      c ≠ ∞ ∧ μ.restrict O = c • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ O) ∧
      μHE[n] (M ∩ O) ≠ ∞ ∧ ∀ O', IsOpen O' → x₀ ∈ O' → 0 < μHE[n] (M ∩ O' ∩ O) := by
    intro x₀ hx₀
    obtain ⟨D, W, φ, hxW, hφ⟩ := hSM.exists_localParametrization hx₀.1
    obtain ⟨a, ha, hφa⟩ : x₀ ∈ φ '' D := hφ.image_eq ▸ ⟨hxW, hx₀.1⟩
    obtain ⟨ψ, T₀, hT₀o, hφaT₀, hψc, hψD, hψM⟩ := GI _ _ M W D φ hφ a ha
    have hx₀T : x₀ ∈ T₀ := hφa ▸ hφaT₀
    have hDo : IsOpen D := hφ.isOpen_source
    have hφc2 : ContDiffOn ℝ 2 φ D := hφ.contDiffOn
    have hφM : ∀ w ∈ D, φ w ∈ M := fun w hw ↦ (hφ.image_eq ▸ mem_image_of_mem φ hw).2
    have hψφ : ∀ w ∈ D, φ w ∈ T₀ → ψ (φ w) = w := fun w hw hwT ↦
      hφ.injOn (hψD hwT) hw (hψM _ ⟨hφM w hw, hwT⟩)
    have hψa : ψ x₀ = a := by rw [← hφa]; exact hψφ a ha hφaT₀
    obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.mp (hT₀o.inter hU) x₀ ⟨hx₀T, hx₀.2⟩
    have hK₀ : closedBall x₀ (ρ / 2) ⊆ T₀ ∩ U :=
      (closedBall_subset_ball (half_lt_self hρ)).trans hρT
    have hρ2 : 0 < ρ / 2 := half_pos hρ
    have hρ8 : 0 < ρ / 2 / 2 / 2 := half_pos (half_pos hρ2)
    obtain ⟨R, hR, hRD⟩ : ∃ R > 0, ball a R ⊆ D ∩ φ ⁻¹' ball x₀ (ρ / 2 / 2 / 2) :=
      Metric.mem_nhds_iff.mp (inter_mem (hDo.mem_nhds ha)
        ((hφc2.continuousOn.continuousAt (hDo.mem_nhds ha)).preimage_mem_nhds
          (by rw [hφa]; exact ball_mem_nhds x₀ hρ8)))
    have hDφ := hφc2.fderiv_of_isOpen hDo (m := 1) one_add_one_eq_two.le
    have hJc : ContDiffOn ℝ 1 (fun w ↦ NJ (fderiv ℝ φ w)) D := fun w hw ↦
      ((GN _ (hφ.injective_fderiv hw)).comp w (hDφ.contDiffAt (hDo.mem_nhds hw))).contDiffWithinAt
    have hJpos : ∀ w ∈ D, 0 < NJ (fderiv ℝ φ w) := fun w hw ↦ hNpos _ (hφ.injective_fderiv hw)
    have hψK : ∀ x ∈ closedBall x₀ (ρ / 2), ψ x ∈ D := fun x hx ↦ hψD (hK₀ hx).1
    obtain ⟨xm, hxm, hmin⟩ := (isCompact_closedBall x₀ (ρ / 2)).exists_isMinOn
      ⟨x₀, mem_closedBall_self hρ2.le⟩
      (hJc.continuousOn.comp (hψc.continuousOn.mono fun x hx ↦ (hK₀ hx).1) hψK)
    have hm : 0 < NJ (fderiv ℝ φ (ψ xm)) := hJpos _ (hψK xm hxm)
    have hψB : ContinuousOn ψ (ball x₀ (ρ / 2)) :=
      hψc.continuousOn.mono fun x hx ↦ (hK₀ (ball_subset_closedBall hx)).1
    have hψm : AEMeasurable ψ (μ.restrict (ball x₀ (ρ / 2))) := hψB.aemeasurable measurableSet_ball
    have hμK : μ (closedBall x₀ (ρ / 2)) ≠ ∞ := by
      rw [hμ]; exact V.weight_finite_on_compact _ (isCompact_closedBall _ _)
          (hK₀.trans inter_subset_right)
    obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : Measure (EuclideanSpace ℝ (Fin n)), ϑ = (μ.restrict (ball x₀ (ρ / 2))).map ψ :=
        ⟨_, rfl⟩
    have hϑfin : ϑ univ < ∞ := by
      rw [hϑ, Measure.map_apply_of_aemeasurable hψm MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
      exact (measure_mono ball_subset_closedBall).trans_lt (lt_top_iff_ne_top.mpr hμK)
    have hJm : Measurable (fun u ↦ NJ (fderiv ℝ φ u)) := hNc.measurable.comp (measurable_fderiv ℝ φ)
    have hϑm : ∀ᵐ u ∂ϑ, NJ (fderiv ℝ φ (ψ xm)) ≤ NJ (fderiv ℝ φ u) := by
      rw [hϑ, ae_map_iff hψm (measurableSet_le measurable_const hJm),
        ae_restrict_iff' measurableSet_ball]
      exact Eventually.of_forall fun x hx ↦ (isMinOn_iff.mp hmin) x (ball_subset_closedBall hx)
    have hT₀B : ball x₀ (ρ / 2) ⊆ T₀ := fun x hx ↦ (hK₀ (ball_subset_closedBall hx)).1
    have hMU : M ∩ U ∈ ae μ := mem_ae_iff.mpr hμM
    have hG4h : ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ζ → tsupport ζ ⊆ ball a (R / 2) → ∀ v,
        ∫ u, (1 / NJ (fderiv ℝ φ u)) * fderiv ℝ ζ u v ∂ϑ = 0 := by
      intro ζ hζ hζs v
      obtain ⟨Y, hY⟩ : ∃ Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ w, Y w = (ζ w / NJ (fderiv ℝ φ w)) • v := ⟨_, fun _ ↦ rfl⟩
      have hYc : ContDiffOn ℝ 1 Y D := by
        rw [funext hY]
        exact (hζ.contDiffOn.div hJc fun w hw ↦ (hJpos w hw).ne').smul contDiffOn_const
      have hY0 : ∀ w, w ∉ ball a (R / 2) → Y w = 0 := fun w hw ↦ by
        rw [hY, image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hζs h)), zero_div, zero_smul]
      let χ : ContDiffBump x₀ := ⟨ρ / 2 / 2 / 2, ρ / 2 / 2, hρ8, half_lt_self (half_pos hρ2)⟩
      have hχs : tsupport χ ⊆ ball x₀ (ρ / 2) := by
        rw [χ.tsupport_eq]; exact closedBall_subset_ball (half_lt_self hρ2)
      obtain ⟨Xf, hXf⟩ : ∃ Xf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
          Xf = fun y ↦ χ y • fderiv ℝ φ (ψ y) (Y (ψ y)) := ⟨_, rfl⟩
      have hψ1 : ContDiffOn ℝ 1 ψ T₀ := hψc.of_le one_le_two
      have hXc : ContDiff ℝ 1 Xf := by
        rw [hXf]
        exact GCut _ _ 1 χ _ T₀ hT₀o χ.contDiff ((hDφ.comp hψ1 hψD).clm_apply
          (hYc.comp hψ1 hψD)) (hχs.trans hT₀B)
      have hXs : tsupport Xf ⊆ ball x₀ (ρ / 2) := by
        rw [hXf]; exact (tsupport_smul_subset_left _ _).trans hχs
      let X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U := ⟨Xf, hXc,
        (isCompact_closedBall x₀ (ρ / 2)).of_isClosed_subset (isClosed_tsupport _)
          (hXs.trans ball_subset_closedBall),
        hXs.trans fun x hx ↦ (hK₀ (ball_subset_closedBall hx)).2⟩
      have hdiv : ∀ x ∈ ball x₀ (ρ / 2), x ∈ M → x ∈ μ.support →
          Varifold.tangentialDivergence Xf x (T x) =
            (1 / NJ (fderiv ℝ φ (ψ x))) * fderiv ℝ ζ (ψ x) v := by
        intro x hxB hxM hxs
        have hxT : x ∈ T₀ := hT₀B hxB
        have hxU : x ∈ U := (hK₀ (ball_subset_closedBall hxB)).2
        have hu : ψ x ∈ D := hψD hxT
        have hφu : φ (ψ x) = x := hψM x ⟨hxM, hxT⟩
        have hplane := hP1 (x, T x) (hTspt x ⟨hxU, hxs⟩) hxU D W φ hφ (ψ x) hu hφu
        have hev : (fun w ↦ Xf (φ w)) =ᶠ[𝓝 (ψ x)] fun w ↦ fderiv ℝ φ w (Y w) := by
          filter_upwards [hDo.mem_nhds hu,
            (hφc2.continuousOn.continuousAt (hDo.mem_nhds hu)).preimage_mem_nhds
              (hT₀o.mem_nhds (by rw [hφu]; exact hxT))] with w hw hwT
          rw [hXf]
          simp only [hψφ w hw hwT]
          by_cases hwB : w ∈ ball a (R / 2)
          · rw [χ.one_of_mem_closedBall (ball_subset_closedBall
              (hRD (ball_subset_ball (half_le_self hR.le) hwB)).2), one_smul]
          · rw [hY0 w hwB, map_zero, smul_zero]
        have hφd : DifferentiableAt ℝ φ (ψ x) :=
          (hφc2.contDiffAt (hDo.mem_nhds hu)).differentiableAt two_ne_zero
        have hK : (fderiv ℝ Xf x).comp (fderiv ℝ φ (ψ x)) =
            fderiv ℝ (fun w ↦ fderiv ℝ φ w (Y w)) (ψ x) := by
          rw [← hev.fderiv_eq]
          have := fderiv_comp (ψ x) (hXc.differentiable one_ne_zero (φ (ψ x))) hφd
          rw [hφu] at this
          exact this.symm
        have h1 := hGE Xf x (T x) (fderiv ℝ φ (ψ x)) (hXc.differentiable one_ne_zero x) hplane
        rw [hK] at h1
        obtain ⟨ℓ, hK1, hK2⟩ := GPx _ _ NJ φ ζ (ψ x) v Y (hφc2.contDiffAt (hDo.mem_nhds hu))
          ((GN _ (hφ.injective_fderiv hu)).differentiableAt one_ne_zero) (hJpos _ hu).ne'
          (hζ.differentiable one_ne_zero _) hY
        have e1 := h1.unique hK1
        obtain ⟨P', hP'⟩ :=
            ((fderiv ℝ φ (ψ x)) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr (hφ.injective_fderiv hu))
        obtain ⟨Pl, hPl⟩ : ∃ Pl : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n), ∀ w, Pl (fderiv ℝ φ (ψ x) w) = w :=
          ⟨LinearMap.toContinuousLinearMap P', fun w ↦ LinearMap.congr_fun hP' w⟩
        obtain ⟨X₂, hX₂⟩ : ∃ X₂ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
            X₂ = (ℓ.comp Pl).smulRight (fderiv ℝ φ (ψ x) v) := ⟨_, rfl⟩
        have h4 := hGE X₂ x (T x) (fderiv ℝ φ (ψ x)) X₂.differentiableAt hplane
        rw [X₂.fderiv, show X₂.comp (fderiv ℝ φ (ψ x)) = ℓ.smulRight (fderiv ℝ φ (ψ x) v) from
          ContinuousLinearMap.ext fun w ↦ by
            rw [hX₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.comp_apply, hPl, ContinuousLinearMap.smulRight_apply]] at h4
        have e3 := h4.unique hK2
        have hP : (T x).starProjection ((fderiv ℝ φ (ψ x)) v) = (fderiv ℝ φ (ψ x)) v :=
          (T x).toSubmodule.starProjection_eq_self_iff.mpr
            (hplane ▸ LinearMap.mem_range_self _ v)
        have e4 : Varifold.tangentialDivergence X₂ x (T x) = ℓ v := by
          rw [hTD, X₂.fderiv, show
              (T x).starProjection.toLinearMap ∘ₗ (X₂ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
              ((ℓ.comp Pl : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ).smulRight
                ((T x).starProjection (fderiv ℝ φ (ψ x) v)) from
            LinearMap.ext fun w ↦ by rw [hX₂]; exact map_smul (T x).starProjection _ _,
            LinearMap.trace_smulRight, hP]
          change ℓ (Pl (fderiv ℝ φ (ψ x) v)) = ℓ v
          rw [hPl]
        rw [one_div, inv_mul_eq_div, eq_div_iff (hJpos _ hu).ne', e1, ← e3, e4, mul_comm (ℓ v),
          sub_add_cancel]
      have h0 : ∫ z, Varifold.tangentialDivergence Xf z.1 z.2 ∂V.toMeasure = 0 := hV X
      rw [hVT, integral_map hgm.aemeasurable
        (Varifold.continuous_tangentialDivergence hXc).aestronglyMeasurable,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x₀ (ρ / 2)) (fun x hx ↦ by
          simp only [hTD, fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hXs h)),
            ContinuousLinearMap.toLinearMap_zero, LinearMap.comp_zero, map_zero]),
        setIntegral_congr_ae measurableSet_ball (Eventually.mono (inter_mem hMU μ.support_mem_ae)
          fun x hx hxB ↦ hdiv x hxB hx.1.1 hx.2)] at h0
      rw [hϑ, integral_map (f := fun u ↦ (1 / NJ (fderiv ℝ φ u)) * fderiv ℝ ζ u v) hψm
        ((measurable_const.div hJm).mul ((hζ.continuous_fderiv
          one_ne_zero).clm_apply continuous_const).measurable).aestronglyMeasurable]
      exact h0
    obtain ⟨c, hc⟩ := @G4w ϑ ⟨hϑfin⟩ (fun u ↦ NJ (fderiv ℝ φ u)) a (R / 2) _ (half_pos hR) hm hJm
        hϑm hG4h
    have hR2 : 0 < R / 2 := half_pos hR
    have hR4 : 0 < R / 2 / 2 := half_pos hR2
    have hR8' : 0 < R / 2 / 2 / 2 := half_pos hR4
    have hR8 : 0 < R / 2 / 2 / 2 / 2 := half_pos hR8'
    have hrR : closedBall a (R / 2 / 2 / 2 / 2) ⊆ ball a R := closedBall_subset_ball
      ((half_lt_self hR8').trans ((half_lt_self hR4).trans ((half_lt_self hR2).trans
        (half_lt_self hR))))
    have hBD : ∀ w ∈ ball a (R / 2 / 2 / 2 / 2), w ∈ D ∧ φ w ∈ ball x₀ (ρ / 2) := fun w hw ↦
      ⟨(hRD (hrR (ball_subset_closedBall hw))).1,
        ball_subset_ball ((half_le_self (half_pos hρ2).le).trans (half_le_self hρ2.le))
          (hRD (hrR (ball_subset_closedBall hw))).2⟩
    obtain ⟨O, hOdef⟩ : ∃ O : Set (EuclideanSpace ℝ (Fin N)),
        O = ball x₀ (ρ / 2) ∩ ψ ⁻¹' ball a (R / 2 / 2 / 2 / 2) := ⟨_, rfl⟩
    have hOB : O ⊆ ball x₀ (ρ / 2) := hOdef ▸ inter_subset_left
    have hOo : IsOpen O := hOdef ▸ hψB.isOpen_inter_preimage isOpen_ball isOpen_ball
    have hψO : ContinuousOn ψ O := hψB.mono hOB
    have hMO : φ '' ball a (R / 2 / 2 / 2 / 2) = M ∩ O := by
      rw [hOdef]; ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hwD, hwB⟩ := hBD w hw
        exact ⟨hφM w hwD, hwB, by rw [mem_preimage, hψφ w hwD (hT₀B hwB)]; exact hw⟩
      · rintro ⟨hyM, hyB, hyr⟩
        exact ⟨ψ y, hyr, hψM y ⟨hyM, hT₀B hyB⟩⟩
    have hMOm : MeasurableSet (M ∩ O) := by
      have hgc : ContinuousOn (fun y ↦ φ (ψ y) - y) O :=
        ((hφc2.continuousOn.comp hψB fun y hy ↦ hψK y (ball_subset_closedBall hy)).sub
          continuousOn_id).mono hOB
      have e : M ∩ O = O \ (O ∩ (fun y ↦ φ (ψ y) - y) ⁻¹' {0}ᶜ) := by
        ext y; constructor
        · rintro ⟨hyM, hyO⟩
          exact ⟨hyO, fun h ↦ h.2 (sub_eq_zero.mpr (hψM y ⟨hyM, hT₀B (hOB hyO)⟩))⟩
        · rintro ⟨hyO, hy⟩
          refine ⟨?_, hyO⟩
          have e' : φ (ψ y) = y := by_contra fun h ↦ hy ⟨hyO, sub_ne_zero.mpr h⟩
          rw [← e']; exact hφM _ (hψD (hT₀B (hOB hyO)))
      rw [e]
      exact hOo.measurableSet.diff
          (hgc.isOpen_inter_preimage hOo isOpen_compl_singleton).measurableSet
    obtain ⟨C, hC⟩ := (isCompact_closedBall a (R / 2 / 2 / 2 / 2)).exists_bound_of_continuousOn
      (hDφ.continuousOn.mono fun w hw ↦ (hRD (hrR hw)).1)
    have hK : LipschitzOnWith (Real.toNNReal C) φ (ball a (R / 2 / 2 / 2 / 2)) :=
      (convex_ball a _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (fun w hw ↦
        ((hφc2.contDiffAt (hDo.mem_nhds (hBD w hw).1)).differentiableAt
            two_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        fun w hw ↦ by
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
          exact le_max_of_le_left (hC w (ball_subset_closedBall hw))
    have h5 := G5 φ ψ a (R / 2 / 2 / 2 / 2) _
        (fun u hu ↦ (hφc2.contDiffAt (hDo.mem_nhds (hBD u hu).1)).of_le
      one_le_two) (fun u hu ↦ hφ.injective_fderiv (hBD u hu).1)
      (fun u hu ↦ hψφ u (hBD u hu).1 (hT₀B (hBD u hu).2)) hK (hMO ▸ hMOm)
      (hMO ▸ hψO.mono inter_subset_right)
    rw [hMO] at h5
    have hpush : (μ.restrict O).map ψ =
        ENNReal.ofReal c • ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ O)).map ψ := by
      rw [h5, ← hc, hϑ, Measure.restrict_map_of_aemeasurable hψm measurableSet_ball,
        Measure.restrict_restrict' measurableSet_ball, hOdef, inter_comm]
    have hφB : AEMeasurable φ ((volume.restrict (ball a (R / 2 / 2 / 2 / 2))).withDensity
        fun u ↦ ENNReal.ofReal (NJ (fderiv ℝ φ u))) :=
      ((hφc2.continuousOn.mono fun w hw ↦ (hBD w hw).1).aemeasurable measurableSet_ball).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hpull : ∀ ϖ : Measure (EuclideanSpace ℝ (Fin N)), ϖ (M ∩ O)ᶜ = 0 → AEMeasurable ψ ϖ →
        AEMeasurable φ (ϖ.map ψ) → (ϖ.map ψ).map φ = ϖ := by
      intro ϖ h0 hψ' hφ'
      rw [AEMeasurable.map_map_of_aemeasurable hφ' hψ', Measure.map_congr (g := id) ?_,
        Measure.map_id]
      filter_upwards [mem_ae_iff.mpr h0] with y hy
      exact hψM y ⟨hy.1, hT₀B (hOB hy.2)⟩
    have e1 := hpull (μ.restrict O) (by
        rw [Measure.restrict_apply' hOo.measurableSet]
        refine measure_mono_null (fun y hy ↦ ?_) hμM
        exact fun h ↦ hy.1 ⟨h.1, hy.2⟩)
      (hψO.aemeasurable hOo.measurableSet) (by rw [hpush, h5]; exact hφB.smul_measure _)
    have e2 := hpull ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ O)) (by
        rw [Measure.restrict_apply' hMOm, compl_inter_self, measure_empty])
      ((hψO.mono inter_subset_right).aemeasurable hMOm) (by rw [h5]; exact hφB)
    refine ⟨O, hOo, ?_, fun y hy ↦ (hK₀ (ball_subset_closedBall (hOB hy))).2,
      ENNReal.ofReal c, ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
    · rw [hOdef]
      exact ⟨mem_ball_self hρ2, by rw [mem_preimage, hψa]; exact mem_ball_self hR8⟩
    · rw [← e1, hpush, Measure.map_smul _ (by rw [h5]; exact hφB), e2]
    · rw [← hMO]
      refine ne_top_of_le_ne_top ?_
          (LipschitzOnWith.euclideanHausdorffMeasure_image_le n hK)
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) measure_ball_lt_top.ne
    · intro O' hO' hxO'
      obtain ⟨s', hs', hsB⟩ : ∃ s' > 0, ball a s' ⊆ ball a (R / 2 / 2 / 2 / 2) ∩ φ ⁻¹' O' :=
        Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds a hR8)
          ((hφc2.continuousOn.continuousAt (hDo.mem_nhds ha)).preimage_mem_nhds
            (hO'.mem_nhds (by rw [hφa]; exact hxO'))))
      refine lt_of_lt_of_le ?_ (measure_mono (s := ψ ⁻¹' ball a s' ∩ (M ∩ O)) ?_)
      · rw [← Measure.restrict_apply' hMOm, ← Measure.map_apply_of_aemeasurable
          ((hψO.mono inter_subset_right).aemeasurable hMOm) measurableSet_ball, h5,
          withDensity_apply _ measurableSet_ball, setLIntegral_pos_iff hJm.ennreal_ofReal,
          Measure.restrict_apply' measurableSet_ball]
        refine lt_of_lt_of_le (measure_ball_pos volume a hs') (measure_mono fun u hu ↦ ?_)
        exact ⟨⟨(ENNReal.ofReal_pos.mpr (hJpos u (hBD u (hsB hu).1).1)).ne', hu⟩, (hsB hu).1⟩
      · rintro y ⟨hys, hyM, hyO⟩
        refine ⟨⟨hyM, ?_⟩, hyO⟩
        rw [← hψM y ⟨hyM, hT₀B (hOB hyO)⟩]
        exact (hsB hys).2
  have hglue : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ = c • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ U) := by
    choose! O hO hxO hOU c hc hμO hfinO hposO using hLC
    have hcc : ∀ x ∈ M ∩ U, ∀ y ∈ M ∩ U, y ∈ O x → c y = c x := by
      intro x hx y hy hyx
      have h1 : μ (O x ∩ O y) = c y * μHE[n] (O x ∩ (M ∩ O y)) := by
        rw [← Measure.restrict_apply (hO x hx).measurableSet, hμO y hy, Measure.smul_apply,
          Measure.restrict_apply (hO x hx).measurableSet, smul_eq_mul]
      have h2 : μ (O y ∩ O x) = c x * μHE[n] (O y ∩ (M ∩ O x)) := by
        rw [← Measure.restrict_apply (hO y hy).measurableSet, hμO x hx, Measure.smul_apply,
          Measure.restrict_apply (hO y hy).measurableSet, smul_eq_mul]
      rw [inter_comm (O y) (O x), show O y ∩ (M ∩ O x) = O x ∩ (M ∩ O y) from
        Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.2.2, h.2.1, h.1⟩, fun h ↦ ⟨h.2.2, h.2.1, h.1⟩⟩] at h2
      have hpos : μHE[n] (O x ∩ (M ∩ O y)) ≠ 0 := by
        refine ((hposO y hy (O x) (hO x hx) hyx).trans_le (measure_mono ?_)).ne'
        exact fun _ h ↦ ⟨h.1.2, h.1.1, h.2⟩
      exact (ENNReal.mul_left_inj hpos (ne_top_of_le_ne_top (hfinO y hy)
        (measure_mono inter_subset_right))).mp (h1.symm.trans h2)
    by_cases hne' : (M ∩ U).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne'
      have hall : ∀ y ∈ M ∩ U, c y = c x₀ := by
        have hsplit := isPreconnected_iff_subset_of_disjoint.mp hconn
          (⋃ x ∈ {x | x ∈ M ∩ U ∧ c x = c x₀}, O x) (⋃ x ∈ {x | x ∈ M ∩ U ∧ c x ≠ c x₀}, O x)
          (isOpen_biUnion fun x hx ↦ hO x hx.1) (isOpen_biUnion fun x hx ↦ hO x hx.1)
          (fun y hy ↦ by
            by_cases h : c y = c x₀
            · exact Or.inl (mem_biUnion (x := y) ⟨hy, h⟩ (hxO y hy))
            · exact Or.inr (mem_biUnion (x := y) ⟨hy, h⟩ (hxO y hy)))
          (by
            refine eq_empty_iff_forall_notMem.mpr fun y ⟨hy, h₁, h₂⟩ ↦ ?_
            obtain ⟨x, ⟨hx, hcx⟩, hyx⟩ := mem_iUnion₂.mp h₁
            obtain ⟨x', ⟨hx', hcx'⟩, hyx'⟩ := mem_iUnion₂.mp h₂
            exact hcx' ((hcc x' hx' y hy hyx').symm.trans ((hcc x hx y hy hyx).trans hcx)))
        intro y hy
        rcases hsplit with h | h
        · obtain ⟨x, ⟨hx, hcx⟩, hyx⟩ := mem_iUnion₂.mp (h hy)
          exact (hcc x hx y hy hyx).trans hcx
        · obtain ⟨x, ⟨hx, hcx⟩, hx₀x⟩ := mem_iUnion₂.mp (h hx₀)
          exact absurd (hcc x hx x₀ hx₀ hx₀x).symm hcx
      obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun x : ↥(M ∩ U) ↦ O x) (fun x ↦ hO x x.2)
      have hcov : M ∩ U ⊆ ⋃ x ∈ S, O x := by
        intro y hy
        rw [hSU]
        exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxO y hy⟩
      have : Countable S := hSc.to_subtype
      have hres : μ.restrict (⋃ x : S, O x) =
          (c x₀ • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ U)).restrict (⋃ x : S, O x) := by
        refine Measure.restrict_iUnion_congr.mpr fun x ↦ ?_
        rw [hμO x x.1.2, hall x x.1.2, Measure.restrict_smul,
          Measure.restrict_restrict (hO x x.1.2).measurableSet]
        congr 2
        ext y
        exact ⟨fun h ↦ ⟨h.2, h.1, hOU x x.1.2 h.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
      have hcov' : M ∩ U ⊆ ⋃ x : S, O x := fun y hy ↦ by
        obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.mp (hcov hy)
        exact mem_iUnion.mpr ⟨⟨x, hxS⟩, hyx⟩
      have hUo : MeasurableSet (⋃ x : S, O x) := (isOpen_iUnion fun x ↦ hO _ x.1.2).measurableSet
      have h1 : μ.restrict (⋃ x : S, O x) = μ :=
        Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.mpr hμM) hcov')
      rw [h1, Measure.restrict_smul, Measure.restrict_restrict hUo, inter_eq_right.mpr hcov']
          at hres
      exact ⟨c x₀, hc x₀ hx₀, hres⟩
    · refine ⟨0, ENNReal.zero_ne_top, ?_⟩
      rw [zero_smul]
      have h0 : M ∩ U = ∅ := not_nonempty_iff_eq_empty.mp hne'
      rw [h0, compl_empty] at hμM
      exact Measure.measure_univ_eq_zero.mp hμM
  obtain ⟨c, hc, hμc⟩ := hglue
  refine ⟨c, T, hc, hTm, by rw [hVT, hμc], fun hc0 x hx ↦ ?_⟩
  have hxs : x ∈ μ.support := by
    rw [Measure.mem_support_iff_forall]
    intro O' hO'
    obtain ⟨O'', hO''O', hO''o, hxO''⟩ := _root_.mem_nhds_iff.mp hO'
    obtain ⟨O, -, -, hOU, -, -, -, -, hposO⟩ := hLC x hx
    refine lt_of_lt_of_le ?_ (measure_mono hO''O')
    rw [hμc, Measure.smul_apply, Measure.restrict_apply hO''o.measurableSet, smul_eq_mul]
    exact ENNReal.mul_pos hc0 ((hposO O'' hO''o hxO'').trans_le
      (measure_mono (s := M ∩ O'' ∩ O) (t := O'' ∩ (M ∩ U))
        fun y hy ↦ ⟨hy.1.2, hy.1.1, hOU hy.2⟩)).ne'
  obtain ⟨D, W, φ, hxW, hφ⟩ := hSM.exists_localParametrization hx.1
  obtain ⟨a, ha, rfl⟩ : x ∈ φ '' D := hφ.image_eq ▸ ⟨hxW, hx.1⟩
  rw [hP1 (φ a, T (φ a)) (hTspt (φ a) ⟨hx.2, hxs⟩) hx.2 D W φ hφ a ha rfl,
    classicalTangentSpace_eq_range_fderiv hφ (by norm_num : (1:ℕ∞) ≤ 2) ha]
  rfl

theorem eq_constant_smul_planeVarifoldMeasure_of_stationary_of_support_subset_submanifold :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (M : Set (EuclideanSpace ℝ (Fin N))),
      V.isStationary → Submanifold.IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M →
      U ∩ V.weight.support ⊆ M → IsPreconnected (M ∩ U) →
      ∃ θ₀ : ℝ, 0 ≤ θ₀ ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))),
          MeasurableSet A →
          V.toMeasure A = ENNReal.ofReal θ₀ *
            (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
              {x | x ∈ M ∩ U ∧ ∃ (hx : x ∈ M) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))),
                (S.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) =
                  Submanifold.classicalTangentSpace M x hx ∧ (x, S) ∈ A} := by
  intro N n U V M hV hM hsupp hconn
  rcases M.eq_empty_or_nonempty with rfl | hne
  · have hV0 : V.toMeasure = 0 := by
      refine ae_eq_bot.mp (eventually_false_iff_eq_bot.mp ?_)
      filter_upwards [V.ae_mem_domain,
        ae_of_ae_map measurable_fst.aemeasurable V.weight.support_mem_ae] with z hzU hz
      exact hsupp ⟨hzU.1, hz⟩
    exact ⟨0, le_rfl, fun A _ ↦ by simp [hV0]⟩
  obtain ⟨c, T, hc, hT, hVc, hplane⟩ :=
    exists_constant_measure_eq_map_of_stationary_of_support_subset_submanifold N n U V M hV hM hsupp hconn hne
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun A hA ↦ ?_⟩
  have hgraph : Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ (x, T x) := measurable_id.prodMk hT
  rw [ENNReal.ofReal_toReal hc, hVc, Measure.map_apply hgraph hA, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hgraph hA)]
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_mul, zero_mul]
  congr 2
  ext x
  refine ⟨fun ⟨hxA, hx⟩ ↦ ⟨hx, hx.1, T x, hplane hc0 x hx, hxA⟩,
    fun ⟨hx, hxM, S, hS, hxS⟩ ↦ ⟨?_, hx⟩⟩
  obtain rfl : S = T x :=
    Grassmannian.ext (SetLike.coe_injective (hS.trans (hplane hc0 x hx).symm))
  exact hxS

end Constancy
end
end DifferentialGeometry.Analysis.GeometricMeasure
