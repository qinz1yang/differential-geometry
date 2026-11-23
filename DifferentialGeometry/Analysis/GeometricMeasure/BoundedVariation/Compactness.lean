/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.Extension
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation

private theorem uniform_bounds_of_bounded
    {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hS : ⨆ k, ((∫⁻ x in W, ‖u k x‖ₑ) + variationOn (u k) W) < ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k, (∫⁻ x in W, ‖u k x‖ₑ) ≤ ENNReal.ofReal c ∧
      variationOn (u k) W ≤ ENNReal.ofReal c := by
  set S := ⨆ k, ((∫⁻ x in W, ‖u k x‖ₑ) + variationOn (u k) W)
  refine ⟨S.toReal, ENNReal.toReal_nonneg, fun k ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hS.ne]
  have hk := le_iSup (fun k ↦ (∫⁻ x in W, ‖u k x‖ₑ) + variationOn (u k) W) k
  exact ⟨le_self_add.trans hk, le_add_self.trans hk⟩

theorem integral_mul_euclideanDivergence_le_of_variationOn_le
    {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hvar : variationOn u W ≤ ENNReal.ofReal c)
    (g : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hg : IsC1TestField g) (hsupp : tsupport g ⊆ W) :
    (∫ x in W, u x * euclideanDivergence (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) ≤
      c * compactlySupportedSupNorm g := by
  set s := compactlySupportedSupNorm g
  have hbdd : BddAbove (range fun x ↦ ‖g x‖) := by
    obtain ⟨C, hC⟩ := (map_continuous g).bounded_above_of_compact_support g.hasCompactSupport
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have hle : ∀ x, ‖g x‖ ≤ s := fun x ↦ le_csSup hbdd ⟨x, rfl⟩
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hle 0)
  rcases hs0.eq_or_lt with hs | hs
  · have hg0 : (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = 0 :=
      funext fun x ↦ norm_le_zero_iff.mp (hs ▸ hle x)
    have hdiv0 : ∀ x, euclideanDivergence
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := fun x ↦ by
      simp [euclideanDivergence, hg0]
    simp [hdiv0, ← hs]
  · set h : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      s⁻¹ • g
    have hcoe : (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        s⁻¹ • (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      CompactlySupportedContinuousMap.coe_smul _ _
    have hC1 : IsC1TestField h := by
      unfold IsC1TestField
      rw [hcoe]
      exact hg.const_smul s⁻¹
    have hsupp' : tsupport h ⊆ W := by
      rw [hcoe]
      exact (tsupport_smul_subset_right (fun _ ↦ s⁻¹) g).trans hsupp
    have hnorm : compactlySupportedSupNorm h ≤ 1 := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      simp only [hcoe, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      calc
        s⁻¹ * ‖g x‖ ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left (hle x) (inv_nonneg.mpr hs.le)
        _ = 1 := inv_mul_cancel₀ hs.ne'
    have hdiv : ∀ x, euclideanDivergence (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
        s⁻¹ * euclideanDivergence (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
      fun x ↦ by
        have hd : DifferentiableAt ℝ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
          hg.differentiable one_ne_zero x
        simp only [euclideanDivergence, hcoe, fderiv_const_smul hd,
          ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    have h1 : (∫ x in W,
        u x * euclideanDivergence (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) ≤ c :=
      (ENNReal.ofReal_le_ofReal_iff hc).mp
        ((show ENNReal.ofReal (∫ x in W,
            u x * euclideanDivergence (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) ≤
            variationOn u W from
          le_iSup_of_le h <| le_iSup_of_le hC1.isLipschitzTestField <|
            le_iSup_of_le hsupp' <| le_iSup_of_le hnorm le_rfl).trans hvar)
    have h2 : (∫ x in W,
        u x * euclideanDivergence (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) =
        s⁻¹ * ∫ x in W,
          u x * euclideanDivergence (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [hdiv x]
      ring
    rw [h2, inv_mul_le_iff₀ hs] at h1
    linarith

private theorem convolution_bound_and_lipschitz
    {n : ℕ} (ρ F : EuclideanSpace ℝ (Fin n) → ℝ) {A : ℝ} {K : ℝ≥0}
    (hA : ∀ x, |ρ x| ≤ A) (hK : LipschitzWith K ρ) (hF : Integrable F volume)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x| ≤ A * (∫ t, |F t|) ∧
    |convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x -
      convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume y| ≤
      K * ‖x - y‖ * (∫ t, |F t|) := by
  have hswap : ∀ z, convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume z =
      ∫ t, ρ (z - t) * F t := fun z ↦ by
    simp only [convolution_lsmul_swap, smul_eq_mul]
  have hint : ∀ z, Integrable (fun t ↦ ρ (z - t) * F t) volume := fun z ↦
    hF.bdd_mul (hK.continuous.comp (continuous_sub_left z)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hA (z - t))
  refine ⟨?_, ?_⟩
  · calc
      |convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x|
          = ‖∫ t, ρ (x - t) * F t‖ := by rw [hswap, Real.norm_eq_abs]
      _ ≤ ∫ t, A * |F t| := by
          refine norm_integral_le_of_norm_le (hF.abs.const_mul A) (Eventually.of_forall fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)
      _ = A * ∫ t, |F t| := integral_const_mul A _
  · calc
      |convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x -
          convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume y|
          = ‖∫ t, (ρ (x - t) * F t - ρ (y - t) * F t)‖ := by
            rw [hswap, hswap, integral_sub (hint x) (hint y), Real.norm_eq_abs]
      _ ≤ ∫ t, K * ‖x - y‖ * |F t| := by
          refine norm_integral_le_of_norm_le (hF.abs.const_mul _) (Eventually.of_forall fun t ↦ ?_)
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hLip := hK.dist_le_mul (x - t) (y - t)
          rwa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at hLip
      _ = K * ‖x - y‖ * ∫ t, |F t| := integral_const_mul _ _

private theorem lintegral_finite_net_of_lipschitz_approx
    {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hQ : IsCompact Q) (hu : ∀ k, IntegrableOn (u k) Q volume)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (B Λ : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k, ∀ x ∈ Q, |w k x| ≤ B) ∧
      (∀ k, ∀ x ∈ Q, ∀ y ∈ Q, |w k x - w k y| ≤ Λ * ‖x - y‖) ∧
      ∀ k, (∫⁻ x in Q, ‖u k x - w k x‖ₑ) ≤ ENNReal.ofReal ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset ℕ, ∀ k, ∃ j ∈ F, (∫⁻ x in Q, ‖u k x - u j x‖ₑ) < ENNReal.ofReal ε := by
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  have hQfin : volume Q < ⊤ := hQ.measure_lt_top
  set m : ℝ := (volume Q).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  obtain ⟨B, Λ, w, hB, hΛ, hw⟩ := happrox (ε / 4) (by positivity)
  obtain ⟨Λ', hΛ'0, hwΛ'⟩ : ∃ Λ' : ℝ, 0 ≤ Λ' ∧
      ∀ k, ∀ x ∈ Q, ∀ y ∈ Q, |w k x - w k y| ≤ Λ' * ‖x - y‖ :=
    ⟨max Λ 0, le_max_right _ _, fun k x hx y hy ↦
      (hΛ k x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  set η : ℝ := ε / (4 * (m + 1)) with hη
  have hη0 : 0 < η := by positivity
  set r : ℝ := η / (4 * (Λ' + 1)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨T, hTQ, hTfin, hQT⟩ := hQ.finite_cover_balls hr0
  have : Fintype T := hTfin.fintype
  let p : ℕ → T → ℝ := fun k q ↦ w k q
  have hpB : Set.range p ⊆ closedBall 0 (max B 0) := by
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, dist_pi_le_iff (le_max_right _ _)]
    intro q
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    exact (hB k q (hTQ q.2)).trans (le_max_left _ _)
  have hptb : TotallyBounded (Set.range p) := (isCompact_closedBall _ _).totallyBounded.subset hpB
  obtain ⟨t, htp, htfin, hpt⟩ := Metric.finite_approx_of_totallyBounded hptb (η / 2) (by positivity)
  refine ⟨htfin.toFinset.image (Function.invFun p), fun k ↦ ?_⟩
  obtain ⟨y, hyt, hky⟩ : ∃ y ∈ t, p k ∈ ball y (η / 2) := by
    simpa using hpt (Set.mem_range_self k)
  set j := Function.invFun p y
  have hpj : p j = y := Function.invFun_eq (htp hyt)
  refine ⟨j, Finset.mem_image.2 ⟨y, htfin.mem_toFinset.2 hyt, rfl⟩, ?_⟩
  have hT : ∀ q ∈ T, |w k q - w j q| < η / 2 := fun q hq ↦ by
    have hd : dist (p k) (p j) < η / 2 := by rw [hpj]; exact hky
    have hq' := dist_le_pi_dist (p k) (p j) ⟨q, hq⟩
    rw [Real.dist_eq] at hq'
    exact hq'.trans_lt hd
  have hΛr : Λ' * r ≤ η / 4 := by
    rw [hr, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hQpt : ∀ x ∈ Q, ‖w k x - w j x‖ₑ ≤ ENNReal.ofReal η := fun x hx ↦ by
    obtain ⟨q, hqT, hxq⟩ : ∃ q ∈ T, x ∈ ball q r := by simpa using hQT hx
    have hq : q ∈ Q := hTQ hqT
    rw [mem_ball, dist_eq_norm] at hxq
    have h1 : |w k x - w k q| ≤ Λ' * r :=
      (hwΛ' k x hx q hq).trans (mul_le_mul_of_nonneg_left hxq.le hΛ'0)
    have h2 : |w j q - w j x| ≤ Λ' * r := by
      refine (hwΛ' j q hq x hx).trans (mul_le_mul_of_nonneg_left ?_ hΛ'0)
      rw [norm_sub_rev]
      exact hxq.le
    have h3 : |w k x - w j x| ≤ η := calc
      |w k x - w j x| = |(w k x - w k q) + (w k q - w j q) + (w j q - w j x)| := by
        congr 1; ring
      _ ≤ |w k x - w k q| + |w k q - w j q| + |w j q - w j x| := abs_add_three _ _ _
      _ ≤ η := by linarith [hT q hqT]
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h3
  have hηm : η * m ≤ ε / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hwkj : (∫⁻ x in Q, ‖w k x - w j x‖ₑ) ≤ ENNReal.ofReal (ε / 4) := calc
    (∫⁻ x in Q, ‖w k x - w j x‖ₑ) ≤ ∫⁻ _ in Q, ENNReal.ofReal η :=
      setLIntegral_mono measurable_const hQpt
    _ = ENNReal.ofReal (η * m) := by
      rw [setLIntegral_const, ENNReal.ofReal_mul hη0.le, hm, ENNReal.ofReal_toReal hQfin.ne]
    _ ≤ ENNReal.ofReal (ε / 4) := ENNReal.ofReal_le_ofReal hηm
  have hwm : ∀ i, AEStronglyMeasurable (w i) (volume.restrict Q) := fun i ↦
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Λ') fun x hx y hy ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hΛ'0]
      exact hwΛ' i x hx y hy).continuousOn.aestronglyMeasurable hQm
  have hk : AEMeasurable (fun x ↦ ‖u k x - w k x‖ₑ) (volume.restrict Q) :=
    ((hu k).aestronglyMeasurable.sub (hwm k)).enorm
  have hkj : AEMeasurable (fun x ↦ ‖u k x - w k x‖ₑ + ‖w k x - w j x‖ₑ) (volume.restrict Q) :=
    hk.add ((hwm k).sub (hwm j)).enorm
  calc
    (∫⁻ x in Q, ‖u k x - u j x‖ₑ)
        ≤ ∫⁻ x in Q, (‖u k x - w k x‖ₑ + ‖w k x - w j x‖ₑ + ‖u j x - w j x‖ₑ) := by
          refine lintegral_mono fun x ↦ ?_
          calc
            ‖u k x - u j x‖ₑ = ‖(u k x - w k x) + (w k x - w j x) + (w j x - u j x)‖ₑ := by
              congr 1; ring
            _ ≤ ‖u k x - w k x‖ₑ + ‖w k x - w j x‖ₑ + ‖w j x - u j x‖ₑ :=
              (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
            _ = _ := by rw [enorm_sub_rev (w j x)]
    _ = (∫⁻ x in Q, ‖u k x - w k x‖ₑ) + (∫⁻ x in Q, ‖w k x - w j x‖ₑ) +
          ∫⁻ x in Q, ‖u j x - w j x‖ₑ := by
        rw [lintegral_add_left' hkj, lintegral_add_left' hk]
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
        add_le_add (add_le_add (hw k) hwkj) (hw j)
    _ = ENNReal.ofReal (3 * ε / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

private theorem isOpen_exists_compact_exhaustion
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    ∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsCompact (Q j)) ∧ (∀ j, Q j ⊆ U) ∧ Monotone Q ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ j, K ⊆ Q j := by
  let Q : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    closedBall 0 ((j : ℝ) + 1) ∩ {x | ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ infEDist x Uᶜ}
  have hQc (j : ℕ) : IsCompact (Q j) :=
    (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const continuous_infEDist)
  have hQU (j : ℕ) : Q j ⊆ U := fun x hx ↦ by
    by_contra hxU
    have h1 : ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ infEDist x Uᶜ := hx.2
    rw [infEDist_zero_of_mem hxU] at h1
    exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 (by positivity)))
  have hQint (j : ℕ) : Q j ⊆ interior (Q (j + 1)) := fun x hx ↦ by
    have h2 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    have h12 : ENNReal.ofReal (1 / ((j : ℝ) + 2)) < ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    refine mem_interior.2 ⟨ball 0 ((j : ℝ) + 2) ∩
        {y | ENNReal.ofReal (1 / ((j : ℝ) + 2)) < infEDist y Uᶜ}, ?_,
      isOpen_ball.inter (isOpen_lt continuous_const continuous_infEDist), ?_⟩
    · rintro y ⟨hy1, hy2⟩
      refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [h2]
        exact (mem_ball_zero_iff.1 hy1).le
      · change ENNReal.ofReal (1 / (((j + 1 : ℕ) : ℝ) + 1)) ≤ infEDist y Uᶜ
        rw [h2]
        exact le_of_lt hy2
    · have hx1 : ‖x‖ ≤ (j : ℝ) + 1 := mem_closedBall_zero_iff.1 hx.1
      have hx2 : ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ infEDist x Uᶜ := hx.2
      exact ⟨mem_ball_zero_iff.2 (by linarith), lt_of_lt_of_le h12 hx2⟩
  have hQm : Monotone Q := monotone_nat_of_le_succ fun j ↦ (hQint j).trans interior_subset
  have hQcover (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ U) : ∃ j, x ∈ Q j := by
    have hx0 : infEDist x Uᶜ ≠ 0 := fun h ↦
      (mem_iff_infEDist_zero_of_closed hU.isClosed_compl).2 h hx
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hx0
    obtain ⟨j, hj⟩ := exists_nat_ge (max ‖x‖ (m : ℝ))
    have hmj : m ≤ j + 1 := by
      have : (m : ℝ) ≤ j := (le_max_right _ _).trans hj
      have : m ≤ j := by exact_mod_cast this
      omega
    refine ⟨j, mem_closedBall_zero_iff.2 (by linarith [le_max_left ‖x‖ (m : ℝ)]), ?_⟩
    change ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ infEDist x Uᶜ
    calc
      ENNReal.ofReal (1 / ((j : ℝ) + 1)) = ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1),
          ← Nat.cast_succ, ENNReal.ofReal_natCast]
      _ ≤ (m : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 (Nat.cast_le.2 hmj)
      _ ≤ infEDist x Uᶜ := hm.le
  refine ⟨Q, hQc, hQU, hQm, fun K hK hKU ↦ ?_⟩
  obtain ⟨j, hj⟩ := hK.elim_directed_cover (fun j ↦ interior (Q (j + 1)))
    (fun _ ↦ isOpen_interior)
    (fun x hx ↦ by
      obtain ⟨j, hj⟩ := hQcover x (hKU hx)
      exact mem_iUnion.2 ⟨j, hQint j hj⟩)
    (directed_of_isDirected_le fun i j hij ↦ interior_mono (hQm (Nat.succ_le_succ hij)))
  exact ⟨j + 1, hj.trans interior_subset⟩

private theorem exists_subseq_tendsto_lintegral_of_finite_nets
    {n : ℕ} (Q : ℕ → Set (EuclideanSpace ℝ (Fin n))) (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hint : ∀ j k, IntegrableOn (u k) (Q j) volume)
    (hnet : ∀ j, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset ℕ, ∀ k, ∃ i ∈ F, (∫⁻ x in Q j, ‖u k x - u i x‖ₑ) < ENNReal.ofReal ε) :
    ∃ (ψ : ℕ → ℕ) (G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono ψ ∧ (∀ j, IntegrableOn (G j) (Q j) volume) ∧
      ∀ j, Tendsto (fun k ↦ ∫⁻ x in Q j, ‖u (ψ k) x - G j x‖ₑ) atTop (𝓝 0) := by
  have hmem : ∀ j k, MemLp (u k) 1 (volume.restrict (Q j)) :=
    fun j k ↦ memLp_one_iff_integrable.2 (hint j k)
  let f : (j : ℕ) → ℕ → Lp ℝ 1 (volume.restrict (Q j)) := fun j k ↦ (hmem j k).toLp (u k)
  have hdist : ∀ j k i, edist (f j k) (f j i) = ∫⁻ x in Q j, ‖u k x - u i x‖ₑ := by
    intro j k i
    rw [Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_enorm
      ((hint j k).aestronglyMeasurable.sub (hint j i).aestronglyMeasurable)]
    rfl
  have htb : ∀ j, TotallyBounded (range (f j)) := by
    intro j
    rw [totallyBounded_iff]
    intro ε hε
    obtain ⟨F, hF⟩ := hnet j ε hε
    refine ⟨f j '' F, F.finite_toSet.image _, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hiF, hi⟩ := hF k
    refine mem_iUnion₂.2 ⟨f j i, mem_image_of_mem _ hiF, ?_⟩
    rw [mem_ball, dist_edist]
    exact ENNReal.toReal_lt_of_lt_ofReal (by rw [hdist]; exact hi)
  have hcpt : ∀ j, IsCompact (closure (range (f j))) :=
    fun j ↦ (htb j).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨a, -, ψ, hψ, hlim⟩ := (isCompact_univ_pi hcpt).tendsto_subseq
    (x := fun k j ↦ f j k) fun k ↦ mem_univ_pi.2 fun j ↦ subset_closure (mem_range_self k)
  refine ⟨ψ, fun j ↦ ⇑(a j), hψ, fun j ↦ memLp_one_iff_integrable.1 (Lp.memLp (a j)), fun j ↦ ?_⟩
  have h1 : Tendsto (fun k ↦ edist (f j (ψ k)) (a j)) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (tendsto_pi_nhds.1 hlim j)
  refine h1.congr fun k ↦ ?_
  rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  refine lintegral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hmem j (ψ k))] with x hx
  simp only [f, Pi.sub_apply, hx]

private theorem tendstoLocallyInL1_of_exhaustion_limits
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (Q : ℕ → Set (EuclideanSpace ℝ (Fin n))) (w G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : IsOpen U) (hQc : ∀ j, IsCompact (Q j)) (hQm : Monotone Q)
    (hcof : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ j, K ⊆ Q j)
    (hw : ∀ j k, AEStronglyMeasurable (w k) (volume.restrict (Q j)))
    (hG : ∀ j, IntegrableOn (G j) (Q j) volume)
    (hlim : ∀ j, Tendsto (fun k ↦ ∫⁻ x in Q j, ‖w k x - G j x‖ₑ) atTop (𝓝 0)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LocallyIntegrableOn v U volume ∧ TendstoLocallyInL1 w v U atTop := by
  have hQmeas : ∀ j, MeasurableSet (Q j) := fun j ↦ (hQc j).isClosed.measurableSet
  have compat : ∀ i j, i ≤ j → G i =ᵐ[volume.restrict (Q i)] G j := by
    intro i j hij
    have hsub : Q i ⊆ Q j := hQm hij
    have hGi : AEStronglyMeasurable (G i) (volume.restrict (Q i)) := (hG i).aestronglyMeasurable
    have hGj : AEStronglyMeasurable (G j) (volume.restrict (Q i)) :=
      (hG j).aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbound : ∀ k, ∫⁻ x in Q i, ‖G i x - G j x‖ₑ ≤
        (∫⁻ x in Q i, ‖w k x - G i x‖ₑ) + ∫⁻ x in Q j, ‖w k x - G j x‖ₑ := by
      intro k
      calc
        ∫⁻ x in Q i, ‖G i x - G j x‖ₑ
            ≤ ∫⁻ x in Q i, (‖w k x - G i x‖ₑ + ‖w k x - G j x‖ₑ) := by
              refine lintegral_mono fun x ↦ ?_
              calc
                ‖G i x - G j x‖ₑ = ‖(w k x - G j x) - (w k x - G i x)‖ₑ := by congr 1; ring
                _ ≤ ‖w k x - G j x‖ₑ + ‖w k x - G i x‖ₑ := enorm_sub_le
                _ = ‖w k x - G i x‖ₑ + ‖w k x - G j x‖ₑ := add_comm _ _
        _ = (∫⁻ x in Q i, ‖w k x - G i x‖ₑ) + ∫⁻ x in Q i, ‖w k x - G j x‖ₑ :=
            lintegral_add_left' ((hw i k).sub hGi).enorm _
        _ ≤ (∫⁻ x in Q i, ‖w k x - G i x‖ₑ) + ∫⁻ x in Q j, ‖w k x - G j x‖ₑ :=
            add_le_add le_rfl (lintegral_mono_set hsub)
    have hzero : ∫⁻ x in Q i, ‖G i x - G j x‖ₑ = 0 := by
      have hT : Tendsto (fun k ↦ (∫⁻ x in Q i, ‖w k x - G i x‖ₑ) +
          ∫⁻ x in Q j, ‖w k x - G j x‖ₑ) atTop (𝓝 0) := by
        simpa using (hlim i).add (hlim j)
      exact le_antisymm (ge_of_tendsto' hT hbound) zero_le
    filter_upwards [(lintegral_eq_zero_iff' (hGi.sub hGj).enorm).1 hzero] with x hx
    simpa [sub_eq_zero] using hx
  classical
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if h : ∃ j, x ∈ Q j then G (Nat.find h) x else 0
  have hv : ∀ j, v =ᵐ[volume.restrict (Q j)] G j := by
    intro j
    have h1 : ∀ i, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        i ≤ j → x ∈ Q i → G i x = G j x := by
      intro i
      by_cases hij : i ≤ j
      · filter_upwards [(ae_restrict_iff' (hQmeas i)).1 (compat i j hij)] with x hx _ hxi
        exact hx hxi
      · exact Eventually.of_forall fun x h ↦ absurd h hij
    rw [EventuallyEq, ae_restrict_iff' (hQmeas j)]
    filter_upwards [ae_all_iff.2 h1] with x hx hxj
    have hex : ∃ j, x ∈ Q j := ⟨j, hxj⟩
    simp only [v, hex, ↓reduceDIte]
    exact hx _ (Nat.find_min' hex hxj) (Nat.find_spec hex)
  have hvint : ∀ j, IntegrableOn v (Q j) volume := fun j ↦ (hG j).congr_fun_ae (hv j).symm
  refine ⟨v, ?_, ?_⟩
  · rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    obtain ⟨j, hj⟩ := hcof K hK hKU
    exact (hvint j).mono_set hj
  · intro K hK hKU
    obtain ⟨j, hj⟩ := hcof K hK hKU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim j)
      (fun _ ↦ zero_le) fun k ↦ ?_
    calc
      ∫⁻ x in K, ‖w k x - v x‖ₑ ≤ ∫⁻ x in Q j, ‖w k x - v x‖ₑ := lintegral_mono_set hj
      _ = ∫⁻ x in Q j, ‖w k x - G j x‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hv j] with x hx
          rw [hx]

private theorem exists_subseq_tendstoLocallyInL1_of_finite_nets
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : IsOpen U) (hloc : ∀ k, LocallyIntegrableOn (u k) U volume)
    (hnet : ∀ Q : Set (EuclideanSpace ℝ (Fin n)), IsCompact Q → Q ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset ℕ, ∀ k, ∃ j ∈ F, (∫⁻ x in Q, ‖u k x - u j x‖ₑ) < ENNReal.ofReal ε) :
    ∃ (ψ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono ψ ∧ LocallyIntegrableOn v U volume ∧
      TendstoLocallyInL1 (fun k ↦ u (ψ k)) v U atTop := by
  obtain ⟨Q, hQc, hQU, hQm, hcof⟩ := isOpen_exists_compact_exhaustion hU
  have hint : ∀ j k, IntegrableOn (u k) (Q j) volume :=
    fun j k ↦ (hloc k).integrableOn_compact_subset (hQU j) (hQc j)
  obtain ⟨ψ, G, hψ, hG, hlim⟩ := exists_subseq_tendsto_lintegral_of_finite_nets Q u
    hint fun j ε hε ↦ hnet (Q j) (hQc j) (hQU j) ε hε
  obtain ⟨v, hv, hconv⟩ := tendstoLocallyInL1_of_exhaustion_limits Q (fun k ↦ u (ψ k)) G
    hU hQc hQm hcof (fun j k ↦ (hint j (ψ k)).aestronglyMeasurable) hG hlim
  exact ⟨ψ, v, hψ, hv, hconv⟩

private theorem translate_sub_lintegral_le_of_fderiv
    {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) (M : ℝ≥0∞)
    (hw : ContDiff ℝ 1 w)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∫⁻ y in (fun x ↦ x - s • z) '' Q, ‖fderiv ℝ w y‖ₑ ≤ M) :
    ∫⁻ x in Q, ‖w (x - z) - w x‖ₑ ≤ ENNReal.ofReal ‖z‖ * M := by
  have hdiff : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
  have hpt : ∀ x, ‖w (x - z) - w x‖ₑ ≤
      ENNReal.ofReal ‖z‖ * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • z)‖ₑ := by
    intro x
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun s : ℝ ↦ w (x - s • z)) (fderiv ℝ w (x - s • z) (-z)) s := by
      intro s
      have hline : HasDerivAt (fun s : ℝ ↦ x - s • z) (-z) s := by
        simpa using ((hasDerivAt_id' s).smul_const z).const_sub x
      exact (hdiff (x - s • z)).hasFDerivAt.comp_hasDerivAt s hline
    have hgc : Continuous fun s : ℝ ↦ fderiv ℝ w (x - s • z) (-z) :=
      (hcont.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have heq : w (x - z) - w x = ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ w (x - s • z) (-z) := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hgc.intervalIntegrable 0 1)]
      simp
    rw [heq]
    calc
      ‖∫ s in Ioc (0 : ℝ) 1, fderiv ℝ w (x - s • z) (-z)‖ₑ
          ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • z) (-z)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • z) (-z)‖ₑ :=
            lintegral_mono_set Ioc_subset_Icc_self
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ‖z‖ * ‖fderiv ℝ w (x - s • z)‖ₑ := by
            refine lintegral_mono fun s ↦ ?_
            calc
              ‖fderiv ℝ w (x - s • z) (-z)‖ₑ ≤ ‖fderiv ℝ w (x - s • z)‖ₑ * ‖-z‖ₑ :=
                ContinuousLinearMap.le_opENorm _ _
              _ = ENNReal.ofReal ‖z‖ * ‖fderiv ℝ w (x - s • z)‖ₑ := by
                rw [enorm_neg, mul_comm, ofReal_norm]
      _ = ENNReal.ofReal ‖z‖ * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • z)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hmeas : AEMeasurable (Function.uncurry fun x (s : ℝ) ↦ ‖fderiv ℝ w (x - s • z)‖ₑ)
      ((volume.restrict Q).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (hcont.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).enorm.aemeasurable
  have htr : ∀ s ∈ Icc (0 : ℝ) 1, ∫⁻ x in Q, ‖fderiv ℝ w (x - s • z)‖ₑ ≤ M := fun s hs ↦
    ((measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) (s • z)).setLIntegral_comp_emb
      (measurableEmbedding_subRight (s • z)) (fun y ↦ ‖fderiv ℝ w y‖ₑ) Q).le.trans (hM s hs)
  calc
    ∫⁻ x in Q, ‖w (x - z) - w x‖ₑ
        ≤ ∫⁻ x in Q, ENNReal.ofReal ‖z‖ * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • z)‖ₑ :=
          lintegral_mono hpt
    _ = ENNReal.ofReal ‖z‖ * ∫⁻ x in Q, ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • z)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ‖z‖ * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x in Q, ‖fderiv ℝ w (x - s • z)‖ₑ := by
          rw [lintegral_lintegral_swap hmeas]
    _ ≤ ENNReal.ofReal ‖z‖ * ∫⁻ _ in Icc (0 : ℝ) 1, M :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc htr)
    _ = ENNReal.ofReal ‖z‖ * M := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

private theorem translate_sub_lintegral_le_of_tendsto
    {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) (C : ℝ≥0∞)
    (hF : AEStronglyMeasurable F volume) (hw : ∀ j, AEStronglyMeasurable (w j) volume)
    (he : Tendsto (fun j ↦ ∫⁻ x, ‖w j x - F x‖ₑ) atTop (𝓝 0))
    (hC : ∀ j, ∫⁻ x in Q, ‖w j (x - z) - w j x‖ₑ ≤ C) :
    ∫⁻ x in Q, ‖F (x - z) - F x‖ₑ ≤ C := by
  have hT : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ x - z) volume volume :=
    measurePreserving_sub_right volume z
  have hbound : ∀ j, ∫⁻ x in Q, ‖F (x - z) - F x‖ₑ ≤
      (∫⁻ x, ‖w j x - F x‖ₑ) + C + ∫⁻ x, ‖w j x - F x‖ₑ := by
    intro j
    have hFz : AEStronglyMeasurable (fun x ↦ F (x - z)) volume := hF.comp_measurePreserving hT
    have hwz : AEStronglyMeasurable (fun x ↦ w j (x - z)) volume :=
      (hw j).comp_measurePreserving hT
    have ha : AEMeasurable (fun x ↦ ‖F (x - z) - w j (x - z)‖ₑ) (volume.restrict Q) :=
      (hFz.sub hwz).enorm.restrict
    have hab : AEMeasurable (fun x ↦ ‖F (x - z) - w j (x - z)‖ₑ + ‖w j (x - z) - w j x‖ₑ)
        (volume.restrict Q) :=
      ha.add (hwz.sub (hw j)).enorm.restrict
    have htr : ∫⁻ x, ‖F (x - z) - w j (x - z)‖ₑ = ∫⁻ x, ‖w j x - F x‖ₑ :=
      calc
        ∫⁻ x, ‖F (x - z) - w j (x - z)‖ₑ = ∫⁻ y, ‖F y - w j y‖ₑ :=
          lintegral_sub_right_eq_self (fun y ↦ ‖F y - w j y‖ₑ) z
        _ = ∫⁻ y, ‖w j y - F y‖ₑ := lintegral_congr fun y ↦ enorm_sub_rev _ _
    calc
      ∫⁻ x in Q, ‖F (x - z) - F x‖ₑ
          ≤ ∫⁻ x in Q, (‖F (x - z) - w j (x - z)‖ₑ + ‖w j (x - z) - w j x‖ₑ +
              ‖w j x - F x‖ₑ) := by
            refine lintegral_mono fun x ↦ ?_
            have h : F (x - z) - F x =
                (F (x - z) - w j (x - z)) + (w j (x - z) - w j x) + (w j x - F x) := by ring
            rw [h]
            exact enorm_add₃_le
      _ = (∫⁻ x in Q, ‖F (x - z) - w j (x - z)‖ₑ) + (∫⁻ x in Q, ‖w j (x - z) - w j x‖ₑ) +
            ∫⁻ x in Q, ‖w j x - F x‖ₑ := by
          rw [lintegral_add_left' hab, lintegral_add_left' ha]
      _ ≤ (∫⁻ x, ‖w j x - F x‖ₑ) + C + ∫⁻ x, ‖w j x - F x‖ₑ :=
          add_le_add (add_le_add ((setLIntegral_le_lintegral Q _).trans htr.le) (hC j))
            (setLIntegral_le_lintegral Q _)
  have hlim : Tendsto (fun j ↦ (∫⁻ x, ‖w j x - F x‖ₑ) + C + ∫⁻ x, ‖w j x - F x‖ₑ) atTop
      (𝓝 C) := by
    have h := (he.add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C))).add he
    rwa [zero_add, add_zero] at h
  exact ge_of_tendsto' hlim hbound

private theorem convolution_sub_lintegral_le_of_translate
    {n : ℕ} (F ρ : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (σ : ℝ) (C : ℝ≥0∞)
    (hF : Integrable F volume) (hρc : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hρs : Function.support ρ ⊆ ball 0 σ) (hρi : ∫ x, ρ x = 1)
    (hT : ∀ t : EuclideanSpace ℝ (Fin n), ‖t‖ < σ → ∫⁻ x in Q, ‖F (x - t) - F x‖ₑ ≤ C) :
    ∫⁻ x in Q, ‖convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x - F x‖ₑ ≤ C := by
  have hρcs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) σ)
      (hρs.trans ball_subset_closedBall)
  have hρint : Integrable ρ volume := hρc.integrable_of_hasCompactSupport hρcs
  have hpt : ∀ x, ‖convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x - F x‖ₑ ≤
      ∫⁻ t, ‖ρ t‖ₑ * ‖F (x - t) - F x‖ₑ := by
    intro x
    have h1 : Integrable (fun t ↦ ρ t * F (x - t)) volume := by
      simpa [ConvolutionExistsAt] using
        hρcs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρc hF.locallyIntegrable x
    have h2 : Integrable (fun t ↦ ρ t * F x) volume := hρint.mul_const _
    have heq : convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x - F x =
        ∫ t, (ρ t * F (x - t) - ρ t * F x) := by
      rw [integral_sub h1 h2, integral_mul_const, hρi, one_mul, convolution_lsmul]
      simp only [smul_eq_mul]
    rw [heq]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun t ↦ ?_
    rw [← mul_sub, enorm_mul]
  have hmeas : AEMeasurable (Function.uncurry fun x t ↦ ‖ρ t‖ₑ * ‖F (x - t) - F x‖ₑ)
      ((volume.restrict Q).prod volume) := by
    have hsub : Measure.QuasiMeasurePreserving
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 - p.2)
        (volume.prod volume) volume :=
      quasiMeasurePreserving_sub_of_right_invariant volume volume
    have hA : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ F (p.1 - p.2) - F p.1)
        (volume.prod volume) :=
      (hF.aestronglyMeasurable.comp_quasiMeasurePreserving hsub).sub
        (hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    have hB : AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖ρ p.2‖ₑ * ‖F (p.1 - p.2) - F p.1‖ₑ)
        (volume.prod volume) :=
      (hρc.measurable.enorm.comp measurable_snd).aemeasurable.mul hA.enorm
    exact hB.mono_ac ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
      Measure.AbsolutelyContinuous.rfl)
  have hρ1 : ∫⁻ t, ‖ρ t‖ₑ = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hρint (Eventually.of_forall hρn)
    rw [hρi, ENNReal.ofReal_one] at h1
    rw [h1]
    exact lintegral_congr fun t ↦ Real.enorm_eq_ofReal (hρn t)
  calc
    ∫⁻ x in Q, ‖convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume x - F x‖ₑ
        ≤ ∫⁻ x in Q, ∫⁻ t, ‖ρ t‖ₑ * ‖F (x - t) - F x‖ₑ := lintegral_mono hpt
    _ = ∫⁻ t, ∫⁻ x in Q, ‖ρ t‖ₑ * ‖F (x - t) - F x‖ₑ := lintegral_lintegral_swap hmeas
    _ = ∫⁻ t, ‖ρ t‖ₑ * ∫⁻ x in Q, ‖F (x - t) - F x‖ₑ :=
        lintegral_congr fun t ↦ lintegral_const_mul' _ _ enorm_ne_top
    _ ≤ ∫⁻ t, ‖ρ t‖ₑ * C := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : ρ t = 0
        · simp [ht]
        · gcongr
          exact hT t (mem_ball_zero_iff.1 (hρs ht))
    _ = (∫⁻ t, ‖ρ t‖ₑ) * C := lintegral_mul_const'' _ hρint.aestronglyMeasurable.enorm
    _ = C := by rw [hρ1, one_mul]

private theorem poincare_level_set_lintegral_le
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ β c : ℝ) (hU : MeasurableSet U) (hu : AEMeasurable u (volume.restrict U))
    (hθ : 0 < θ)
    (hlev : ENNReal.ofReal θ * volume U ≤
      min (volume {x ∈ U | β ≤ u x}) (volume {x ∈ U | u x ≤ β})) :
    ∫⁻ x in U, ‖u x - β‖ₑ ≤ ENNReal.ofReal (1 + θ⁻¹) * ∫⁻ x in U, ‖u x - c‖ₑ := by
  have h1 : ∫⁻ x in U, ‖u x - β‖ₑ ≤ (∫⁻ x in U, ‖u x - c‖ₑ) + ‖c - β‖ₑ * volume U :=
    calc
      ∫⁻ x in U, ‖u x - β‖ₑ ≤ ∫⁻ x in U, (‖u x - c‖ₑ + ‖c - β‖ₑ) :=
          lintegral_mono fun x ↦ by
            simpa only [sub_add_sub_cancel] using enorm_add_le (u x - c) (c - β)
      _ = (∫⁻ x in U, ‖u x - c‖ₑ) + ‖c - β‖ₑ * volume U := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hlevel : ENNReal.ofReal θ * volume U ≤ volume ({x | ‖c - β‖ₑ ≤ ‖u x - c‖ₑ} ∩ U) := by
    rcases le_or_gt c β with hcb | hbc
    · have hsub : {x ∈ U | β ≤ u x} ⊆ {x | ‖c - β‖ₑ ≤ ‖u x - c‖ₑ} ∩ U := fun x hx ↦ by
        refine ⟨?_, hx.1⟩
        change ‖c - β‖ₑ ≤ ‖u x - c‖ₑ
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_sub_comm c β,
          abs_of_nonneg (sub_nonneg.2 hcb)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hx.2, le_abs_self (u x - c)])
      exact (hlev.trans (min_le_left _ _)).trans (measure_mono hsub)
    · have hsub : {x ∈ U | u x ≤ β} ⊆ {x | ‖c - β‖ₑ ≤ ‖u x - c‖ₑ} ∩ U := fun x hx ↦ by
        refine ⟨?_, hx.1⟩
        change ‖c - β‖ₑ ≤ ‖u x - c‖ₑ
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_pos (sub_pos.2 hbc)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hx.2, neg_le_abs (u x - c)])
      exact (hlev.trans (min_le_right _ _)).trans (measure_mono hsub)
  have h2 : ‖c - β‖ₑ * (ENNReal.ofReal θ * volume U) ≤ ∫⁻ x in U, ‖u x - c‖ₑ :=
    calc
      ‖c - β‖ₑ * (ENNReal.ofReal θ * volume U)
          ≤ ‖c - β‖ₑ * volume ({x | ‖c - β‖ₑ ≤ ‖u x - c‖ₑ} ∩ U) := by gcongr
      _ = ‖c - β‖ₑ * (volume.restrict U) {x | ‖c - β‖ₑ ≤ ‖u x - c‖ₑ} := by
          rw [Measure.restrict_apply' hU]
      _ ≤ ∫⁻ x in U, ‖u x - c‖ₑ := mul_meas_ge_le_lintegral₀ (hu.sub_const c).enorm _
  have hinv : ENNReal.ofReal θ⁻¹ * ENNReal.ofReal θ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hθ.le), inv_mul_cancel₀ hθ.ne', ENNReal.ofReal_one]
  have h3 : ‖c - β‖ₑ * volume U ≤ ENNReal.ofReal θ⁻¹ * ∫⁻ x in U, ‖u x - c‖ₑ :=
    calc
      ‖c - β‖ₑ * volume U
          = ENNReal.ofReal θ⁻¹ * ENNReal.ofReal θ * (‖c - β‖ₑ * volume U) := by
            rw [hinv, one_mul]
      _ = ENNReal.ofReal θ⁻¹ * (‖c - β‖ₑ * (ENNReal.ofReal θ * volume U)) := by ring
      _ ≤ ENNReal.ofReal θ⁻¹ * ∫⁻ x in U, ‖u x - c‖ₑ := by gcongr
  calc
    ∫⁻ x in U, ‖u x - β‖ₑ ≤ (∫⁻ x in U, ‖u x - c‖ₑ) + ‖c - β‖ₑ * volume U := h1
    _ ≤ (∫⁻ x in U, ‖u x - c‖ₑ) + ENNReal.ofReal θ⁻¹ * ∫⁻ x in U, ‖u x - c‖ₑ := by gcongr
    _ = ENNReal.ofReal (1 + θ⁻¹) * ∫⁻ x in U, ‖u x - c‖ₑ := by
        rw [ENNReal.ofReal_add zero_le_one (inv_nonneg.2 hθ.le), ENNReal.ofReal_one, add_mul,
          one_mul]

private theorem convex_poincare_smooth_lintegral_le
    {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hO : IsOpen O) (hOb : Bornology.IsBounded O) (hOc : Convex ℝ O) (hw : ContDiff ℝ 1 w) :
    ∫⁻ x in O, ‖w x - (volume O).toReal⁻¹ * ∫ y in O, w y‖ₑ ≤
      ENNReal.ofReal (2 ^ n * Metric.diam O) * ∫⁻ x in O, ‖fderiv ℝ w x‖ₑ := by
  rcases O.eq_empty_or_nonempty with rfl | hne
  · simp
  have dil : ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (a : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      0 < s → ∫⁻ y, F (a + s • y) = ENNReal.ofReal ((s ^ n)⁻¹) * ∫⁻ y, F y := by
    intro F a s hs
    have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hs.ne'
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs n))] at hmap
    have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin n) ↦ s • y) :=
      (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding
    calc
      ∫⁻ y, F (a + s • y)
          = ∫⁻ z, F (a + z) ∂(Measure.map (fun y : EuclideanSpace ℝ (Fin n) ↦ s • y) volume) := by
          rw [hemb.lintegral_map]
      _ = ENNReal.ofReal ((s ^ n)⁻¹) * ∫⁻ z, F (a + z) := by
          rw [hmap, lintegral_smul_measure]; rfl
      _ = ENNReal.ofReal ((s ^ n)⁻¹) * ∫⁻ y, F y := by
          rw [lintegral_add_left_eq_self]
  have half : ∀ s : ℝ, 1 / 2 ≤ s → ENNReal.ofReal ((s ^ n)⁻¹) ≤ 2 ^ n := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have h1 : s⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
    calc
      ENNReal.ofReal ((s ^ n)⁻¹) ≤ ENNReal.ofReal (2 ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) h1 n
      _ = 2 ^ n := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have seg : ∀ x y : EuclideanSpace ℝ (Fin n), ‖w x - w y‖ₑ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • (y - x))‖ₑ * ‖y - x‖ₑ := by
    intro x y
    have hdiff : Differentiable ℝ w := hw.differentiable one_ne_zero
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ w (x + t • (y - x)))
        (fderiv ℝ w (x + t • (y - x)) (y - x)) t := by
      intro t _
      have hg : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact (hdiff _).hasFDerivAt.comp_hasDerivAt t hg
    have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ w (x + t • (y - x)) (y - x))
        volume 0 1 := by
      have hcont : Continuous (fun z ↦ fderiv ℝ w z) := hw.continuous_fderiv one_ne_zero
      apply Continuous.intervalIntegrable
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le zero_le_one] at hftc
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
    calc
      ‖w x - w y‖ₑ = ‖w y - w x‖ₑ := by rw [← enorm_neg, neg_sub]
      _ = ‖∫ t in Ioc (0 : ℝ) 1, fderiv ℝ w (x + t • (y - x)) (y - x)‖ₑ := by rw [hftc]
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • (y - x)) (y - x)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • (y - x))‖ₑ * ‖y - x‖ₑ := by
          apply lintegral_mono
          intro t
          exact ContinuousLinearMap.le_opENorm _ _
  have double : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, Measurable F →
      ∫⁻ x in O, ∫⁻ y in O, ∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x)) ≤
        2 ^ n * (∫⁻ z, F z) * volume O := by
    intro F hF
    have swap1 : ∀ x, ∫⁻ y in O, ∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x)) =
        ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in O, F (x + t • (y - x)) := by
      intro x
      apply lintegral_lintegral_swap
      exact (hF.comp (by fun_prop)).aemeasurable
    have swap2 : ∫⁻ x in O, ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in O, F (x + t • (y - x)) =
        ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in O, ∫⁻ y in O, F (x + t • (y - x)) := by
      apply lintegral_lintegral_swap
      exact (Measurable.lintegral_prod_right'
        (f := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) ↦
          F (q.1.1 + q.1.2 • (q.2 - q.1.1)))
        (hF.comp (by fun_prop))).aemeasurable
    rw [lintegral_congr swap1, swap2]
    have hJ : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ x in O, ∫⁻ y in O, F (x + t • (y - x)) ≤
        2 ^ n * (∫⁻ z, F z) * volume O := by
      intro t ht
      by_cases h2 : 1 / 2 ≤ t
      · calc
          ∫⁻ x in O, ∫⁻ y in O, F (x + t • (y - x))
              ≤ ∫⁻ _ in O, 2 ^ n * ∫⁻ z, F z := by
                apply lintegral_mono; intro x
                calc
                  ∫⁻ y in O, F (x + t • (y - x)) ≤ ∫⁻ y, F (x + t • (y - x)) :=
                    setLIntegral_le_lintegral _ _
                  _ = ∫⁻ y, F ((1 - t) • x + t • y) := by
                    congr 1; ext y; congr 1; module
                  _ = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ z, F z := dil F ((1 - t) • x) t ht.1
                  _ ≤ 2 ^ n * ∫⁻ z, F z := by gcongr; exact half t h2
          _ = 2 ^ n * (∫⁻ z, F z) * volume O := setLIntegral_const _ _
      · push Not at h2
        have hm : Measurable
            (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦ F (x + t • (y - x))) :=
          hF.comp (by fun_prop)
        rw [lintegral_lintegral_swap hm.aemeasurable]
        calc
          ∫⁻ y in O, ∫⁻ x in O, F (x + t • (y - x))
              ≤ ∫⁻ _ in O, 2 ^ n * ∫⁻ z, F z := by
                apply lintegral_mono; intro y
                calc
                  ∫⁻ x in O, F (x + t • (y - x)) ≤ ∫⁻ x, F (x + t • (y - x)) :=
                    setLIntegral_le_lintegral _ _
                  _ = ∫⁻ x, F (t • y + (1 - t) • x) := by
                    congr 1; ext x; congr 1; module
                  _ = ENNReal.ofReal (((1 - t) ^ n)⁻¹) * ∫⁻ z, F z :=
                    dil F (t • y) (1 - t) (by linarith)
                  _ ≤ 2 ^ n * ∫⁻ z, F z := by gcongr; exact half (1 - t) (by linarith)
          _ = 2 ^ n * (∫⁻ z, F z) * volume O := setLIntegral_const _ _
    calc
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in O, ∫⁻ y in O, F (x + t • (y - x))
          ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, 2 ^ n * (∫⁻ z, F z) * volume O :=
          setLIntegral_mono' measurableSet_Ioc hJ
      _ = 2 ^ n * (∫⁻ z, F z) * volume O := by
          rw [setLIntegral_const, Real.volume_Ioc]; simp
  have hm0 : volume O ≠ 0 := (hO.measure_pos volume hne).ne'
  have hmt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have hwint : IntegrableOn w O volume :=
    (hw.continuous.continuousOn.integrableOn_compact hOb.isCompact_closure).mono_set subset_closure
  have mean : ∀ x, ‖w x - (volume O).toReal⁻¹ * ∫ y in O, w y‖ₑ ≤
      (volume O)⁻¹ * ∫⁻ y in O, ‖w x - w y‖ₑ := by
    intro x
    have hI : ∫ y in O, (w x - w y) = (volume O).toReal * w x - ∫ y in O, w y := by
      rw [integral_sub (integrableOn_const (C := w x) hmt) hwint, setIntegral_const, smul_eq_mul,
        measureReal_def]
    have hmR : (volume O).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hm0, hmt⟩
    have key : w x - (volume O).toReal⁻¹ * ∫ y in O, w y =
        (volume O).toReal⁻¹ * ∫ y in O, (w x - w y) := by
      rw [hI]; field_simp
    have hinv : ‖(volume O).toReal⁻¹‖ₑ = (volume O)⁻¹ := by
      rw [Real.enorm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg), ← ENNReal.toReal_inv,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hm0)]
    rw [key, enorm_mul, hinv]
    gcongr
    exact enorm_integral_le_lintegral_enorm _
  have hcont : Continuous (fun z ↦ fderiv ℝ w z) := hw.continuous_fderiv one_ne_zero
  set F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := O.indicator (fun z ↦ ‖fderiv ℝ w z‖ₑ) with hFdef
  have hF : Measurable F := (hcont.enorm.measurable).indicator hO.measurableSet
  have hFint : ∫⁻ z, F z = ∫⁻ x in O, ‖fderiv ℝ w x‖ₑ := lintegral_indicator hO.measurableSet _
  set D := Metric.diam O with hD
  have hseg : ∀ x ∈ O, ∀ y ∈ O, ‖w x - w y‖ₑ ≤
      ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x)) := by
    intro x hx y hy
    calc
      ‖w x - w y‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • (y - x))‖ₑ * ‖y - x‖ₑ :=
          seg x y
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal D * F (x + t • (y - x)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          have hmem : x + t • (y - x) ∈ O := hOc.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2⟩
          rw [hFdef, indicator_of_mem hmem, mul_comm]
          gcongr
          rw [← ofReal_norm, ← dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal (dist_le_diam_of_mem hOb hy hx)
      _ = ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hstar : ∫⁻ x in O, ∫⁻ y in O, ‖w x - w y‖ₑ ≤
      ENNReal.ofReal D * (2 ^ n * (∫⁻ z, F z) * volume O) := by
    calc
      ∫⁻ x in O, ∫⁻ y in O, ‖w x - w y‖ₑ
          ≤ ∫⁻ x in O, ∫⁻ y in O, ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x)) := by
            apply setLIntegral_mono' hO.measurableSet; intro x hx
            apply setLIntegral_mono' hO.measurableSet; intro y hy
            exact hseg x hx y hy
      _ = ENNReal.ofReal D * ∫⁻ x in O, ∫⁻ y in O, ∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; ext x
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal D * (2 ^ n * (∫⁻ z, F z) * volume O) := by
            gcongr; exact double F hF
  calc
    ∫⁻ x in O, ‖w x - (volume O).toReal⁻¹ * ∫ y in O, w y‖ₑ
        ≤ ∫⁻ x in O, (volume O)⁻¹ * ∫⁻ y in O, ‖w x - w y‖ₑ := lintegral_mono mean
    _ = (volume O)⁻¹ * ∫⁻ x in O, ∫⁻ y in O, ‖w x - w y‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm0)
    _ ≤ (volume O)⁻¹ * (ENNReal.ofReal D * (2 ^ n * (∫⁻ z, F z) * volume O)) := by gcongr
    _ = ((volume O)⁻¹ * volume O) * (2 ^ n * ENNReal.ofReal D * ∫⁻ z, F z) := by ring
    _ = ENNReal.ofReal (2 ^ n * D) * ∫⁻ x in O, ‖fderiv ℝ w x‖ₑ := by
        rw [ENNReal.inv_mul_cancel hm0 hmt, one_mul, hFint, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

private theorem convex_open_exists_inner_exhaustion
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hconv : Convex ℝ U) :
    ∃ (O : ℕ → Set (EuclideanSpace ℝ (Fin n))) (σ : ℕ → ℝ),
      Monotone O ∧ ⋃ j, O j = U ∧ Tendsto σ atTop (𝓝 0) ∧
      ∀ j, IsOpen (O j) ∧ Convex ℝ (O j) ∧ 0 < σ j ∧ ∀ x ∈ O j, closedBall x (σ j) ⊆ U := by
  have hσpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j ↦ by positivity
  have hσanti : ∀ i j : ℕ, i ≤ j → 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := fun i j hij ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  by_cases hUniv : U = univ
  · subst hUniv
    exact ⟨fun _ ↦ univ, fun j ↦ 1 / ((j : ℝ) + 1), monotone_const, iUnion_const _,
      tendsto_one_div_add_atTop_nhds_zero_nat,
      fun j ↦ ⟨isOpen_univ, convex_univ, hσpos j, fun _ _ ↦ subset_univ _⟩⟩
  have hne : (Uᶜ).Nonempty := nonempty_compl.2 hUniv
  have hcl : IsClosed Uᶜ := hU.isClosed_compl
  have key : ∀ x z : EuclideanSpace ℝ (Fin n), dist x z < infDist x Uᶜ → z ∈ U := fun x z h ↦
    notMem_compl_iff.1 (notMem_of_dist_lt_infDist h)
  refine ⟨fun j ↦ {x | 1 / ((j : ℝ) + 1) < infDist x Uᶜ}, fun j ↦ 1 / ((j : ℝ) + 1), ?_, ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun j ↦ ⟨?_, ?_, hσpos j, ?_⟩⟩
  · intro i j hij x hx
    exact (hσanti i j hij).trans_lt hx
  · ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj⟩
      exact key x x (by rw [dist_self]; exact (hσpos j).trans hj)
    · intro hx
      exact exists_nat_one_div_lt ((hcl.notMem_iff_infDist_pos hne).1 (notMem_compl_iff.2 hx))
  · exact isOpen_lt continuous_const (continuous_infDist_pt _)
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    refine (lt_min hx hy).trans_le ((le_infDist hne).2 fun p hp ↦ not_lt.1 fun hlt ↦ hp ?_)
    rw [dist_comm, dist_eq_norm] at hlt
    have hxv : x + (p - (a • x + b • y)) ∈ U := key x _ (by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      exact hlt.trans_le (min_le_left _ _))
    have hyv : y + (p - (a • x + b • y)) ∈ U := key y _ (by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      exact hlt.trans_le (min_le_right _ _))
    have hcomb : a • (x + (p - (a • x + b • y))) + b • (y + (p - (a • x + b • y))) = p := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, add_sub_cancel]
    exact hcomb ▸ hconv hxv hyv ha hb hab
  · intro x hx p hp
    rw [mem_closedBall, dist_comm] at hp
    exact key x p (hp.trans_lt hx)

private theorem mean_oscillation_lintegral_le_of_approx
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (O : ℕ → Set (EuclideanSpace ℝ (Fin n))) (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0∞)
    (hUfin : volume U < ⊤) (hu : IntegrableOn u U volume)
    (hOm : ∀ j, MeasurableSet (O j)) (hOmono : Monotone O) (hOU : ⋃ j, O j = U)
    (hw : ∀ j, IntegrableOn (w j) (O j) volume)
    (he : Tendsto (fun j ↦ ∫⁻ x in O j, ‖w j x - u x‖ₑ) atTop (𝓝 0))
    (hK : ∀ j, ∫⁻ x in O j, ‖w j x - (volume (O j)).toReal⁻¹ * ∫ y in O j, w j y‖ₑ ≤ K) :
    ∫⁻ x in U, ‖u x - (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ ≤ K := by
  have hsub : ∀ j, O j ⊆ U := fun j ↦ hOU ▸ subset_iUnion O j
  by_cases hU0 : volume U = 0
  · rw [setLIntegral_measure_zero U _ hU0]
    exact zero_le
  have hmeas : Tendsto (fun j ↦ (volume (O j)).toReal) atTop (𝓝 (volume U).toReal) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) hOmono
    rw [hOU] at h
    exact (ENNReal.tendsto_toReal hUfin.ne).comp h
  have hint_u : Tendsto (fun j ↦ ∫ y in O j, u y) atTop (𝓝 (∫ y in U, u y)) := by
    have h := tendsto_setIntegral_of_monotone (μ := volume) (f := u) hOm hOmono (hOU.symm ▸ hu)
    rwa [hOU] at h
  have hdiff : Tendsto (fun j ↦ (∫ y in O j, w j y) - ∫ y in O j, u y) atTop (𝓝 0) := by
    refine tendsto_zero_iff_enorm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun j ↦ zero_le)
        (fun j ↦ ?_))
    change ‖(∫ y in O j, w j y) - ∫ y in O j, u y‖ₑ ≤ ∫⁻ x in O j, ‖w j x - u x‖ₑ
    rw [← integral_sub (hw j) (hu.mono_set (hsub j))]
    exact enorm_integral_le_lintegral_enorm _
  have hint_w : Tendsto (fun j ↦ ∫ y in O j, w j y) atTop (𝓝 (∫ y in U, u y)) := by
    simpa using hdiff.add hint_u
  have hM : (volume U).toReal ≠ 0 := (ENNReal.toReal_pos hU0 hUfin.ne).ne'
  have hc : Tendsto (fun j ↦ (volume (O j)).toReal⁻¹ * ∫ y in O j, w j y) atTop
      (𝓝 ((volume U).toReal⁻¹ * ∫ y in U, u y)) := (hmeas.inv₀ hM).mul hint_w
  have hc' : Tendsto (fun j ↦ ‖(volume (O j)).toReal⁻¹ * (∫ y in O j, w j y) -
      (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ * volume U) atTop (𝓝 0) := by
    have h1 := tendsto_zero_iff_enorm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hc)
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hUfin.ne)
  have hr := he.add hc'
  rw [add_zero] at hr
  have hbound : ∀ j, ∫⁻ x in O j, ‖u x - (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ ≤
      K + ((∫⁻ x in O j, ‖w j x - u x‖ₑ) + ‖(volume (O j)).toReal⁻¹ * (∫ y in O j, w j y) -
        (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ * volume U) := by
    intro j
    set ub := (volume U).toReal⁻¹ * ∫ y in U, u y
    set cj := (volume (O j)).toReal⁻¹ * ∫ y in O j, w j y
    have hpt : ∀ x, ‖u x - ub‖ₑ ≤ ‖w j x - u x‖ₑ + (‖w j x - cj‖ₑ + ‖cj - ub‖ₑ) := by
      intro x
      calc
        ‖u x - ub‖ₑ = ‖-(w j x - u x) + ((w j x - cj) + (cj - ub))‖ₑ := by congr 1; ring
        _ ≤ ‖-(w j x - u x)‖ₑ + ‖(w j x - cj) + (cj - ub)‖ₑ := enorm_add_le _ _
        _ ≤ ‖w j x - u x‖ₑ + (‖w j x - cj‖ₑ + ‖cj - ub‖ₑ) := by
          rw [enorm_neg]
          gcongr
          exact enorm_add_le _ _
    have hae : AEMeasurable (fun x ↦ ‖w j x - u x‖ₑ) (volume.restrict (O j)) :=
      ((hw j).sub (hu.mono_set (hsub j))).aemeasurable.enorm
    calc
      ∫⁻ x in O j, ‖u x - ub‖ₑ
          ≤ ∫⁻ x in O j, ‖w j x - u x‖ₑ + (‖w j x - cj‖ₑ + ‖cj - ub‖ₑ) := lintegral_mono hpt
      _ = (∫⁻ x in O j, ‖w j x - u x‖ₑ) +
            ((∫⁻ x in O j, ‖w j x - cj‖ₑ) + ‖cj - ub‖ₑ * volume (O j)) := by
          rw [lintegral_add_left' hae, lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ (∫⁻ x in O j, ‖w j x - u x‖ₑ) + (K + ‖cj - ub‖ₑ * volume U) := by
          gcongr
          · exact hK j
          · exact hsub j
      _ = K + ((∫⁻ x in O j, ‖w j x - u x‖ₑ) + ‖cj - ub‖ₑ * volume U) := add_left_comm _ _ _
  have hO : ∀ j, ∫⁻ x in O j, ‖u x - (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ ≤ K := by
    intro j
    have hlim := (tendsto_const_nhds (x := K)).add hr
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    exact (lintegral_mono_set (hOmono hk)).trans (hbound k)
  calc
    ∫⁻ x in U, ‖u x - (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ
        = ∫⁻ x in ⋃ j, O j, ‖u x - (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ := by rw [hOU]
    _ = ⨆ j, ∫⁻ x in O j, ‖u x - (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ :=
        setLIntegral_iUnion_of_directed _ hOmono.directed_le
    _ ≤ K := iSup_le hO

private theorem mollifier_sub_lintegral_le
    {n : ℕ} (W Q : Set (EuclideanSpace ℝ (Fin n))) (u ρ : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (hW : IsOpen W) (hu : IntegrableOn u W volume) (hQ : MeasurableSet Q)
    (hρc : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρs : Function.support ρ ⊆ ball 0 σ)
    (hρi : ∫ x, ρ x = 1) (hQW : ∀ x ∈ Q, closedBall x σ ⊆ W) :
    ∫⁻ x in Q, ‖convolution ρ (W.indicator u) (ContinuousLinearMap.lsmul ℝ ℝ) volume x - u x‖ₑ ≤
      ENNReal.ofReal σ * variationOn u W := by
  have hF : Integrable (W.indicator u) volume := (integrable_indicator_iff hW.measurableSet).2 hu
  have hσ : 0 < σ := by
    by_contra hσ
    have hρ0 : ρ = 0 :=
      Function.support_eq_empty_iff.1 (subset_eq_empty hρs (ball_eq_empty.2 (not_lt.1 hσ)))
    simp [hρ0] at hρi
  have htrans : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < σ →
      ∫⁻ x in Q, ‖W.indicator u (x - z) - W.indicator u x‖ₑ ≤
        ENNReal.ofReal ‖z‖ * variationOn u W := by
    intro z hz
    set τ : ℕ → ℝ := fun j ↦ (σ - ‖z‖) / (j + 2)
    have hτpos : ∀ j, 0 < τ j := fun j ↦ div_pos (sub_pos.2 hz) (by positivity)
    have hτle : ∀ j, τ j ≤ σ - ‖z‖ := fun j ↦
      div_le_self (sub_pos.2 hz).le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have hτlim : Tendsto τ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    let c : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun j ↦
      ⟨τ j / 2, τ j, half_pos (hτpos j), half_lt_self (hτpos j)⟩
    set ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦ (c j).normed volume
    have hψs : ∀ j, Function.support (ψ j) ⊆ ball 0 (τ j) := fun j ↦
      (c j).support_normed_eq.subset
    set w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun j ↦ convolution (ψ j) (W.indicator u) (ContinuousLinearMap.lsmul ℝ ℝ) volume
    have hwc : ∀ j, ContDiff ℝ 1 (w j) := fun j ↦
      (c j).hasCompactSupport_normed.contDiff_convolution_left _ (c j).contDiff_normed
        hF.locallyIntegrable
    have hgrad : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
        ∫⁻ y in (fun x ↦ x - s • z) '' Q, ‖fderiv ℝ (w j) y‖ₑ ≤ variationOn u W := by
      intro j s hs
      refine lintegral_norm_fderiv_mollifier_le_variationOn hW hu
        (c j).contDiff_normed (c j).nonneg_normed (hψs j) (c j).integral_normed ?_
      rintro _ ⟨x, hx, rfl⟩
      refine (closedBall_subset_closedBall' (?_ : τ j + dist (x - s • z) x ≤ σ)).trans (hQW x hx)
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [hτle j, hs.2, norm_nonneg z]
    exact translate_sub_lintegral_le_of_tendsto (W.indicator u) w Q z _
      hF.aestronglyMeasurable (fun j ↦ (hwc j).continuous.aestronglyMeasurable)
      (mollifier_tendsto_lintegral_of_integrable hF
        (fun j ↦ (c j).continuous_normed) (fun j ↦ (c j).nonneg_normed) hψs
        (fun j ↦ (c j).integral_normed) hτlim)
      fun j ↦ translate_sub_lintegral_le_of_fderiv (w j) Q z _ (hwc j) (hgrad j)
  have hconv := convolution_sub_lintegral_le_of_translate (W.indicator u) ρ Q σ
    (ENNReal.ofReal σ * variationOn u W) hF hρc hρn hρs hρi fun t ht ↦
      (htrans t ht).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ht.le) zero_le)
  refine (setLIntegral_congr_fun hQ fun x hx ↦ ?_).trans_le hconv
  simp only [indicator_of_mem (hQW x hx (mem_closedBall_self hσ.le))]

theorem exists_subseq_tendstoLocallyInL1_of_bounded_isLocallyBV
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hBV : ∀ k, IsLocallyBV U (u k))
    (hS : ∀ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W → IsRelativelyCompactIn W U →
      ⨆ k, ((∫⁻ x in W, ‖u k x‖ₑ) + variationOn (u k) W) < ⊤) :
    ∃ (ψ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono ψ ∧ IsLocallyBV U v ∧
      TendstoLocallyInL1 (fun k ↦ u (ψ k)) v U atTop ∧
      ∀ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W → IsRelativelyCompactIn W U →
        variationOn v W ≤ liminf (fun k ↦ variationOn (u (ψ k)) W) atTop := by
  have hU : IsOpen U := (hBV 0).1
  have hloc : ∀ k, LocallyIntegrableOn (u k) U volume := fun k ↦ (hBV k).2.1
  have hA0 : ∀ W, IsOpen W → IsRelativelyCompactIn W U → ∃ c : ℝ, 0 ≤ c ∧
      ∀ k, (∫⁻ x in W, ‖u k x‖ₑ) ≤ ENNReal.ofReal c ∧
        variationOn (u k) W ≤ ENNReal.ofReal c := fun W _ hWU ↦
    uniform_bounds_of_bounded (hS W ‹_› hWU)
  have hA1 : ∀ Q : Set (EuclideanSpace ℝ (Fin n)), IsCompact Q → Q ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset ℕ, ∀ k, ∃ j ∈ F, (∫⁻ x in Q, ‖u k x - u j x‖ₑ) < ENNReal.ofReal ε := by
    intro Q hQ hQU
    obtain ⟨δ, hδ, hδU⟩ := hQ.exists_cthickening_subset_open hU hQU
    set W := thickening (δ / 2) Q
    have hWo : IsOpen W := isOpen_thickening
    have hWcl : closure W ⊆ cthickening (δ / 2) Q := closure_thickening_subset_cthickening _ _
    have hWU : IsRelativelyCompactIn W U :=
      ⟨hQ.cthickening.of_isClosed_subset isClosed_closure hWcl,
        hWcl.trans ((cthickening_mono (by linarith) Q).trans hδU)⟩
    obtain ⟨c, hc, hcu⟩ := hA0 W hWo hWU
    have hWint : ∀ k, IntegrableOn (u k) W volume := fun k ↦
      ((hloc k).integrableOn_compact_subset hWU.2 hWU.1).mono_set subset_closure
    have hFint : ∀ k, Integrable (W.indicator (u k)) volume := fun k ↦
      (hWint k).integrable_indicator hWo.measurableSet
    have hF1 : ∀ k, (∫ t, |W.indicator (u k) t|) ≤ c := fun k ↦ by
      have h := integral_norm_eq_lintegral_enorm (hFint k).aestronglyMeasurable
      simp only [Real.norm_eq_abs] at h
      rw [h]
      refine ENNReal.toReal_le_of_le_ofReal hc ?_
      simp_rw [enorm_indicator_eq_indicator_enorm]
      rw [lintegral_indicator hWo.measurableSet]
      exact (hcu k).1
    refine lintegral_finite_net_of_lipschitz_approx Q u hQ
      (fun k ↦ (hloc k).integrableOn_compact_subset hQU hQ) fun ε hε ↦ ?_
    set σ := min (δ / 4) (ε / (c + 1))
    have hσ : 0 < σ := lt_min (by positivity) (by positivity)
    have hσδ : σ < δ / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hσc : σ * c ≤ ε := calc
      σ * c ≤ ε / (c + 1) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
    let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨σ / 2, σ, half_pos hσ, half_lt_self hσ⟩
    set ρ : EuclideanSpace ℝ (Fin n) → ℝ := f.normed volume
    have hρcs : HasCompactSupport ρ := f.hasCompactSupport_normed
    have hρC1 : ContDiff ℝ 1 ρ := f.contDiff_normed
    obtain ⟨K, hK⟩ := hρC1.lipschitzWith_of_hasCompactSupport hρcs one_ne_zero
    obtain ⟨A, hA⟩ := f.continuous_normed.bounded_above_of_compact_support hρcs
    have hA' : ∀ x, |ρ x| ≤ A := fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hA x)
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
    refine ⟨A * c, K * c, fun k ↦ convolution ρ (W.indicator (u k))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume, fun k x _ ↦ ?_, fun k x _ y _ ↦ ?_, fun k ↦ ?_⟩
    · exact (convolution_bound_and_lipschitz ρ _ hA' hK (hFint k) x x).1.trans
        (mul_le_mul_of_nonneg_left (hF1 k) hA0)
    · calc
        _ ≤ K * ‖x - y‖ * (∫ t, |W.indicator (u k) t|) :=
            (convolution_bound_and_lipschitz ρ _ hA' hK (hFint k) x y).2
        _ ≤ K * ‖x - y‖ * c := mul_le_mul_of_nonneg_left (hF1 k) (by positivity)
        _ = K * c * ‖x - y‖ := by ring
    · have hball : ∀ x ∈ Q, closedBall x σ ⊆ W := fun x hx y hy ↦
        mem_thickening_iff.2 ⟨x, hx, (mem_closedBall.1 hy).trans_lt hσδ⟩
      calc
        (∫⁻ x in Q, ‖u k x - convolution ρ (W.indicator (u k))
            (ContinuousLinearMap.lsmul ℝ ℝ) volume x‖ₑ)
            = ∫⁻ x in Q, ‖convolution ρ (W.indicator (u k))
                (ContinuousLinearMap.lsmul ℝ ℝ) volume x - u k x‖ₑ :=
              lintegral_congr fun x ↦ enorm_sub_rev _ _
        _ ≤ ENNReal.ofReal σ * variationOn (u k) W :=
            mollifier_sub_lintegral_le W Q (u k) ρ σ hWo (hWint k)
              hQ.isClosed.measurableSet f.continuous_normed f.nonneg_normed
              f.support_normed_eq.subset f.integral_normed hball
        _ ≤ ENNReal.ofReal σ * ENNReal.ofReal c := by gcongr; exact (hcu k).2
        _ = ENNReal.ofReal (σ * c) := (ENNReal.ofReal_mul hσ.le).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hσc
  obtain ⟨ψ, v, hψ, hv, hL1⟩ :=
    exists_subseq_tendstoLocallyInL1_of_finite_nets u hU hloc hA1
  have hlocψ : ∀ᶠ k in atTop, LocallyIntegrableOn (u (ψ k)) U volume :=
    Eventually.of_forall fun k ↦ hloc (ψ k)
  refine ⟨ψ, v, hψ, ?_, hL1, fun W hW hWU ↦ ?_⟩
  · refine isLocallyBV_of_locallyL1_of_uniform_bound hU hv hlocψ hL1
      fun W hW hWU ↦ ?_
    obtain ⟨c, hc, hcu⟩ := hA0 W hW hWU
    exact ⟨c, hc, Eventually.of_forall fun k g hg hgW ↦
      integral_mul_euclideanDivergence_le_of_variationOn_le hc (hcu (ψ k)).2 g hg hgW⟩
  · exact variationOn_le_liminf_of_locallyL1 hv hlocψ hL1 hWU

theorem bv_poincare_inequality_of_convex
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {θ β : ℝ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hR : 0 ≤ R) (hUR : U ⊆ closedBall ξ R) (hu : IntegrableOn u U volume)
    (hθ : 0 < θ)
    (hlevel : ENNReal.ofReal θ * volume U ≤
      min (volume {x ∈ U | β ≤ u x}) (volume {x ∈ U | u x ≤ β})) :
    ∫⁻ x in U, ‖u x - β‖ₑ ≤
      ENNReal.ofReal (2 ^ (n + 1) * (1 + θ⁻¹) * R) * variationOn u U := by
  obtain ⟨O, σ, hOmono, hOU, hσ, hO⟩ := convex_open_exists_inner_exhaustion U hUo hUc
  have hOsub : ∀ j, O j ⊆ U := fun j ↦ hOU ▸ subset_iUnion O j
  obtain ⟨ρ, hρc, hρd, hρn, hρs, hρi, hρcs⟩ : ∃ ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ j, Continuous (ρ j)) ∧ (∀ j (m : ℕ∞), ContDiff ℝ m (ρ j)) ∧
      (∀ j x, 0 ≤ ρ j x) ∧ (∀ j, Function.support (ρ j) ⊆ ball 0 (σ j)) ∧
      (∀ j, ∫ x, ρ j x = 1) ∧ ∀ j, HasCompactSupport (ρ j) := by
    let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun j ↦
      ⟨σ j / 2, σ j, half_pos (hO j).2.2.1, half_lt_self (hO j).2.2.1⟩
    exact ⟨fun j ↦ (φ j).normed volume, fun j ↦ (φ j).continuous_normed,
      fun j _ ↦ (φ j).contDiff_normed, fun j ↦ (φ j).nonneg_normed,
      fun j ↦ (φ j).support_normed_eq.subset, fun j ↦ (φ j).integral_normed,
      fun j ↦ (φ j).hasCompactSupport_normed⟩
  have hF : Integrable (U.indicator u) volume := (integrable_indicator_iff hUo.measurableSet).2 hu
  set w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦
    convolution (ρ j) (U.indicator u) (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hwC : ∀ j, ContDiff ℝ 1 (w j) := fun j ↦
    (hρcs j).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρd j 1)
      hF.locallyIntegrable
  have hwint : ∀ j, IntegrableOn (w j) (O j) volume := fun j ↦
    ((hwC j).continuous.continuousOn.integrableOn_compact
      (hUb.subset (hOsub j)).isCompact_closure).mono_set subset_closure
  have he : Tendsto (fun j ↦ ∫⁻ x in O j, ‖w j x - u x‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (mollifier_tendsto_lintegral_of_integrable hF hρc hρn hρs hρi hσ)
      (fun j ↦ zero_le) fun j ↦ ?_
    calc
      ∫⁻ x in O j, ‖w j x - u x‖ₑ = ∫⁻ x in O j, ‖w j x - U.indicator u x‖ₑ :=
          setLIntegral_congr_fun (hO j).1.measurableSet fun x hx ↦ by
            rw [indicator_of_mem (hOsub j hx)]
      _ ≤ ∫⁻ x, ‖w j x - U.indicator u x‖ₑ := setLIntegral_le_lintegral _ _
  have hdiam : Metric.diam U ≤ 2 * R :=
    (Metric.diam_mono hUR isBounded_closedBall).trans (Metric.diam_closedBall hR)
  have hK : ∀ j, ∫⁻ x in O j, ‖w j x - (volume (O j)).toReal⁻¹ * ∫ y in O j, w j y‖ₑ ≤
      ENNReal.ofReal (2 ^ n * (2 * R)) * variationOn u U := by
    intro j
    calc
      ∫⁻ x in O j, ‖w j x - (volume (O j)).toReal⁻¹ * ∫ y in O j, w j y‖ₑ
          ≤ ENNReal.ofReal (2 ^ n * Metric.diam (O j)) * ∫⁻ x in O j, ‖fderiv ℝ (w j) x‖ₑ :=
            convex_poincare_smooth_lintegral_le (O j) (w j) (hO j).1
              (hUb.subset (hOsub j)) (hO j).2.1 (hwC j)
      _ ≤ ENNReal.ofReal (2 ^ n * (2 * R)) * variationOn u U := by
          gcongr
          · exact (Metric.diam_mono (hOsub j) hUb).trans hdiam
          · exact lintegral_norm_fderiv_mollifier_le_variationOn hUo hu
              (hρd j 2) (hρn j) (hρs j) (hρi j) (hO j).2.2.2
  have hmean := mean_oscillation_lintegral_le_of_approx U u O w _
    hUb.measure_lt_top hu (fun j ↦ (hO j).1.measurableSet) hOmono hOU hwint he hK
  calc
    ∫⁻ x in U, ‖u x - β‖ₑ
        ≤ ENNReal.ofReal (1 + θ⁻¹) * ∫⁻ x in U, ‖u x - (volume U).toReal⁻¹ * ∫ y in U, u y‖ₑ :=
          poincare_level_set_lintegral_le U u θ β _ hUo.measurableSet
            (Integrable.aemeasurable hu) hθ hlevel
    _ ≤ ENNReal.ofReal (1 + θ⁻¹) * (ENNReal.ofReal (2 ^ n * (2 * R)) * variationOn u U) := by
          gcongr
    _ = ENNReal.ofReal (2 ^ (n + 1) * (1 + θ⁻¹) * R) * variationOn u U := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

end DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation
