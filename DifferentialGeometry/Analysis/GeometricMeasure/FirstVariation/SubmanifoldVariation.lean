/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.DivergenceIdentity
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.NormDet
@[expose] public section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation
open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
local notation "Rn" n:max => EuclideanSpace ℝ (Fin n)

def IsAdmissibleDeformation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ∞) (U K : Set E) (φ : ℝ → E → E) : Prop :=
  IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
    ContDiffOn ℝ (r : WithTop ℕ∞) (fun p : ℝ × E ↦ φ p.1 p.2) (Ioo (-1) 1 ×ˢ U) ∧
    (∀ x ∈ U, φ 0 x = x) ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ K → φ t x = x) ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, BijOn (φ t) U U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ (φ t) x)

noncomputable def deformedArea {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (M K : Set E) (φ : ℝ → E → E) (t : ℝ) : ℝ≥0∞ :=
  μHE[n] (φ t '' (M ∩ K))
private noncomputable def areaJacobianT {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) : ℝ :=
  Real.sqrt ((ContinuousLinearMap.adjoint L ∘L L).det)
private theorem areaJacobianT_eq_normDet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) :
    areaJacobianT L = L.toLinearMap.normDet := by
  rw [areaJacobianT]
  have h := ContinuousLinearMap.normDet_sq L
  rw [show ((ContinuousLinearMap.adjoint L ∘L L).det) = L.toLinearMap.normDet ^ 2 by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.symm]
  exact Real.sqrt_sq L.toLinearMap.normDet_nonneg

private noncomputable def tangentSpaceOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) : Submodule ℝ E :=
  by
  classical
  exact if h : y ∈ M then tangentSpace M y h else ⊥

private theorem tangentSpaceOn_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentSpaceOn M y = tangentSpace M y hy := by
  simp [tangentSpaceOn, hy]

private noncomputable def tangentProjectionOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (y : E) : E →L[ℝ] E :=
  by
  classical
  exact if h : y ∈ M then tangentProjection M y h else 0

private theorem tangentProjectionOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentProjectionOn M y = tangentProjection M y hy := by
  simp [tangentProjectionOn, hy]

private noncomputable def normalPartOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y v : E) : E :=
  by
  classical
  exact if h : y ∈ M then normalPart M y h v else 0

private theorem normalPartOn_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) (v : E) :
    normalPartOn M y v = normalPart M y hy v := by
  simp [normalPartOn, hy]

private noncomputable def tangentialDivergenceOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (X : E → E) (y : E) : ℝ :=
  by
  classical
  exact if h : y ∈ M then tangentialDivergence M X y h else 0

private theorem tangentialDivergenceOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M)
    (X : E → E) : tangentialDivergenceOn M X y = tangentialDivergence M X y hy := by
  simp [tangentialDivergenceOn, hy]

private noncomputable def secondVariationIntegrandOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (φ : ℝ → E → E) (y : E) : ℝ := by
  classical
  exact if h : y ∈ M then secondVariationIntegrand M φ y h else 0

private theorem secondVariationIntegrandOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {φ : ℝ → E → E} {y : E}
    (hy : y ∈ M) : secondVariationIntegrandOn M φ y = secondVariationIntegrand M φ y hy := by
  simp [secondVariationIntegrandOn, hy]

private theorem tangentProjectionOn_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) :
    tangentProjectionOn M y = (tangentSpaceOn M y).starProjection := by
  by_cases hy : y ∈ M
  · rw [tangentProjectionOn_of_mem hy, tangentSpaceOn_of_mem hy]
    rfl
  · rw [tangentProjectionOn, dite_eq_right hy, tangentSpaceOn, dite_eq_right hy]
    simp

private theorem continuousOn_tangentProjectionOn {n N : ℕ} {M : Set (Rn N)}
    (hM : IsEuclideanSubmanifold (E := Rn n) 1 M) : ContinuousOn (tangentProjectionOn M) M :=
  (continuousOn_iff_continuous_domRestrict).2
    ((IsEuclideanSubmanifold.tangentProjection_continuous hM).congr
      (fun y ↦ (tangentProjectionOn_of_mem y.2).symm))

theorem deformedArea_lt_top_of_isAdmissible {n N : ℕ} {M K U : Set (Rn N)}
    {φ : ℝ → Rn N → Rn N} (hfin : ∀ K', IsCompact K' → K' ⊆ U → μHE[n] (K' ∩ M) < ⊤)
    (hφ : IsAdmissibleDeformation 2 U K φ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), deformedArea n M K φ t < ⊤ := by
  obtain ⟨hU, hKc, hKU, hΦ, -, -, -⟩ := hφ
  have hΦ1 : ContDiffOn ℝ 1 (fun p : ℝ × Rn N ↦ φ p.1 p.2) (Ioo (-1 : ℝ) 1 ×ˢ U) :=
    hΦ.of_le (by norm_num)
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht
  have hpair : ContDiffOn ℝ 1 (fun x : Rn N ↦ (t, x)) U :=
    contDiffOn_const.prodMk contDiffOn_id
  have hcont : ContDiffOn ℝ 1 (φ t) U := by
    have h := hΦ1.comp hpair
      (fun x hx ↦ (show (t, x) ∈ Ioo (-1 : ℝ) 1 ×ˢ U from ⟨ht, hx⟩))
    simpa only [Function.comp_def] using h
  have hloc : LocallyLipschitzOn U (φ t) := by
    intro x hx
    obtain ⟨C, s, hs, hLip⟩ := (hcont.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, hLip⟩
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc (hloc.mono hKU)
  have himg : μHE[n] (φ t '' (M ∩ K)) ≤ (C : ℝ≥0∞) ^ n * μHE[n] (M ∩ K) :=
    LipschitzOnWith.euclideanHausdorffMeasure_image_le n (hC.mono inter_subset_right)
  have hfinK : μHE[n] (M ∩ K) < ⊤ := by rw [inter_comm]; exact hfin K hKc hKU
  exact himg.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfinK)


open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
private theorem injective_area_formula : ∀ (n N : ℕ) (s : Set (Rn n)) (Φ : Rn n → Rn N), MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ Φ x) → (∀ x ∈ s, Function.Injective (fderiv ℝ Φ x)) → InjOn Φ s → μHE[n] (Φ '' s) = ∫⁻ x in s, ENNReal.ofReal (areaJacobianT (fderiv ℝ Φ x)) ∂μHE[n] := by
  intro n N s Φ hs hΦ hreg hinj
  classical
  have area : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (s : Set E) (Φ : E → F), MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ Φ x) →
      (∀ x ∈ s, Function.Injective (fderiv ℝ Φ x)) → InjOn Φ s →
      μHE[Module.finrank ℝ E] (Φ '' s) =
        ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
    intro E F _ _ _ _ _ _ _ _ _ _ s Φ hs hΦ hregΦ hinjΦ
    have hcontJ : Continuous (fun L : E →L[ℝ] F ↦ L.toLinearMap.normDet) := by
      have heq : (fun L : E →L[ℝ] F ↦ L.toLinearMap.normDet) =
          fun L ↦ Real.sqrt ((L.adjoint ∘L L).det) := by
        funext L
        rw [← L.normDet_sq]
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          (Real.sqrt_sq L.toLinearMap.normDet_nonneg).symm
      rw [heq]
      exact Real.continuous_sqrt.comp
        (ContinuousLinearMap.continuous_det.comp
          (Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id))
    have himage_le : ∀ (φ γ : E → F) (t : Set E) (K : ℝ≥0), InjOn γ t →
        (∀ x ∈ t, ∀ y ∈ t, dist (φ x) (φ y) ≤ K * dist (γ x) (γ y)) →
        μHE[Module.finrank ℝ E] (φ '' t) ≤
          (K : ℝ≥0∞) ^ Module.finrank ℝ E * μHE[Module.finrank ℝ E] (γ '' t) := by
      intro φ γ t K hγ hφγ
      have hh : LipschitzOnWith K (φ ∘ Function.invFunOn γ t) (γ '' t) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        simpa only [Function.comp_apply, hγ.leftInvOn_invFunOn hx,
          hγ.leftInvOn_invFunOn hy] using hφγ x hx y hy
      have himage : (φ ∘ Function.invFunOn γ t) '' (γ '' t) = φ '' t := by
        rw [image_comp, hγ.invFunOn_image Subset.rfl]
      simpa only [himage] using
        LipschitzOnWith.euclideanHausdorffMeasure_image_le (Module.finrank ℝ E) hh
    have happrox_upper : ∀ (φ : E → F) (L : E →L[ℝ] F) (t : Set E) (δ K : ℝ≥0),
        ApproximatesLinearOn φ L t δ → AntilipschitzWith K L →
        μHE[Module.finrank ℝ E] (φ '' t) ≤ ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
          (ENNReal.ofReal L.toLinearMap.normDet * volume t) := by
      intro φ L t δ K hf hL
      rw [← L.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
      apply himage_le φ L t _ hL.injective.injOn
      intro x hx y hy
      have hb : ‖x - y‖ ≤ K * ‖L x - L y‖ := by
        simpa only [dist_eq_norm] using hL.le_mul_dist x y
      have herror : ‖φ x - φ y - (L x - L y)‖ ≤ (δ : ℝ) * K * ‖L x - L y‖ := by
        calc
          _ ≤ δ * ‖x - y‖ := by simpa only [map_sub] using hf x hx y hy
          _ ≤ δ * (K * ‖L x - L y‖) := mul_le_mul_of_nonneg_left hb δ.2
          _ = _ := by ring
      simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]
      calc
        ‖φ x - φ y‖ ≤ ‖φ x - φ y - (L x - L y)‖ + ‖L x - L y‖ := norm_le_norm_sub_add _ _
        _ ≤ (δ : ℝ) * K * ‖L x - L y‖ + ‖L x - L y‖ := add_le_add herror le_rfl
        _ = (1 + (δ : ℝ) * K) * ‖L x - L y‖ := by ring
    have happrox_lower : ∀ (φ : E → F) (L : E →L[ℝ] F) (t : Set E) (δ K : ℝ≥0),
        ApproximatesLinearOn φ L t δ → AntilipschitzWith K L → δ * K < 1 →
        ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
          (((1 - δ * K)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
            μHE[Module.finrank ℝ E] (φ '' t) := by
      intro φ L t δ K hf hL hδ
      have hδR : (δ : ℝ) * K < 1 := hδ
      have hdist : ∀ x ∈ t, ∀ y ∈ t, dist (L x) (L y) ≤
          ((1 - δ * K)⁻¹ : ℝ≥0) * dist (φ x) (φ y) := by
        intro x hx y hy
        have hb : ‖x - y‖ ≤ K * ‖L x - L y‖ := by
          simpa only [dist_eq_norm] using hL.le_mul_dist x y
        have herror : ‖φ x - φ y - (L x - L y)‖ ≤ (δ : ℝ) * K * ‖L x - L y‖ := by
          calc
            _ ≤ δ * ‖x - y‖ := by simpa only [map_sub] using hf x hx y hy
            _ ≤ δ * (K * ‖L x - L y‖) := mul_le_mul_of_nonneg_left hb δ.2
            _ = _ := by ring
        have htriangle : ‖L x - L y‖ ≤ ‖φ x - φ y‖ + ‖φ x - φ y - (L x - L y)‖ := by
          simpa only [norm_sub_rev, add_comm] using
            (norm_le_norm_sub_add (L x - L y) (φ x - φ y))
        simp only [dist_eq_norm, NNReal.coe_inv, NNReal.coe_sub hδ.le, NNReal.coe_one,
          NNReal.coe_mul, inv_mul_eq_div]
        apply (le_div_iff₀ (sub_pos.mpr hδR)).mpr
        nlinarith
      have hφinj : InjOn φ t := by
        intro x hx y hy hxy
        apply hL.injective
        apply dist_le_zero.mp
        simpa only [hxy, dist_self, mul_zero] using hdist x hx y hy
      rw [← L.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
      exact himage_le L φ t _ hφinj hdist
    have hradius : ∀ L : E →L[ℝ] F, Function.Injective L → ∀ q : ℝ≥0, 1 < q →
        ∃ δ : ℝ≥0, 0 < δ ∧
          (∀ B : E →L[ℝ] F, ‖B - L‖ ≤ δ →
            ENNReal.ofReal B.toLinearMap.normDet ≤ q * ENNReal.ofReal L.toLinearMap.normDet ∧
            ENNReal.ofReal L.toLinearMap.normDet ≤ q * ENNReal.ofReal B.toLinearMap.normDet) ∧
          (∀ (t : Set E) (φ : E → F), ApproximatesLinearOn φ L t δ →
            μHE[Module.finrank ℝ E] (φ '' t) ≤
                q * (ENNReal.ofReal L.toLinearMap.normDet * volume t) ∧
              ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
                q * μHE[Module.finrank ℝ E] (φ '' t)) := by
      intro L hL q hq
      obtain ⟨δ₀, hδ₀, harea⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (t : Set E) (φ : E → F),
          ApproximatesLinearOn φ L t δ →
          μHE[Module.finrank ℝ E] (φ '' t) ≤
              q * (ENNReal.ofReal L.toLinearMap.normDet * volume t) ∧
            ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
              q * μHE[Module.finrank ℝ E] (φ '' t) := by
        obtain ⟨K, _, hK⟩ :=
          L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
        have hsmall : ∀ᶠ δ : ℝ≥0 in 𝓝 0, δ * K < 1 :=
          (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
        have hupper : ∀ᶠ δ : ℝ≥0 in 𝓝 0, (1 + δ * K) ^ Module.finrank ℝ E < q :=
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow _).eventually_lt
            continuousAt_const (by simpa using hq)
        have hlower : ∀ᶠ δ : ℝ≥0 in 𝓝 0, ((1 - δ * K)⁻¹) ^ Module.finrank ℝ E < q := by
          apply ContinuousAt.eventually_lt _ continuousAt_const (by simpa using hq)
          apply ContinuousAt.pow
          apply ContinuousAt.inv₀
          · exact continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
          · simp
        have hevent : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, 0 < δ ∧ δ * K < 1 ∧
            (1 + δ * K) ^ Module.finrank ℝ E < q ∧ ((1 - δ * K)⁻¹) ^ Module.finrank ℝ E < q := by
          filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds,
            hupper.filter_mono nhdsWithin_le_nhds, hlower.filter_mono nhdsWithin_le_nhds]
            with δ hδ hsmall hupper hlower
          exact ⟨hδ, hsmall, hupper, hlower⟩
        obtain ⟨δ, hδ, hδsmall, hδupper, hδlower⟩ := hevent.exists
        refine ⟨δ, hδ, fun t φ hf ↦ ⟨?_, ?_⟩⟩
        · refine (happrox_upper φ L t δ K hf hK).trans ?_
          gcongr
          exact_mod_cast hδupper.le
        · refine (happrox_lower φ L t δ K hf hK hδsmall).trans ?_
          gcongr
          exact_mod_cast hδlower.le
      have hJ : 0 < L.toLinearMap.normDet := by
        apply lt_of_le_of_ne L.toLinearMap.normDet_nonneg
        exact Ne.symm ((L.toLinearMap.normDet_ne_zero_tfae.out 5 1).mp hL)
      have hqR : (1 : ℝ) < q := hq
      have hmul : L.toLinearMap.normDet < (q : ℝ) * L.toLinearMap.normDet := by nlinarith
      have hnear : ∀ᶠ B : E →L[ℝ] F in 𝓝 L,
          B.toLinearMap.normDet < (q : ℝ) * L.toLinearMap.normDet ∧
            L.toLinearMap.normDet < (q : ℝ) * B.toLinearMap.normDet :=
        (hcontJ.continuousAt.eventually_lt continuousAt_const hmul).and
          (continuousAt_const.eventually_lt (continuousAt_const.mul hcontJ.continuousAt) hmul)
      obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
      let δ₁ : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
      refine ⟨min δ₀ δ₁, lt_min hδ₀ (half_pos hε), ?_, ?_⟩
      · intro B hB
        have hdist : dist B L < ε := by
          rw [dist_eq_norm]
          exact hB.trans_lt (lt_of_le_of_lt (by exact_mod_cast min_le_right δ₀ δ₁)
            (half_lt_self hε))
        obtain ⟨hupper, hlower⟩ := hnear hdist
        constructor
        · simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg q), ENNReal.ofReal_coe_nnreal] using
            ENNReal.ofReal_le_ofReal hupper.le
        · simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg q), ENNReal.ofReal_coe_nnreal] using
            ENNReal.ofReal_le_ofReal hlower.le
      · intro t φ hf
        exact harea t φ (hf.mono_num (min_le_left _ _))
    have hderiv_ctrl : ∀ (t : Set E) (A : E →L[ℝ] F) (δ : ℝ≥0), ApproximatesLinearOn Φ A t δ →
        MeasurableSet t → (∀ x ∈ t, HasFDerivWithinAt Φ (fderiv ℝ Φ x) t x) →
        ∀ᵐ x ∂(volume : Measure E).restrict t, ‖fderiv ℝ Φ x - A‖₊ ≤ δ := by
      intro t A δ hf ht hf'
      open scoped Pointwise in
      filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure E) t,
        ae_restrict_mem ht]
      intro x hx xt
      apply ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z ↦ ?_
      suffices H : ∀ ε, 0 < ε →
          ‖(fderiv ℝ Φ x - A) z‖ ≤ (δ + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ε by
        have : Tendsto (fun ε : ℝ ↦ ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ε)
            (𝓝[>] 0) (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖fderiv ℝ Φ x - A‖ * 0)) :=
          Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
        simp only [add_zero, mul_zero] at this
        apply le_of_tendsto_of_tendsto tendsto_const_nhds this
        filter_upwards [self_mem_nhdsWithin]
        exact H
      intro ε εpos
      have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (t ∩ ({x} + r • closedBall z ε)).Nonempty :=
        Measure.eventually_nonempty_inter_smul_of_density_one volume t x hx _
          measurableSet_closedBall (measure_closedBall_pos volume z εpos).ne'
      obtain ⟨ρ, ρpos, hρ⟩ : ∃ ρ > 0,
          ball x ρ ∩ t ⊆ {y : E | ‖Φ y - Φ x - (fderiv ℝ Φ x) (y - x)‖ ≤ ε * ‖y - x‖} :=
        mem_nhdsWithin_iff.1 ((hf' x xt).isLittleO.bound εpos)
      have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • closedBall z ε ⊆ ball x ρ := by
        apply nhdsWithin_le_nhds
        exact eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x ρpos)
      obtain ⟨r, ⟨y, ⟨yt, hy⟩⟩, rρ, rpos⟩ : ∃ r : ℝ, (t ∩ ({x} + r • closedBall z ε)).Nonempty ∧
          {x} + r • closedBall z ε ⊆ ball x ρ ∧ 0 < r :=
        (B₁.and (B₂.and self_mem_nhdsWithin)).exists
      obtain ⟨a, az, ya⟩ : ∃ a, a ∈ closedBall z ε ∧ y = x + r • a := by
        simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
        rcases hy with ⟨a, az, ha⟩
        exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
      have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
        calc
          ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
          _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
          _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
      have I : r * ‖(fderiv ℝ Φ x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
        calc
          r * ‖(fderiv ℝ Φ x - A) a‖ = ‖(fderiv ℝ Φ x - A) (r • a)‖ := by
            simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
          _ = ‖Φ y - Φ x - A (y - x) - (Φ y - Φ x - (fderiv ℝ Φ x) (y - x))‖ := by
            simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
              Pi.sub_apply, map_smul, smul_sub]
          _ ≤ ‖Φ y - Φ x - A (y - x)‖ + ‖Φ y - Φ x - (fderiv ℝ Φ x) (y - x)‖ :=
            norm_sub_le _ _
          _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ := add_le_add (hf _ yt _ xt) (hρ ⟨rρ hy, yt⟩)
          _ = r * (δ + ε) * ‖a‖ := by
            simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg rpos.le]
            ring
          _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
      calc
        ‖(fderiv ℝ Φ x - A) z‖ = ‖(fderiv ℝ Φ x - A) a + (fderiv ℝ Φ x - A) (z - a)‖ := by
          congr 1
          simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
          abel
        _ ≤ ‖(fderiv ℝ Φ x - A) a‖ + ‖(fderiv ℝ Φ x - A) (z - a)‖ := norm_add_le _ _
        _ ≤ (δ + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ‖z - a‖ := by
          apply add_le_add
          · rw [mul_assoc] at I
            exact (mul_le_mul_iff_right₀ rpos).1 I
          · apply ContinuousLinearMap.le_opNorm
        _ ≤ (δ + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ε := by
          rw [mem_closedBall_iff_norm'] at az
          gcongr
    have hcore : ∀ B : Set E, MeasurableSet B → B ⊆ s →
        μHE[Module.finrank ℝ E] (Φ '' B) =
          ∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
      intro B hB hBs
      have hf' : ∀ x ∈ B, HasFDerivWithinAt Φ (fderiv ℝ Φ x) B x := fun x hx ↦
        (hΦ x (hBs hx)).hasFDerivAt.hasFDerivWithinAt
      have hinjB : InjOn Φ B := hinjΦ.mono hBs
      have hcomp : ∀ q : ℝ≥0, 1 < q →
          μHE[Module.finrank ℝ E] (Φ '' B) ≤
              (q : ℝ≥0∞) ^ 2 * ∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet ∧
            (∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) ≤
              (q : ℝ≥0∞) ^ 2 * μHE[Module.finrank ℝ E] (Φ '' B) := by
        intro q hq
        rcases eq_empty_or_nonempty B with rfl | hBne
        · simp
        have hchoice : ∀ L : E →L[ℝ] F, ∃ δ : ℝ≥0, 0 < δ ∧ (Function.Injective L →
            (∀ C : E →L[ℝ] F, ‖C - L‖ ≤ δ →
              ENNReal.ofReal C.toLinearMap.normDet ≤ q * ENNReal.ofReal L.toLinearMap.normDet ∧
              ENNReal.ofReal L.toLinearMap.normDet ≤ q * ENNReal.ofReal C.toLinearMap.normDet) ∧
            (∀ (t : Set E) (φ : E → F), ApproximatesLinearOn φ L t δ →
              μHE[Module.finrank ℝ E] (φ '' t) ≤
                  q * (ENNReal.ofReal L.toLinearMap.normDet * volume t) ∧
                ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
                  q * μHE[Module.finrank ℝ E] (φ '' t))) := by
          intro L
          by_cases hL : Function.Injective L
          · obtain ⟨δ, hδ, hJ, harea⟩ := hradius L hL q hq
            exact ⟨δ, hδ, fun _ ↦ ⟨hJ, harea⟩⟩
          · exact ⟨1, zero_lt_one, fun h ↦ (hL h).elim⟩
        choose δ hδpos hδ using hchoice
        obtain ⟨t, L, hdisj, ht, hcover, happrox, hactual⟩ :=
          exists_partition_approximatesLinearOn_of_hasFDerivWithinAt Φ B (fderiv ℝ Φ) hf' δ
            (fun L ↦ (hδpos L).ne')
        have hLreg (i : ℕ) : Function.Injective (L i) := by
          obtain ⟨x, hx, hL⟩ := hactual hBne i
          rw [hL]
          exact hregΦ x (hBs hx)
        have hseq : B = ⋃ i, B ∩ t i := by
          rw [← inter_iUnion]
          exact Subset.antisymm (subset_inter Subset.rfl hcover) inter_subset_left
        have hsumimage : μHE[Module.finrank ℝ E] (Φ '' B) =
            ∑' i, μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) := by
          conv_lhs => rw [hseq, image_iUnion]
          apply measure_iUnion
          · intro i j hij
            exact Disjoint.image (Disjoint.mono inter_subset_right inter_subset_right (hdisj hij))
              hinjB inter_subset_left inter_subset_left
          · intro i
            apply (hB.inter (ht i)).image_of_continuousOn_injOn
            · exact fun x hx ↦ (hf' x hx.1).continuousWithinAt.mono inter_subset_left
            · exact hinjB.mono inter_subset_left
        have hsumintegral : (∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) =
            ∑' i, ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
          conv_lhs => rw [hseq]
          exact lintegral_iUnion (fun i ↦ hB.inter (ht i))
            (pairwise_disjoint_mono hdisj (fun _ ↦ inter_subset_right)) _
        have hpiece (i : ℕ) :
            μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) ≤ (q : ℝ≥0∞) ^ 2 *
                ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet ∧
              (∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) ≤
                (q : ℝ≥0∞) ^ 2 * μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) := by
          have hJ := (hδ (L i) (hLreg i)).1
          obtain ⟨harea_upper, harea_lower⟩ := (hδ (L i) (hLreg i)).2 (B ∩ t i) Φ (happrox i)
          have hderiv := hderiv_ctrl (B ∩ t i) (L i) (δ (L i)) (happrox i) (hB.inter (ht i))
            (fun x hx ↦ (hf' x hx.1).mono inter_subset_left)
          have hJupper :
              (∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) ≤
                q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i)) := by
            calc
              _ ≤ ∫⁻ _ in B ∩ t i, (q : ℝ≥0∞) * ENNReal.ofReal (L i).toLinearMap.normDet := by
                apply lintegral_mono_ae
                filter_upwards [hderiv] with x hx
                exact (hJ (fderiv ℝ Φ x) hx).1
              _ = _ := by rw [setLIntegral_const, mul_assoc]
          have hJlower : ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i) ≤
              q * ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
            calc
              _ = ∫⁻ _ in B ∩ t i, ENNReal.ofReal (L i).toLinearMap.normDet :=
                (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ x in B ∩ t i,
                  (q : ℝ≥0∞) * ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
                apply lintegral_mono_ae
                filter_upwards [hderiv] with x hx
                exact (hJ (fderiv ℝ Φ x) hx).2
              _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
          constructor
          · calc
              _ ≤ q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i)) :=
                harea_upper
              _ ≤ q * (q * ∫⁻ x in B ∩ t i,
                  ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) := by gcongr
              _ = _ := by rw [pow_two, mul_assoc]
          · calc
              _ ≤ q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i)) := hJupper
              _ ≤ q * (q * μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i))) := by gcongr
              _ = _ := by rw [pow_two, mul_assoc]
        rw [hsumimage, hsumintegral]
        constructor
        · calc
            _ ≤ ∑' i, (q : ℝ≥0∞) ^ 2 *
                ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet :=
              ENNReal.tsum_le_tsum (fun i ↦ (hpiece i).1)
            _ = _ := ENNReal.tsum_mul_left
        · calc
            _ ≤ ∑' i, (q : ℝ≥0∞) ^ 2 * μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) :=
              ENNReal.tsum_le_tsum (fun i ↦ (hpiece i).2)
            _ = _ := ENNReal.tsum_mul_left
      have hlimit (a : ℝ≥0∞) :
          Tendsto (fun q : ℝ≥0 ↦ (q : ℝ≥0∞) ^ 2 * a) (𝓝[>] 1) (𝓝 a) := by
        have hcoe : Tendsto (fun q : ℝ≥0 ↦ (q : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) :=
          (ENNReal.tendsto_coe.2 tendsto_id).mono_left nhdsWithin_le_nhds
        simpa only [one_pow, one_mul] using
          ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := 2) hcoe) (Or.inl (by simp))
      apply le_antisymm
      · apply ge_of_tendsto (hlimit _)
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hcomp q hq).1
      · apply ge_of_tendsto (hlimit _)
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hcomp q hq).2
    exact hcore s hs subset_rfl
  have hJ : ∀ L : Rn n →L[ℝ] Rn N, areaJacobianT L = (L : Rn n →ₗ[ℝ] Rn N).normDet := by
    intro L
    have h := L.normDet_sq
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [areaJacobianT, ← h, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  have key := area (Rn n) (Rn N) s Φ hs hΦ hreg hinj
  rw [finrank_euclideanSpace_fin] at key
  rw [key, EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
  simp only [hJ]
private theorem injective_weighted_area_formula : ∀ (n N : ℕ) (s : Set (Rn n)) (Φ : Rn n → Rn N) (g : Rn N → ℝ≥0∞), MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ Φ x) → (∀ x ∈ s, Function.Injective (fderiv ℝ Φ x)) → InjOn Φ s → ∫⁻ y in Φ '' s, g y ∂μHE[n] = ∫⁻ x in s, ENNReal.ofReal (areaJacobianT (fderiv ℝ Φ x)) * g (Φ x) ∂μHE[n] := by
  intro n N s Φ g hs hΦ hreg hinj
  have hJmeas : Measurable (fun x : Rn n ↦ ENNReal.ofReal (areaJacobianT (fderiv ℝ Φ x))) := by
    have hc : Continuous (fun L : Rn n →L[ℝ] Rn N ↦ areaJacobianT L) :=
      Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
        (Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id))
    exact (hc.measurable.comp (measurable_fderiv ℝ Φ)).ennreal_ofReal
  have hcont : ContinuousOn Φ s := fun x hx ↦ (hΦ x hx).continuousAt.continuousWithinAt
  have hemb : MeasurableEmbedding (s.domRestrict Φ) := hcont.measurableEmbedding hs hinj
  have hsub := MeasurableEmbedding.subtype_coe hs
  have hmap : Measure.map (s.domRestrict Φ)
      (((μHE[n] : Measure (Rn n)).withDensity
        (fun x ↦ ENNReal.ofReal (areaJacobianT (fderiv ℝ Φ x)))).comap (Subtype.val : s → Rn n)) =
        (μHE[n] : Measure (Rn N)).restrict (Φ '' s) := by
    ext t ht
    rw [Measure.map_apply hemb.measurable ht, hsub.comap_apply]
    have hCm : MeasurableSet (Subtype.val '' ((s.domRestrict Φ) ⁻¹' t)) :=
      hsub.measurableSet_image' (hemb.measurable ht)
    have hCs : Subtype.val '' ((s.domRestrict Φ) ⁻¹' t) ⊆ s := by
      rintro x ⟨v, _, rfl⟩
      exact v.property
    rw [withDensity_apply _ hCm,
      ← injective_area_formula n N _ Φ hCm (fun x hx ↦ hΦ x (hCs hx))
        (fun x hx ↦ hreg x (hCs hx)) (hinj.mono hCs), Measure.restrict_apply ht]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨hv, ⟨v, v.property, rfl⟩⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨⟨x, hx⟩, hy, rfl⟩, rfl⟩
  rw [← hmap, hemb.lintegral_map]
  change (∫⁻ x : s, (fun x : Rn n ↦ g (Φ x)) x ∂
    (((μHE[n] : Measure (Rn n)).withDensity
      (fun x ↦ ENNReal.ofReal (areaJacobianT (fderiv ℝ Φ x)))).comap (Subtype.val : s → Rn n))) = _
  rw [lintegral_subtype_comap hs (fun x : Rn n ↦ g (Φ x)),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ _ _ hs]
  · rfl
  · simp only [eventually_true, ENNReal.ofReal_lt_top]
  · exact hJmeas.aemeasurable
private theorem areaJacobianT_chain_rule : ∀ (n N N' : ℕ) (L : Rn n →L[ℝ] Rn N) (A : Rn N →L[ℝ] Rn N') (T : Submodule ℝ (Rn N)), T = LinearMap.range L.toLinearMap → areaJacobianT (A.comp L) = areaJacobianT (A.comp T.subtypeL) * areaJacobianT L := by
  intro n N N' L A T hT
  subst hT
  have hJ : ∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (K : E →L[ℝ] F), areaJacobianT K = (K : E →ₗ[ℝ] F).normDet := by
    intro E F _ _ _ _ _ _ _ K
    have h := K.normDet_sq
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [areaJacobianT, ← h, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  rw [hJ, hJ, hJ]
  exact LinearMap.normDet_comp (L : Rn n →ₗ[ℝ] Rn N) (A : Rn N →ₗ[ℝ] Rn N')
private theorem chart_image_area : ∀ (n N N' : ℕ) (M : Set (Rn N)) (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N) (f : Rn N → Rn N') (B : Set (Rn N)), IsLocalParametrization 1 M V W ψ → (∀ x ∈ V, tangentSpaceOn M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap) → MeasurableSet B → B ⊆ W ∩ M → (∀ y ∈ B, DifferentiableAt ℝ f y) → (∀ y ∈ B, Function.Injective (fderiv ℝ f y)) → InjOn f B → μHE[n] (f '' B) = ∫⁻ y in B, ENNReal.ofReal (areaJacobianT ((fderiv ℝ f y).comp (tangentSpaceOn M y).subtypeL)) ∂μHE[n] := by
  intro n N N' M V W ψ f B hrep hT hB hBWM hfd hfinj hfB
  have hV : IsOpen V := hrep.isOpen_source
  have hψd : ∀ x ∈ V, DifferentiableAt ℝ ψ x := fun x hx ↦
    (hrep.contDiffOn.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  have hB' : MeasurableSet (V ∩ ψ ⁻¹' B) := by
    rw [← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtype_coe hV.measurableSet).measurableSet_image'
      ((continuousOn_iff_continuous_domRestrict.mp hrep.contDiffOn.continuousOn).measurable hB)
  have hψB : ψ '' (V ∩ ψ ⁻¹' B) = B := by
    rw [image_inter_preimage, hrep.image_eq, inter_eq_right.mpr hBWM]
  have hF : ∀ x ∈ V ∩ ψ ⁻¹' B, fderiv ℝ (f ∘ ψ) x = (fderiv ℝ f (ψ x)).comp (fderiv ℝ ψ x) :=
    fun x hx ↦ fderiv_comp x (hfd (ψ x) hx.2) (hψd x hx.1)
  have hFd : ∀ x ∈ V ∩ ψ ⁻¹' B, DifferentiableAt ℝ (f ∘ ψ) x :=
    fun x hx ↦ (hfd (ψ x) hx.2).comp x (hψd x hx.1)
  have hFreg : ∀ x ∈ V ∩ ψ ⁻¹' B, Function.Injective (fderiv ℝ (f ∘ ψ) x) := by
    intro x hx
    rw [hF x hx, ContinuousLinearMap.coe_comp]
    exact (hfinj (ψ x) hx.2).comp (hrep.injective_fderiv hx.1)
  have hFinj : InjOn (f ∘ ψ) (V ∩ ψ ⁻¹' B) := by
    intro x hx x' hx' h
    have hψx : ψ x ∈ B := hx.2
    have hψx' : ψ x' ∈ B := hx'.2
    exact hrep.injOn hx.1 hx'.1 (hfB hψx hψx' h)
  have h5 := injective_area_formula n N' (V ∩ ψ ⁻¹' B) (f ∘ ψ) hB' hFd
    hFreg hFinj
  rw [image_comp, hψB] at h5
  have h6 : ∫⁻ x in V ∩ ψ ⁻¹' B, ENNReal.ofReal (areaJacobianT (fderiv ℝ (f ∘ ψ) x)) ∂μHE[n] =
      ∫⁻ x in V ∩ ψ ⁻¹' B, ENNReal.ofReal (areaJacobianT (fderiv ℝ ψ x)) *
        ENNReal.ofReal (areaJacobianT ((fderiv ℝ f (ψ x)).comp (tangentSpaceOn M (ψ x)).subtypeL))
        ∂μHE[n] := by
    refine setLIntegral_congr_fun hB' fun x hx ↦ ?_
    have h0 : 0 ≤ areaJacobianT ((fderiv ℝ f (ψ x)).comp (tangentSpaceOn M (ψ x)).subtypeL) :=
      Real.sqrt_nonneg _
    change ENNReal.ofReal (areaJacobianT (fderiv ℝ (f ∘ ψ) x)) = _
    rw [hF x hx, areaJacobianT_chain_rule n N N' _ _ _ (hT x hx.1),
      ENNReal.ofReal_mul h0, mul_comm]
  have h7 := injective_weighted_area_formula n N (V ∩ ψ ⁻¹' B) ψ
    (fun y ↦ ENNReal.ofReal (areaJacobianT ((fderiv ℝ f y).comp (tangentSpaceOn M y).subtypeL)))
    hB' (fun x hx ↦ hψd x hx.1) (fun x hx ↦ hrep.injective_fderiv hx.1)
    (hrep.injOn.mono inter_subset_left)
  rw [hψB] at h7
  exact h5.trans (h6.trans h7.symm)
private theorem submanifold_image_area : ∀ (n N N' : ℕ) (M S : Set (Rn N)) (f : Rn N → Rn N'), IsEuclideanSubmanifold (E := Rn n) 1 M → (∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 1 M V W ψ → ∀ x ∈ V, tangentSpaceOn M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap) → MeasurableSet S → S ⊆ M → (∀ y ∈ S, DifferentiableAt ℝ f y) → (∀ y ∈ S, Function.Injective (fderiv ℝ f y)) → InjOn f S → μHE[n] (f '' S) = ∫⁻ y in S, ENNReal.ofReal (areaJacobianT ((fderiv ℝ f y).comp (tangentSpaceOn M y).subtypeL)) ∂μHE[n] := by
  intro n N N' M S f hM hT hS hSM hfd hfi hinj
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  choose V W ψ hzW hrep using fun z : M ↦ hM.exists_localParametrization z.2
  obtain ⟨T, hTc, hTW⟩ :=
    TopologicalSpace.isOpen_iUnion_countable W fun z ↦ (hrep z).isOpen_target
  have hcov : ∀ y ∈ S, ∃ z ∈ T, y ∈ W z := by
    intro y hy
    have hy' : y ∈ ⋃ z ∈ T, W z := hTW ▸ mem_iUnion.2 ⟨⟨y, hSM hy⟩, hzW _⟩
    simpa only [mem_iUnion, exists_prop] using hy'
  obtain ⟨z₀, hz₀, -⟩ := hcov y₀ hy₀
  obtain ⟨e, rfl⟩ := hTc.exists_eq_range ⟨z₀, hz₀⟩
  set B : ℕ → Set (Rn N) := disjointed fun k ↦ S ∩ W (e k) with hB
  have hBm : ∀ k, MeasurableSet (B k) :=
    MeasurableSet.disjointed fun k ↦ hS.inter (hrep (e k)).isOpen_target.measurableSet
  have hBsub : ∀ k, B k ⊆ S ∩ W (e k) := disjointed_subset _
  have hBS : ∀ k, B k ⊆ S := fun k y hy ↦ (hBsub k hy).1
  have hBd : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
  have hBU : ⋃ k, B k = S := by
    rw [hB, iUnion_disjointed, ← inter_iUnion, inter_eq_left]
    intro y hy
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcov y hy
    exact mem_iUnion.2 ⟨k, hk⟩
  have hpiece : ∀ k, μHE[n] (f '' B k) = ∫⁻ y in B k,
      ENNReal.ofReal (areaJacobianT ((fderiv ℝ f y).comp (tangentSpaceOn M y).subtypeL)) ∂μHE[n] :=
    fun k ↦ chart_image_area n N N' M (V (e k)) (W (e k)) (ψ (e k)) f (B k)
      (hrep (e k)) (hT _ _ _ (hrep (e k))) (hBm k)
      (fun y hy ↦ ⟨(hBsub k hy).2, hSM (hBsub k hy).1⟩) (fun y hy ↦ hfd y (hBS k hy))
      (fun y hy ↦ hfi y (hBS k hy)) (hinj.mono (hBS k))
  have hfBm : ∀ k, MeasurableSet (f '' B k) := fun k ↦
    (hBm k).image_of_continuousOn_injOn
      (fun y hy ↦ (hfd y (hBS k hy)).continuousAt.continuousWithinAt) (hinj.mono (hBS k))
  have hfBd : Pairwise (Function.onFun Disjoint fun k ↦ f '' B k) := fun i j hij ↦
    (hBd hij).image hinj (hBS i) (hBS j)
  rw [← hBU, image_iUnion, measure_iUnion hfBd hfBm, lintegral_iUnion hBm hBd]
  exact tsum_congr hpiece
private theorem matrix_det_hasDerivAt_leibniz : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : ℝ → Matrix ι ι ℝ) (H : Matrix ι ι ℝ) (x : ℝ), (∀ i k, HasDerivAt (fun s ↦ G s i k) (H i k) x) → HasDerivAt (fun t ↦ (G t).det) (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ m : ι, (∏ j ∈ Finset.univ.erase m, G x (σ j) j) * H (σ m) m) x := by
  intro ι _ _ G H x hG
  simp_rw [Matrix.det_apply']
  refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_
  simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i s ↦ G s (σ i) i) (f' := fun i ↦ H (σ i) i) fun i _ ↦ hG (σ i) i
private theorem matrix_det_leibniz_first_order_at_one : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ), ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ m : ι, (∏ j ∈ Finset.univ.erase m, (1 : Matrix ι ι ℝ) (σ j) j) * H (σ m) m = H.trace := by
  intro ι _ _ H
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · have hprod : ∀ m : ι,
        ∏ j ∈ Finset.univ.erase m, (1 : Matrix ι ι ℝ) ((1 : Equiv.Perm ι) j) j = 1 :=
      fun m ↦ Finset.prod_eq_one fun j _ ↦ Matrix.one_apply_eq j
    simp [hprod, Matrix.trace]
  · intro σ _ hσ
    obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := not_forall.1 fun h ↦ hσ (Equiv.ext h)
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    obtain ⟨j, hjm, hj⟩ : ∃ j, j ≠ m ∧ σ j ≠ j := by
      by_cases hym : y = m
      · rw [hym] at hy
        exact ⟨σ m, hy, fun h ↦ hy (σ.injective h)⟩
      · exact ⟨y, hym, hy⟩
    have hzero : ∏ j ∈ Finset.univ.erase m, (1 : Matrix ι ι ℝ) (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjm, Finset.mem_univ j⟩) (Matrix.one_apply_ne hj)
    rw [hzero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
private theorem matrix_det_leibniz_second_order_at_one : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ), ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ m : ι, (∑ l ∈ Finset.univ.erase m, (∏ j ∈ (Finset.univ.erase m).erase l, (1 : Matrix ι ι ℝ) (σ j) j) * B (σ l) l) * B (σ m) m = B.trace ^ 2 - (B * B).trace := by
  intro ι _ _ B
  have hclass : ∀ (m l : ι) (σ : Equiv.Perm ι), m ≠ l → (∀ j, j ≠ m → j ≠ l → σ j = j) →
      σ = 1 ∨ σ = Equiv.swap m l := by
    intro m l σ hml h
    have hmoved : ∀ y, σ y ≠ y → σ y = m ∨ σ y = l := by
      intro y hy
      by_contra hc
      exact hy (σ.injective (h (σ y) (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e))))
    by_cases hm : σ m = m
    · have hl : σ l = l := by
        by_contra hl
        rcases hmoved l hl with h1 | h1
        · exact hml (σ.injective (hm.trans h1.symm))
        · exact hl h1
      left
      ext j
      by_cases hjm : j = m
      · subst hjm; simpa using hm
      by_cases hjl : j = l
      · subst hjl; simpa using hl
      simpa using h j hjm hjl
    · have hm' : σ m = l := (hmoved m hm).resolve_left hm
      have hl' : σ l = m := by
        have hl : σ l ≠ l := fun hl => hml (σ.injective (hm'.trans hl.symm))
        exact (hmoved l hl).resolve_right hl
      right
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [hm']
      by_cases hjl : j = l
      · subst hjl; simp [hl']
      rw [h j hjm hjl, Equiv.swap_apply_of_ne_of_ne hjm hjl]
  have hS : ∀ m l : ι, m ≠ l →
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ j ∈ (Finset.univ.erase m).erase l, (1 : Matrix ι ι ℝ) (σ j) j) * B (σ l) l * B (σ m) m)
        = B l l * B m m - B m l * B l m := by
    intro m l hml
    have hne : (1 : Equiv.Perm ι) ≠ Equiv.swap m l := by
      intro h
      have h' := congrArg (fun τ : Equiv.Perm ι => τ m) h
      simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left] at h'
      exact hml h'
    rw [← Finset.sum_subset (Finset.subset_univ {1, Equiv.swap m l}) ?_]
    · rw [Finset.sum_pair hne]
      have hP1 :
          ∏ j ∈ (Finset.univ.erase m).erase l, (1 : Matrix ι ι ℝ) ((1 : Equiv.Perm ι) j) j = 1 :=
        Finset.prod_eq_one fun j _ => Matrix.one_apply_eq j
      have hP2 :
          ∏ j ∈ (Finset.univ.erase m).erase l, (1 : Matrix ι ι ℝ) (Equiv.swap m l j) j = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rw [Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.1, Matrix.one_apply_eq]
      rw [hP1, hP2, Equiv.Perm.sign_swap hml, Equiv.Perm.sign_one, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      simp only [Equiv.Perm.coe_one, id_eq, Units.val_one, Units.val_neg, Int.cast_one,
        Int.cast_neg]
      ring
    · intro σ _ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
      have hP : ∏ j ∈ (Finset.univ.erase m).erase l, (1 : Matrix ι ι ℝ) (σ j) j = 0 := by
        by_contra hP
        have hfix : ∀ j, j ≠ m → j ≠ l → σ j = j := by
          intro j hjm hjl
          by_contra hj
          exact hP (Finset.prod_eq_zero
            (Finset.mem_erase.2 ⟨hjl, Finset.mem_erase.2 ⟨hjm, Finset.mem_univ j⟩⟩)
            (Matrix.one_apply_ne hj))
        rcases hclass m l σ hml hfix with h | h
        · exact hσ.1 h
        · exact hσ.2 h
      rw [hP]
      ring
  calc ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ m : ι, (∑ l ∈ Finset.univ.erase m,
          (∏ j ∈ (Finset.univ.erase m).erase l, (1 : Matrix ι ι ℝ) (σ j) j) * B (σ l) l) * B (σ m) m
      = ∑ m : ι, ∑ l ∈ Finset.univ.erase m, ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ j ∈ (Finset.univ.erase m).erase l, (1 : Matrix ι ι ℝ) (σ j) j) * B (σ l) l *
            B (σ m) m) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ m : ι, ∑ l ∈ Finset.univ.erase m, (B l l * B m m - B m l * B l m) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl =>
          hS m l (Finset.ne_of_mem_erase hl).symm
    _ = ∑ m : ι, ∑ l : ι, (B l l * B m m - B m l * B l m) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_erase _ (sub_self _)
    _ = B.trace ^ 2 - (B * B).trace := by
        simp only [Finset.sum_sub_distrib, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq,
          Finset.sum_mul_sum]
        rw [Finset.sum_comm (f := fun m l => B l l * B m m)]
private theorem matrix_det_derivatives_at_one : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : ℝ → Matrix ι ι ℝ), G 0 = 1 → (∀ G₁ : Matrix ι ι ℝ, (∀ i k, HasDerivAt (fun t ↦ G t i k) (G₁ i k) 0) → HasDerivAt (fun t ↦ (G t).det) G₁.trace 0) ∧ ∀ (G' : ℝ → Matrix ι ι ℝ) (G₂ : Matrix ι ι ℝ), (∀ᶠ t in 𝓝 0, ∀ i k, HasDerivAt (fun s ↦ G s i k) (G' t i k) t) → (∀ i k, HasDerivAt (fun t ↦ G' t i k) (G₂ i k) 0) → (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun s ↦ (G s).det) t) ∧ HasDerivAt (deriv (fun t ↦ (G t).det)) (G₂.trace + (G' 0).trace ^ 2 - (G' 0 * G' 0).trace) 0 := by
  intro ι _ _ G hG0
  refine ⟨fun G₁ hG₁ ↦ ?_, fun G' G₂ hG' hG₂ ↦ ?_⟩
  · have h := matrix_det_hasDerivAt_leibniz ι G G₁ 0 hG₁
    rwa [hG0, matrix_det_leibniz_first_order_at_one] at h
  · have hdet : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s ↦ (G s).det)
        (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ m : ι, (∏ j ∈ Finset.univ.erase m, G t (σ j) j) * G' t (σ m) m) t :=
      hG'.mono fun t ht ↦ matrix_det_hasDerivAt_leibniz ι G (G' t) t ht
    refine ⟨hdet.mono fun t ht ↦ ht.differentiableAt, ?_⟩
    have hG'0 : ∀ i k, HasDerivAt (fun s ↦ G s i k) (G' 0 i k) 0 := hG'.self_of_nhds
    have hφ : HasDerivAt (fun t ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ m : ι, (∏ j ∈ Finset.univ.erase m, G t (σ j) j) * G' t (σ m) m)
        (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ m : ι,
          ((∑ l ∈ Finset.univ.erase m, (∏ j ∈ (Finset.univ.erase m).erase l, G 0 (σ j) j) *
              G' 0 (σ l) l) * G' 0 (σ m) m +
            (∏ j ∈ Finset.univ.erase m, G 0 (σ j) j) * G₂ (σ m) m)) 0 := by
      refine HasDerivAt.fun_sum fun σ _ ↦ (HasDerivAt.fun_sum fun m _ ↦ ?_).const_mul _
      refine HasDerivAt.fun_mul ?_ (hG₂ (σ m) m)
      simpa only [smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := Finset.univ.erase m) fun j _ ↦ hG'0 (σ j) j
    rw [hG0] at hφ
    simp only [mul_add, Finset.sum_add_distrib,
      matrix_det_leibniz_second_order_at_one,
      matrix_det_leibniz_first_order_at_one] at hφ
    exact (hφ.congr_deriv (by ring)).congr_of_eventuallyEq (hdet.mono fun t ht ↦ ht.deriv)
private theorem sqrt_derivatives_at_one : ∀ (h : ℝ → ℝ) (h₁ : ℝ), h 0 = 1 → HasDerivAt h h₁ 0 → HasDerivAt (fun t ↦ Real.sqrt (h t)) (h₁ / 2) 0 ∧ ∀ h₂ : ℝ, (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ h t) → HasDerivAt (deriv h) h₂ 0 → HasDerivAt (deriv (fun t ↦ Real.sqrt (h t))) (h₂ / 2 - h₁ ^ 2 / 4) 0 := by
  intro h h₁ h0 hd
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (h t)) (h₁ / 2) 0 := by
    simpa [h0] using hd.sqrt (by rw [h0]; exact one_ne_zero)
  refine ⟨hsqrt, fun h₂ hdiff hdd ↦ ?_⟩
  have hpos : ∀ᶠ t in 𝓝 0, 0 < h t :=
    hd.continuousAt.eventually (lt_mem_nhds (by rw [h0]; exact one_pos))
  have heq : deriv (fun t ↦ Real.sqrt (h t)) =ᶠ[𝓝 0]
      fun t ↦ deriv h t / (2 * Real.sqrt (h t)) := by
    filter_upwards [hpos, hdiff] with t ht hdt
    exact (hdt.hasDerivAt.sqrt ht.ne').deriv
  have hq := hdd.fun_div (hsqrt.const_mul 2) (by rw [h0, Real.sqrt_one]; norm_num)
  rw [hd.deriv, h0, Real.sqrt_one] at hq
  convert hq.congr_of_eventuallyEq heq using 1
  ring
private theorem gram_det_identity : ∀ (N N' : ℕ) (T : Submodule ℝ (Rn N)) (A : Rn N →L[ℝ] Rn N'), areaJacobianT (A.comp T.subtypeL) = Real.sqrt ((1 - T.starProjection + T.starProjection ∘L ContinuousLinearMap.adjoint A ∘L A ∘L T.starProjection).det) := by
  intro N N' T A
  have hadj : ContinuousLinearMap.adjoint (A.comp T.subtypeL) =
      T.orthogonalProjectionOnto ∘L ContinuousLinearMap.adjoint A := by
    rw [ContinuousLinearMap.adjoint_comp, T.adjoint_subtypeL]
  let e : (T × Tᗮ) ≃ₗ[ℝ] Rn N := Submodule.prodEquivOfIsCompl T Tᗮ T.isCompl_orthogonal
  have hblock : ((1 - T.starProjection + T.starProjection ∘L ContinuousLinearMap.adjoint A ∘L
        A ∘L T.starProjection : Rn N →L[ℝ] Rn N) : Rn N →ₗ[ℝ] Rn N) =
      (e : (T × Tᗮ) →ₗ[ℝ] Rn N) ∘ₗ
        (LinearMap.prodMap ((ContinuousLinearMap.adjoint (A.comp T.subtypeL) ∘L
          A.comp T.subtypeL : T →L[ℝ] T) : T →ₗ[ℝ] T) LinearMap.id) ∘ₗ
        (e.symm : Rn N →ₗ[ℝ] (T × Tᗮ)) := by
    rw [← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm]
    refine LinearMap.ext fun ⟨u, w⟩ => ?_
    have hu : T.starProjection (u : Rn N) = u := T.starProjection_mem_subspace_eq_self u
    have hw : T.starProjection (w : Rn N) = 0 := T.starProjection_apply_eq_zero_iff.mpr w.2
    simp [e, hadj, hu, hw, add_comm]
  unfold areaJacobianT
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, hblock, LinearMap.det_conj,
    LinearMap.det_prodMap, LinearMap.det_id, mul_one]
private theorem gram_det_derivatives : ∀ (N : ℕ) (T : Submodule ℝ (Rn N)) (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ T) (A : ℝ → Rn N →L[ℝ] Rn N), A 0 = 1 → let j : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - T.starProjection + T.starProjection ∘L ContinuousLinearMap.adjoint (A t) ∘L A t ∘L T.starProjection).det); (∀ A₁ : Rn N →L[ℝ] Rn N, HasDerivAt A A₁ 0 → HasDerivAt j (∑ i, inner ℝ (b i : Rn N) (A₁ (b i : Rn N))) 0) ∧ ∀ A₁ A₂ : Rn N →L[ℝ] Rn N, (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ A t) → HasDerivAt A A₁ 0 → HasDerivAt (deriv A) A₂ 0 → HasDerivAt (deriv j) (∑ i, inner ℝ (b i : Rn N) (A₂ (b i : Rn N)) + (∑ i, inner ℝ (b i : Rn N) (A₁ (b i : Rn N))) ^ 2 + ∑ i, ‖A₁ (b i : Rn N) - T.starProjection (A₁ (b i : Rn N))‖ ^ 2 - ∑ i, ∑ k, inner ℝ (b i : Rn N) (A₁ (b k : Rn N)) * inner ℝ (b k : Rn N) (A₁ (b i : Rn N))) 0 := by
  intro N T ι _ b A hA0 j
  classical
  let G : ℝ → Matrix ι ι ℝ := fun t ↦
    Matrix.of fun i k ↦ inner ℝ (A t (b i : Rn N)) (A t (b k : Rn N))
  have hj : j = fun t ↦ Real.sqrt (G t).det := by
    funext t
    dsimp only [j]
    rw [← gram_det_identity N N T (A t), areaJacobianT,
      ← ContinuousLinearMap.normDet_sq, LinearMap.normDet_sq_eq_det_gram _ b]
    rfl
  have hG0 : G 0 = 1 := by
    ext i k
    simp [G, hA0, Matrix.one_apply, ← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal]
  have hh0 : (G 0).det = 1 := by rw [hG0, Matrix.det_one]
  have happ : ∀ {B : ℝ → Rn N →L[ℝ] Rn N} {B' : Rn N →L[ℝ] Rn N} {t : ℝ} (v : Rn N),
      HasDerivAt B B' t → HasDerivAt (fun s ↦ B s v) (B' v) t := by
    intro B B' t v hB
    simpa using hB.clm_apply (hasDerivAt_const t v)
  obtain ⟨hdet1, hdet2⟩ := matrix_det_derivatives_at_one ι G hG0
  refine ⟨fun A₁ hA₁ ↦ ?_, fun A₁ A₂ hdiff hA₁ hA₂ ↦ ?_⟩
  · let G₁ : Matrix ι ι ℝ := Matrix.of fun i k ↦
      inner ℝ (b i : Rn N) (A₁ (b k : Rn N)) + inner ℝ (A₁ (b i : Rn N)) (b k : Rn N)
    have hG₁ : ∀ i k, HasDerivAt (fun t ↦ G t i k) (G₁ i k) 0 := by
      intro i k
      have h := (happ (b i : Rn N) hA₁).inner ℝ (happ (b k : Rn N) hA₁)
      rw [hA0, one_apply_eq_self, one_apply_eq_self] at h
      exact h
    have h := (sqrt_derivatives_at_one (fun t ↦ (G t).det) _ hh0
      (hdet1 G₁ hG₁)).1
    rw [hj]
    convert h using 1
    simp only [G₁, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, real_inner_comm (b _ : Rn N)
      (A₁ _), ← two_mul, ← Finset.mul_sum]
    ring
  · have hd0 : deriv A 0 = A₁ := hA₁.deriv
    let G' : ℝ → Matrix ι ι ℝ := fun t ↦ Matrix.of fun i k ↦
      inner ℝ (A t (b i : Rn N)) (deriv A t (b k : Rn N)) +
        inner ℝ (deriv A t (b i : Rn N)) (A t (b k : Rn N))
    have hG' : ∀ᶠ t in 𝓝 0, ∀ i k, HasDerivAt (fun s ↦ G s i k) (G' t i k) t := by
      filter_upwards [hdiff] with t ht i k
      exact (happ (b i : Rn N) ht.hasDerivAt).inner ℝ (happ (b k : Rn N) ht.hasDerivAt)
    let G₂ : Matrix ι ι ℝ := Matrix.of fun i k ↦
      (inner ℝ (b i : Rn N) (A₂ (b k : Rn N)) + inner ℝ (A₁ (b i : Rn N)) (A₁ (b k : Rn N))) +
        (inner ℝ (A₁ (b i : Rn N)) (A₁ (b k : Rn N)) + inner ℝ (A₂ (b i : Rn N)) (b k : Rn N))
    have hG₂ : ∀ i k, HasDerivAt (fun t ↦ G' t i k) (G₂ i k) 0 := by
      intro i k
      have h := ((happ (b i : Rn N) hA₁).inner ℝ (happ (b k : Rn N) hA₂)).add
        ((happ (b i : Rn N) hA₂).inner ℝ (happ (b k : Rn N) hA₁))
      rw [hA0, hd0, one_apply_eq_self, one_apply_eq_self] at h
      exact h
    obtain ⟨hhdiff, hh2⟩ := hdet2 G' G₂ hG' hG₂
    have h := (sqrt_derivatives_at_one (fun t ↦ (G t).det) _ hh0
      (hdet1 (G' 0) hG'.self_of_nhds)).2 _ hhdiff hh2
    rw [hj]
    convert h using 1
    have hG'0 : ∀ i k, G' 0 i k = inner ℝ (b i : Rn N) (A₁ (b k : Rn N)) +
        inner ℝ (b k : Rn N) (A₁ (b i : Rn N)) := by
      intro i k
      simp only [G', Matrix.of_apply, hA0, hd0, one_apply_eq_self, real_inner_comm (b k : Rn N)]
    have htr1 : (G' 0).trace = 2 * ∑ i, inner ℝ (b i : Rn N) (A₁ (b i : Rn N)) := by
      simp only [Matrix.trace, Matrix.diag_apply, hG'0, ← two_mul, ← Finset.mul_sum]
    have htr2 : G₂.trace = 2 * ∑ i, inner ℝ (b i : Rn N) (A₂ (b i : Rn N)) +
        2 * ∑ i, ‖A₁ (b i : Rn N)‖ ^ 2 := by
      simp only [G₂, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, real_inner_self_eq_norm_sq,
        real_inner_comm (b _ : Rn N) (A₂ _), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsq : ∀ a : ι → ι → ℝ, ∑ i, ∑ k, (a i k + a k i) * (a k i + a i k) =
        2 * ∑ i, ∑ k, a i k ^ 2 + 2 * ∑ i, ∑ k, a i k * a k i := by
      intro a
      have hc : ∑ i, ∑ k, a k i ^ 2 = ∑ i, ∑ k, a i k ^ 2 := Finset.sum_comm
      calc ∑ i, ∑ k, (a i k + a k i) * (a k i + a i k)
          = ∑ i, ∑ k, a i k ^ 2 + ∑ i, ∑ k, a k i ^ 2 + 2 * ∑ i, ∑ k, a i k * a k i := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = 2 * ∑ i, ∑ k, a i k ^ 2 + 2 * ∑ i, ∑ k, a i k * a k i := by rw [hc]; ring
    have htr3 : (G' 0 * G' 0).trace =
        2 * ∑ i, ∑ k, inner ℝ (b i : Rn N) (A₁ (b k : Rn N)) ^ 2 +
          2 * ∑ i, ∑ k, inner ℝ (b i : Rn N) (A₁ (b k : Rn N)) *
            inner ℝ (b k : Rn N) (A₁ (b i : Rn N)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hG'0]
      exact hsq fun i k ↦ inner ℝ (b i : Rn N) (A₁ (b k : Rn N))
    have hnormal : ∀ v : Rn N,
        ‖v - T.starProjection v‖ ^ 2 = ‖v‖ ^ 2 - ∑ k, inner ℝ (b k : Rn N) v ^ 2 := by
      intro v
      have hpars : ∑ k, inner ℝ (b k : Rn N) v ^ 2 = ‖T.starProjection v‖ ^ 2 := by
        rw [Submodule.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_inner_right]
        simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      have horth : inner ℝ (v - T.starProjection v) (T.starProjection v) = 0 :=
        Submodule.starProjection_inner_eq_zero v _ (T.starProjection_apply_mem v)
      have hpyth := norm_add_sq_real (v - T.starProjection v) (T.starProjection v)
      rw [sub_add_cancel, horth] at hpyth
      rw [hpars]
      linarith
    have hnsum : ∑ i, ‖A₁ (b i : Rn N) - T.starProjection (A₁ (b i : Rn N))‖ ^ 2 =
        ∑ i, ‖A₁ (b i : Rn N)‖ ^ 2 - ∑ i, ∑ k, inner ℝ (b i : Rn N) (A₁ (b k : Rn N)) ^ 2 := by
      simp only [hnormal, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i k ↦ inner ℝ (b k : Rn N) (A₁ (b i : Rn N)) ^ 2)]
    rw [htr1, htr2, htr3, hnsum]
    ring
private theorem deformation_vanish_off_closed : ∀ (N : ℕ) (K : Set (Rn N)) (φ : ℝ → Rn N → Rn N), IsClosed K → (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ K → φ t x = x) → ∀ x, x ∉ K → initialVelocity φ x = 0 ∧ initialAcceleration φ x = 0 ∧ fderiv ℝ (initialVelocity φ) x = 0 ∧ fderiv ℝ (initialAcceleration φ) x = 0 := by
  intro N K φ hK hfix
  have hderiv : ∀ y, y ∉ K → ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun s ↦ φ s y) t = 0 := by
    intro y hy t ht
    have hconst : (fun s ↦ φ s y) =ᶠ[𝓝 t] fun _ ↦ y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hfix s hs y hy
    rw [hconst.deriv_eq, deriv_const]
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hX : ∀ y, y ∉ K → initialVelocity φ y = 0 := fun y hy ↦ hderiv y hy 0 h0
  have hZ : ∀ y, y ∉ K → initialAcceleration φ y = 0 := by
    intro y hy
    have hzero : (fun t ↦ deriv (fun s ↦ φ s y) t) =ᶠ[𝓝 0] fun _ ↦ (0 : Rn N) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
      exact hderiv y hy t ht
    change deriv (fun t ↦ deriv (fun s ↦ φ s y) t) 0 = 0
    rw [hzero.deriv_eq, deriv_const]
  intro x hx
  have hnhds : Kᶜ ∈ 𝓝 x := hK.isOpen_compl.mem_nhds hx
  have hXloc : initialVelocity φ =ᶠ[𝓝 x] fun _ ↦ (0 : Rn N) := by
    filter_upwards [hnhds] with y hy
    exact hX y hy
  have hZloc : initialAcceleration φ =ᶠ[𝓝 x] fun _ ↦ (0 : Rn N) := by
    filter_upwards [hnhds] with y hy
    exact hZ y hy
  refine ⟨hX x hx, hZ x hx, ?_, ?_⟩
  · rw [hXloc.fderiv_eq, fderiv_const_apply]
  · rw [hZloc.fderiv_eq, fderiv_const_apply]
private theorem deformation_partials_contDiffOn : ∀ (N : ℕ) (Φ : ℝ → Rn N → Rn N) (O : Set (ℝ × Rn N)) (m n : WithTop ℕ∞), IsOpen O → ContDiffOn ℝ n (fun p : ℝ × Rn N ↦ Φ p.1 p.2) O → m + 1 ≤ n → ContDiffOn ℝ m (fun p : ℝ × Rn N ↦ fderiv ℝ (Φ p.1) p.2) O ∧ ContDiffOn ℝ m (fun p : ℝ × Rn N ↦ deriv (fun s ↦ Φ s p.2) p.1) O := by
  intro N Φ O m n hO hF hmn
  have hn : n ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hmn)).ne'
  have hdiff : ∀ p ∈ O, DifferentiableAt ℝ (fun p : ℝ × Rn N ↦ Φ p.1 p.2) p := fun p hp ↦
    (hF.contDiffAt (hO.mem_nhds hp)).differentiableAt hn
  have hDF : ContDiffOn ℝ m (fderiv ℝ fun p : ℝ × Rn N ↦ Φ p.1 p.2) O :=
    hF.fderiv_of_isOpen hO hmn
  constructor
  · refine (hDF.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Rn N)))).congr ?_
    rintro ⟨t, x⟩ hp
    exact (HasFDerivAt.comp (g := fun p : ℝ × Rn N => Φ p.1 p.2)
      (f := fun x' : Rn N => (t, x')) (x := x)
      (hdiff (t, x) hp).hasFDerivAt (hasFDerivAt_prodMk_right t x)).fderiv
  · refine (hDF.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : Rn N))))).congr ?_
    rintro ⟨t, x⟩ hp
    have hcurve : HasDerivAt (fun t' : ℝ => (t', x)) (1, 0) t := by
      simpa using (HasDerivAt.prodMk (hasDerivAt_id (x := t)) (hasDerivAt_const (x := t) (c := x)))
    exact (HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × Rn N => Φ p.1 p.2)
      (f := fun t' : ℝ => (t', x)) (x := t)
      (hdiff (t, x) hp).hasFDerivAt hcurve).deriv
private theorem deformation_mixed_partial : ∀ (N : ℕ) (Φ : ℝ → Rn N → Rn N) (t : ℝ) (y : Rn N), ContDiffAt ℝ 2 (fun p : ℝ × Rn N ↦ Φ p.1 p.2) (t, y) → HasDerivAt (fun s ↦ fderiv ℝ (Φ s) y) (fderiv ℝ (fun x ↦ deriv (fun s ↦ Φ s x) t) y) t := by
  intro N Φ t y hF
  set F : ℝ × Rn N → Rn N := fun p ↦ Φ p.1 p.2
  set e₀ : ℝ × Rn N := (1, 0)
  set L : Rn N →L[ℝ] ℝ × Rn N := ContinuousLinearMap.inr ℝ ℝ (Rn N)
  set M : ℝ × Rn N → (Rn N →L[ℝ] Rn N) := fun p ↦ (fderiv ℝ (fderiv ℝ F) p e₀).comp L
  obtain ⟨u, hu, hFu⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  have hB : IsOpen (ball (t, y) r) := isOpen_ball
  have hFB : ContDiffOn ℝ 2 F (ball (t, y) r) := hFu.mono hru
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ F) (ball (t, y) r) :=
    hFB.fderiv_of_isOpen hB (by norm_num)
  have hD2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ F)) (ball (t, y) r) :=
    hDF.fderiv_of_isOpen hB (by norm_num)
  have hF1 : ∀ p ∈ ball (t, y) r, HasFDerivAt F (fderiv ℝ F p) p := fun p hp ↦
    ((hFB.differentiableOn (by norm_num)) p hp).differentiableAt (hB.mem_nhds hp) |>.hasFDerivAt
  have hF2 : ∀ p ∈ ball (t, y) r, HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    fun p hp ↦
      ((hDF.differentiableOn (by norm_num)) p hp).differentiableAt (hB.mem_nhds hp) |>.hasFDerivAt
  have hmem : ∀ s x, |s - t| < r → dist x y < r → (s, x) ∈ ball (t, y) r := by
    intro s x hs hx
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨hs, hx⟩
  have hpath : ∀ (s : ℝ) (x : Rn N), HasDerivAt (fun σ : ℝ ↦ (σ, x)) e₀ s := fun s x ↦
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have ha : ∀ s x, (s, x) ∈ ball (t, y) r → HasFDerivAt (Φ s) ((fderiv ℝ F (s, x)).comp L) x :=
    fun s x hp ↦ (hF1 (s, x) hp).comp x (hasFDerivAt_prodMk_right s x)
  have hb : ∀ s x, (s, x) ∈ ball (t, y) r →
      HasDerivAt (fun σ ↦ Φ σ x) (fderiv ℝ F (s, x) e₀) s :=
    fun s x hp ↦ by
      have h := (hF1 (s, x) hp).comp_hasDerivAt s (hpath s x)
      exact h
  have hc : ∀ s x, (s, x) ∈ ball (t, y) r →
      HasDerivAt (fun σ ↦ (fderiv ℝ F (σ, x)).comp L) (M (s, x)) s := by
    intro s x hp
    have h1 : HasDerivAt (fun σ ↦ fderiv ℝ F (σ, x)) (fderiv ℝ (fderiv ℝ F) (s, x) e₀) s :=
      (hF2 (s, x) hp).comp_hasDerivAt s (hpath s x)
    simpa using h1.clm_comp (hasDerivAt_const s L)
  have key : HasFDerivAt (fun x ↦ deriv (fun s ↦ Φ s x) t) (M (t, y)) y := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[≠] (0 : ℝ))
      (f := fun h x ↦ h⁻¹ • (Φ (t + h) x - Φ t x))
      (f' := fun h x ↦ h⁻¹ • ((fderiv ℝ F (t + h, x)).comp L - (fderiv ℝ F (t, x)).comp L))
      (g' := fun x ↦ M (t, x)) ?_ ?_ ?_
    · rw [Metric.tendstoUniformlyOnFilter_iff]
      intro ε hε
      have hMc : ContinuousAt M (t, y) :=
        ((hD2.continuousOn.continuousAt (hB.mem_nhds (mem_ball_self hr))).clm_apply
          continuousAt_const).clm_comp continuousAt_const
      obtain ⟨δ, hδ, hδM⟩ := Metric.continuousAt_iff.mp hMc (ε / 2) (half_pos hε)
      have hδ' : 0 < min δ r := lt_min hδ hr
      have hev1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < min δ r ∧ h ≠ 0 := by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hδ'), self_mem_nhdsWithin]
          with h h1 h2
        refine ⟨?_, h2⟩
        rwa [mem_ball, Real.dist_eq, sub_zero] at h1
      have hev2 : ∀ᶠ x in 𝓝 y, dist x y < min δ r := ball_mem_nhds y hδ'
      filter_upwards [hev1.prod_mk hev2]
      rintro ⟨h, x⟩ ⟨⟨hh, hh0⟩, hx⟩
      dsimp only
      have hxδ : dist x y < δ := lt_of_lt_of_le hx (min_le_left _ _)
      have hxr : dist x y < r := lt_of_lt_of_le hx (min_le_right _ _)
      have hclose : ∀ σ, |σ - t| < min δ r → dist (M (σ, x)) (M (t, y)) < ε / 2 := by
        intro σ hσ
        apply hδM
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
        exact ⟨lt_of_lt_of_le hσ (min_le_left _ _), hxδ⟩
      have hmvt : ‖(fderiv ℝ F (t + h, x)).comp L - (fderiv ℝ F (t, x)).comp L - h • M (t, y)‖
          ≤ ε / 2 * |h| := by
        have hderiv : ∀ σ ∈ ball t (min δ r), HasDerivWithinAt
            (fun σ ↦ (fderiv ℝ F (σ, x)).comp L - σ • M (t, y)) (M (σ, x) - M (t, y))
            (ball t (min δ r)) σ := by
          intro σ hσ
          rw [mem_ball, Real.dist_eq] at hσ
          have h1 := hc σ x (hmem σ x (lt_of_lt_of_le hσ (min_le_right _ _)) hxr)
          have h2 := (hasDerivAt_id' σ).smul_const (M (t, y))
          have h3 := (h1.sub h2).hasDerivWithinAt (s := ball t (min δ r))
          rw [one_smul] at h3
          exact h3
        have hbound : ∀ σ ∈ ball t (min δ r), ‖M (σ, x) - M (t, y)‖ ≤ ε / 2 := by
          intro σ hσ
          rw [mem_ball, Real.dist_eq] at hσ
          rw [← dist_eq_norm]
          exact (hclose σ hσ).le
        have hth : t + h ∈ ball t (min δ r) := by
          rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
          exact hh
        have hlip := (convex_ball t (min δ r)).norm_image_sub_le_of_norm_hasDerivWithin_le
          hderiv hbound (mem_ball_self hδ') hth
        simp only [add_sub_cancel_left, Real.norm_eq_abs] at hlip
        calc _ = ‖(fderiv ℝ F (t + h, x)).comp L - (t + h) • M (t, y)
              - ((fderiv ℝ F (t, x)).comp L - t • M (t, y))‖ := by
              congr 1
              rw [show (t + h) • M (t, y) = t • M (t, y) + h • M (t, y) from add_smul t h (M (t, y))]
              abel
          _ ≤ ε / 2 * |h| := hlip
      have hfinal : dist (M (t, y))
          (h⁻¹ • ((fderiv ℝ F (t + h, x)).comp L - (fderiv ℝ F (t, x)).comp L)) ≤ ε / 2 := by
        rw [dist_eq_norm]
        have e2 : M (t, y) - h⁻¹ • ((fderiv ℝ F (t + h, x)).comp L - (fderiv ℝ F (t, x)).comp L)
            = -(h⁻¹ • ((fderiv ℝ F (t + h, x)).comp L - (fderiv ℝ F (t, x)).comp L
              - h • M (t, y))) := by
          rw [smul_sub (h⁻¹) _ (h • M (t, y)), smul_smul, inv_mul_cancel₀ hh0, one_smul]; abel
        rw [e2, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs]
        have habs : 0 < |h| := abs_pos.mpr hh0
        calc |h|⁻¹ * ‖_‖ ≤ |h|⁻¹ * (ε / 2 * |h|) := by gcongr
          _ = ε / 2 := by field_simp
      calc dist (M (t, x)) (h⁻¹ • ((fderiv ℝ F (t + h, x)).comp L - (fderiv ℝ F (t, x)).comp L))
          ≤ dist (M (t, x)) (M (t, y)) + dist (M (t, y))
              (h⁻¹ • ((fderiv ℝ F (t + h, x)).comp L - (fderiv ℝ F (t, x)).comp L)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hclose t (by simpa using hδ')) hfinal
        _ = ε := add_halves ε
    · have h1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < r := by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hr)] with h h1
        rwa [mem_ball, Real.dist_eq, sub_zero] at h1
      have h2 : ∀ᶠ x in 𝓝 y, dist x y < r := ball_mem_nhds y hr
      filter_upwards [h1.prod_mk h2]
      rintro ⟨h, x⟩ ⟨hh, hx⟩
      have p1 := ha (t + h) x (hmem (t + h) x (by simpa using hh) hx)
      have p2 := ha t x (hmem t x (by simpa using hr) hx)
      exact (p1.sub p2).const_smul h⁻¹
    · filter_upwards [ball_mem_nhds y hr] with x hx
      have hbx := hb t x (hmem t x (by simpa using hr) hx)
      change Tendsto (fun h ↦ h⁻¹ • (Φ (t + h) x - Φ t x)) (𝓝[≠] 0) (𝓝 (deriv (fun s ↦ Φ s x) t))
      rw [hbx.deriv]
      exact hbx.tendsto_slope_zero
  rw [key.fderiv]
  refine (hc t y (mem_ball_self hr)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds t hr] with s hs
  rw [mem_ball, Real.dist_eq] at hs
  exact (ha s y (hmem s y hs (by simpa using hr))).fderiv
private theorem deformation_calculus : ∀ (N : ℕ) (U K : Set (Rn N)) (φ : ℝ → Rn N → Rn N), (∀ r : ℕ∞, IsAdmissibleDeformation r U K φ → ∀ x, x ∉ K → initialVelocity φ x = 0 ∧ initialAcceleration φ x = 0 ∧ fderiv ℝ (initialVelocity φ) x = 0 ∧ fderiv ℝ (initialAcceleration φ) x = 0) ∧ (IsAdmissibleDeformation 2 U K φ → (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ 1 (fun p : ℝ × Rn N ↦ fderiv ℝ (φ p.1) p.2) (t, x)) ∧ ∀ y ∈ U, fderiv ℝ (φ 0) y = 1 ∧ HasDerivAt (fun t ↦ fderiv ℝ (φ t) y) (fderiv ℝ (initialVelocity φ) y) 0) ∧ (IsAdmissibleDeformation 3 U K φ → (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ 2 (fun p : ℝ × Rn N ↦ fderiv ℝ (φ p.1) p.2) (t, x)) ∧ ∀ y ∈ U, (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun s ↦ fderiv ℝ (φ s) y) t) ∧ HasDerivAt (deriv (fun s ↦ fderiv ℝ (φ s) y)) (fderiv ℝ (initialAcceleration φ) y) 0) := by
  intro N U K φ
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hI : Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := isOpen_Ioo.mem_nhds h0
  refine ⟨?_, ?_, ?_⟩
  · rintro r ⟨-, hK, -, -, -, hfix, -⟩
    exact deformation_vanish_off_closed N K φ hK.isClosed hfix
  · rintro ⟨hU, -, -, hC, hid, -, -⟩
    have hO : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ U) := isOpen_Ioo.prod hU
    have hA := (deformation_partials_contDiffOn N φ _ 1 _ hO hC
      (by norm_num)).1
    refine ⟨fun t ht x hx ↦ hA.contDiffAt (hO.mem_nhds ⟨ht, hx⟩), fun y hy ↦ ⟨?_, ?_⟩⟩
    · have hid' : φ 0 =ᶠ[𝓝 y] id := Filter.eventually_of_mem (hU.mem_nhds hy) hid
      rw [hid'.fderiv_eq, fderiv_id]
      rfl
    · exact deformation_mixed_partial N φ 0 y
        (hC.contDiffAt (hO.mem_nhds ⟨h0, hy⟩))
  · rintro ⟨hU, -, -, hC, -, -, -⟩
    have hO : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ U) := isOpen_Ioo.prod hU
    obtain ⟨hA, hΨ⟩ := deformation_partials_contDiffOn N φ _ 2 _ hO hC
      (by norm_num)
    refine ⟨fun t ht x hx ↦ hA.contDiffAt (hO.mem_nhds ⟨ht, hx⟩), fun y hy ↦ ?_⟩
    have hM : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ fderiv ℝ (φ s) y)
        (fderiv ℝ (fun x ↦ deriv (fun s ↦ φ s x) t) y) t := fun t ht ↦
      deformation_mixed_partial N φ t y
        ((hC.contDiffAt (hO.mem_nhds ⟨ht, hy⟩)).of_le (by norm_num))
    refine ⟨Filter.eventually_of_mem hI fun t ht ↦ (hM t ht).differentiableAt, ?_⟩
    exact (deformation_mixed_partial N (fun t x ↦ deriv (fun s ↦ φ s x) t)
      0 y (hΨ.contDiffAt (hO.mem_nhds ⟨h0, hy⟩))).congr_of_eventuallyEq
      (Filter.eventually_of_mem hI fun t ht ↦ (hM t ht).deriv)
private theorem jacobian_family : ∀ (N : ℕ) (U K : Set (Rn N)) (φ : ℝ → Rn N → Rn N), let g : ℝ × (Rn N × (Rn N →L[ℝ] Rn N)) → ℝ := fun p ↦ Real.sqrt ((1 - p.2.2 + p.2.2 ∘L ContinuousLinearMap.adjoint (fderiv ℝ (φ p.1) p.2.1) ∘L fderiv ℝ (φ p.1) p.2.1 ∘L p.2.2).det); (IsAdmissibleDeformation 2 U K φ → (∀ x ∈ U, ∀ P : Rn N →L[ℝ] Rn N, P ∘L P = P → ContDiffAt ℝ 1 g (0, (x, P))) ∧ ∀ (M : Set (Rn N)) (y : Rn N), y ∈ U → y ∈ M → HasDerivAt (fun t ↦ g (t, (y, tangentProjectionOn M y))) (tangentialDivergenceOn M (initialVelocity φ) y) 0) ∧ (IsAdmissibleDeformation 3 U K φ → (∀ x ∈ U, ∀ P : Rn N →L[ℝ] Rn N, P ∘L P = P → ContDiffAt ℝ 2 g (0, (x, P))) ∧ ∀ (M : Set (Rn N)) (y : Rn N), y ∈ U → y ∈ M → HasDerivAt (fun t ↦ deriv (fun s ↦ g (s, (y, tangentProjectionOn M y))) t) (secondVariationIntegrandOn M φ y) 0) ∧ ∀ r : ℕ∞, IsAdmissibleDeformation r U K φ → ∀ (M : Set (Rn N)) (y : Rn N), y ∉ K → tangentialDivergenceOn M (initialVelocity φ) y = 0 ∧ secondVariationIntegrandOn M φ y = 0 := by
  intro N U K φ g
  have hG := gram_det_derivatives
  have hD := deformation_calculus N U K φ
  have h32 : IsAdmissibleDeformation 3 U K φ → IsAdmissibleDeformation 2 U K φ := by
    rintro ⟨hU, hK, hKU, hφ, hφ0, hfix, hbij⟩
    exact ⟨hU, hK, hKU, hφ.of_le (by exact_mod_cast (by norm_num : (2 : ℕ∞) ≤ 3)), hφ0, hfix, hbij⟩
  have hdet : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k (fun B : Rn N →L[ℝ] Rn N ↦ B.det) := by
    intro k
    classical
    let e := EuclideanSpace.basisFun (Fin N) ℝ
    have h : (fun B : Rn N →L[ℝ] Rn N ↦ B.det) = fun B ↦
        ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i, inner ℝ (e (σ i)) (B (e i)) := by
      funext B
      change LinearMap.det (B : Rn N →ₗ[ℝ] Rn N) = _
      rw [← LinearMap.det_toMatrix e.toBasis, Matrix.det_apply]
      simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [h]
    refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ (contDiff_prod fun i _ ↦ ?_)
    exact contDiff_const.inner ℝ (ContinuousLinearMap.apply ℝ (Rn N) (e i)).contDiff
  have hadj : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k
      (fun B : Rn N →L[ℝ] Rn N ↦ ContinuousLinearMap.adjoint B) := by
    intro k
    let L : (Rn N →L[ℝ] Rn N) →L[ℝ] (Rn N →L[ℝ] Rn N) :=
      { toFun := fun B ↦ ContinuousLinearMap.adjoint B
        map_add' := fun B C ↦ map_add _ B C
        map_smul' := fun c B ↦ by simp
        cont := ContinuousLinearMap.adjoint.continuous }
    exact L.contDiff
  have hsmooth : ∀ {k : WithTop ℕ∞} (x : Rn N) (P : Rn N →L[ℝ] Rn N), P ∘L P = P →
      ContDiffAt ℝ k (fun p : ℝ × Rn N ↦ fderiv ℝ (φ p.1) p.2) (0, x) →
      fderiv ℝ (φ 0) x = 1 → ContDiffAt ℝ k g (0, (x, P)) := by
    intro k x P hP hA hA0
    have hA' : ContDiffAt ℝ k
        (fun p : ℝ × (Rn N × (Rn N →L[ℝ] Rn N)) ↦ fderiv ℝ (φ p.1) p.2.1) (0, (x, P)) :=
      hA.comp (f := fun p : ℝ × (Rn N × (Rn N →L[ℝ] Rn N)) ↦ (p.1, p.2.1)) (0, (x, P))
        (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    have hP' : ContDiffAt ℝ k (fun p : ℝ × (Rn N × (Rn N →L[ℝ] Rn N)) ↦ p.2.2) (0, (x, P)) :=
      contDiffAt_snd.snd
    have hΓ : ContDiffAt ℝ k (fun p : ℝ × (Rn N × (Rn N →L[ℝ] Rn N)) ↦ 1 - p.2.2 +
        p.2.2 ∘L ContinuousLinearMap.adjoint (fderiv ℝ (φ p.1) p.2.1) ∘L fderiv ℝ (φ p.1) p.2.1 ∘L
          p.2.2) (0, (x, P)) :=
      (contDiffAt_const.sub hP').add
        (hP'.clm_comp ((hadj.contDiffAt.comp _ hA').clm_comp (hA'.clm_comp hP')))
    have h1 : 1 - P + P ∘L ContinuousLinearMap.adjoint (fderiv ℝ (φ 0) x) ∘L fderiv ℝ (φ 0) x ∘L
        P = 1 := by
      rw [hA0, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp, hP, sub_add_cancel]
    refine (hdet.contDiffAt.comp _ hΓ).sqrt ?_
    change (1 - P + P ∘L ContinuousLinearMap.adjoint (fderiv ℝ (φ 0) x) ∘L fderiv ℝ (φ 0) x ∘L
      P).det ≠ 0
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_one, map_one]
    exact one_ne_zero
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun h2 ↦ ⟨fun x hx P hP ↦ ?_, fun M y hy hyM ↦ ?_⟩,
    fun h3 ↦ ⟨fun x hx P hP ↦ ?_, fun M y hy hyM ↦ ?_⟩, fun r hr M y hy ↦ ?_⟩
  · exact hsmooth x P hP ((hD.2.1 h2).1 0 h0 x hx) ((hD.2.1 h2).2 x hx).1
  · obtain ⟨hA0, hA1⟩ := (hD.2.1 h2).2 y hy
    rw [tangentProjectionOn_of_mem hyM, tangentialDivergenceOn_of_mem hyM (initialVelocity φ)]
    exact (hG N (tangentSpace M y hyM) _ (stdOrthonormalBasis ℝ (tangentSpace M y hyM))
      (fun t ↦ fderiv ℝ (φ t) y) hA0).1 _ hA1
  · exact hsmooth x P hP ((hD.2.2 h3).1 0 h0 x hx) ((hD.2.1 (h32 h3)).2 x hx).1
  · obtain ⟨hA0, hA1⟩ := (hD.2.1 (h32 h3)).2 y hy
    obtain ⟨hev, hA2⟩ := (hD.2.2 h3).2 y hy
    rw [tangentProjectionOn_of_mem hyM, secondVariationIntegrandOn_of_mem hyM]
    exact (hG N (tangentSpace M y hyM) _ (stdOrthonormalBasis ℝ (tangentSpace M y hyM))
      (fun t ↦ fderiv ℝ (φ t) y) hA0).2 _ _ hev hA1 hA2
  · obtain ⟨-, -, hX, hZ⟩ := hD.1 r hr y hy
    by_cases hyM : y ∈ M
    · simp [secondVariationIntegrandOn, tangentialDivergenceOn, hyM,
        secondVariationIntegrand, tangentialDivergence, normalPart, hX, hZ]
    · simp [secondVariationIntegrandOn, tangentialDivergenceOn, hyM]
private theorem param_integral_deriv : ∀ (α X : Type) [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X] (μ : Measure α) (S : Set α) (C : Set X) (e : α → X) (g : ℝ × X → ℝ), MeasurableSet S → μ S < ⊤ → IsCompact C → (∀ z ∈ S, e z ∈ C) → AEStronglyMeasurable e (μ.restrict S) → ((∀ x ∈ C, ContDiffAt ℝ 1 g (0, x)) → (∀ᶠ t in 𝓝 0, Integrable (fun z ↦ g (t, e z)) (μ.restrict S)) ∧ HasDerivAt (fun t ↦ ∫ z in S, g (t, e z) ∂μ) (∫ z in S, deriv (fun t ↦ g (t, e z)) 0 ∂μ) 0) ∧ ((∀ x ∈ C, ContDiffAt ℝ 2 g (0, x)) → (∀ᶠ t in 𝓝 0, HasDerivAt (fun s ↦ ∫ z in S, g (s, e z) ∂μ) (∫ z in S, deriv (fun s ↦ g (s, e z)) t ∂μ) t) ∧ HasDerivAt (fun t ↦ ∫ z in S, deriv (fun s ↦ g (s, e z)) t ∂μ) (∫ z in S, deriv (fun t ↦ deriv (fun s ↦ g (s, e z)) t) 0 ∂μ) 0) := by
  intro α X _ _ _ μ S C e g hS hμS hC heC he
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμS.ne
  have hmeas : ∀ h : X → ℝ, (∀ x ∈ C, ContinuousAt h x) →
      AEStronglyMeasurable (fun z ↦ h (e z)) (μ.restrict S) := by
    intro h hh
    obtain ⟨e', he'm, hee'⟩ := he
    have h' : AEStronglyMeasurable (fun z ↦ h (e' z)) (μ.restrict S) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n z ↦ h (he'm.approx n z)) (fun n ↦ ?_) ?_
      · exact ((he'm.approx n).map h).stronglyMeasurable.aestronglyMeasurable
      · filter_upwards [hee', ae_restrict_mem hS] with z hz hzS
        exact (hh (e' z) (hz ▸ heC z hzS)).tendsto.comp (he'm.tendsto_approx z)
    exact h'.congr (hee'.fun_comp h).symm
  have facts : ∀ (G : ℝ × X → ℝ) (t : ℝ) (x : X), ContDiffAt ℝ 1 G (t, x) →
      ContinuousAt G (t, x) ∧ ContinuousAt (fun q ↦ fderiv ℝ G q (1, 0)) (t, x) ∧
        HasDerivAt (fun s ↦ G (s, x)) (fderiv ℝ G (t, x) (1, 0)) t := by
    intro G t x hG
    refine ⟨hG.continuousAt, ?_, ?_⟩
    · exact (hG.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
    · exact (hG.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have tube : ∀ n : WithTop ℕ∞, n ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) →
      (∀ x ∈ C, ContDiffAt ℝ n g (0, x)) →
        ∃ r > 0, ∀ t : ℝ, |t| < 2 * r → ∀ x ∈ C, ContDiffAt ℝ n g (t, x) := by
    intro n hn hg
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C, ContDiffAt ℝ n g (t, x) :=
      hC.eventually_forall_of_forall_eventually (P := fun t x ↦ ContDiffAt ℝ n g (t, x))
        fun x hx ↦ (hg x hx).eventually hn
    obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε / 2, half_pos hε, fun t ht x hx ↦ hεball ?_ x hx⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  have core : ∀ (G G' : ℝ × X → ℝ) (r : ℝ), 0 < r →
      (∀ t : ℝ, |t| < 2 * r → ∀ x ∈ C, ContinuousAt G (t, x) ∧ ContinuousAt G' (t, x) ∧
        HasDerivAt (fun s ↦ G (s, x)) (G' (t, x)) t) →
      ∀ t₀ : ℝ, |t₀| < r → Integrable (fun z ↦ G (t₀, e z)) (μ.restrict S) ∧
        HasDerivAt (fun t ↦ ∫ z in S, G (t, e z) ∂μ) (∫ z in S, G' (t₀, e z) ∂μ) t₀ := by
    intro G G' r hr hG t₀ ht₀
    have hmG : ∀ t : ℝ, |t| < 2 * r → AEStronglyMeasurable (fun z ↦ G (t, e z)) (μ.restrict S) :=
      fun t ht ↦ hmeas (fun x ↦ G (t, x)) fun x hx ↦
        (hG t ht x hx).1.comp (continuous_const.prodMk continuous_id).continuousAt
    have hmG' : ∀ t : ℝ, |t| < 2 * r → AEStronglyMeasurable (fun z ↦ G' (t, e z)) (μ.restrict S) :=
      fun t ht ↦ hmeas (fun x ↦ G' (t, x)) fun x hx ↦
        (hG t ht x hx).2.1.comp (continuous_const.prodMk continuous_id).continuousAt
    have hQ : IsCompact (closedBall (0 : ℝ) r ×ˢ C) := (isCompact_closedBall 0 r).prod hC
    have hQmem : ∀ p ∈ closedBall (0 : ℝ) r ×ˢ C, |p.1| < 2 * r ∧ p.2 ∈ C := by
      intro p hp
      refine ⟨?_, hp.2⟩
      have := hp.1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith
    obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (f := G)
      (continuousOn_of_forall_continuousAt fun p hp ↦ (hG p.1 (hQmem p hp).1 p.2 (hQmem p hp).2).1)
    obtain ⟨B', hB'⟩ := hQ.exists_bound_of_continuousOn (f := G')
      (continuousOn_of_forall_continuousAt fun p hp ↦
        (hG p.1 (hQmem p hp).1 p.2 (hQmem p hp).2).2.1)
    have hint : Integrable (fun z ↦ G (t₀, e z)) (μ.restrict S) := by
      refine (integrable_const B).mono' (hmG t₀ (by linarith [abs_nonneg t₀])) ?_
      filter_upwards [ae_restrict_mem hS] with z hz
      refine hB (t₀, e z) ⟨?_, heC z hz⟩
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact ht₀.le
    refine ⟨hint, ?_⟩
    have hpos : 0 < r - |t₀| := by linarith
    have hball : ∀ t ∈ ball t₀ (r - |t₀|), |t| < r := by
      intro t ht
      rw [mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict S)
      (F := fun t z ↦ G (t, e z)) (F' := fun t z ↦ G' (t, e z)) (x₀ := t₀)
      (bound := fun _ ↦ B') (s := ball t₀ (r - |t₀|))
      (ball_mem_nhds t₀ hpos)
      (eventually_of_mem (ball_mem_nhds t₀ hpos) fun t ht ↦
        hmG t (by linarith [hball t ht]))
      hint (hmG' t₀ (by linarith [abs_nonneg t₀]))
      (by
        filter_upwards [ae_restrict_mem hS] with z hz t ht
        refine hB' (t, e z) ⟨?_, heC z hz⟩
        rw [mem_closedBall, Real.dist_eq, sub_zero]
        exact (hball t ht).le)
      (integrable_const B')
      (by
        filter_upwards [ae_restrict_mem hS] with z hz t ht
        exact (hG t (by linarith [hball t ht]) (e z) (heC z hz)).2.2)
    exact hd.2
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨r, hr, hgr⟩ := tube 1 (by simp) h1
    have hG : ∀ t : ℝ, |t| < 2 * r → ∀ x ∈ C, ContinuousAt g (t, x) ∧
        ContinuousAt (fun q ↦ fderiv ℝ g q (1, 0)) (t, x) ∧
          HasDerivAt (fun s ↦ g (s, x)) (fderiv ℝ g (t, x) (1, 0)) t :=
      fun t ht x hx ↦ facts g t x (hgr t ht x hx)
    refine ⟨?_, ?_⟩
    · filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t ht
      rw [mem_ball, Real.dist_eq, sub_zero] at ht
      exact (core g _ r hr hG t ht).1
    · refine (core g _ r hr hG 0 (by simpa using hr)).2.congr_deriv ?_
      refine setIntegral_congr_fun hS fun z hz ↦ ?_
      exact ((hG 0 (by simpa using hr) (e z) (heC z hz)).2.2.deriv).symm
  · obtain ⟨r, hr, hgr⟩ := tube 2 (by simp) h2
    have hG : ∀ t : ℝ, |t| < 2 * r → ∀ x ∈ C, ContinuousAt g (t, x) ∧
        ContinuousAt (fun q ↦ fderiv ℝ g q (1, 0)) (t, x) ∧
          HasDerivAt (fun s ↦ g (s, x)) (fderiv ℝ g (t, x) (1, 0)) t :=
      fun t ht x hx ↦ facts g t x ((hgr t ht x hx).of_le (by norm_num))
    have hG1 : ∀ t : ℝ, |t| < 2 * r → ∀ x ∈ C,
        ContinuousAt (fun q ↦ fderiv ℝ g q (1, 0)) (t, x) ∧
        ContinuousAt (fun q ↦ fderiv ℝ (fun q ↦ fderiv ℝ g q (1, 0)) q (1, 0)) (t, x) ∧
          HasDerivAt (fun s ↦ fderiv ℝ g (s, x) (1, 0))
            (fderiv ℝ (fun q ↦ fderiv ℝ g q (1, 0)) (t, x) (1, 0)) t :=
      fun t ht x hx ↦ facts (fun q ↦ fderiv ℝ g q (1, 0)) t x
        (((hgr t ht x hx).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    have h2r : (0 : ℝ) < 2 * r := by linarith
    refine ⟨?_, ?_⟩
    · filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t ht
      rw [mem_ball, Real.dist_eq, sub_zero] at ht
      refine (core g _ r hr hG t ht).2.congr_deriv ?_
      refine setIntegral_congr_fun hS fun z hz ↦ ?_
      exact ((hG t (by linarith) (e z) (heC z hz)).2.2.deriv).symm
    · refine ((core _ _ r hr hG1 0 (by simpa using hr)).2.congr_deriv ?_).congr_of_eventuallyEq ?_
      · refine setIntegral_congr_fun hS fun z hz ↦ ?_
        have hev : (fun t ↦ deriv (fun s ↦ g (s, e z)) t) =ᶠ[𝓝 0]
            fun t ↦ fderiv ℝ g (t, e z) (1, 0) := by
          filter_upwards [ball_mem_nhds (0 : ℝ) h2r] with t ht
          rw [mem_ball, Real.dist_eq, sub_zero] at ht
          exact (hG t ht (e z) (heC z hz)).2.2.deriv
        exact (hev.deriv_eq.trans (hG1 0 (by simpa using h2r) (e z) (heC z hz)).2.2.deriv).symm
      · filter_upwards [ball_mem_nhds (0 : ℝ) h2r] with t ht
        rw [mem_ball, Real.dist_eq, sub_zero] at ht
        exact setIntegral_congr_fun hS fun z hz ↦ (hG t ht (e z) (heC z hz)).2.2.deriv
private theorem first_and_second_variation_core :
∀ (n ℓ : ℕ) (M U K : Set (Rn (n + ℓ))) (φ : ℝ → Rn (n + ℓ) → Rn (n + ℓ)),
      IsEuclideanSubmanifold (E := Rn n) 1 M →
      (∀ K', IsCompact K' → K' ⊆ U → μHE[n] (K' ∩ M) < ⊤) → IsAdmissibleDeformation 2 U K φ →
      HasDerivAt (fun t => (deformedArea n M K φ t).toReal)
          (∫ y in M, tangentialDivergenceOn M (initialVelocity φ) y ∂μHE[n]) 0 ∧
        (IsAdmissibleDeformation 3 U K φ →
          (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun t => (deformedArea n M K φ t).toReal) t) ∧
            HasDerivAt (deriv (fun t => (deformedArea n M K φ t).toReal))
              (∫ y in M, secondVariationIntegrandOn M φ y ∂μHE[n]) 0) := by
  have hImage := submanifold_image_area
  have hGram := gram_det_identity
  have hFamily := jacobian_family
  have hParam := param_integral_deriv
  intro n ℓ M U K φ hM hfin hφ
  obtain ⟨hUo, hKc, hKU, hΦ, -, -, hφbij⟩ := id hφ
  obtain ⟨hF2, hF3, hFV⟩ := hFamily (n + ℓ) U K φ
  have hMmeas : MeasurableSet M := IsEuclideanSubmanifold.measurableSet hM
  have hPcont : ContinuousOn (tangentProjectionOn M) M := continuousOn_tangentProjectionOn hM
  have hS : MeasurableSet (M ∩ K) := hMmeas.inter hKc.measurableSet
  have hμS : μHE[n] (M ∩ K) < ⊤ := by
    rw [inter_comm]
    exact hfin K hKc hKU
  set g : ℝ × (Rn (n + ℓ) × (Rn (n + ℓ) →L[ℝ] Rn (n + ℓ))) → ℝ := fun p ↦
    Real.sqrt ((1 - p.2.2 + p.2.2 ∘L ContinuousLinearMap.adjoint (fderiv ℝ (φ p.1) p.2.1) ∘L
      fderiv ℝ (φ p.1) p.2.1 ∘L p.2.2).det)
  set e : Rn (n + ℓ) → Rn (n + ℓ) × (Rn (n + ℓ) →L[ℝ] Rn (n + ℓ)) :=
    fun y ↦ (y, tangentProjectionOn M y)
  set C : Set (Rn (n + ℓ) × (Rn (n + ℓ) →L[ℝ] Rn (n + ℓ))) :=
    K ×ˢ (closedBall 0 1 ∩ {P | P ∘L P = P})
  have hC : IsCompact C :=
    hKc.prod ((isCompact_closedBall 0 1).inter_right
      (isClosed_eq (continuous_id.clm_comp continuous_id) continuous_id))
  have heC : ∀ z ∈ M ∩ K, e z ∈ C := fun z hz ↦ by
    simp only [e]
    rw [tangentProjectionOn_eq]
    exact ⟨hz.2, mem_closedBall_zero_iff.mpr (Submodule.starProjection_norm_le _),
      (Submodule.isIdempotentElem_starProjection _).eq⟩
  have hem : AEStronglyMeasurable e (μHE[n].restrict (M ∩ K)) :=
    (continuousOn_id.prodMk (hPcont.mono inter_subset_left)).aestronglyMeasurable hS
  have hP := hParam (Rn (n + ℓ)) (Rn (n + ℓ) × (Rn (n + ℓ) →L[ℝ] Rn (n + ℓ))) μHE[n] (M ∩ K) C e g
    hS hμS hC heC hem
  have hg1 : ∀ x ∈ C, ContDiffAt ℝ 1 g (0, x) := fun x hx ↦
    (hF2 hφ).1 x.1 (hKU hx.1) x.2 hx.2.2
  obtain ⟨hint, hderiv⟩ := hP.1 hg1
  have harea : ∀ t ∈ Ioo (-1 : ℝ) 1,
      μHE[n] (φ t '' (M ∩ K)) = ∫⁻ y in M ∩ K, ENNReal.ofReal (g (t, e y)) ∂μHE[n] := by
    intro t ht
    have hT : ∀ (V : Set (Rn n)) (W : Set (Rn (n + ℓ))) (ψ : Rn n → Rn (n + ℓ)),
        IsLocalParametrization 1 M V W ψ →
          ∀ x ∈ V, tangentSpaceOn M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap :=
      fun V W ψ hψ x hx ↦ by
        rw [tangentSpaceOn_of_mem ((hψ.image_eq ▸ mem_image_of_mem ψ hx).2)]
        exact IsLocalParametrization.tangentSpace_eq_range_fderiv le_rfl hψ hx _
    have hdiff : ∀ y ∈ M ∩ K, DifferentiableAt ℝ (φ t) y := by
      intro y hy
      have hΦy : DifferentiableAt ℝ (fun p : ℝ × Rn (n + ℓ) ↦ φ p.1 p.2) (t, y) :=
        (hΦ.contDiffAt ((isOpen_Ioo.prod hUo).mem_nhds ⟨ht, hKU hy.2⟩)).differentiableAt
          (by norm_num)
      exact hΦy.comp y ((differentiableAt_const t).prodMk differentiableAt_id)
    rw [hImage n (n + ℓ) (n + ℓ) M (M ∩ K) (φ t) hM hT hS inter_subset_left hdiff
      (fun y hy ↦ ((hφbij t ht).2 y (hKU hy.2)).1)
      (InjOn.mono (fun y hy ↦ hKU hy.2) (hφbij t ht).1.injOn)]
    refine lintegral_congr fun y ↦ ?_
    simp only [e]
    rw [hGram, tangentProjectionOn_eq]
  have heq : (fun t => (deformedArea n M K φ t).toReal) =ᶠ[𝓝 0] fun t ↦ ∫ z in M ∩ K, g (t, e z) ∂μHE[n] := by
    filter_upwards [hint, Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t hti ht
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ Real.sqrt_nonneg _)
      hti.aestronglyMeasurable, ← harea t ht]
    rfl
  have hval : ∫ z in M ∩ K, deriv (fun t ↦ g (t, e z)) 0 ∂μHE[n] =
      ∫ y in M, tangentialDivergenceOn M (initialVelocity φ) y ∂μHE[n] := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMmeas inter_subset_left
      fun y hy ↦ (hFV 2 hφ M y fun hyK ↦ hy.2 ⟨hy.1, hyK⟩).1]
    exact setIntegral_congr_fun hS fun z hz ↦ ((hF2 hφ).2 M z (hKU hz.2) hz.1).deriv
  refine ⟨hval ▸ hderiv.congr_of_eventuallyEq heq, fun hφ3 ↦ ?_⟩
  have hg2 : ∀ x ∈ C, ContDiffAt ℝ 2 g (0, x) := fun x hx ↦
    (hF3 hφ3).1 x.1 (hKU hx.1) x.2 hx.2.2
  obtain ⟨hderivs, hderiv2⟩ := hP.2 hg2
  have hev : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => (deformedArea n M K φ t).toReal)
      (∫ z in M ∩ K, deriv (fun s ↦ g (s, e z)) t ∂μHE[n]) t := by
    filter_upwards [hderivs, heq.eventuallyEq_nhds] with t ht hteq
    exact ht.congr_of_eventuallyEq hteq
  have hval2 : ∫ z in M ∩ K, deriv (fun t ↦ deriv (fun s ↦ g (s, e z)) t) 0 ∂μHE[n] =
      ∫ y in M, secondVariationIntegrandOn M φ y ∂μHE[n] := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMmeas inter_subset_left
      fun y hy ↦ (hFV 3 hφ3 M y fun hyK ↦ hy.2 ⟨hy.1, hyK⟩).2]
    exact setIntegral_congr_fun hS fun z hz ↦ ((hF3 hφ3).2 M z (hKU hz.2) hz.1).deriv
  exact ⟨hev.mono fun t ht ↦ ht.differentiableAt,
    hval2 ▸ hderiv2.congr_of_eventuallyEq (hev.mono fun t ht ↦ ht.deriv)⟩
theorem first_variation_deformedArea (n ℓ : ℕ) (M U K : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (φ : ℝ → EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 M) (_hU : IsOpen U) (_hne : (U ∩ M).Nonempty)
    (hfin : ∀ K', IsCompact K' → K' ⊆ U → μHE[n] (K' ∩ M) < ⊤)
    (hφ : IsAdmissibleDeformation 2 U K φ)
    (_harea : ∀ᶠ t in 𝓝 (0 : ℝ), deformedArea n M K φ t < ⊤) :
    HasDerivAt (fun t => (deformedArea n M K φ t).toReal)
      (∫ y : M, tangentialDivergence M (initialVelocity φ) y.1 y.2
        ∂(μHE[n].comap Subtype.val)) 0 := by
  have hMmeas : MeasurableSet M := IsEuclideanSubmanifold.measurableSet hM
  have hcore := (first_and_second_variation_core n ℓ M U K φ hM hfin hφ).1
  have h1a : (fun y : M ↦ tangentialDivergence M (initialVelocity φ) y.1 y.2) =
      (fun y : M ↦ tangentialDivergenceOn M (initialVelocity φ) y.1) := by
    funext y
    exact (tangentialDivergenceOn_of_mem y.2 (initialVelocity φ)).symm
  have h1 : ∫ y : M, tangentialDivergence M (initialVelocity φ) y.1 y.2
        ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, tangentialDivergenceOn M (initialVelocity φ) y ∂μHE[n] := by
    rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h1a y)),
      integral_subtype_comap hMmeas (f := fun z ↦ tangentialDivergenceOn M (initialVelocity φ) z)]
  rwa [h1]

theorem second_variation_deformedArea (n ℓ : ℕ) (M U K : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (φ : ℝ → EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 M) (_hU : IsOpen U) (_hne : (U ∩ M).Nonempty)
    (hfin : ∀ K', IsCompact K' → K' ⊆ U → μHE[n] (K' ∩ M) < ⊤)
    (hφ : IsAdmissibleDeformation 3 U K φ)
    (_harea : ∀ᶠ t in 𝓝 (0 : ℝ), deformedArea n M K φ t < ⊤) :
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun t => (deformedArea n M K φ t).toReal) t) ∧
      HasDerivAt (deriv (fun t => (deformedArea n M K φ t).toReal))
        (∫ y : M, secondVariationIntegrand M φ y.1 y.2 ∂(μHE[n].comap Subtype.val)) 0 := by
  have hMmeas : MeasurableSet M := IsEuclideanSubmanifold.measurableSet hM
  have hφ2 : IsAdmissibleDeformation 2 U K φ := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hφ
    exact ⟨h₁, h₂, h₃, h₄.of_le (by norm_num), h₅, h₆, h₇⟩
  obtain ⟨hreg, hcore⟩ := (first_and_second_variation_core n ℓ M U K φ hM hfin hφ2).2 hφ
  refine ⟨hreg, ?_⟩
  have h2a : (fun y : M ↦ secondVariationIntegrand M φ y.1 y.2) =
      (fun y : M ↦ secondVariationIntegrandOn M φ y.1) := by
    funext y
    exact (secondVariationIntegrandOn_of_mem y.2).symm
  have h2 : ∫ y : M, secondVariationIntegrand M φ y.1 y.2 ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, secondVariationIntegrandOn M φ y ∂μHE[n] := by
    rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h2a y)),
      integral_subtype_comap hMmeas (f := fun z ↦ secondVariationIntegrandOn M φ z)]
  rwa [h2]

end DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation
