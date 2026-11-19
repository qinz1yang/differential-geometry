/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Rescaling
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.RadonConvergence
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Semicontinuity
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.TangentRadialRigidity
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.StationaryMonotonicity
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.RieszRepresentation
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure
open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
noncomputable section

namespace Varifold

variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

def vagueConverges (μs : ℕ → Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
    (μ : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) : Prop :=
  ∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
    Tendsto (fun j ↦ ∫ z, f z ∂(μs j)) atTop (𝓝 (∫ z, f z ∂μ))

def isVarifoldTangent (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N))
    (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))) : Prop :=
  ∃ (t : ℕ → ℝ) (ht : ∀ j, 0 < t j), Tendsto t atTop (𝓝 0) ∧
    vagueConverges (fun j ↦ V.rescaledMeasure x (t j) (ht j)) C.toMeasure

private theorem exists_cylinder_cutoff :
    ∀ (N n : ℕ) (a b : ℝ), a < b → ∃ F : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), ∀ ν : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), ν (closedBall (0 : EuclideanSpace ℝ (Fin N)) b ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞ → ν (closedBall (0 : EuclideanSpace ℝ (Fin N)) a ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤ ENNReal.ofReal (∫ z, F z ∂ν) ∧ ENNReal.ofReal (∫ z, F z ∂ν) ≤ ν (closedBall (0 : EuclideanSpace ℝ (Fin N)) b ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
  intro N n a b hab
  have hd : 0 < b - a := sub_pos.2 hab
  set Ka := closedBall (0 : EuclideanSpace ℝ (Fin N)) a ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
  set Kb := closedBall (0 : EuclideanSpace ℝ (Fin N)) b ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) with hKb
  set h : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ := fun z ↦ min 1 (max 0 ((b - ‖z.1‖) / (b - a)))
  have hcont : Continuous h :=
    continuous_const.min (continuous_const.max
      ((continuous_const.sub (continuous_norm.comp continuous_fst)).div_const _))
  have h_nonneg : ∀ z, 0 ≤ h z := fun z ↦ le_min zero_le_one (le_max_left _ _)
  have h_le_one : ∀ z, h z ≤ 1 := fun z ↦ min_le_left _ _
  have h_one : ∀ z ∈ Ka, h z = 1 := by
    rintro ⟨y, S⟩ ⟨hy, -⟩
    rw [mem_closedBall, dist_zero_right] at hy
    have h1 : 1 ≤ (b - ‖y‖) / (b - a) := by
      rw [le_div_iff₀ hd]
      linarith
    change min 1 (max 0 ((b - ‖y‖) / (b - a))) = 1
    rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  have h_zero : ∀ z ∉ Kb, h z = 0 := by
    rintro ⟨y, S⟩ hz
    have hy : b < ‖y‖ := by
      simpa [hKb, mem_prod, mem_closedBall, dist_zero_right] using hz
    have h0 : (b - ‖y‖) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    change min 1 (max 0 ((b - ‖y‖) / (b - a))) = 0
    rw [max_eq_left h0, min_eq_right zero_le_one]
  have hKb_cpt : IsCompact Kb := (isCompact_closedBall 0 b).prod isCompact_univ
  refine ⟨⟨⟨h, hcont⟩, HasCompactSupport.intro hKb_cpt h_zero⟩, fun ν hν ↦ ?_⟩
  have hFz : ∀ z, (⟨⟨h, hcont⟩, HasCompactSupport.intro hKb_cpt h_zero⟩ :
      C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)) z = h z := fun z ↦ rfl
  simp only [hFz]
  have hmeasA : MeasurableSet Ka := measurableSet_closedBall.prod MeasurableSet.univ
  have hmeasB : MeasurableSet Kb := measurableSet_closedBall.prod MeasurableSet.univ
  have hint : Integrable h ν := by
    refine Integrable.mono' ((integrable_indicator_iff hmeasB).2
      (integrableOn_const (C := (1 : ℝ)) hν)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Kb
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (h_nonneg z)]
      exact h_le_one z
    · rw [indicator_of_notMem hz, h_zero z hz, norm_zero]
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h_nonneg)]
  constructor
  · calc ν Ka = ∫⁻ z, Ka.indicator 1 z ∂ν := (lintegral_indicator_one hmeasA).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (h z) ∂ν := lintegral_mono fun z ↦ by
        by_cases hz : z ∈ Ka
        · rw [indicator_of_mem hz, Pi.one_apply, h_one z hz, ENNReal.ofReal_one]
        · rw [indicator_of_notMem hz]
          exact zero_le
  · calc ∫⁻ z, ENNReal.ofReal (h z) ∂ν ≤ ∫⁻ z, Kb.indicator 1 z ∂ν := lintegral_mono fun z ↦ by
          by_cases hz : z ∈ Kb
          · rw [indicator_of_mem hz, Pi.one_apply]
            exact ENNReal.ofReal_le_one.2 (h_le_one z)
          · rw [indicator_of_notMem hz, h_zero z hz, ENNReal.ofReal_zero]
      _ = ν Kb := lintegral_indicator_one hmeasB

private theorem cylinder_bounds_of_vagueConverges :
    ∀ (N n : ℕ) (μs : ℕ → Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) (μ : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) (a b : ℝ) (La Lb : ℝ≥0∞), vagueConverges μs μ → a < b → μ (closedBall (0 : EuclideanSpace ℝ (Fin N)) b ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞ → Tendsto (fun j ↦ μs j (closedBall (0 : EuclideanSpace ℝ (Fin N)) a ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))) atTop (𝓝 La) → Tendsto (fun j ↦ μs j (closedBall (0 : EuclideanSpace ℝ (Fin N)) b ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))) atTop (𝓝 Lb) → Lb ≠ ∞ → μ (closedBall (0 : EuclideanSpace ℝ (Fin N)) a ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤ Lb ∧ La ≤ μ (closedBall (0 : EuclideanSpace ℝ (Fin N)) b ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
  intro N n μs μ a b La Lb hconv hab hμb hLa hLb hLb_ne
  obtain ⟨F, hF⟩ := exists_cylinder_cutoff N n a b hab
  obtain ⟨hμa, hμF⟩ := hF μ hμb
  have hev := (hLb.eventually_ne hLb_ne).mono fun j hj ↦ hF (μs j) hj
  have hFlim := ENNReal.tendsto_ofReal (hconv F)
  exact ⟨hμa.trans (le_of_tendsto_of_tendsto hFlim hLb (hev.mono fun j hj ↦ hj.2)),
    (le_of_tendsto_of_tendsto hLa hFlim (hev.mono fun j hj ↦ hj.1)).trans hμF⟩

private theorem hasDensity_of_closedBall_scaling :
    ∀ (N n : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin N))) (y z : EuclideanSpace ℝ (Fin N)) (t δ : ℝ) (c θ : ℝ≥0∞), 0 < t → 0 < δ → c ≠ ∞ → (∀ ρ : ℝ, 0 < ρ → ρ < δ → ν (closedBall y ρ) = c * (ENNReal.ofReal (t⁻¹ ^ n) * μ (closedBall z (t * ρ)))) → MeasureTheory.HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ z θ → MeasureTheory.HasDimensionalDensityAt ν.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y (c * θ) := by
  intro N n μ ν y z t δ c θ ht hδ hc hscale hμ
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (MeasureTheory.realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := ENNReal.ofReal_ne_top
  have hs : Tendsto (fun ρ : ℝ ↦ t * ρ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul t).tendsto' 0 0 (mul_zero t)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ρ hρ ↦ mul_pos ht hρ⟩
  have hlim : Tendsto (fun ρ ↦ c * MeasureTheory.dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ z (t * ρ)) (𝓝[>] 0) (𝓝 (c * θ)) :=
    ENNReal.Tendsto.const_mul (Tendsto.comp hμ hs) (Or.inr hc)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
  have hT0 : ENNReal.ofReal t ^ n ≠ 0 := pow_ne_zero n (ENNReal.ofReal_pos.2 ht).ne'
  have hTtop : ENNReal.ofReal t ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [MeasureTheory.dimensionalDensityQuotient, MeasureTheory.dimensionalDensityQuotient,
    Set.univ_inter, Set.univ_inter, Measure.toOuterMeasure_apply, Measure.toOuterMeasure_apply,
    ENNReal.rpow_natCast, ENNReal.rpow_natCast, hscale ρ hρ.1 hρ.2, ENNReal.ofReal_mul ht.le, mul_pow,
    ENNReal.ofReal_pow (inv_nonneg.2 ht.le), ENNReal.ofReal_inv_of_pos ht, ← ENNReal.inv_pow,
    div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hω0) (Or.inl hωtop),
    ENNReal.mul_inv (Or.inl hT0) (Or.inl hTtop), ENNReal.mul_inv (Or.inl hω0) (Or.inl hωtop)]
  ring

private theorem exists_restricted_varifold :
    ∀ (N n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) (c : ℝ≥0∞), IsOpen Ω → c ≠ ∞ → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → μ (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞) → ∃ W : Varifold n Ω, W.toMeasure = c • μ.restrict (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
  intro N n Ω μ c hΩ hc hμ
  refine ⟨⟨hΩ, c • μ.restrict (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))), ?_, ?_⟩, rfl⟩
  · rw [Measure.smul_apply, Measure.restrict_apply (hΩ.measurableSet.compl.prod MeasurableSet.univ),
      prod_inter_prod, compl_inter_self, empty_prod, measure_empty, smul_zero]
  · intro K hK hKΩ
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top hc
      (ne_top_of_le_ne_top (hμ K hK hKΩ) (Measure.restrict_apply_le _ _))

private theorem restricted_firstVariation_control :
    ∀ (N n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) (W : Varifold n Ω) (c β : ℝ≥0∞), c ≠ ∞ → β ≠ ∞ → W.toMeasure = c • μ.restrict (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) → (∀ X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ Ω → (∀ y, ‖X y‖ ≤ 1) → ENNReal.ofReal |∫ z, tangentialDivergence X z.1 z.2 ∂μ| ≤ β) → ∃ hW : W.hasLocallyBoundedFirstVariation, ∀ O : Set (EuclideanSpace ℝ (Fin N)), isRelCompactOpenIn O Ω → W.totalVariationMeasure hW O ≤ c * β := by
  intro N n Ω μ W c β hc hβ hW hdiv
  have hfv : ∀ X : TestVectorField Ω,
      W.firstVariation X = c.toReal * ∫ z, tangentialDivergence X z.1 z.2 ∂μ := by
    intro X
    rw [firstVariation, hW, integral_smul_measure, smul_eq_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    by_contra hne
    exact hz ⟨X.support_subset (support_tangentialDivergence_subset X hne).1, mem_univ _⟩
  have hnorm : ∀ O : Set (EuclideanSpace ℝ (Fin N)), W.firstVariationNormOn O ≤ c * β := by
    intro O
    rw [firstVariationNormOn]
    refine iSup_le fun X ↦ ?_
    split_ifs with hXO
    · rw [hfv X, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
      gcongr
      exact hdiv X X.contDiff X.compactSupport X.support_subset hXO.2
    · exact zero_le
  have hW' : W.hasLocallyBoundedFirstVariation := fun O _ _ ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hβ) (hnorm O)
  refine ⟨hW', fun O hO ↦ ?_⟩
  rw [W.totalVariationMeasure_eq_norm hW' O hO.1 hO.2]
  exact hnorm O


private theorem rescaledMeasure_prod_univ :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) (ht : 0 < t),
      (∀ A : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet A →
        (V.rescaledMeasure x t ht) (A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
          ENNReal.ofReal (t⁻¹ ^ n) * V.weight {z | t⁻¹ • (z - x) ∈ A}) ∧
      (∀ (y : EuclideanSpace ℝ (Fin N)) (ρ : ℝ),
        (V.rescaledMeasure x t ht) (closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
          ENNReal.ofReal (t⁻¹ ^ n) * V.weight (closedBall (x + t • y) (t * ρ))) := by
  intro N n U V x t ht
  have hη : Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ t⁻¹ • (z - x) := by fun_prop
  have hφ : Measurable fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      (t⁻¹ • (z.1 - x), z.2) := by fun_prop
  have hcyl : ∀ A : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet A →
      (V.rescaledMeasure x t ht) (A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
        ENNReal.ofReal (t⁻¹ ^ n) * V.weight {z | t⁻¹ • (z - x) ∈ A} := by
    intro A hA
    have hA' : MeasurableSet {z : EuclideanSpace ℝ (Fin N) | t⁻¹ • (z - x) ∈ A} := hη hA
    have hm : Measurable (rescalePointMap (n := n) x t) := by
      unfold rescalePointMap
      fun_prop
    have hmap : (rescalePointMap (n := n) x t) ⁻¹'
        (A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
        {z | t⁻¹ • (z - x) ∈ A} ×ˢ univ := by
      ext z
      simp [rescalePointMap]
    rw [rescaledMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hm (hA.prod MeasurableSet.univ), hmap, V.weight_apply hA']
  refine ⟨hcyl, fun y ρ ↦ ?_⟩
  have hball : {z : EuclideanSpace ℝ (Fin N) | t⁻¹ • (z - x) ∈ closedBall y ρ} =
      closedBall (x + t • y) (t * ρ) := by
    ext w
    have hw : t⁻¹ • (w - x) - y = t⁻¹ • (w - (x + t • y)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      abel
    rw [mem_ofPred_eq, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, hw, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht]
  rw [hcyl _ measurableSet_closedBall, hball]


private theorem bad_set_weight_le :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (t R : ℝ) (ht : 0 < t) (_hR : 0 < R)
      (c : ℝ≥0∞) (W : Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) R))
      (E O : Set (EuclideanSpace ℝ (Fin N))),
      W.toMeasure = c • (V.rescaledMeasure x t ht).restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) → O ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R → W.weight ({y | x + t • y ∈ E} ∩ O) ≤ c * (ENNReal.ofReal R ^ n * (V.weight {z | z ∈ closedBall x (t * R) ∧ z ∈ E} / ENNReal.ofReal (t * R) ^ n)) := by
  intro N n U V x t R ht hR c W E O hW hO
  obtain ⟨Eh, hEEh, hEhm, hμEh⟩ : ∃ Eh : Set (EuclideanSpace ℝ (Fin N)),
      {z | z ∈ closedBall x (t * R) ∧ z ∈ E} ⊆ Eh ∧ MeasurableSet Eh ∧
        V.weight Eh = V.weight {z | z ∈ closedBall x (t * R) ∧ z ∈ E} :=
    ⟨_, subset_toMeasurable _ _, measurableSet_toMeasurable _ _, measure_toMeasurable _⟩
  have hAm : MeasurableSet {y : EuclideanSpace ℝ (Fin N) | x + t • y ∈ Eh} :=
    hEhm.preimage (measurable_const.add (measurable_id.const_smul t))
  have hsub : {y | x + t • y ∈ E} ∩ O ⊆ {y | x + t • y ∈ Eh} := by
    rintro y ⟨hyE, hyO⟩
    refine hEEh ⟨?_, hyE⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 (hO hyO)).le ht.le
  have hpre : {z | t⁻¹ • (z - x) ∈ {y | x + t • y ∈ Eh}} = Eh := by
    ext z
    simp only [mem_ofPred_eq, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  have harith : ∀ M : ℝ≥0∞, ENNReal.ofReal (t⁻¹ ^ n) * M =
      ENNReal.ofReal R ^ n * (M / ENNReal.ofReal (t * R) ^ n) := by
    intro M
    have hT0 : ENNReal.ofReal t ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 ht).ne'
    have hTtop : ENNReal.ofReal t ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hQ0 : ENNReal.ofReal R ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hR).ne'
    have hQtop : ENNReal.ofReal R ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_pow (inv_nonneg.2 ht.le), ENNReal.ofReal_inv_of_pos ht, ← ENNReal.inv_pow,
      ENNReal.ofReal_mul ht.le, mul_pow, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hT0) (Or.inl hTtop)]
    calc (ENNReal.ofReal t ^ n)⁻¹ * M
        = (ENNReal.ofReal t ^ n)⁻¹ * M * (ENNReal.ofReal R ^ n * (ENNReal.ofReal R ^ n)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hQ0 hQtop, mul_one]
      _ = ENNReal.ofReal R ^ n * ((ENNReal.ofReal t ^ n)⁻¹ * (ENNReal.ofReal R ^ n)⁻¹ * M) := by
          ring
  calc W.weight ({y | x + t • y ∈ E} ∩ O)
      ≤ W.weight {y | x + t • y ∈ Eh} := measure_mono hsub
    _ = W.toMeasure ({y | x + t • y ∈ Eh} ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := W.weight_apply hAm
    _ = c * (V.rescaledMeasure x t ht).restrict
          (ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))
          ({y | x + t • y ∈ Eh} ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
        rw [hW, Measure.smul_apply, smul_eq_mul]
    _ ≤ c * (V.rescaledMeasure x t ht) ({y | x + t • y ∈ Eh} ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
        gcongr
        exact Measure.restrict_le_self
    _ = c * (ENNReal.ofReal (t⁻¹ ^ n) * V.weight {z | z ∈ closedBall x (t * R) ∧ z ∈ E}) := by
        rw [(rescaledMeasure_prod_univ N n U V x t ht).1 _ hAm,
          hpre, hμEh]
    _ = c * (ENNReal.ofReal R ^ n *
          (V.weight {z | z ∈ closedBall x (t * R) ∧ z ∈ E} / ENNReal.ofReal (t * R) ^ n)) := by
        rw [harith]


private theorem restricted_hasDensity :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (t R : ℝ) (ht : 0 < t)
      (c θ : ℝ≥0∞) (W : Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) R))
      (y : EuclideanSpace ℝ (Fin N)), c ≠ ∞ →
      W.toMeasure = c • (V.rescaledMeasure x t ht).restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) → y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R → MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ (x + t • y) θ → MeasureTheory.HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y (c * θ) := by
  intro N n U V x t R ht c θ W y hc hW hy hθ
  have hδ : 0 < R - ‖y‖ := sub_pos.2 (mem_ball_zero_iff.1 hy)
  refine hasDensity_of_closedBall_scaling N n V.weight W.weight
    y (x + t • y) t (R - ‖y‖) c θ ht hδ hc (fun ρ _ hρδ ↦ ?_) hθ
  have hsub : closedBall y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
      _ < R := by linarith
  rw [W.weight_apply measurableSet_closedBall, hW, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_closedBall.prod MeasurableSet.univ),
    Set.inter_eq_left.2 (Set.prod_mono hsub subset_rfl),
    (rescaledMeasure_prod_univ N n U V x t ht).2 y ρ]


private theorem ae_hasDensity_of_restricted :
    ∀ (N n : ℕ) (U Ω : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (W : Varifold n Ω) (c : ℝ≥0∞), c ≠ 0 → c ≠ ∞ → W.toMeasure = c • V.toMeasure.restrict (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) → (∀ᵐ y ∂W.weight, ∃ θ : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y θ ∧ 1 ≤ θ) → ∀ᵐ y ∂V.weight, y ∈ Ω → ∃ θ : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y θ ∧ c⁻¹ ≤ θ := by
  intro N n U Ω V W c hc0 hctop hW hdens
  have hΩ : MeasurableSet Ω := W.isOpen_domain.measurableSet
  have hweight : W.weight = c • V.weight.restrict Ω := by
    ext A hA
    rw [W.weight_apply hA, hW, Measure.smul_apply,
      Measure.restrict_apply (hA.prod MeasurableSet.univ), prod_inter_prod, inter_univ,
      Measure.smul_apply, Measure.restrict_apply hA, V.weight_apply (hA.inter hΩ)]
  have hac : V.weight.restrict Ω ≪ W.weight := by
    rw [hweight]
    exact Measure.absolutelyContinuous_smul hc0
  filter_upwards [(ae_restrict_iff' hΩ).1 (hac.ae_le hdens)] with y hy hyΩ
  obtain ⟨θ, hθ, h1θ⟩ := hy hyΩ
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 W.isOpen_domain y hyΩ
  refine ⟨c⁻¹ * θ, hasDensity_of_closedBall_scaling N n W.weight
    V.weight y y 1 δ c⁻¹ θ one_pos hδ (ENNReal.inv_ne_top.2 hc0) (fun ρ _ hρδ ↦ ?_) hθ, ?_⟩
  · rw [inv_one, one_pow, ENNReal.ofReal_one, one_mul, one_mul, hweight, Measure.smul_apply,
      Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.2 ((closedBall_subset_ball hρδ).trans hδΩ), smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  · calc c⁻¹ = c⁻¹ * 1 := (mul_one _).symm
      _ ≤ c⁻¹ * θ := by gcongr


private theorem rescaled_integral_eq :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) (ht : 0 < t)
      (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 X →
      ∫ z, tangentialDivergence X z.1 z.2 ∂(V.rescaledMeasure x t ht) = t⁻¹ ^ n * V.firstVariation (fun z : EuclideanSpace ℝ (Fin N) ↦ t • X (t⁻¹ • (z - x))) := by
  intro N n U V x t ht X hX
  have hfderiv : ∀ w : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ t • X (t⁻¹ • (z - x))) w = fderiv ℝ X (t⁻¹ • (w - x)) := by
    intro w
    have hψ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ t⁻¹ • (z - x))
        (t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) w :=
      ((hasFDerivAt_id w).sub_const x).const_smul t⁻¹
    have hXψ : HasFDerivAt X (fderiv ℝ X (t⁻¹ • (w - x))) (t⁻¹ • (w - x)) :=
      (hX.differentiable one_ne_zero _).hasFDerivAt
    have hY : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ t • X (t⁻¹ • (z - x)))
        (t • (fderiv ℝ X (t⁻¹ • (w - x))).comp (t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) w :=
      (hXψ.comp w hψ).const_smul t
    rw [hY.fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_smul, mul_inv_cancel₀ ht.ne']
  have hdiv : ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      tangentialDivergence X (t⁻¹ • (z.1 - x)) z.2 =
        tangentialDivergence (fun z : EuclideanSpace ℝ (Fin N) ↦ t • X (t⁻¹ • (z - x))) z.1 z.2 := by
    intro z
    simp only [tangentialDivergence, hfderiv]
  have hφ : Measurable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ (t⁻¹ • (z.1 - x), z.2)) :=
    ((measurable_fst.sub_const x).const_smul t⁻¹).prodMk measurable_snd
  have hφm : Measurable (rescalePointMap (n := n) x t) := by
    unfold rescalePointMap
    exact hφ
  rw [show V.rescaledMeasure x t ht = ENNReal.ofReal (t⁻¹ ^ n) •
      V.toMeasure.map (rescalePointMap (n := n) x t) from rfl,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (hφm.aemeasurable) (continuous_tangentialDivergence hX).aestronglyMeasurable]
  simp only [hdiv, rescalePointMap]
  rfl


private theorem firstVariation_le_variationMeasure :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (W : Set (EuclideanSpace ℝ (Fin N))) (Y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (K : ℝ)
      (hV : V.hasLocallyBoundedFirstVariation), IsOpen W → IsCompact (closure W) → closure W ⊆ U → ContDiff ℝ 1 Y → tsupport Y ⊆ W → (∀ z, ‖Y z‖ ≤ K) → ENNReal.ofReal |V.firstVariation Y| ≤ ENNReal.ofReal K * V.totalVariationMeasure hV W := by
  intro N n U V W Y K hV hW hWc hWU hY hYW hYK
  have hYc : HasCompactSupport Y :=
    hWc.of_isClosed_subset (isClosed_tsupport Y) (hYW.trans subset_closure)
  let Y' : TestVectorField U := ⟨Y, hY, hYc, (hYW.trans subset_closure).trans hWU⟩
  have hμW : V.totalVariationMeasure hV W = V.firstVariationNormOn W :=
    V.totalVariationMeasure_eq_norm hV W hW ⟨hWc, hWU⟩
  rw [hμW]
  have hK : 0 ≤ K := (norm_nonneg _).trans (hYK 0)
  rcases hK.eq_or_lt with rfl | hKpos
  · have hY0 : Y = fun _ ↦ 0 := funext fun z ↦ norm_le_zero_iff.mp (hYK z)
    rw [hY0, V.firstVariation_zero, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hunit : (Y'.smul K⁻¹).unitSupportedIn W := by
      refine ⟨(Y'.tsupport_smul_subset _).trans hYW, fun z ↦ ?_⟩
      change ‖K⁻¹ • Y z‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos)]
      calc K⁻¹ * ‖Y z‖ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left (hYK z) (inv_nonneg.mpr hK)
        _ = 1 := inv_mul_cancel₀ hKpos.ne'
    have hle := V.le_firstVariationNormOn W _ hunit
    change ENNReal.ofReal |V.firstVariation (K⁻¹ • Y)| ≤ _ at hle
    rw [V.firstVariation_const_smul K⁻¹ hY hYc, abs_mul, abs_of_pos (inv_pos.mpr hKpos)] at hle
    calc ENNReal.ofReal |V.firstVariation Y|
        = ENNReal.ofReal K * ENNReal.ofReal (K⁻¹ * |V.firstVariation Y|) := by
          rw [← ENNReal.ofReal_mul hK, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
      _ ≤ ENNReal.ofReal K * V.firstVariationNormOn W := mul_le_mul_right hle _


private theorem rescaled_divergence_bound :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (t R M : ℝ) (ht : 0 < t)
      (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (hV : V.hasLocallyBoundedFirstVariation), 0 < R → closedBall x (t * R) ⊆ U → ContDiff ℝ 1 X →
      HasCompactSupport X → tsupport X ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R →
      (∀ y, ‖X y‖ ≤ M) →
      ENNReal.ofReal |∫ z, tangentialDivergence X z.1 z.2 ∂(V.rescaledMeasure x t ht)| ≤ ENNReal.ofReal M * (ENNReal.ofReal R ^ n / ENNReal.ofReal R) *
        (ENNReal.ofReal (t * R) * V.totalVariationMeasure hV (closedBall x (t * R)) /
          ENNReal.ofReal (t * R) ^ n) := by
  intro N n U V x t R M ht X hV hR hBU hX _ hXR hXM
  rw [rescaled_integral_eq N n U V x t ht X hX]
  have hψ : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ t⁻¹ • (z - x)) := by fun_prop
  have hY : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ t • X (t⁻¹ • (z - x))) := by fun_prop
  have hYM : ∀ z, ‖t • X (t⁻¹ • (z - x))‖ ≤ t * M := fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hXM _) ht.le
  have hYW : tsupport (fun z : EuclideanSpace ℝ (Fin N) ↦ t • X (t⁻¹ • (z - x))) ⊆ ball x (t * R) := by
    refine (tsupport_smul_subset_right (fun _ ↦ t) _).trans
      ((tsupport_comp_subset_preimage X hψ).trans fun z hz ↦ ?_)
    have hz' := mem_ball_zero_iff.1 (hXR hz)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_lt_iff₀ ht] at hz'
    exact mem_ball_iff_norm.2 hz'
  have hWcl : closure (ball x (t * R)) ⊆ closedBall x (t * R) := closure_ball_subset_closedBall
  have hδ := firstVariation_le_variationMeasure N n U V
    (ball x (t * R)) _ (t * M) hV isOpen_ball
    ((isCompact_closedBall x (t * R)).of_isClosed_subset isClosed_closure hWcl)
    (hWcl.trans hBU) hY hYW hYM
  have htn : 0 ≤ t⁻¹ ^ n := pow_nonneg (inv_nonneg.2 ht.le) n
  have hr : ENNReal.ofReal R * (ENNReal.ofReal R)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top
  rw [abs_mul, abs_of_nonneg htn, ENNReal.ofReal_mul htn, ENNReal.ofReal_pow (inv_nonneg.2 ht.le),
    ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_mul ht.le, mul_pow, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (pow_ne_zero n (ENNReal.ofReal_pos.2 ht).ne'))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)), ENNReal.inv_pow, ENNReal.inv_pow]
  calc (ENNReal.ofReal t)⁻¹ ^ n * ENNReal.ofReal |V.firstVariation fun z ↦ t • X (t⁻¹ • (z - x))|
      ≤ (ENNReal.ofReal t)⁻¹ ^ n *
          (ENNReal.ofReal t * ENNReal.ofReal M * V.totalVariationMeasure hV (closedBall x (t * R))) := by
        gcongr
        rw [← ENNReal.ofReal_mul ht.le]
        refine hδ.trans ?_
        gcongr
        exact ball_subset_closedBall
    _ = (ENNReal.ofReal t)⁻¹ ^ n *
          (ENNReal.ofReal t * ENNReal.ofReal M * V.totalVariationMeasure hV (closedBall x (t * R))) *
          (ENNReal.ofReal R * (ENNReal.ofReal R)⁻¹ *
            (ENNReal.ofReal R * (ENNReal.ofReal R)⁻¹) ^ n) := by
        rw [hr, one_pow, mul_one, mul_one]
    _ = _ := by ring


private theorem tendsto_rescaledMeasure_closedBall_prod :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞) (R : ℝ),
      MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) Set.univ x θ → 0 < R → ∀ (t : ℕ → ℝ) (ht : ∀ j, 0 < t j),
      Tendsto t atTop (𝓝 0) →
      Tendsto (fun j ↦ (V.rescaledMeasure x (t j) (ht j))
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ
          (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))) atTop
        (𝓝 (θ * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
          ENNReal.ofReal R ^ n)) := by
  intro N n U V x θ R hθ hR t ht ht0
  have htR : Tendsto (fun j ↦ t j * R) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using ht0.mul_const R,
      Eventually.of_forall fun j ↦ mul_pos (ht j) hR⟩
  have hD : Tendsto (fun j ↦ MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure
      (n : ℝ) (Nat.cast_nonneg n) Set.univ x (t j * R)) atTop (𝓝 θ) := hθ.comp htR
  have hone : ∀ j, ENNReal.ofReal ((t j)⁻¹ ^ n) *
      (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
        ENNReal.ofReal (t j * R) ^ n) =
      MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal R ^ n := by
    intro j
    have ht0' : (0 : ℝ) < t j := ht j
    have hpow : ENNReal.ofReal (t j * R) ^ n =
        ENNReal.ofReal (t j) ^ n * ENNReal.ofReal R ^ n := by
      rw [ENNReal.ofReal_mul ht0'.le, mul_pow]
    have hinv : ENNReal.ofReal ((t j)⁻¹ ^ n) = (ENNReal.ofReal (t j) ^ n)⁻¹ := by
      rw [ENNReal.ofReal_pow (inv_nonneg.2 ht0'.le), ENNReal.ofReal_inv_of_pos ht0',
        ENNReal.inv_pow]
    have hA : (ENNReal.ofReal (t j) ^ n)⁻¹ * (ENNReal.ofReal (t j) ^ n) = 1 :=
      ENNReal.inv_mul_cancel (pow_ne_zero n (ENNReal.ofReal_pos.2 ht0').ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    rw [hpow, hinv]
    calc (ENNReal.ofReal (t j) ^ n)⁻¹ *
          (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
            (ENNReal.ofReal (t j) ^ n * ENNReal.ofReal R ^ n))
        = ((ENNReal.ofReal (t j) ^ n)⁻¹ * ENNReal.ofReal (t j) ^ n) *
            (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
              ENNReal.ofReal R ^ n) := by ring
      _ = MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
            ENNReal.ofReal R ^ n := by rw [hA, one_mul]
  have hmass : ∀ j, (V.rescaledMeasure x (t j) (ht j))
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
      MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) Set.univ x (t j * R) *
        (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
          ENNReal.ofReal R ^ n) := by
    intro j
    have hwt : V.weight (closedBall x (t j * R)) =
        MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) Set.univ x (t j * R) *
          (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
            ENNReal.ofReal (t j * R) ^ n) := by
      rw [MeasureTheory.dimensionalDensityQuotient, Set.univ_inter, Measure.toOuterMeasure_apply,
        ENNReal.rpow_natCast,
        ENNReal.div_mul_cancel (mul_ne_zero
          (MeasureTheory.realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
          (pow_ne_zero n (ENNReal.ofReal_pos.2 (mul_pos (ht j) hR)).ne'))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    have hx0 : (Metric.closedBall (x + t j • (0 : EuclideanSpace ℝ (Fin N))) (t j * R) :
        Set (EuclideanSpace ℝ (Fin N))) = Metric.closedBall x (t j * R) := by
      rw [smul_zero, add_zero]
    rw [(rescaledMeasure_prod_univ N n U V x (t j) (ht j)).2 0 R, hx0, hwt]
    calc ENNReal.ofReal ((t j)⁻¹ ^ n) *
          (MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
            (Nat.cast_nonneg n) Set.univ x (t j * R) *
            (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
              ENNReal.ofReal (t j * R) ^ n))
        = (ENNReal.ofReal ((t j)⁻¹ ^ n) *
            (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
              ENNReal.ofReal (t j * R) ^ n)) *
            MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
              (Nat.cast_nonneg n) Set.univ x (t j * R) := by ring
      _ = (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
            ENNReal.ofReal R ^ n) *
            MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
              (Nat.cast_nonneg n) Set.univ x (t j * R) := by rw [hone j]
      _ = MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
            (Nat.cast_nonneg n) Set.univ x (t j * R) *
            (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
              ENNReal.ofReal R ^ n) := by ring
  have hcne : MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
      ENNReal.ofReal R ^ n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun j ↦ MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
      ENNReal.ofReal R ^ n * MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure
        (n : ℝ) (Nat.cast_nonneg n) Set.univ x (t j * R)) atTop
      (𝓝 ((θ * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)) *
        ENNReal.ofReal R ^ n)) := by
    have h := (ENNReal.continuous_const_mul hcne).continuousAt.tendsto.comp hD
    have h' : (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
        ENNReal.ofReal R ^ n) * θ = (θ * MeasureTheory.realUnitBallVolume (n : ℝ)
          (Nat.cast_nonneg n)) * ENNReal.ofReal R ^ n := by ring
    rwa [h'] at h
  refine Tendsto.congr' (Eventually.of_forall fun j ↦ ?_) hlim
  exact ((hmass j).trans (mul_comm _ _)).symm

theorem stationary_of_isVarifoldTangent :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))))
      (hV : V.hasLocallyBoundedFirstVariation), x ∈ U →
      Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ * V.totalVariationMeasure hV (closedBall x ρ) /
        ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) →
      isVarifoldTangent V x C → C.isStationary := by
  rintro N n U V x C hV hx h51 ⟨t, ht, ht0, hconv⟩ X
  let f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) :=
    ⟨⟨fun z ↦ tangentialDivergence X z.1 z.2, continuous_tangentialDivergence X.contDiff⟩,
      hasCompactSupport_tangentialDivergence X X.compactSupport⟩
  have hI : Tendsto (fun j ↦ ∫ z, tangentialDivergence X z.1 z.2
      ∂(V.rescaledMeasure x (t j) (ht j))) atTop (𝓝 (C.firstVariation X)) := hconv f
  obtain ⟨R, hR, hXR⟩ := X.compactSupport.isBounded.subset_ball_lt 0 0
  obtain ⟨M, hM⟩ := X.compactSupport.exists_bound_of_continuous X.contDiff.continuous
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (V.isOpen_domain.mem_nhds hx)
  have htR : Tendsto (fun j ↦ t j * R) atTop (𝓝 0) := by
    simpa using ht0.mul_const R
  obtain ⟨K, hK, hbound⟩ : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ j in atTop,
      ENNReal.ofReal |∫ z, tangentialDivergence X z.1 z.2
        ∂(V.rescaledMeasure x (t j) (ht j))| ≤
        K * (ENNReal.ofReal (t j * R) * V.totalVariationMeasure hV (closedBall x (t j * R)) /
          ENNReal.ofReal (t j * R) ^ n) := by
    refine ⟨ENNReal.ofReal M * (ENNReal.ofReal R ^ n / ENNReal.ofReal R),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.ofReal_pos.2 hR).ne'), ?_⟩
    filter_upwards [htR.eventually (eventually_lt_nhds hr)] with j hj
    exact rescaled_divergence_bound N n U V x (t j) R M (ht j) X hV hR
      ((closedBall_subset_closedBall hj.le).trans hrU) X.contDiff X.compactSupport hXR hM
  have hγ := h51.comp (tendsto_nhdsWithin_iff.2
    ⟨htR, Eventually.of_forall fun j ↦ mul_pos (ht j) hR⟩)
  have hKγ := ENNReal.Tendsto.const_mul hγ (Or.inr hK)
  rw [mul_zero] at hKγ
  have habs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKγ
    (Eventually.of_forall fun _ ↦ zero_le) hbound
  have habs' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp habs
  rw [ENNReal.toReal_zero] at habs'
  have hI0 : Tendsto (fun j ↦ ∫ z, tangentialDivergence X z.1 z.2
      ∂(V.rescaledMeasure x (t j) (ht j))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j ↦ (Real.norm_eq_abs _).le)
      (habs'.congr fun j ↦ ENNReal.toReal_ofReal (abs_nonneg _))
  exact tendsto_nhds_unique hI hI0

theorem ball_mass_of_isVarifoldTangent :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (θ₀ : ℝ)
      (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))))
      (_hθ : MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) Set.univ x (ENNReal.ofReal θ₀)),
      isVarifoldTangent V x C → ∀ ρ : ℝ, 0 < ρ →
      C.weight (closedBall 0 ρ) = ENNReal.ofReal θ₀ *
        MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n := by
  intro N n U V x θ₀ C hθ hC ρ hρ
  obtain ⟨t, ht_pos, ht_lim, hconv⟩ := hC
  set L : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal θ₀ *
    MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n
  have hmass : ∀ r : ℝ, 0 < r → Tendsto (fun j ↦ (V.rescaledMeasure x (t j) (ht_pos j))
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) r ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))) atTop (𝓝 (L r)) :=
    fun r hr ↦ tendsto_rescaledMeasure_closedBall_prod N n U V x _ r hθ hr t ht_pos ht_lim
  have hc : ENNReal.ofReal θ₀ *
      MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hL : ∀ r, L r ≠ ∞ :=
    fun r ↦ ENNReal.mul_ne_top hc (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hCK : ∀ r : ℝ, C.toMeasure (closedBall (0 : EuclideanSpace ℝ (Fin N)) r ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
      C.weight (closedBall 0 r) := fun r ↦ (C.weight_apply measurableSet_closedBall).symm
  have hCtop : ∀ r : ℝ, C.weight (closedBall 0 r) ≠ ∞ :=
    fun r ↦ C.weight_finite_on_compact _ (isCompact_closedBall 0 r) (subset_univ _)
  have hbd : ∀ ρ' > ρ, C.weight (closedBall 0 ρ) ≤ L ρ' ∧ L ρ ≤ C.weight (closedBall 0 ρ') := by
    intro ρ' hρ'
    have := cylinder_bounds_of_vagueConverges N n
      (fun j ↦ V.rescaledMeasure x (t j) (ht_pos j)) C.toMeasure ρ ρ' (L ρ) (L ρ') hconv hρ'
      (hCK ρ' ▸ hCtop ρ') (hmass ρ hρ) (hmass ρ' (hρ.trans hρ')) (hL ρ')
    rwa [hCK, hCK] at this
  have hLlim : Tendsto L (𝓝[>] ρ) (𝓝 (L ρ)) :=
    ((ENNReal.continuous_const_mul hc).comp
      ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hClim : Tendsto (fun r ↦ C.weight (closedBall (0 : EuclideanSpace ℝ (Fin N)) r)) (𝓝[>] ρ)
      (𝓝 (C.weight (closedBall 0 ρ))) := by
    have := tendsto_measure_biInter_gt (μ := C.weight)
      (s := closedBall (0 : EuclideanSpace ℝ (Fin N))) (a := ρ)
      (fun r _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun i j _ hij ↦ closedBall_subset_closedBall hij) ⟨ρ + 1, by linarith, hCtop _⟩
    rwa [biInter_gt_closedBall] at this
  have hev : ∀ᶠ ρ' in 𝓝[>] ρ, ρ < ρ' := self_mem_nhdsWithin
  exact le_antisymm (ge_of_tendsto hLlim (hev.mono fun ρ' h ↦ (hbd ρ' h).1))
    (ge_of_tendsto hClim (hev.mono fun ρ' h ↦ (hbd ρ' h).2))

private theorem trace_grassmannian_starProjection (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) S.starProjection.toLinearMap = (n : ℝ) := by
  have hmem : ∀ x : EuclideanSpace ℝ (Fin N), S.toSubmodule.starProjection x ∈ S.toSubmodule := by
    intro x
    have h : S.toSubmodule.starProjection x ∈ S.toSubmodule.starProjection.range := ⟨x, rfl⟩
    rwa [S.toSubmodule.range_starProjection] at h
  have hproj : LinearMap.IsProj S.toSubmodule S.toSubmodule.starProjection.toLinearMap :=
    ⟨fun x ↦ hmem x, fun _ hx ↦ S.toSubmodule.starProjection_eq_self_iff.mpr hx⟩
  have h := hproj.trace
  rw [S.finrank_eq] at h
  simpa only [Grassmannian.starProjection] using h

theorem radial_euler_identity :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))), C.isStationary →
      (∀ᵐ z ∂C.toMeasure, z.2.starProjection z.1 = z.1) →
      ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∫ y, ((n : ℝ) * g y + fderiv ℝ g y y) ∂C.weight = 0 := by
  intro N n C hC hrad g hg hgc
  have hX : C.firstVariation (fun y ↦ g y • y) = 0 :=
    hC ⟨fun y ↦ g y • y, hg.smul contDiff_id, hgc.smul_right, subset_univ _⟩
  have hdiv : ∀ (y : EuclideanSpace ℝ (Fin N))
      (S : Grassmannian n (EuclideanSpace ℝ (Fin N))),
      tangentialDivergence (fun y ↦ g y • y) y S =
        n * g y + fderiv ℝ g y (S.starProjection y) := by
    intro y S
    have hcomp : ((fderiv ℝ (fun y ↦ g y • y) y).toLinearMap).comp
        S.starProjection.toLinearMap =
        g y • S.starProjection.toLinearMap +
          ((fderiv ℝ g y).toLinearMap.comp S.starProjection.toLinearMap).smulRight y := by
      rw [fderiv_fun_smul (f := fun y : EuclideanSpace ℝ (Fin N) ↦ y)
        (hg.differentiable_one y) differentiableAt_id, fderiv_fun_id]
      ext v
      simp [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply]
    rw [tangentialDivergence, hcomp, map_add, map_smul, trace_grassmannian_starProjection,
      LinearMap.trace_smulRight]
    simp only [LinearMap.comp_apply, smul_eq_mul]
    ring_nf
    simp only [ContinuousLinearMap.coe_coe]
  have hae : (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      tangentialDivergence (fun y ↦ g y • y) z.1 z.2) =ᵐ[C.toMeasure]
      fun z ↦ (n : ℝ) * g z.1 + fderiv ℝ g z.1 z.1 := by
    filter_upwards [hrad] with z hz
    rw [hdiv, hz]
  have hcont : Continuous (fun y ↦ (n : ℝ) * g y + fderiv ℝ g y y) :=
    (continuous_const.mul hg.continuous).add
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_id)
  rw [Varifold.weight, integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable,
    ← integral_congr_ae hae]
  exact hX

private theorem pow_of_hasDerivAt :
    ∀ (n : ℕ) (F : ℝ → ℝ), (∀ t : ℝ, 0 < t → HasDerivAt F ((n : ℝ) * F t / t) t) → ∀ s : ℝ, 0 < s → F s = s ^ n * F 1 := by
  intro n F hF s hs
  have hG : ∀ t : ℝ, 0 < t → HasDerivAt (fun r : ℝ ↦ F r / r ^ n) 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    refine ((hF t ht).fun_div (hasDerivAt_pow n t) (pow_ne_zero n ht0)).congr_deriv ?_
    rcases n with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      field_simp
      ring
  have hconst : F s / s ^ n = F 1 / 1 ^ n :=
    (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero (f := fun r : ℝ ↦ F r / r ^ n)
      isPreconnected_Ioi (fun t ht ↦ (hG t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hG t ht).deriv) hs (Set.mem_Ioi.mpr one_pos)
  rw [one_pow, div_one, div_eq_iff (pow_ne_zero n hs.ne')] at hconst
  exact hconst.trans (mul_comm _ _)

private theorem euler_identity_dilate :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasureOnCompacts μ → (∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∫ y, ((n : ℝ) * g y + fderiv ℝ g y y) ∂μ = 0) → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ t : ℝ, 0 < t → (n : ℝ) * (∫ y, g (t⁻¹ • y) ∂μ) + ∫ y, fderiv ℝ g (t⁻¹ • y) (t⁻¹ • y) ∂μ = 0 := by
  intro N n μ hμ H g hg hgc t ht
  have hc : t⁻¹ ≠ 0 := inv_ne_zero ht.ne'
  have hdil : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ g (t⁻¹ • y)) :=
    hg.comp (contDiff_id.const_smul t⁻¹)
  have hdilc : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin N) ↦ g (t⁻¹ • y)) := hgc.comp_smul hc
  have hchain : ∀ y : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ g (t⁻¹ • z)) y y = fderiv ℝ g (t⁻¹ • y) (t⁻¹ • y) := by
    intro y
    have hy : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ g (t⁻¹ • z))
        ((fderiv ℝ g (t⁻¹ • y)).comp (t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) y :=
      ((hg.differentiable one_ne_zero) (t⁻¹ • y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_smul t⁻¹)
    rw [hy.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply]
  have hi₁ : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ (n : ℝ) * g (t⁻¹ • y)) μ :=
    (hdil.continuous.integrable_of_hasCompactSupport hdilc).const_mul _
  have hDc : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ g x x) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hDs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ g x x) := by
    refine hgc.mono' fun x hx ↦ ?_
    by_contra hxg
    exact hx (by simp only [fderiv_of_notMem_tsupport ℝ hxg, zero_apply])
  have hi₂ : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ g (t⁻¹ • y) (t⁻¹ • y)) μ :=
    (hDc.comp (continuous_const_smul t⁻¹)).integrable_of_hasCompactSupport (hDs.comp_smul hc)
  have hH := H _ hdil hdilc
  simp only [hchain] at hH
  rwa [integral_add hi₁ hi₂, integral_const_mul] at hH

private theorem hasDerivAt_dilate_integral :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasureOnCompacts μ → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ t : ℝ, 0 < t → HasDerivAt (fun r : ℝ => ∫ y, g (r⁻¹ • y) ∂μ) (-(t⁻¹ * ∫ y, fderiv ℝ g (t⁻¹ • y) (t⁻¹ • y) ∂μ)) t := by
  intro N μ hμ g hg hgc t ht
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hDcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsuppR : tsupport g ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨L, hL⟩ := hDcont.bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hpt : ∀ y : EuclideanSpace ℝ (Fin N), ∀ r : ℝ, 0 < r →
      HasDerivAt (fun ρ : ℝ => g (ρ⁻¹ • y)) (-(r⁻¹ * fderiv ℝ g (r⁻¹ • y) (r⁻¹ • y))) r := by
    intro y r hr
    have h := (hdiff (r⁻¹ • y)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_inv hr.ne').smul_const y)
    refine h.congr_deriv ?_
    simp only [map_smul, smul_eq_mul]
    ring
  have hI : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  set b : EuclideanSpace ℝ (Fin N) → ℝ :=
    (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * t * R)).indicator fun _ => 2 * L * R / t with hb
  have hbound : ∀ y : EuclideanSpace ℝ (Fin N), ∀ r ∈ Ioo (t / 2) (2 * t),
      ‖-(r⁻¹ * fderiv ℝ g (r⁻¹ • y) (r⁻¹ • y))‖ ≤ b y := by
    intro y r hr
    have hr0 : 0 < r := by linarith [hr.1]
    by_cases hy : r⁻¹ • y ∈ tsupport g
    · have hyR : ‖r⁻¹ • y‖ ≤ R := mem_closedBall_zero_iff.1 (hsuppR hy)
      have hyb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * t * R) := by
        rw [mem_closedBall_zero_iff]
        calc ‖y‖ = r * ‖r⁻¹ • y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), ← mul_assoc,
                mul_inv_cancel₀ hr0.ne', one_mul]
          _ ≤ 2 * t * R := mul_le_mul hr.2.le hyR (norm_nonneg _) (by linarith)
      have hD : |fderiv ℝ g (r⁻¹ • y) (r⁻¹ • y)| ≤ L * R :=
        ((fderiv ℝ g (r⁻¹ • y)).le_opNorm _).trans (mul_le_mul (hL _) hyR (norm_nonneg _) hL0)
      have hinv : r⁻¹ ≤ 2 / t := by
        rw [inv_le_comm₀ hr0 (by positivity), inv_div]
        exact hr.1.le
      rw [hb, indicator_of_mem hyb, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr0)]
      calc r⁻¹ * |fderiv ℝ g (r⁻¹ • y) (r⁻¹ • y)| ≤ 2 / t * (L * R) :=
            mul_le_mul hinv hD (abs_nonneg _) (by positivity)
        _ = 2 * L * R / t := by ring
    · rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply, mul_zero, neg_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) y
  have hb_int : Integrable b μ :=
    (integrableOn_const (isCompact_closedBall 0 _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) => g (r⁻¹ • y)) μ :=
    Eventually.of_forall fun r =>
      (hg.continuous.comp (continuous_const_smul r⁻¹)).aestronglyMeasurable
  have hF_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) => g (t⁻¹ • y)) μ :=
    (hg.continuous.comp (continuous_const_smul t⁻¹)).integrable_of_hasCompactSupport
      (hgc.comp_smul (inv_ne_zero ht.ne'))
  have hF'_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) => -(t⁻¹ * fderiv ℝ g (t⁻¹ • y) (t⁻¹ • y))) μ :=
    (((hDcont.comp (continuous_const_smul t⁻¹)).clm_apply
      (continuous_const_smul t⁻¹)).const_mul t⁻¹).neg.aestronglyMeasurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun r (y : EuclideanSpace ℝ (Fin N)) => g (r⁻¹ • y))
    (F' := fun r (y : EuclideanSpace ℝ (Fin N)) => -(r⁻¹ * fderiv ℝ g (r⁻¹ • y) (r⁻¹ • y)))
    hI hF_meas hF_int hF'_meas (Eventually.of_forall fun y r hr => hbound y r hr) hb_int
    (Eventually.of_forall fun y r hr => hpt y r (by linarith [hr.1]))).2
  rwa [integral_neg, integral_const_mul] at key

private theorem scaling_of_euler_identity :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasureOnCompacts μ → (∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∫ y, ((n : ℝ) * g y + fderiv ℝ g y y) ∂μ = 0) → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ s : ℝ, 0 < s → ∫ y, g (s⁻¹ • y) ∂μ = s ^ n * ∫ y, g y ∂μ := by
  intro N n μ hμ H g hg hgc s hs
  have hF : ∀ t : ℝ, 0 < t → HasDerivAt (fun r : ℝ ↦ ∫ y, g (r⁻¹ • y) ∂μ)
      ((n : ℝ) * (∫ y, g (t⁻¹ • y) ∂μ) / t) t := by
    intro t ht
    have hE := euler_identity_dilate N n μ hμ H g hg hgc t ht
    refine (hasDerivAt_dilate_integral N μ hμ g hg hgc t
      ht).congr_deriv ?_
    linear_combination (-t⁻¹) * hE
  simpa only [inv_one, one_smul] using
    pow_of_hasDerivAt n
      (fun r : ℝ ↦ ∫ y, g (r⁻¹ • y) ∂μ) hF s hs


private theorem tendsto_integral_of_uniform_approx :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (K : Set (EuclideanSpace ℝ (Fin N))) (F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (G : EuclideanSpace ℝ (Fin N) → ℝ), IsFiniteMeasureOnCompacts μ → IsCompact K → (∀ k, Integrable (F k) μ) → Integrable G μ → (∀ k, ∀ y ∉ K, F k y = G y) → (∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y, |F k y - G y| ≤ ε) → Tendsto (fun k => ∫ y, F k y ∂μ) atTop (𝓝 (∫ y, G y ∂μ)) := by
  intro N μ K F G hμ hK hF hG hV hU
  have hKfin : μ K < ∞ := hμ.lt_top_of_isCompact hK
  have hc1 : 0 < μ.real K + 1 := by linarith [measureReal_nonneg (μ := μ) (s := K)]
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hη : 0 < ε / (μ.real K + 1) := div_pos hε hc1
  obtain ⟨k₀, hk₀⟩ := hU _ hη
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hint : ∫ y in K, F k y - G y ∂μ = ∫ y, F k y - G y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [hV k y hy, sub_self]
  rw [Real.dist_eq, ← integral_sub (hF k) hG, ← hint, ← Real.norm_eq_abs]
  calc ‖∫ y in K, F k y - G y ∂μ‖ ≤ ε / (μ.real K + 1) * μ.real K :=
        norm_setIntegral_le_of_norm_le_const hKfin fun y _ ↦ by
          rw [Real.norm_eq_abs]; exact hk₀ k hk y
    _ < ε / (μ.real K + 1) * (μ.real K + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    _ = ε := div_mul_cancel₀ ε hc1.ne'

private theorem exists_contDiff_hasCompactSupport_approx :
    ∀ (N : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ), Continuous g → HasCompactSupport g → ∃ (K : Set (EuclideanSpace ℝ (Fin N))) (φ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ), IsCompact K ∧ (∀ y ∉ K, g y = 0) ∧ (∀ k, ContDiff ℝ 1 (φ k)) ∧ (∀ k, ∀ y ∉ K, φ k y = 0) ∧ (∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y, |φ k y - g y| ≤ ε) := by
  intro N g hg hgc
  have hr : ∀ k : ℕ, 0 < 1 / (2 * ((k : ℝ) + 1)) ∧ 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ ⟨by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith [k.cast_nonneg (α := ℝ)])⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)), ∀ k, (b k).rOut = 1 / ((k : ℝ) + 1) :=
    ⟨fun k ↦ ⟨_, _, (hr k).1, (hr k).2⟩, fun k ↦ rfl⟩
  obtain ⟨ψ, hψ0, hψ1, hψs, hψd, hψc⟩ : ∃ ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ k x, 0 ≤ ψ k x) ∧
      (∀ k, ∫ x, ψ k x = 1) ∧ (∀ k, Function.support (ψ k) ⊆ ball 0 (1 / ((k : ℝ) + 1))) ∧
      (∀ k, ContDiff ℝ (1 : ℕ∞) (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) := by
    have hpos : ∀ k, 0 < ∫ y, b k y := fun k ↦ by
      refine (integral_pos_iff_support_of_nonneg (fun x ↦ (b k).nonneg)
        ((b k).continuous.integrable_of_hasCompactSupport (b k).hasCompactSupport)).2 ?_
      rw [(b k).support_eq]
      exact measure_ball_pos _ _ (b k).rOut_pos
    have hsupp : ∀ k, Function.support (fun x ↦ b k x / ∫ y, b k y) ⊆ Function.support (b k) :=
      fun k x hx h ↦ hx (by simp only [h, zero_div])
    refine ⟨fun k x ↦ b k x / ∫ y, b k y, fun k x ↦ div_nonneg (b k).nonneg (hpos k).le,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ (b k).contDiff.div_const _,
      fun k ↦ (b k).hasCompactSupport.mono' ((hsupp k).trans (subset_tsupport _))⟩
    · rw [integral_div, div_self (hpos k).ne']
    · rw [← hb k, ← (b k).support_eq]
      exact hsupp k
  refine ⟨closedBall 0 1 + tsupport g,
    fun k ↦ convolution (ψ k) g (ContinuousLinearMap.lsmul ℝ ℝ) volume,
    (isCompact_closedBall 0 1).add hgc, ?_, ?_, ?_, ?_⟩
  · intro y hy
    by_contra h
    refine hy ?_
    simpa only [zero_add] using
      Set.add_mem_add (mem_closedBall_self zero_le_one : (0 : EuclideanSpace ℝ (Fin N)) ∈ closedBall 0 1)
        (subset_tsupport g h)
  · intro k
    exact (hψc k).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hψd k)
      hg.locallyIntegrable
  · intro k y hy
    by_contra h
    obtain ⟨a, ha, c, hc, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) h
    refine hy (Set.add_mem_add ?_ (subset_tsupport g hc))
    refine ball_subset_closedBall (ball_subset_ball ?_ (hψs k ha))
    rw [div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  · intro ε hε
    obtain ⟨δ, hδ, hδg⟩ :=
      Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) ε hε
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
    refine ⟨k₀, fun k hk y ↦ ?_⟩
    rw [← Real.dist_eq]
    refine dist_convolution_le hε.le (hψs k) (hψ0 k) (hψ1 k) hg.aestronglyMeasurable
      fun x hx ↦ (hδg ?_).le
    calc dist x y < 1 / ((k : ℝ) + 1) := hx
      _ ≤ 1 / ((k₀ : ℝ) + 1) := by gcongr
      _ < δ := hk₀

private theorem scaling_continuous :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (s : ℝ), IsFiniteMeasureOnCompacts μ → 0 < s → (∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∫ y, g (s⁻¹ • y) ∂μ = s ^ n * ∫ y, g y ∂μ) → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g → HasCompactSupport g → ∫ y, g (s⁻¹ • y) ∂μ = s ^ n * ∫ y, g y ∂μ := by
  intro N n μ s hμ hs hS g hg hgc
  obtain ⟨K, φ, hK, hgK, hφ, hφK, hunif⟩ :=
    exists_contDiff_hasCompactSupport_approx N g hg hgc
  have hφc : ∀ k, HasCompactSupport (φ k) := fun k ↦ HasCompactSupport.intro hK (hφK k)
  have h4 : ∀ k, ∫ y, φ k (s⁻¹ • y) ∂μ = s ^ n * ∫ y, φ k y ∂μ :=
    fun k ↦ hS (φ k) (hφ k) (hφc k)
  have hlim1 : Tendsto (fun k ↦ ∫ y, φ k y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) :=
    tendsto_integral_of_uniform_approx N μ K φ g hμ hK
      (fun k ↦ (hφ k).continuous.integrable_of_hasCompactSupport (hφc k))
      (hg.integrable_of_hasCompactSupport hgc)
      (fun k y hy ↦ (hφK k y hy).trans (hgK y hy).symm) hunif
  have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have hsK : ∀ y ∉ s • K, s⁻¹ • y ∉ K := fun y hy h ↦
    hy ((mem_smul_set_iff_inv_smul_mem₀ hs.ne' K y).2 h)
  have hlim2 : Tendsto (fun k ↦ ∫ y, φ k (s⁻¹ • y) ∂μ) atTop (𝓝 (∫ y, g (s⁻¹ • y) ∂μ)) :=
    tendsto_integral_of_uniform_approx N μ (s • K)
      (fun k y ↦ φ k (s⁻¹ • y)) (fun y ↦ g (s⁻¹ • y)) hμ (hK.smul s)
      (fun k ↦ ((hφ k).continuous.comp (continuous_const_smul s⁻¹)).integrable_of_hasCompactSupport
        ((hφc k).comp_smul hs'))
      ((hg.comp (continuous_const_smul s⁻¹)).integrable_of_hasCompactSupport (hgc.comp_smul hs'))
      (fun k y hy ↦ (hφK k _ (hsK y hy)).trans (hgK _ (hsK y hy)).symm)
      (fun ε hε ↦ (hunif ε hε).imp fun k₀ hk₀ k hk y ↦ hk₀ k hk (s⁻¹ • y))
  exact tendsto_nhds_unique hlim2 ((hlim1.const_mul (s ^ n)).congr fun k ↦ (h4 k).symm)

private theorem measure_homogeneous :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (s : ℝ), IsFiniteMeasureOnCompacts μ → 0 < s → (∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g → HasCompactSupport g → ∫ y, g (s⁻¹ • y) ∂μ = s ^ n * ∫ y, g y ∂μ) → ∀ A : Set (EuclideanSpace ℝ (Fin N)), μ (s • A) = ENNReal.ofReal s ^ n * μ A := by
  intro N n μ s hμ hs hg A
  have hs₀ : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  let T : EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) := (Homeomorph.smulOfNeZero s⁻¹ hs₀).toMeasurableEquiv
  have hc : ENNReal.ofReal s ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h₁ : (μ.map T).Regular := Measure.Regular.map (Homeomorph.smulOfNeZero s⁻¹ hs₀)
  have h₂ : (ENNReal.ofReal s ^ n • μ).Regular := Measure.Regular.smul hc
  have hν : μ.map T = ENNReal.ofReal s ^ n • μ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    rw [integral_map_equiv, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le,
      smul_eq_mul]
    exact hg f f.continuous f.hasCompactSupport
  have hA : s • A = T ⁻¹' A := (Set.preimage_smul_inv₀ hs.ne' A).symm
  rw [hA, ← MeasurableEquiv.map_apply T A, hν, Measure.smul_apply, smul_eq_mul]

theorem homogeneous_of_stationary :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))), C.isStationary → (∀ᵐ z ∂C.toMeasure, z.2.starProjection z.1 = z.1) → ∀ (s : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))), 0 < s → C.weight (s • A) = ENNReal.ofReal s ^ n * C.weight A := by
  intro N n C hC hrad s A hs
  have hfin : IsFiniteMeasureOnCompacts C.weight :=
    ⟨fun K hK ↦ lt_top_iff_ne_top.2 (C.weight_finite_on_compact K hK (subset_univ K))⟩
  have hH := radial_euler_identity N n C hC hrad
  have hS1 := scaling_of_euler_identity N n C.weight hfin hH
  exact measure_homogeneous N n C.weight s hfin hs
    (scaling_continuous N n C.weight s hfin hs
      fun g hg hgc ↦ hS1 g hg hgc s hs) A


private theorem restricted_radon_converges :
    ∀ (N n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
      (μs : ℕ → Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
      (μ : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
      (Ws : ℕ → Varifold n Ω) (W : Varifold n Ω) (c : ℝ≥0∞),
      vagueConverges μs μ → c ≠ ∞ →
      (∀ i, (Ws i).toMeasure = c • (μs i).restrict
        (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))) →
      W.toMeasure = c • μ.restrict
        (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) →
      radonConverges Ws W := by
  intro N n Ω μs μ Ws W c hμ _ hWs hW f
  have hPopen : IsOpen (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) :=
    W.isOpen_domain.prod isOpen_univ
  have hPmeas : MeasurableSet (Ω ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := hPopen.measurableSet
  let F : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) :=
    { toFun := Subtype.val.extend f 0
      continuous_toFun :=
        HasCompactSupport.continuous_extend_zero hPopen f.continuous f.hasCompactSupport
      hasCompactSupport' := f.hasCompactSupport.extend_zero continuous_subtype_val }
  have hF : ∀ z : Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), F z = f z :=
    Subtype.val_injective.extend_apply f 0
  have hF0 : ∀ x ∉ Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
      F x = 0 := fun x hx ↦
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hx (hz ▸ z.2)
  have key : ∀ (Z : Varifold n Ω)
      (ν : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))),
      Z.toMeasure = c • ν.restrict
        (Ω ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) →
        ∫ z, f z ∂Z.domainMeasure = c.toReal * ∫ x, F x ∂ν := by
    intro Z ν hZ
    calc ∫ z, f z ∂Z.domainMeasure = ∫ z, F z ∂Z.domainMeasure := by simp only [hF]
      _ = ∫ x, F x ∂Z.domainMeasure.map Subtype.val :=
        ((MeasurableEmbedding.subtype_coe hPmeas).integral_map _).symm
      _ = c.toReal * ∫ x in Ω ×ˢ
            (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), F x ∂ν := by
        rw [Z.map_domainMeasure, hZ, integral_smul_measure, smul_eq_mul]
      _ = c.toReal * ∫ x, F x ∂ν := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF0]
  have hlim := (hμ F).const_mul c.toReal
  rw [← key W μ hW] at hlim
  exact hlim.congr fun i ↦ (key (Ws i) (μs i) (hWs i)).symm

theorem density_lower_bound_of_isVarifoldTangent :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (τ : ℝ) (hV : V.hasLocallyBoundedFirstVariation),
      x ∈ U → 0 < τ →
      Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ * V.totalVariationMeasure hV (closedBall x ρ) /
        ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun ρ : ℝ ↦ V.weight {y | y ∈ closedBall x ρ ∧ ¬ ∃ θ : ℝ≥0∞,
        MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) Set.univ y θ ∧ ENNReal.ofReal τ ≤ θ} /
        ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) →
      ∀ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))), isVarifoldTangent V x C →
        ∀ᵐ y ∂C.weight, ∃ θ : ℝ≥0∞,
          MeasureTheory.HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ)
            (Nat.cast_nonneg n) Set.univ y θ ∧ ENNReal.ofReal τ ≤ θ := by
  intro N n U V x τ hV hx hτ hvar hbad C hC
  obtain ⟨t, ht0, ht, hconv⟩ := hC
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = (ENNReal.ofReal τ)⁻¹ := ⟨_, rfl⟩
  have hτ0 : ENNReal.ofReal τ ≠ 0 := (ENNReal.ofReal_pos.2 hτ).ne'
  have hc0 : c ≠ 0 := by rw [hc]; exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hctop : c ≠ ∞ := by rw [hc]; exact ENNReal.inv_ne_top.2 hτ0
  have hc1 : c * ENNReal.ofReal τ = 1 := by
    rw [hc]; exact ENNReal.inv_mul_cancel hτ0 ENNReal.ofReal_ne_top
  have hcinv : c⁻¹ = ENNReal.ofReal τ := by rw [hc, inv_inv]
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hx
  suffices key : ∀ R : ℝ, 0 < R → ∀ᵐ y ∂C.weight, y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R →
      ∃ θ : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) Set.univ y θ ∧ ENNReal.ofReal τ ≤ θ by
    filter_upwards [ae_all_iff.2 fun k : ℕ ↦ key ((k : ℝ) + 1) k.cast_add_one_pos] with y hy
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    exact hy k (mem_ball_zero_iff.2 (hk.trans (lt_add_one _)))
  intro R hR
  have htR : Tendsto (fun j ↦ t j * R) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using ht.mul_const R,
      .of_forall fun j ↦ mul_pos (ht0 j) hR⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1
    ((htR.eventually (hvar.eventually (eventually_lt_nhds zero_lt_one))).and
      ((tendsto_nhdsWithin_iff.1 htR).1.eventually (eventually_lt_nhds hε)))
  have hTU : ∀ i : ℕ, closedBall x (t (i + j₀) * R) ⊆ U := fun i ↦
    (closedBall_subset_ball (hj₀ _ (Nat.le_add_left j₀ i)).2).trans hεU
  have hKR : ENNReal.ofReal 1 * (ENNReal.ofReal R ^ n / ENNReal.ofReal R) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 hR).ne')
  have hWex : ∀ i : ℕ, ∃ W : Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) R),
      W.toMeasure = c • (V.rescaledMeasure x (t (i + j₀)) (ht0 _)).restrict
        (ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ
          (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
    intro i
    refine exists_restricted_varifold N n (ball (0 : EuclideanSpace ℝ (Fin N)) R)
      (V.rescaledMeasure x (t (i + j₀)) (ht0 _)) c isOpen_ball hctop fun K _ hKR' ↦
      ne_top_of_le_ne_top ?_ (measure_mono (prod_mono (hKR'.trans ball_subset_closedBall) subset_rfl))
    rw [(rescaledMeasure_prod_univ N n U V x (t (i + j₀)) (ht0 _)).2 0 R, smul_zero, add_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (V.weight_finite_on_compact _ (isCompact_closedBall _ _) (hTU i))
  choose W hW using hWex
  obtain ⟨C', hC'⟩ := exists_restricted_varifold N n (ball (0 : EuclideanSpace ℝ (Fin N)) R)
    C.toMeasure c isOpen_ball hctop fun K hK _ ↦ C.finite_on_compact K hK (subset_univ K)
  have hRadon : radonConverges W C' :=
    restricted_radon_converges N n (ball (0 : EuclideanSpace ℝ (Fin N)) R)
      (fun i ↦ V.rescaledMeasure x (t (i + j₀)) (ht0 _)) C.toMeasure W C' c
      (fun f ↦ (hconv f).comp (tendsto_add_atTop_nat j₀)) hctop hW hC'
  have hFV : ∀ i : ℕ, ∃ hW : (W i).hasLocallyBoundedFirstVariation,
      ∀ O : Set (EuclideanSpace ℝ (Fin N)),
        isRelCompactOpenIn O (ball (0 : EuclideanSpace ℝ (Fin N)) R) →
        (W i).totalVariationMeasure hW O ≤ c * (ENNReal.ofReal 1 *
          (ENNReal.ofReal R ^ n / ENNReal.ofReal R) * (ENNReal.ofReal (t (i + j₀) * R) *
            V.totalVariationMeasure hV (closedBall x (t (i + j₀) * R)) /
              ENNReal.ofReal (t (i + j₀) * R) ^ n)) := fun i ↦
    restricted_firstVariation_control N n (ball (0 : EuclideanSpace ℝ (Fin N)) R)
      (V.rescaledMeasure x (t (i + j₀)) (ht0 _)) (W i) c _ hctop
      (ENNReal.mul_ne_top hKR (ne_top_of_lt (hj₀ _ (Nat.le_add_left j₀ i)).1)) (hW i)
      fun X hX hXc hXR hX1 ↦ rescaled_divergence_bound N n U V x (t (i + j₀)) R 1 (ht0 _) X hV hR
        (hTU i) hX hXc hXR hX1
  choose hWlb hWbd using hFV
  have hβ : Tendsto (fun i : ℕ ↦ c * (ENNReal.ofReal 1 *
      (ENNReal.ofReal R ^ n / ENNReal.ofReal R) * (ENNReal.ofReal (t (i + j₀) * R) *
        V.totalVariationMeasure hV (closedBall x (t (i + j₀) * R)) /
          ENNReal.ofReal (t (i + j₀) * R) ^ n))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      ((hvar.comp htR).comp (tendsto_add_atTop_nat j₀)) (Or.inr hKR)) (Or.inr hctop)
    rw [mul_zero, mul_zero] at h
    exact h
  have hliminf : ∀ O : Set (EuclideanSpace ℝ (Fin N)),
      isRelCompactOpenIn O (ball (0 : EuclideanSpace ℝ (Fin N)) R) →
      liminf (fun i ↦ (W i).totalVariationMeasure (hWlb i) O) atTop ≠ ∞ := by
    intro O hO
    rw [(tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβ (fun _ ↦ zero_le)
      fun i ↦ hWbd i O hO).liminf_eq]
    exact ENNReal.zero_ne_top
  have hdens : ∀ i : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R \ {y |
      x + t (i + j₀) • y ∈ {z | ¬ ∃ θ : ℝ≥0∞,
        MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) Set.univ z θ ∧ ENNReal.ofReal τ ≤ θ}},
      ∃ θ : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt (W i).weight.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) Set.univ y θ ∧ 1 ≤ θ := by
    rintro i y ⟨hyR, hyE⟩
    simp only [mem_ofPred_eq, not_not] at hyE
    obtain ⟨θ, hθ, hτθ⟩ := hyE
    exact ⟨c * θ, restricted_hasDensity N n U V x (t (i + j₀)) R (ht0 _) c θ (W i) y hctop
      (hW i) hyR hθ, hc1.symm.le.trans (mul_le_mul_right hτθ c)⟩
  have hbadW : ∀ O : Set (EuclideanSpace ℝ (Fin N)),
      isRelCompactOpenIn O (ball (0 : EuclideanSpace ℝ (Fin N)) R) →
      Tendsto (fun i ↦ (W i).weight ({y | x + t (i + j₀) • y ∈
        {z | ¬ ∃ θ : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure
          (n : ℝ) (Nat.cast_nonneg n) Set.univ z θ ∧ ENNReal.ofReal τ ≤ θ}} ∩ O)) atTop
        (𝓝 0) := by
    intro O hO
    have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      ((hbad.comp htR).comp (tendsto_add_atTop_nat j₀))
        (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top : ENNReal.ofReal R ^ n ≠ ∞)))
      (Or.inr hctop)
    rw [mul_zero, mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun i ↦ bad_set_weight_le N n U V x (t (i + j₀)) R (ht0 _) hR c (W i) _ O
        (hW i) (subset_closure.trans hO.2.2)
  obtain ⟨-, -, hC'ae⟩ := Density.density_semicontinuity N n (ball (0 : EuclideanSpace ℝ (Fin N)) R)
    W C' (fun i ↦ {y | x + t (i + j₀) • y ∈
      {z | ¬ ∃ θ : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure
        (n : ℝ) (Nat.cast_nonneg n) Set.univ z θ ∧ ENNReal.ofReal τ ≤ θ}})
    hRadon hWlb hliminf hdens hbadW
  have h := ae_hasDensity_of_restricted N n univ (ball (0 : EuclideanSpace ℝ (Fin N)) R)
    C C' c hc0 hctop hC' hC'ae
  rwa [hcinv] at h

private theorem exists_subseq_tendsto_integral {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ℕ → Measure X)
    (hμ : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ j in atTop, μ j K ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : C_c(X, ℝ), ∃ L : ℝ,
      Tendsto (fun j ↦ ∫ x, f x ∂(μ (φ j))) atTop (𝓝 L) := by
  classical
  set K := CompactExhaustion.choice X with hKdef
  have hex : ∀ n, ∃ D : Set C_c(X, ℝ), D.Countable ∧
      (∀ g ∈ D, tsupport g ⊆ K n) ∧ ∀ f : C_c(X, ℝ), tsupport f ⊆ K n → ∀ ε : ℝ, 0 < ε →
        ∃ g ∈ D, ∀ x, |f x - g x| ≤ ε :=
    fun n => DifferentialGeometry.Analysis.Measure.exists_countable_dense_compactlySupported_subset
      (K n) (K.isCompact n)
  choose D hDc hDs hDd using hex
  have hGc : (⋃ n, D n).Countable := Set.countable_iUnion hDc
  have hGne : (⋃ n, D n).Nonempty := by
    obtain ⟨g, hg, -⟩ := hDd 0 (0 : C_c(X, ℝ)) (by simp) 1 one_pos
    exact ⟨g, mem_iUnion.2 ⟨0, hg⟩⟩
  obtain ⟨g, hgG⟩ := hGc.exists_eq_range hGne
  have hint : ∀ (ν : Measure X) (h : C_c(X, ℝ)) (K' : Set X), tsupport h ⊆ K' → ν K' ≠ ∞ →
      Integrable (fun x ↦ h x) ν := by
    intro ν h K' hK' hν
    obtain ⟨M, hM⟩ := (map_continuous h).bounded_above_of_compact_support h.hasCompactSupport
    exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hK')).1
      (Measure.integrableOn_of_bounded hν (map_continuous h).aestronglyMeasurable
        (Eventually.of_forall hM))
  have hest : ∀ (ν : Measure X) (h : X → ℝ) (K' : Set X) (η : ℝ), ν K' ≠ ∞ →
      (∀ x, x ∉ K' → h x = 0) → (∀ x, |h x| ≤ η) → |∫ x, h x ∂ν| ≤ η * ν.real K' := by
    intro ν h K' η hν hK' hη
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hK', ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const hν.lt_top fun x _ ↦
      (Real.norm_eq_abs _).le.trans (hη x)
  have hbdd : ∀ k, ∃ B : ℝ, ∀ j, |∫ x, g k x ∂(μ j)| ≤ B := by
    intro k
    obtain ⟨C, hC, hev⟩ := hμ _ (g k).hasCompactSupport.isCompact
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
    obtain ⟨M, hM⟩ :=
      (map_continuous (g k)).bounded_above_of_compact_support (g k).hasCompactSupport
    refine ⟨|M| * C.toReal + ∑ i ∈ Finset.range J, |∫ x, g k x ∂(μ i)|, fun j ↦ ?_⟩
    have hsum : 0 ≤ ∑ i ∈ Finset.range J, |∫ x, g k x ∂(μ i)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hMC : 0 ≤ |M| * C.toReal := mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
    rcases lt_or_ge j J with hj | hj
    · have h1 : |∫ x, g k x ∂(μ j)| ≤ ∑ i ∈ Finset.range J, |∫ x, g k x ∂(μ i)| :=
        Finset.single_le_sum (f := fun i ↦ |∫ x, g k x ∂(μ i)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 hj)
      linarith
    · have hjC : μ j (tsupport (g k)) ≤ C := hJ j hj
      have h1 : |∫ x, g k x ∂(μ j)| ≤ |M| * (μ j).real (tsupport (g k)) :=
        hest (μ j) (g k) _ |M| (hjC.trans_lt hC.lt_top).ne
          (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
          (fun x ↦ (Real.norm_eq_abs _).ge.trans ((hM x).trans (le_abs_self M)))
      have h2 : |M| * (μ j).real (tsupport (g k)) ≤ |M| * C.toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC hjC) (abs_nonneg M)
      linarith
  choose B hB using hbdd
  obtain ⟨l, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun k ↦ isCompact_Icc (a := -B k) (b := B k)).tendsto_subseq
      (x := fun j k ↦ ∫ x, g k x ∂(μ j)) fun j ↦ mem_univ_pi.2 fun k ↦ abs_le.1 (hB k j)
  have hconv : ∀ k, Tendsto (fun j ↦ ∫ x, g k x ∂(μ (φ j))) atTop (𝓝 (l k)) :=
    fun k ↦ tendsto_pi_nhds.1 hlim k
  refine ⟨φ, hφ, fun f ↦ ?_⟩
  obtain ⟨n, hfn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport.isCompact
  obtain ⟨C, hC, hev⟩ := hμ (K n) (K.isCompact n)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
  have hc : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η * (2 * C.toReal + 2) = ε :=
    ⟨ε / (2 * C.toReal + 2), div_pos hε (by linarith), div_mul_cancel₀ ε (by linarith)⟩
  obtain ⟨h, hhD, hh⟩ := hDd n f hfn η hη
  have hhrange : h ∈ range g := by
    rw [← hgG]
    exact mem_iUnion.2 ⟨n, hhD⟩
  obtain ⟨k, hk⟩ := hhrange
  have hgk : tsupport (g k) ⊆ K n := hk ▸ hDs n h hhD
  have hfg : ∀ x, |f x - g k x| ≤ η := fun x ↦ by rw [hk]; exact hh x
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 (hconv k).cauchySeq η hη
  have hclose : ∀ p, J ≤ p →
      |∫ x, f x ∂(μ (φ p)) - ∫ x, g k x ∂(μ (φ p))| ≤ η * C.toReal := by
    intro p hp
    have hpC : μ (φ p) (K n) ≤ C := hJ _ (hp.trans (hφ.id_le p))
    have hfin : μ (φ p) (K n) ≠ ∞ := (hpC.trans_lt hC.lt_top).ne
    rw [← integral_sub (hint _ f _ hfn hfin) (hint _ (g k) _ hgk hfin)]
    refine (hest _ (fun x ↦ f x - g k x) (K n) η hfin (fun x hx ↦ ?_) hfg).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC hpC) hη.le)
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfn h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hgk h)), sub_zero]
  refine ⟨max N₁ J, fun p hp q hq ↦ ?_⟩
  have h1 := abs_le.1 (hclose p (le_of_max_le_right hp))
  have h2 := abs_le.1 (hclose q (le_of_max_le_right hq))
  have h3 := abs_lt.1 (show |∫ x, g k x ∂(μ (φ p)) - ∫ x, g k x ∂(μ (φ q))| < η from
    Real.dist_eq _ _ ▸ hN₁ p (le_of_max_le_left hp) q (le_of_max_le_left hq))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith


private theorem exists_measure_of_tendsto_integral {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ℕ → Measure X)
    (hμ : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ j in atTop, μ j K ≤ C)
    (hconv : ∀ f : C_c(X, ℝ), ∃ L : ℝ, Tendsto (fun j ↦ ∫ x, f x ∂(μ j)) atTop (𝓝 L)) :
    ∃ ν : Measure X, IsLocallyFiniteMeasure ν ∧
      ∀ f : C_c(X, ℝ), Tendsto (fun j ↦ ∫ x, f x ∂(μ j)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hint : ∀ f : C_c(X, ℝ), ∀ᶠ j in atTop, Integrable f (μ j) := by
    intro f
    obtain ⟨C, hC, hev⟩ := hμ (tsupport f) f.hasCompactSupport.isCompact
    filter_upwards [hev] with j hj
    have : IsFiniteMeasure ((μ j).restrict (tsupport f)) :=
      isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hC hj)
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  choose F hF using hconv
  have hadd : ∀ f g : C_c(X, ℝ), F (f + g) = F f + F g := by
    intro f g
    refine tendsto_nhds_unique (hF (f + g)) (((hF f).add (hF g)).congr' ?_)
    filter_upwards [hint f, hint g] with j hf hg
    rw [CompactlySupportedContinuousMap.coe_add]
    exact (integral_add hf hg).symm
  have hsmul : ∀ (c : ℝ) (f : C_c(X, ℝ)), F (c • f) = c • F f := by
    intro c f
    refine tendsto_nhds_unique (hF (c • f)) (((hF f).const_smul c).congr fun j ↦ ?_)
    rw [CompactlySupportedContinuousMap.coe_smul]
    exact (integral_smul c _).symm
  have hpos : ∀ f : C_c(X, ℝ), 0 ≤ f → 0 ≤ F f := fun f hf ↦
    ge_of_tendsto' (hF f) fun j ↦ integral_nonneg (CompactlySupportedContinuousMap.le_def.1 hf)
  refine ⟨RealRMK.rieszMeasure (PositiveLinearMap.mk₀ ⟨⟨F, hadd⟩, hsmul⟩ hpos), inferInstance,
    fun f ↦ ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact hF f

private theorem exists_radonConverges_rescaled (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N)))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
    (hU : IsOpen U)
    (hμ : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ j in atTop, μ j (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : Varifold n U,
      ∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
        tsupport f ⊆ U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
        Tendsto (fun j ↦ ∫ z, f z ∂(μ (φ j))) atTop (𝓝 (∫ z, f z ∂V.toMeasure)) := by
  set S : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) :=
    U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) with hSdef
  have hSo : IsOpen S := hU.prod isOpen_univ
  have hS : MeasurableSet S := hSo.measurableSet
  have : LocallyCompactSpace S := hSo.locallyCompactSpace
  have hμS : ∀ K : Set S, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ j in atTop, (μ j).comap Subtype.val K ≤ C := by
    intro K hK
    obtain ⟨C, hC, hev⟩ := hμ ((fun z : S ↦ z.1.1) '' K)
      (hK.image (continuous_fst.comp continuous_subtype_val))
      (by rintro _ ⟨z, _, rfl⟩; exact z.2.1)
    refine ⟨C, hC, hev.mono fun j hj ↦ ?_⟩
    rw [comap_subtype_coe_apply hS]
    refine (measure_mono ?_).trans hj
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, mem_univ _⟩
  obtain ⟨φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_integral (X := S) (fun j ↦ (μ j).comap Subtype.val) hμS
  obtain ⟨ν, hν, hconv⟩ :=
    exists_measure_of_tendsto_integral (X := S) (fun j ↦ (μ (φ j)).comap Subtype.val)
      (fun K hK ↦ (hμS K hK).imp fun _ h ↦ ⟨h.1, hφ.tendsto_atTop.eventually h.2⟩) hlim
  refine ⟨φ, hφ, Varifold.ofDomainMeasure hU ν, fun f hf ↦ ?_⟩
  have hf0 : ∀ z, z ∉ S → f z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hf h)
  let f' : C_c(S, ℝ) :=
    ⟨⟨fun z ↦ f z, f.continuous.comp continuous_subtype_val⟩,
      IsCompact.of_isClosed_subset (Topology.IsInducing.subtypeVal.isCompact_preimage'
        f.hasCompactSupport (by rwa [Subtype.range_coe])) (isClosed_tsupport _)
        (closure_minimal (fun z hz ↦ subset_tsupport f hz)
          ((isClosed_tsupport f).preimage continuous_subtype_val))⟩
  have hμf : ∀ j, ∫ z, f' z ∂((μ (φ j)).comap Subtype.val) = ∫ z, f z ∂(μ (φ j)) := fun j ↦
    (integral_subtype_comap hS _).trans (setIntegral_eq_integral_of_forall_compl_eq_zero hf0)
  have hVf : ∫ z, f z ∂(Varifold.ofDomainMeasure hU ν).toMeasure = ∫ z, f' z ∂ν :=
    (MeasurableEmbedding.subtype_coe hS).integral_map _
  rw [hVf]
  exact (hconv f').congr hμf


theorem exists_vagueConverges_rescaledMeasure_of_tendsto_variation :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (θ₀ : ℝ) (hV : V.hasLocallyBoundedFirstVariation),
      x ∈ U → 0 < θ₀ →
      MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) Set.univ x (ENNReal.ofReal θ₀) →
      Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ * V.totalVariationMeasure hV (closedBall x ρ) /
        ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) →
      ∀ (t : ℕ → ℝ) (ht : ∀ j, 0 < t j), Tendsto t atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))),
        vagueConverges (fun j ↦ V.rescaledMeasure x (t (φ j)) (ht (φ j))) C.toMeasure := by
  intro N n U V x θ₀ hV hx hθ0 hdens hvar t ht ht0
  have hbound : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ univ →
      ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ᶠ j in atTop,
        V.rescaledMeasure x (t j) (ht j)
          (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤ M := by
    intro K hK _
    rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact ⟨0, ENNReal.zero_ne_top, Eventually.of_forall fun j => by simp⟩
    · obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall z₀
      have hR : 0 < max (R + ‖z₀‖) 1 := lt_max_of_lt_right one_pos
      have hKsub : K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) ⊆
          closedBall (0 : EuclideanSpace ℝ (Fin N)) (max (R + ‖z₀‖) 1) ×ˢ
            (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
        rintro z ⟨hz, -⟩
        have h1 : dist z.1 z₀ ≤ R := mem_closedBall.1 (hKR hz)
        refine ⟨?_, mem_univ _⟩
        rw [mem_closedBall, dist_zero_right]
        calc ‖z.1‖ = dist z.1 0 := by simp
          _ ≤ dist z.1 z₀ + dist z₀ 0 := dist_triangle _ _ _
          _ ≤ R + ‖z₀‖ := by rw [dist_zero_right]; linarith
          _ ≤ max (R + ‖z₀‖) 1 := le_max_left _ _
      have hL : ENNReal.ofReal θ₀ * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
          ENNReal.ofReal (max (R + ‖z₀‖) 1) ^ n ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      refine ⟨_, ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩, ?_⟩
      filter_upwards [((tendsto_rescaledMeasure_closedBall_prod N n U V x
        (ENNReal.ofReal θ₀) (max (R + ‖z₀‖) 1) hdens hR t ht ht0).eventually
        (eventually_lt_nhds (ENNReal.lt_add_right hL one_ne_zero)))] with j hj
      exact (measure_mono hKsub).trans hj.le
  obtain ⟨φ, hφ, C, hC⟩ := exists_radonConverges_rescaled N n univ
    (fun j ↦ V.rescaledMeasure x (t j) (ht j)) isOpen_univ hbound
  exact ⟨φ, hφ, C, fun f ↦ hC f (by simp)⟩

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
