/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.Radon.FieldGluing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

universe u v

variable {X : Type u} [MeasurableSpace X]
  {H : Type v} [NormedAddCommGroup H]
  (μ : Measure X) [IsFiniteMeasure μ]

section Inclusion

variable [NormedSpace ℝ H]

noncomputable def finiteL2ToL1Linear : Lp H 2 μ →ₗ[ℝ] Lp H 1 μ where
  toFun F := ⟨F.1, Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) F.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteL2ToL1Linear_coeFn (F : Lp H 2 μ) :
    (finiteL2ToL1Linear μ F : X → H) = F := rfl

theorem finiteL2ToL1Linear_norm_le (F : Lp H 2 μ) :
    ‖finiteL2ToL1Linear μ F‖ ≤ (μ univ ^ (1 / 2 : ℝ)).toReal * ‖F‖ := by
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable F)
  have hfin : eLpNorm (F : X → H) 2 μ * μ univ ^ (1 / 2 : ℝ) ≠ ∞ := by
    finiteness
  have hb' : eLpNorm (F : X → H) 1 μ ≤
      eLpNorm (F : X → H) 2 μ * μ univ ^ (1 / 2 : ℝ) := by
    convert hb using 1
    norm_num
  have ht := ENNReal.toReal_mono hfin hb'
  simpa only [Lp.norm_def, finiteL2ToL1Linear_coeFn, ENNReal.toReal_mul, mul_comm] using ht

noncomputable def finiteL2ToL1 : Lp H 2 μ →L[ℝ] Lp H 1 μ :=
  (finiteL2ToL1Linear μ).mkContinuous (μ univ ^ (1 / 2 : ℝ)).toReal
    (finiteL2ToL1Linear_norm_le μ)

theorem finiteL2ToL1_toLp {f : X → H} (hf : MemLp f 2 μ) :
    finiteL2ToL1 μ (hf.toLp f) =
      (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f := rfl

end Inclusion

variable [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def finiteL1DualField (T : Lp H 1 μ →L[ℝ] ℝ) : Lp H 2 μ :=
  (InnerProductSpace.toDual ℝ (Lp H 2 μ)).symm (T.comp (finiteL2ToL1 μ))

theorem finiteL1DualField_represents (T : Lp H 1 μ →L[ℝ] ℝ)
    {f : X → H} (hf : MemLp f 2 μ) :
    T ((hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f) =
      ∫ x, inner ℝ (f x) (finiteL1DualField μ T x) ∂μ := by
  have h := InnerProductSpace.toDual_symm_apply
    (𝕜 := ℝ) (x := hf.toLp f) (y := T.comp (finiteL2ToL1 μ))
  change inner ℝ (finiteL1DualField μ T) (hf.toLp f) = _ at h
  rw [L2.inner_def] at h
  rw [← finiteL2ToL1_toLp μ hf]
  change (T.comp (finiteL2ToL1 μ)) (hf.toLp f) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_comm]

theorem finiteL1DualField_norm_le_one (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    ∀ᵐ x ∂μ, ‖finiteL1DualField μ T x‖ ≤ 1 := by
  let ν := finiteL1DualField μ T
  have hν : MemLp (ν : X → H) 2 μ := Lp.memLp ν
  have hν1 : Integrable (ν : X → H) μ :=
    memLp_one_iff_integrable.mp (hν.mono_exponent (by norm_num))
  have hνsq : Integrable (fun x => ‖ν x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hν.aestronglyMeasurable).mp hν
  have hle : (fun x => ‖ν x‖ ^ 2) ≤ᵐ[μ] (fun x => ‖ν x‖) := by
    apply ae_le_of_forall_setIntegral_le hνsq hν1.norm
    intro S hS _
    let hSν : MemLp (S.indicator (ν : X → H)) 2 μ := hν.indicator hS.nullMeasurableSet
    let F : Lp H 1 μ := (hSν.mono_exponent (by norm_num)).toLp _
    have hbound : T F ≤ ‖F‖ := (le_abs_self _).trans
      ((T.le_opNorm F).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg F)))
    have heq : T F = ∫ x in S, ‖ν x‖ ^ 2 ∂μ := by
      rw [finiteL1DualField_represents μ T hSν]
      have heq' : (fun x => inner ℝ (S.indicator (ν : X → H) x) (ν x)) =
          S.indicator (fun x => ‖ν x‖ ^ 2) := by
        funext x
        by_cases hx : x ∈ S <;> simp [hx]
      rw [heq', integral_indicator hS]
    have hnorm : ‖F‖ = ∫ x in S, ‖ν x‖ ∂μ := by
      rw [L1.norm_eq_integral_norm]
      have hF : (F : X → H) =ᵐ[μ] S.indicator (ν : X → H) :=
        MemLp.coeFn_toLp (hSν.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      calc
        (∫ x, ‖F x‖ ∂μ) = ∫ x, ‖S.indicator (ν : X → H) x‖ ∂μ :=
          integral_congr_ae (by filter_upwards [hF] with x hx; rw [hx])
        _ = ∫ x in S, ‖ν x‖ ∂μ := by
          simp_rw [norm_indicator_eq_indicator_norm]
          exact integral_indicator hS
    rwa [heq, hnorm] at hbound
  filter_upwards [hle] with x hx
  nlinarith [norm_nonneg (ν x)]

end MeasureTheory

end

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

universe u v

variable {X : Type u} [MeasurableSpace X]
  {H : Type v} [NormedAddCommGroup H]
  (μ : Measure X) {s : Set X} (hs : MeasurableSet s)

noncomputable def zeroExtendL1 (F : Lp H 1 (μ.restrict s)) : Lp H 1 μ :=
  ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp F)).toLp
    (s.indicator (F : X → H))

theorem zeroExtendL1_coeFn (F : Lp H 1 (μ.restrict s)) :
    zeroExtendL1 μ hs F =ᵐ[μ] s.indicator (F : X → H) :=
  MemLp.coeFn_toLp _

theorem zeroExtendL1_norm (F : Lp H 1 (μ.restrict s)) :
    ‖zeroExtendL1 μ hs F‖ = ‖F‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (zeroExtendL1_coeFn μ hs F),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

section Linear

variable [NormedSpace ℝ H]

noncomputable def zeroExtendL1Linear : Lp H 1 (μ.restrict s) →ₗ[ℝ] Lp H 1 μ where
  toFun := zeroExtendL1 μ hs
  map_add' F G := by
    apply Lp.ext
    refine (zeroExtendL1_coeFn μ hs (F + G)).trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add F G)).trans ?_
    change s.indicator (fun x => F x + G x) =ᵐ[μ] _
    rw [indicator_add]
    exact ((zeroExtendL1_coeFn μ hs F).add (zeroExtendL1_coeFn μ hs G)).symm.trans
      (Lp.coeFn_add _ _).symm
  map_smul' c F := by
    apply Lp.ext
    refine (zeroExtendL1_coeFn μ hs (c • F)).trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c F)).trans ?_
    change s.indicator (fun x => c • F x) =ᵐ[μ] _
    rw [indicator_smul]
    exact ((zeroExtendL1_coeFn μ hs F).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

noncomputable def zeroExtendL1Continuous : Lp H 1 (μ.restrict s) →L[ℝ] Lp H 1 μ :=
  (zeroExtendL1Linear μ hs).mkContinuous 1 fun F => by
    change ‖zeroExtendL1 μ hs F‖ ≤ 1 * ‖F‖
    rw [zeroExtendL1_norm, one_mul]

theorem zeroExtendL1Continuous_norm_le :
    ‖zeroExtendL1Continuous μ hs (H := H)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  change ‖zeroExtendL1 μ hs F‖ ≤ 1 * ‖F‖
  rw [zeroExtendL1_norm, one_mul]

theorem zeroExtendL1Continuous_toLp {f : X → H} (hf : MemLp f 1 (μ.restrict s)) :
    zeroExtendL1Continuous μ hs (hf.toLp f) =
      ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hf).toLp (s.indicator f) := by
  change zeroExtendL1 μ hs (hf.toLp f) = _
  apply Lp.ext
  exact (zeroExtendL1_coeFn μ hs (hf.toLp f)).trans
    (((ae_eq_restrict_iff_indicator_ae_eq hs).mp hf.coeFn_toLp).trans
      (MemLp.coeFn_toLp _).symm)

theorem zeroExtendL1Continuous_coeFn_toLp {f : X → H} (hf : MemLp f 1 (μ.restrict s)) :
    zeroExtendL1Continuous μ hs (hf.toLp f) =ᵐ[μ] s.indicator f := by
  rw [zeroExtendL1Continuous_toLp]
  exact MemLp.coeFn_toLp _

end Linear

section Hilbert

variable [InnerProductSpace ℝ H] [CompleteSpace H] [IsFiniteMeasure (μ.restrict s)]

theorem exists_bounded_finite_restricted_L1_field
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    ∃ ν : X → H, StronglyMeasurable ν ∧ (∀ x, ‖ν x‖ ≤ 1) ∧
      ∀ (f : X → H) (hf : MemLp f 2 (μ.restrict s)),
        T (zeroExtendL1Continuous μ hs
          ((hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f)) =
          ∫ x in s, inner ℝ (f x) (ν x) ∂μ := by
  classical
  let Ts := T.comp (zeroExtendL1Continuous μ hs)
  have hTs : ‖Ts‖ ≤ 1 := by
    calc
      ‖Ts‖ ≤ ‖T‖ * ‖zeroExtendL1Continuous μ hs (H := H)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hT (zeroExtendL1Continuous_norm_le μ hs)
        (norm_nonneg (zeroExtendL1Continuous μ hs (H := H))) zero_le_one
      _ = 1 := one_mul 1
  let v := finiteL1DualField (μ.restrict s) Ts
  have hv : StronglyMeasurable (v : X → H) := Lp.stronglyMeasurable v
  have hvle : ∀ᵐ x ∂μ.restrict s, ‖v x‖ ≤ 1 :=
    finiteL1DualField_norm_le_one (μ.restrict s) Ts hTs
  let A : Set X := {x | ‖v x‖ ≤ 1}
  let ν : X → H := A.piecewise v (fun _ => 0)
  have hA : MeasurableSet A := measurableSet_le hv.norm.measurable measurable_const
  have hν : StronglyMeasurable ν := hv.piecewise hA stronglyMeasurable_const
  have hνle (x : X) : ‖ν x‖ ≤ 1 := by
    by_cases hx : x ∈ A
    · change ‖v x‖ ≤ 1 at hx
      simpa only [ν, piecewise_eq_of_mem A _ _ hx] using hx
    · simp [ν, hx]
  have heq : ν =ᵐ[μ.restrict s] v := by
    filter_upwards [hvle] with x hx
    exact piecewise_eq_of_mem A _ _ hx
  refine ⟨ν, hν, hνle, ?_⟩
  intro f hf
  change Ts _ = _
  rw [finiteL1DualField_represents (μ.restrict s) Ts hf]
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]

noncomputable def boundedFiniteRestrictedL1Field
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) : X → H :=
  (exists_bounded_finite_restricted_L1_field μ hs T hT).choose

theorem boundedFiniteRestrictedL1Field_spec
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    StronglyMeasurable (boundedFiniteRestrictedL1Field μ hs T hT) ∧
      (∀ x, ‖boundedFiniteRestrictedL1Field μ hs T hT x‖ ≤ 1) ∧
      ∀ (f : X → H) (hf : MemLp f 2 (μ.restrict s)),
        T (zeroExtendL1Continuous μ hs
          ((hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f)) =
          ∫ x in s, inner ℝ (f x) (boundedFiniteRestrictedL1Field μ hs T hT x) ∂μ :=
  (exists_bounded_finite_restricted_L1_field μ hs T hT).choose_spec

theorem boundedFiniteRestrictedL1Field_ae_eq_inter
    {t : Set X} (ht : MeasurableSet t) [IsFiniteMeasure (μ.restrict t)]
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    boundedFiniteRestrictedL1Field μ hs T hT =ᵐ[μ.restrict (s ∩ t)]
      boundedFiniteRestrictedL1Field μ ht T hT := by
  classical
  let v := boundedFiniteRestrictedL1Field μ hs T hT
  let w := boundedFiniteRestrictedL1Field μ ht T hT
  obtain ⟨hv, hvle, hvrep⟩ := boundedFiniteRestrictedL1Field_spec μ hs T hT
  obtain ⟨hw, hwle, hwrep⟩ := boundedFiniteRestrictedL1Field_spec μ ht T hT
  let d : X → H := fun x => v x - w x
  let f : X → H := (s ∩ t).indicator d
  have hd : StronglyMeasurable d := hv.sub hw
  have hdle (x : X) : ‖d x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hvle x, hwle x])
  have hf : StronglyMeasurable f := hd.indicator (hs.inter ht)
  have hfle (x : X) : ‖f x‖ ≤ 2 := by
    by_cases hx : x ∈ s ∩ t
    · simpa [f, hx] using hdle x
    · simp [f, hx]
  have hfs : MemLp f 2 (μ.restrict s) :=
    MemLp.of_bound hf.aestronglyMeasurable 2 (Eventually.of_forall hfle)
  have hft : MemLp f 2 (μ.restrict t) :=
    MemLp.of_bound hf.aestronglyMeasurable 2 (Eventually.of_forall hfle)
  have hF : zeroExtendL1Continuous μ hs
      ((hfs.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f) =
      zeroExtendL1Continuous μ ht
      ((hft.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f) := by
    apply Lp.ext
    refine (zeroExtendL1Continuous_coeFn_toLp μ hs _).trans ?_
    refine EventuallyEq.trans ?_ (zeroExtendL1Continuous_coeFn_toLp μ ht _).symm
    exact Eventually.of_forall fun x => by
      by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [f, hxs, hxt]
  have heq : (∫ x in s ∩ t, inner ℝ (d x) (v x) ∂μ) =
      ∫ x in s ∩ t, inner ℝ (d x) (w x) ∂μ := by
    have hvtest := hvrep f hfs
    have hwtest := hwrep f hft
    have hiv : (fun x => inner ℝ (f x) (v x)) =
        (s ∩ t).indicator (fun x => inner ℝ (d x) (v x)) := by
      funext x
      by_cases hx : x ∈ s ∩ t <;> simp [f, hx]
    have hiw : (fun x => inner ℝ (f x) (w x)) =
        (s ∩ t).indicator (fun x => inner ℝ (d x) (w x)) := by
      funext x
      by_cases hx : x ∈ s ∩ t <;> simp [f, hx]
    change _ = ∫ x in s, inner ℝ (f x) (v x) ∂μ at hvtest
    change _ = ∫ x in t, inner ℝ (f x) (w x) ∂μ at hwtest
    rw [hiv, setIntegral_indicator (hs.inter ht)] at hvtest
    rw [hiw, setIntegral_indicator (hs.inter ht)] at hwtest
    rw [← inter_assoc, inter_self] at hvtest
    rw [inter_left_comm, inter_self] at hwtest
    exact hvtest.symm.trans ((congrArg T hF).trans hwtest)
  have hμs : μ s < ∞ := lt_top_iff_ne_top.mpr (isFiniteMeasure_restrict.mp inferInstance)
  let _ : IsFiniteMeasure (μ.restrict (s ∩ t)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_left).trans_lt hμs).ne
  have hdmem : MemLp d 2 (μ.restrict (s ∩ t)) :=
    MemLp.of_bound hd.aestronglyMeasurable 2 (Eventually.of_forall hdle)
  have hivint : Integrable (fun x => inner ℝ (d x) (v x)) (μ.restrict (s ∩ t)) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hd.inner hv).aestronglyMeasurable 2
    exact Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hvle x)).trans (hdle x))
  have hiwint : Integrable (fun x => inner ℝ (d x) (w x)) (μ.restrict (s ∩ t)) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hd.inner hw).aestronglyMeasurable 2
    exact Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hwle x)).trans (hdle x))
  have hzero : (∫ x in s ∩ t, ‖d x‖ ^ 2 ∂μ) = 0 := by
    calc
      (∫ x in s ∩ t, ‖d x‖ ^ 2 ∂μ) =
          ∫ x in s ∩ t, inner ℝ (d x) (v x) - inner ℝ (d x) (w x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change ‖d x‖ ^ 2 = inner ℝ (d x) (v x) - inner ℝ (d x) (w x)
          rw [← inner_sub_right]
          exact (real_inner_self_eq_norm_sq (d x)).symm
      _ = (∫ x in s ∩ t, inner ℝ (d x) (v x) ∂μ) -
          ∫ x in s ∩ t, inner ℝ (d x) (w x) ∂μ := integral_sub hivint hiwint
      _ = 0 := sub_eq_zero.mpr heq
  have hsq : (fun x => ‖d x‖ ^ 2) =ᵐ[μ.restrict (s ∩ t)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖d x‖)
      ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hdmem)).mp hzero
  filter_upwards [hsq] with x hx
  change ‖d x‖ ^ 2 = 0 at hx
  have hx0 : d x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (d x)])
  exact sub_eq_zero.mp hx0

end Hilbert

end MeasureTheory

end

section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace MeasureTheory

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.Regular]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def compactL1DualField (C : Set X) (hC : IsCompact C)
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) : X → H := by
  let _ : Fact (μ C < ∞) := ⟨hC.measure_lt_top⟩
  exact boundedFiniteRestrictedL1Field μ hC.measurableSet T hT

omit [LocallyCompactSpace X] in
theorem compactL1DualField_stronglyMeasurable (C : Set X) (hC : IsCompact C)
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    StronglyMeasurable (compactL1DualField μ C hC T hT) := by
  let _ : Fact (μ C < ∞) := ⟨hC.measure_lt_top⟩
  exact (boundedFiniteRestrictedL1Field_spec μ hC.measurableSet T hT).1

omit [LocallyCompactSpace X] in
theorem compactL1DualField_norm_le_one (C : Set X) (hC : IsCompact C)
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) (x : X) :
    ‖compactL1DualField μ C hC T hT x‖ ≤ 1 := by
  let _ : Fact (μ C < ∞) := ⟨hC.measure_lt_top⟩
  exact (boundedFiniteRestrictedL1Field_spec μ hC.measurableSet T hT).2.1 x

omit [LocallyCompactSpace X] in
theorem compactL1DualField_ae_eq_inter (C : Set X) (hC : IsCompact C)
    (D : Set X) (hD : IsCompact D) (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    compactL1DualField μ C hC T hT =ᵐ[μ.restrict (C ∩ D)]
      compactL1DualField μ D hD T hT := by
  let _ : Fact (μ C < ∞) := ⟨hC.measure_lt_top⟩
  let _ : Fact (μ D < ∞) := ⟨hD.measure_lt_top⟩
  exact boundedFiniteRestrictedL1Field_ae_eq_inter μ hC.measurableSet hD.measurableSet T hT

theorem exists_radon_local_L1_dual_field [MeasurableSpace H] [BorelSpace H]
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    ∃ ν : X → H, @Measurable X H μ.toOuterMeasure.caratheodory _ ν ∧
      (∀ x, ‖ν x‖ ≤ 1) ∧
      ∀ (C : Set X) (hC : IsCompact C),
        ν =ᵐ[μ.restrict C] compactL1DualField μ C hC T hT := by
  obtain ⟨ι, K, hK, hdisj, hcount, hcover⟩ :=
    exists_compact_support_local_decomposition μ
  let f : ι → X → H := fun i => compactL1DualField μ (K i) (hK i).1 T hT
  have hf (i : ι) : Measurable (f i) :=
    (compactL1DualField_stronglyMeasurable μ (K i) (hK i).1 T hT).measurable
  obtain ⟨ν, hν, hνK, hvalues⟩ := exists_measurable_gluing_on_compact_supports μ K
    (fun i => (hK i).1) hdisj f hf 0
  refine ⟨ν, hν, ?_, ?_⟩
  · intro x
    rcases hvalues x with hx | ⟨i, _, hx⟩
    · simp [hx]
    · rw [hx]
      exact compactL1DualField_norm_le_one μ (K i) (hK i).1 T hT x
  · intro C hC
    let J : Set ι := {i | ((μ.restrict (K i)).support ∩ C).Nonempty}
    have hJ : J.Countable := hcount C hC
    have hae : ∀ᵐ x ∂μ, ∀ i ∈ J,
        x ∈ K i → x ∈ C → ν x = compactL1DualField μ C hC T hT x := by
      apply (ae_ball_iff hJ).mpr
      intro i _
      have hi := compactL1DualField_ae_eq_inter μ (K i) (hK i).1 C hC T hT
      filter_upwards [(ae_restrict_iff' (hK i).1.measurableSet).mp (hνK i),
        (ae_restrict_iff' ((hK i).1.measurableSet.inter hC.measurableSet)).mp hi]
        with x hx hxi hxK hxC
      exact (hx hxK).trans (hxi ⟨hxK, hxC⟩)
    apply (ae_restrict_iff' hC.measurableSet).mpr
    filter_upwards [ae_subset.mpr (hcover C hC), hae] with x hx hxi hxC
    obtain ⟨i, hxS⟩ := mem_iUnion.mp (hx hxC)
    exact hxi i ⟨x, hxS, hxC⟩
      (support_restrict_subset_of_isCompact μ (hK i).1 hxS) hxC

end MeasureTheory

end
