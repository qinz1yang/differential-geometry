/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.Measure
public import DifferentialGeometry.Analysis.GeometricMeasure.Covering.SymmetricVitali

@[expose] public section

open Filter Metric Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

open DifferentialGeometry.Analysis.GeometricMeasure.Covering

universe u v

variable {X : Type u} [PseudoMetricSpace X]

noncomputable def dimensionalDensityQuotient
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (A ∩ closedBall x r) / (realUnitBallVolume n hn * ENNReal.ofReal r ^ n)

noncomputable def dimensionalUpperDensity
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) : ℝ≥0∞ :=
  limsup (dimensionalDensityQuotient μ n hn A x) (𝓝[>] (0 : ℝ))

noncomputable def dimensionalLowerDensity
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) : ℝ≥0∞ :=
  liminf (dimensionalDensityQuotient μ n hn A x) (𝓝[>] (0 : ℝ))

def HasDimensionalDensityAt
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) (d : ℝ≥0∞) : Prop :=
  Tendsto (dimensionalDensityQuotient μ n hn A x) (𝓝[>] (0 : ℝ)) (𝓝 d)

theorem dimensionalDensityQuotient_restrict
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) :
    dimensionalDensityQuotient (OuterMeasure.restrict A μ) n hn univ x =
      dimensionalDensityQuotient μ n hn A x := by
  funext r
  simp [dimensionalDensityQuotient, OuterMeasure.restrict_apply, inter_comm]

theorem dimensionalUpperDensity_restrict
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) :
    dimensionalUpperDensity (OuterMeasure.restrict A μ) n hn univ x =
      dimensionalUpperDensity μ n hn A x := by
  rw [dimensionalUpperDensity, dimensionalDensityQuotient_restrict, dimensionalUpperDensity]

theorem dimensionalLowerDensity_restrict
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) :
    dimensionalLowerDensity (OuterMeasure.restrict A μ) n hn univ x =
      dimensionalLowerDensity μ n hn A x := by
  rw [dimensionalLowerDensity, dimensionalDensityQuotient_restrict, dimensionalLowerDensity]

theorem dimensionalLowerDensity_le_upper
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) :
    dimensionalLowerDensity μ n hn A x ≤ dimensionalUpperDensity μ n hn A x :=
  liminf_le_limsup

theorem hasDimensionalDensityAt_iff
    (μ : OuterMeasure X) (n : ℝ) (hn : 0 ≤ n) (A : Set X) (x : X) (d : ℝ≥0∞) :
    HasDimensionalDensityAt μ n hn A x d ↔
      dimensionalLowerDensity μ n hn A x = d ∧ dimensionalUpperDensity μ n hn A x = d := by
  constructor
  · intro h
    exact ⟨h.liminf_eq, h.limsup_eq⟩
  · rintro ⟨hi, hs⟩
    exact tendsto_of_liminf_eq_limsup hi hs

def zeroBallRegion (μ : OuterMeasure X) : Set X :=
  {x | ∃ r > 0, μ (closedBall x r) = 0}

theorem isOpen_zeroBallRegion (μ : OuterMeasure X) :
    IsOpen (zeroBallRegion μ) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, hr, hμr⟩ := hx
  refine ⟨r / 2, half_pos hr, fun y hy => ⟨r / 2, half_pos hr, ?_⟩⟩
  apply measure_mono_null (t := closedBall x r) ?_ hμr
  intro z hz
  have hzy := mem_closedBall.mp hz
  have hyx := mem_ball.mp hy
  have htri := dist_triangle z y x
  rw [mem_closedBall]
  linarith

theorem eventually_closedBall_measure_zero_of_mem_zeroBallRegion
    {μ : OuterMeasure X} {x : X} (hx : x ∈ zeroBallRegion μ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) = 0 := by
  obtain ⟨R, hR, hμR⟩ := hx
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hR)] with r hr
  exact measure_mono_null (closedBall_subset_closedBall hr.le) hμR

noncomputable def outerRelativeDensityQuotient
    (μ ν : OuterMeasure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (closedBall x r) / ν (closedBall x r)

noncomputable def outerRelativeUpperDensity
    (μ ν : OuterMeasure X) (x : X) : ℝ≥0∞ :=
  limsup (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

noncomputable def outerRelativeLowerDensity
    (μ ν : OuterMeasure X) (x : X) : ℝ≥0∞ :=
  liminf (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

theorem tendsto_outerRelativeDensityQuotient_zero
    (μ ν : OuterMeasure X) {x : X} (hx : x ∈ zeroBallRegion μ) :
    Tendsto (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_closedBall_measure_zero_of_mem_zeroBallRegion hx] with r hr
  simp [outerRelativeDensityQuotient, hr]

theorem tendsto_outerRelativeDensityQuotient_top
    (μ ν : OuterMeasure X) {x : X}
    (hxν : x ∈ zeroBallRegion ν) (hxμ : x ∉ zeroBallRegion μ) :
    Tendsto (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) (𝓝 ∞) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_closedBall_measure_zero_of_mem_zeroBallRegion hxν,
    self_mem_nhdsWithin] with r hr hrpos
  have hμ : μ (closedBall x r) ≠ 0 := fun h => hxμ ⟨r, hrpos, h⟩
  simp [outerRelativeDensityQuotient, hr, ENNReal.div_zero, hμ]

open Classical in
theorem outerRelativeUpperDensity_eq_piecewise
    (μ ν : OuterMeasure X) (x : X) :
    outerRelativeUpperDensity μ ν x =
      if x ∈ zeroBallRegion μ then 0 else
      if x ∈ zeroBallRegion ν then ∞ else
      limsup (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) := by
  split_ifs with hμ hν
  · exact (tendsto_outerRelativeDensityQuotient_zero μ ν hμ).limsup_eq
  · exact (tendsto_outerRelativeDensityQuotient_top μ ν hν hμ).limsup_eq
  · rfl

open Classical in
theorem outerRelativeLowerDensity_eq_piecewise
    (μ ν : OuterMeasure X) (x : X) :
    outerRelativeLowerDensity μ ν x =
      if x ∈ zeroBallRegion μ then 0 else
      if x ∈ zeroBallRegion ν then ∞ else
      liminf (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) := by
  split_ifs with hμ hν
  · exact (tendsto_outerRelativeDensityQuotient_zero μ ν hμ).liminf_eq
  · exact (tendsto_outerRelativeDensityQuotient_top μ ν hν hμ).liminf_eq
  · rfl

section Measurable

variable [MeasurableSpace X]

theorem upperSemicontinuous_measure_closedBall [OpensMeasurableSpace X]
    (μ : Measure X)
    (hfinite : ∀ x r, μ (closedBall x r) ≠ ∞) (r : ℝ) :
    UpperSemicontinuous (fun x => μ (closedBall x r)) := by
  intro x a ha
  have ht := tendsto_measure_biInter_gt
    (μ := μ) (a := r) (s := closedBall x)
    (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
    (fun _ _ _ hij => closedBall_subset_closedBall hij)
    ⟨r + 1, by linarith, hfinite x (r + 1)⟩
  rw [biInter_gt_closedBall] at ht
  obtain ⟨R, hRa, hrR⟩ :=
    ((ht.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hrR)] with y hy
  apply lt_of_le_of_lt (measure_mono ?_) hRa
  intro z hz
  have hzy := mem_closedBall.mp hz
  have hyx := mem_ball.mp hy
  have htri := dist_triangle z y x
  rw [mem_closedBall]
  linarith

theorem lowerSemicontinuous_measure_ball
    (μ : Measure X) (r : ℝ) :
    LowerSemicontinuous (fun x => μ (ball x r)) := by
  intro x a ha
  have hm : Monotone (fun s : Set.Iio r => ball x (s : ℝ)) :=
    fun _ _ h => ball_subset_ball h
  have hu : (⋃ s : Set.Iio r, ball x (s : ℝ)) = ball x r := by
    simpa only [iUnion_subtype, mem_Iio] using biUnion_lt_ball x r
  have heq := hm.measure_iUnion (μ := μ)
  rw [hu] at heq
  change a < μ (ball x r) at ha
  rw [heq] at ha
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp ha
  filter_upwards [ball_mem_nhds x (sub_pos.mpr s.property)] with y hy
  apply lt_of_lt_of_le hs (measure_mono ?_)
  intro z hz
  have hzx := mem_ball.mp hz
  have hyx := mem_ball.mp hy
  have htri := dist_triangle z x y
  rw [dist_comm x y] at htri
  rw [mem_ball]
  linarith

end Measurable

theorem upperSemicontinuous_outerMeasure_inter_closedBall
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (hfinite : ∀ x r, μ (closedBall x r) ≠ ∞) (A : Set X) (r : ℝ) :
    UpperSemicontinuous (fun x => μ (A ∩ closedBall x r)) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let ν := OuterMeasure.restrict A μ
  have hν : borel X ≤ ν.caratheodory := fun S hS =>
    OuterMeasure.isCaratheodory_restrict (hμ S hS)
  have happly : ∀ x r, ν.toMeasure hν (closedBall x r) = μ (A ∩ closedBall x r) := by
    intro x r
    rw [toMeasure_apply ν hν measurableSet_closedBall]
    simp only [ν, OuterMeasure.restrict_apply, inter_comm]
  have hf : ∀ x r, ν.toMeasure hν (closedBall x r) ≠ ∞ := by
    intro x r
    rw [happly]
    exact ne_top_of_le_ne_top (hfinite x r) (μ.mono inter_subset_right)
  simpa only [happly] using upperSemicontinuous_measure_closedBall (ν.toMeasure hν) hf r

theorem lowerSemicontinuous_outerMeasure_inter_ball
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (A : Set X) (r : ℝ) :
    LowerSemicontinuous (fun x => μ (A ∩ ball x r)) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let ν := OuterMeasure.restrict A μ
  have hν : borel X ≤ ν.caratheodory := fun S hS =>
    OuterMeasure.isCaratheodory_restrict (hμ S hS)
  have happly : ∀ x, ν.toMeasure hν (ball x r) = μ (A ∩ ball x r) := by
    intro x
    rw [toMeasure_apply ν hν measurableSet_ball]
    simp only [ν, OuterMeasure.restrict_apply, inter_comm]
  simpa only [happly] using lowerSemicontinuous_measure_ball (ν.toMeasure hν) r

theorem tendsto_outerMeasure_inter_closedBall_right
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (hfinite : ∀ x r, μ (closedBall x r) ≠ ∞) (A : Set X) (x : X) (r : ℝ) :
    Tendsto (fun s => μ (A ∩ closedBall x s)) (𝓝[>] r)
      (𝓝 (μ (A ∩ closedBall x r))) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let ν := OuterMeasure.restrict A μ
  have hν : borel X ≤ ν.caratheodory := fun S hS =>
    OuterMeasure.isCaratheodory_restrict (hμ S hS)
  have happly : ∀ s, ν.toMeasure hν (closedBall x s) = μ (A ∩ closedBall x s) := by
    intro s
    rw [toMeasure_apply ν hν measurableSet_closedBall]
    simp only [ν, OuterMeasure.restrict_apply, inter_comm]
  have hf : ν.toMeasure hν (closedBall x (r + 1)) ≠ ∞ := by
    rw [happly]
    exact ne_top_of_le_ne_top (hfinite x (r + 1)) (μ.mono inter_subset_right)
  simpa only [biInter_gt_closedBall, Function.comp_def, happly] using
    (tendsto_measure_biInter_gt (μ := ν.toMeasure hν)
      (a := r) (s := closedBall x)
      (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
      (fun _ _ _ hij => closedBall_subset_closedBall hij)
      ⟨r + 1, by linarith, hf⟩)

theorem tendsto_dimensionalDensityQuotient_right
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (hfinite : ∀ x r, μ (closedBall x r) ≠ ∞)
    {n : ℝ} (hn : 0 ≤ n) (A : Set X) (x : X) {r : ℝ} (hr : 0 < r) :
    Tendsto (dimensionalDensityQuotient μ n hn A x) (𝓝[>] r)
      (𝓝 (dimensionalDensityQuotient μ n hn A x r)) := by
  have hp0 : ENNReal.ofReal r ^ n ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
  have hden : Tendsto (fun s : ℝ => realUnitBallVolume n hn * ENNReal.ofReal s ^ n)
      (𝓝 r) (𝓝 (realUnitBallVolume n hn * ENNReal.ofReal r ^ n)) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).tendsto r) (Or.inl hp0)
  have hden0 : realUnitBallVolume n hn * ENNReal.ofReal r ^ n ≠ 0 :=
    mul_ne_zero (realUnitBallVolume_pos hn).ne' hp0
  exact ENNReal.Tendsto.div
    (tendsto_outerMeasure_inter_closedBall_right μ hμ hfinite A x r)
    (Or.inr hden0) (hden.mono_left nhdsWithin_le_nhds)
    (Or.inr (ne_top_of_le_ne_top (hfinite x r) (μ.mono inter_subset_right)))

theorem nhdsGT_zero_basis_rat :
    (𝓝[>] (0 : ℝ)).HasBasis (fun q : ℚ => 0 < q)
      (fun q => Set.Ioo 0 (q : ℝ)) := by
  apply (nhdsGT_basis (0 : ℝ)).to_hasBasis
  · intro δ hδ
    obtain ⟨q, hq, hqδ⟩ := exists_pos_rat_lt hδ
    exact ⟨q, hq, Ioo_subset_Ioo_right hqδ.le⟩
  · intro q hq
    exact ⟨(q : ℝ), by exact_mod_cast hq, subset_rfl⟩

private theorem iSup_rat_Ioo_eq_of_tendsto_right
    {Y : Type*} [CompleteLinearOrder Y] [DenselyOrdered Y]
    [TopologicalSpace Y] [OrderTopology Y]
    (f : ℝ → Y) (δ : ℝ)
    (hf : ∀ r ∈ Set.Ioo 0 δ, Tendsto f (𝓝[>] r) (𝓝 (f r))) :
    (⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Set.Ioo 0 δ), f q) =
      ⨆ r : ℝ, ⨆ (_ : r ∈ Set.Ioo 0 δ), f r := by
  apply le_antisymm
  · exact iSup_le fun q => iSup_le fun hq => le_iSup₂_of_le (q : ℝ) hq le_rfl
  · refine iSup_le fun r => iSup_le fun hr => le_of_forall_lt fun a ha => ?_
    obtain ⟨R, hrR, hR⟩ :=
      (nhdsGT_basis r).mem_iff.mp ((hf r hr).eventually (lt_mem_nhds ha))
    obtain ⟨q, hrq, hq⟩ := exists_rat_btwn (lt_min hrR hr.2)
    have hqδ : (q : ℝ) ∈ Set.Ioo 0 δ :=
      ⟨hr.1.trans hrq, hq.trans_le (min_le_right _ _)⟩
    calc
      a < f (q : ℝ) := hR ⟨hrq, hq.trans_le (min_le_left _ _)⟩
      _ ≤ ⨆ s : ℚ, ⨆ (_ : (s : ℝ) ∈ Set.Ioo 0 δ), f s :=
        le_iSup₂_of_le q hqδ le_rfl

theorem upperSemicontinuous_dimensionalDensityQuotient
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (hfinite : ∀ x r, μ (closedBall x r) ≠ ∞)
    {n : ℝ} (hn : 0 ≤ n) (A : Set X) {r : ℝ} (hr : 0 < r) :
    UpperSemicontinuous (fun x => dimensionalDensityQuotient μ n hn A x r) := by
  have hden0 : realUnitBallVolume n hn * ENNReal.ofReal r ^ n ≠ 0 :=
    mul_ne_zero (realUnitBallVolume_pos hn).ne'
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
  exact (ENNReal.continuous_div_const _ hden0).comp_upperSemicontinuous
    (upperSemicontinuous_outerMeasure_inter_closedBall μ hμ hfinite A r)
    (fun _ _ h => ENNReal.div_le_div_right h _)

theorem measurable_dimensionalLowerDensity [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (hfinite : ∀ x r, μ (closedBall x r) ≠ ∞)
    {n : ℝ} (hn : 0 ≤ n) (A : Set X) :
    Measurable (dimensionalLowerDensity μ n hn A) := by
  unfold dimensionalLowerDensity
  simp_rw [nhdsGT_zero_basis_rat.liminf_eq_iSup_iInf]
  apply Measurable.iSup fun q => Measurable.iSup fun _ => ?_
  exact (upperSemicontinuous_biInf fun r hr =>
    upperSemicontinuous_dimensionalDensityQuotient μ hμ hfinite hn A hr.1).measurable

theorem measurable_dimensionalUpperDensity [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (hfinite : ∀ x r, μ (closedBall x r) ≠ ∞)
    {n : ℝ} (hn : 0 ≤ n) (A : Set X) :
    Measurable (dimensionalUpperDensity μ n hn A) := by
  unfold dimensionalUpperDensity
  simp_rw [nhdsGT_zero_basis_rat.limsup_eq_iInf_iSup]
  apply Measurable.iInf fun q => Measurable.iInf fun _ => ?_
  have heq : (fun x => ⨆ r : ℝ, ⨆ (_ : r ∈ Set.Ioo 0 (q : ℝ)),
      dimensionalDensityQuotient μ n hn A x r) =
      (fun x => ⨆ s : ℚ, ⨆ (_ : (s : ℝ) ∈ Set.Ioo 0 (q : ℝ)),
        dimensionalDensityQuotient μ n hn A x s) := by
    funext x
    exact (iSup_rat_Ioo_eq_of_tendsto_right _ _ fun r hr =>
      tendsto_dimensionalDensityQuotient_right μ hμ hfinite hn A x hr.1).symm
  rw [heq]
  exact Measurable.iSup fun s => Measurable.iSup fun hs =>
    (upperSemicontinuous_dimensionalDensityQuotient μ hμ hfinite hn A hs.1).measurable

theorem borelMeasurable_dimensionalDensities
    (μ : OuterMeasure X) (hμ : borel X ≤ μ.caratheodory)
    (hfinite : ∀ x r, 0 < r → μ (closedBall x r) ≠ ∞)
    {n : ℝ} (hn : 0 ≤ n) (A : Set X) :
    @Measurable X ℝ≥0∞ (borel X) _ (dimensionalLowerDensity μ n hn A) ∧
      @Measurable X ℝ≥0∞ (borel X) _ (dimensionalUpperDensity μ n hn A) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hf : ∀ x r, μ (closedBall x r) ≠ ∞ := by
    intro x r
    exact ne_top_of_le_ne_top
      (hfinite x (max r 1) (zero_lt_one.trans_le (le_max_right _ _)))
      (μ.mono (closedBall_subset_closedBall (le_max_left _ _)))
  exact ⟨measurable_dimensionalLowerDensity μ hμ hf hn A,
    measurable_dimensionalUpperDensity μ hμ hf hn A⟩

theorem zeroBallRegion_toOuterMeasure_eq_compl_support
    [MeasurableSpace X] (μ : Measure X) :
    zeroBallRegion μ.toOuterMeasure = μ.supportᶜ := by
  ext x
  exact (Metric.nhds_basis_closedBall.notMem_measureSupport (μ := μ)).symm

theorem measure_zeroBallRegion_eq_zero [MeasurableSpace X] [SecondCountableTopology X]
    (μ : Measure X) : μ (zeroBallRegion μ.toOuterMeasure) = 0 := by
  rw [zeroBallRegion_toOuterMeasure_eq_compl_support]
  exact μ.measure_compl_support

theorem outerMeasure_zeroBallRegion_eq_zero [TopologicalSpace.SeparableSpace X]
    (μ : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ) :
    μ (zeroBallRegion μ) = 0 := by
  let _ : MeasurableSpace X := borel X
  simpa only [hμ.toOuterMeasure_toBorelMeasure, hμ.toBorelMeasure_apply_all] using
    measure_zeroBallRegion_eq_zero hμ.toBorelMeasure

private theorem nullMeasurableSet_of_isCaratheodory_of_ne_top
    {Y : Type u} [MeasurableSpace Y]
    (μ : Measure Y) {A : Set Y}
    (hA : μ.toOuterMeasure.IsCaratheodory A) (hAfin : μ A ≠ ∞) :
    NullMeasurableSet A μ := by
  let T := toMeasurable μ A
  have hAT : A ⊆ T := subset_toMeasurable μ A
  have hT : MeasurableSet T := measurableSet_toMeasurable μ A
  have hTm : μ T = μ A := measure_toMeasurable A
  have hsplit : μ T = μ A + μ (T \ A) := by
    have h := hA T
    change μ T = μ (T ∩ A) + μ (T \ A) at h
    simpa only [inter_eq_right.mpr hAT] using h
  have hz : μ (T \ A) = 0 := by
    apply (ENNReal.add_left_inj hAfin).mp
    simpa only [zero_add, add_comm] using hsplit.symm.trans hTm
  exact hT.nullMeasurableSet.congr
    ((ae_le_set.mpr hz).antisymm hAT.eventuallySubset)

private theorem nullMeasurableSet_of_isCaratheodory
    {Y : Type u} [MeasurableSpace Y]
    (μ : Measure Y) [SigmaFinite μ] {A : Set Y}
    (hA : μ.toOuterMeasure.IsCaratheodory A) :
    NullMeasurableSet A μ := by
  have hAn : ∀ n : ℕ, NullMeasurableSet (A ∩ spanningSets μ n) μ := by
    intro n
    apply nullMeasurableSet_of_isCaratheodory_of_ne_top μ
    · exact μ.toOuterMeasure.isCaratheodory_inter hA
        (le_toOuterMeasure_caratheodory μ _ (measurableSet_spanningSets μ n))
    · exact ((measure_mono inter_subset_right).trans_lt
        (measure_spanningSets_lt_top μ n)).ne
  simpa only [← inter_iUnion, iUnion_spanningSets, inter_univ] using
    NullMeasurableSet.iUnion hAn

private theorem ae_tendsto_measure_inter_div_of_nullMeasurableSet
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [HasBesicovitchCovering E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {A : Set E} (hA : NullMeasurableSet A μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => μ (A ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (A.indicator 1 x)) := by
  let B := toMeasurable μ A
  have hBA : B =ᵐ[μ] A := hA.toMeasurable_ae_eq
  filter_upwards
    [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ
      (measurableSet_toMeasurable μ A), hBA] with x hx hxBA
  have heq : ∀ r, μ (B ∩ closedBall x r) = μ (A ∩ closedBall x r) :=
    fun r => measure_congr (hBA.inter EventuallyEq.rfl)
  change Tendsto (fun r => μ (B ∩ closedBall x r) / μ (closedBall x r))
    (𝓝[>] (0 : ℝ)) (𝓝 (B.indicator 1 x)) at hx
  classical
  simpa only [← heq, Set.indicator_apply, hxBA] using hx

private theorem volume_closedBall_eq_densityNormalization
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (closedBall x r) =
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    have hball : closedBall x r = ({x} : Set (EuclideanSpace ℝ (Fin 0))) := by
      ext y
      simp [Subsingleton.elim y x, hr.le]
    rw [← normalizedHausdorffMeasure_euclidean 0, hball,
      normalizedHausdorffMeasure_zero_singleton]
    simp
  · let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    have hpi : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      ring
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, hpi,
      realUnitBallVolume_eq, ENNReal.rpow_natCast, mul_comm]

theorem ae_hasDimensionalDensityAt_volume
    (n : ℕ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure.IsCaratheodory A) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      HasDimensionalDensityAt volume.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) A x
        (A.indicator 1 x) := by
  have hAnull := nullMeasurableSet_of_isCaratheodory volume hA
  filter_upwards [ae_tendsto_measure_inter_div_of_nullMeasurableSet
    volume hAnull] with x hx
  apply hx.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [dimensionalDensityQuotient, Measure.toOuterMeasure_apply,
    volume_closedBall_eq_densityNormalization n x hr]

theorem ae_dimensionalDensities_volume
    (n : ℕ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure.IsCaratheodory A) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      dimensionalLowerDensity volume.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) A x =
          A.indicator 1 x ∧
      dimensionalUpperDensity volume.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) A x =
          A.indicator 1 x := by
  filter_upwards [ae_hasDimensionalDensityAt_volume n hA] with x hx
  exact (hasDimensionalDensityAt_iff _ _ _ _ _ _).mp hx

theorem outerRelativeUpperDensity_volume_eq_dimensional
    (n : ℕ) (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    outerRelativeUpperDensity μ volume.toOuterMeasure x =
      dimensionalUpperDensity μ (n : ℝ) (Nat.cast_nonneg n) univ x := by
  apply Filter.limsup_congr
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [outerRelativeDensityQuotient, dimensionalDensityQuotient,
    Measure.toOuterMeasure_apply, univ_inter,
    volume_closedBall_eq_densityNormalization n x hr]

theorem outerRelativeLowerDensity_volume_eq_dimensional
    (n : ℕ) (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    outerRelativeLowerDensity μ volume.toOuterMeasure x =
      dimensionalLowerDensity μ (n : ℝ) (Nat.cast_nonneg n) univ x := by
  apply Filter.liminf_congr
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [outerRelativeDensityQuotient, dimensionalDensityQuotient,
    Measure.toOuterMeasure_apply, univ_inter,
    volume_closedBall_eq_densityNormalization n x hr]

private theorem hasSymmetricVitaliProperty_of_hasBesicovitchCovering
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [HasBesicovitchCovering E]
    (μ : Measure E) [SFinite μ] :
    HasSymmetricVitaliProperty μ.toOuterMeasure := by
  intro A _ B _ hfine
  have hf : ∀ x ∈ A, ∀ ε > 0,
      ({r : ℝ | (x, r) ∈ B} ∩ Set.Ioo 0 ε).Nonempty := by
    intro x hx ε hε
    obtain ⟨r, hr, hB⟩ := hfine x hx ε hε
    exact ⟨r, hB, hr⟩
  obtain ⟨D, hcount, _, hB, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae_aux μ
      (fun x => {r : ℝ | (x, r) ∈ B}) A hf
  refine ⟨D, ?_, hcount, hdisj, hnull⟩
  intro p hp
  exact hB p hp

theorem hasSymmetricVitaliProperty_euclidean
    (n : ℕ) (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : OuterMeasure.IsBorelRegular μ)
    (hcompact : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → μ K < ∞) :
    HasSymmetricVitaliProperty μ := by
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  let _ : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  let ν := hμ.toBorelMeasure
  let _ : IsFiniteMeasureOnCompacts ν := ⟨fun {K} hK => by
    rw [hμ.toBorelMeasure_apply_all]
    exact hcompact K hK⟩
  simpa only [ν, hμ.toOuterMeasure_toBorelMeasure] using
    hasSymmetricVitaliProperty_of_hasBesicovitchCovering ν

noncomputable def relativeDensityQuotient [MeasurableSpace X]
    (μ ν : Measure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (closedBall x r) / ν (closedBall x r)

noncomputable def relativeUpperDensity [MeasurableSpace X]
    (μ ν : Measure X) (x : X) : ℝ≥0∞ :=
  limsup (relativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

noncomputable def relativeLowerDensity [MeasurableSpace X]
    (μ ν : Measure X) (x : X) : ℝ≥0∞ :=
  liminf (relativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))

def HasRelativeDensityAt [MeasurableSpace X]
    (μ ν : Measure X) (x : X) (c : ℝ≥0∞) : Prop :=
  Tendsto (relativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) (𝓝 c)

theorem relativeUpperDensity_eq_outer [MeasurableSpace X]
    (μ ν : Measure X) (x : X) :
    relativeUpperDensity μ ν x = outerRelativeUpperDensity μ.toOuterMeasure ν.toOuterMeasure x :=
  rfl

theorem relativeLowerDensity_eq_outer [MeasurableSpace X]
    (μ ν : Measure X) (x : X) :
    relativeLowerDensity μ ν x = outerRelativeLowerDensity μ.toOuterMeasure ν.toOuterMeasure x :=
  rfl

theorem hasRelativeDensityAt_iff [MeasurableSpace X]
    (μ ν : Measure X) (x : X) (c : ℝ≥0∞) :
    HasRelativeDensityAt μ ν x c ↔
      relativeLowerDensity μ ν x = c ∧ relativeUpperDensity μ ν x = c := by
  constructor
  · intro h
    exact ⟨h.liminf_eq, h.limsup_eq⟩
  · rintro ⟨hi, hs⟩
    exact tendsto_of_liminf_eq_limsup hi hs

end MeasureTheory
