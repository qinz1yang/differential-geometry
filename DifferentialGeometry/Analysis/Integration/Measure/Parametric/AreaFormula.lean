module

public import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.ImageIntegralBound
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Density
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

noncomputable section

open Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance AreaFormula.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma pou_term_map_le
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn (modelWithCornersSelf ℝ E) I 1 f U)
    (himg : MeasurableSet (f '' K)) (a : M) :
    ((Chart.chartLocalMeasure (I := I) g a).withDensity
        (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y))) (f '' K) ≤
      ∫⁻ x in K, ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(Chart.modelHaar (E := E)) := by
  classical
  let S : Set M := (chartAt H a).source
  let V : Set E := U ∩ f ⁻¹' S
  let Ka : Set E := K ∩ V
  have hVopen : IsOpen V := by
    dsimp only [V, S]
    exact hf.continuousOn.isOpen_inter_preimage hU (chartAt H a).open_source
  have hVU : V ⊆ U := by
    dsimp only [V]
    exact inter_subset_left
  have hVchart : ∀ x ∈ V, f x ∈ (chartAt H a).source := by
    intro x hx
    exact hx.2
  have hKa : MeasurableSet Ka := hK.inter hVopen.measurableSet
  let fa : E → E := V.piecewise (fun x => extChartAt I a (f x)) 0
  let fa' : E → (E →L[ℝ] E) :=
    fun x => fderiv ℝ (fun z => extChartAt I a (f z)) x
  let Wa : E → ℝ≥0∞ := (extChartAt I a).target.piecewise
    (fun q => ENNReal.ofReal (Chart.chartDensity g a ((extChartAt I a).symm q) *
      Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q))) 0
  have hfa : ∀ x ∈ V, fa x = extChartAt I a (f x) := by
    intro x hx
    dsimp only [fa]
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hWa : ∀ q ∈ (extChartAt I a).target,
      Wa q = ENNReal.ofReal (Chart.chartDensity g a ((extChartAt I a).symm q) *
        Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q)) := by
    intro q hq
    dsimp only [Wa]
    exact Set.piecewise_eq_of_mem _ _ _ hq
  have hcoord : ContDiffOn ℝ 1 (fun x : E => extChartAt I a (f x)) V :=
    contDiffOn_extChartAt_comp (I := I) hf hVU a hVchart
  have hfa_meas : Measurable fa := by
    refine ContinuousOn.measurable_piecewise ?_ continuous_const.continuousOn
      hVopen.measurableSet
    exact (continuousOn_extChartAt (I := I) a).comp
      ((hf.mono hVU).continuousOn) (fun x hx => by
        rw [extChartAt_source]
        exact hVchart x hx)
  have htarget_meas : MeasurableSet (extChartAt I a).target :=
    Riemannian.measurableSet_extChartAt_target (I := I) a
  have hsymm : ContinuousOn (extChartAt I a).symm (extChartAt I a).target :=
    continuousOn_extChartAt_symm (I := I) a
  have hsymm_maps : MapsTo (extChartAt I a).symm (extChartAt I a).target S := by
    intro q hq
    dsimp only [S]
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I a).map_target hq
  have hWa_meas : Measurable Wa := by
    refine ContinuousOn.measurable_piecewise ?_ continuous_const.continuousOn htarget_meas
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ ?_)
    · refine (Riemannian.chartDensity_continuousOn (I := I) g a).comp hsymm (fun q hq => ?_)
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I) a]
      exact hsymm_maps hq
    · exact (Riemannian.chartAtlasPOU I M a).contMDiff.continuous.comp_continuousOn hsymm
  have hderiv : ∀ x ∈ Ka, HasFDerivWithinAt fa (fa' x) Ka x := by
    intro x hx
    have hxV : x ∈ V := hx.2
    have hcd : ContDiffAt ℝ 1 (fun z : E => extChartAt I a (f z)) x :=
      (hcoord x hxV).contDiffAt (hVopen.mem_nhds hxV)
    have hfd : HasFDerivAt (fun z : E => extChartAt I a (f z)) (fa' x) x :=
      (hcd.differentiableAt (by norm_num)).hasFDerivAt
    have heq : fa =ᶠ[nhds x] (fun z : E => extChartAt I a (f z)) :=
      eventuallyEq_of_mem (hVopen.mem_nhds hxV) (fun z hz => hfa z hz)
    exact (hfd.congr_of_eventuallyEq heq).hasFDerivWithinAt
  have hpoU_meas : Measurable (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y)) :=
    ENNReal.measurable_ofReal.comp (Riemannian.chartAtlasPOU I M a).contMDiff.continuous.measurable
  have heq : ∀ q ∈ (extChartAt I a).target,
      ENNReal.ofReal (Chart.chartDensity g a ((extChartAt I a).symm q)) *
          (f '' K).indicator (fun y : M =>
            ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y)) ((extChartAt I a).symm q) =
        (fa '' Ka).indicator Wa q := by
    intro q hq
    by_cases hqimg : q ∈ fa '' Ka
    · have hqmem := hqimg
      obtain ⟨x, hxKa, hxq⟩ := hqimg
      have hxV : x ∈ V := hxKa.2
      have hfxS : f x ∈ S := hxV.2
      have hfax : fa x = extChartAt I a (f x) := hfa x hxV
      have hsymmq : (extChartAt I a).symm q = f x := by
        rw [← hxq, hfax]
        exact (extChartAt I a).left_inv (by rw [extChartAt_source]; exact hfxS)
      have hfximg : f x ∈ f '' K := ⟨x, hxKa.1, rfl⟩
      have hcdnn : 0 ≤ Chart.chartDensity g a (f x) := Real.sqrt_nonneg _
      rw [hsymmq, Set.indicator_of_mem hfximg, Set.indicator_of_mem hqmem,
        hWa q hq, hsymmq]
      exact (ENNReal.ofReal_mul hcdnn).symm
    · rw [Set.indicator_of_notMem hqimg]
      by_contra hne
      refine hqimg ?_
      have hind : (f '' K).indicator (fun y : M =>
          ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y)) ((extChartAt I a).symm q) ≠ 0 :=
        fun hz => hne (by rw [hz, mul_zero])
      have himgmem : (extChartAt I a).symm q ∈ f '' K := by
        by_contra hnot
        exact hind (Set.indicator_of_notMem hnot _)
      have hpou_ne : ENNReal.ofReal
          (Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q)) ≠ 0 := by
        rwa [Set.indicator_of_mem himgmem] at hind
      have hpou_pos : 0 < Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q) :=
        ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hpou_ne)
      have hsymmS : (extChartAt I a).symm q ∈ S :=
        (Riemannian.chartAtlasPOU_isSubordinate I M) a
          (subset_tsupport _ (Function.mem_support.mpr hpou_pos.ne'))
      obtain ⟨x, hxK, hfx⟩ := himgmem
      have hxV : x ∈ V := ⟨hKU hxK, by change f x ∈ S; rw [hfx]; exact hsymmS⟩
      refine ⟨x, ⟨hxK, hxV⟩, ?_⟩
      rw [hfa x hxV, hfx]
      exact (extChartAt I a).right_inv hq
  rw [withDensity_apply _ himg,
    Riemannian.chartLocalMeasure_setLintegral_indicator (I := I) g a himg hpoU_meas]
  calc
    ∫⁻ q in (extChartAt I a).target,
        ENNReal.ofReal (Chart.chartDensity g a ((extChartAt I a).symm q)) *
          (f '' K).indicator (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y))
            ((extChartAt I a).symm q) ∂(Chart.modelHaar (E := E))
        = ∫⁻ q in (extChartAt I a).target, (fa '' Ka).indicator Wa q
            ∂(Chart.modelHaar (E := E)) :=
          setLIntegral_congr_fun htarget_meas heq
    _ ≤ ∫⁻ q, (fa '' Ka).indicator Wa q ∂(Chart.modelHaar (E := E)) :=
      setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ q in fa '' Ka, Wa q ∂(Chart.modelHaar (E := E)) :=
      lintegral_indicator_le _ _
    _ ≤ ∫⁻ x in Ka, Wa (fa x) * ENNReal.ofReal |(fa' x).det|
        ∂(Chart.modelHaar (E := E)) :=
      image_lintegral_le (Chart.modelHaar (E := E)) hKa hfa_meas hderiv hWa_meas
    _ = ∫⁻ x in Ka, ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(Chart.modelHaar (E := E)) := by
      refine setLIntegral_congr_fun hKa (fun x hx => ?_)
      have hxV : x ∈ V := hx.2
      have hfxS : f x ∈ S := hxV.2
      have hfax : fa x = extChartAt I a (f x) := hfa x hxV
      have hmap : extChartAt I a (f x) ∈ (extChartAt I a).target :=
        (extChartAt I a).map_source (by rw [extChartAt_source]; exact hfxS)
      have hsymm : (extChartAt I a).symm (extChartAt I a (f x)) = f x :=
        (extChartAt I a).left_inv (by rw [extChartAt_source]; exact hfxS)
      have hWat : Wa (fa x) = ENNReal.ofReal
          (Chart.chartDensity g a (f x) * Riemannian.chartAtlasPOU I M a (f x)) := by
        rw [hfax, hWa _ hmap, hsymm]
      have hmdiff : MDifferentiableAt (modelWithCornersSelf ℝ E) I f x :=
        (((hf.mono hVU) x hxV).contMDiffAt (hVopen.mem_nhds hxV)).mdifferentiableAt
          (by norm_num)
      have hbase : f x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
        rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I) a]
        exact hfxS
      have hjac := paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt
        (I := I) g f hmdiff a hbase
      have hcdnn : 0 ≤ Chart.chartDensity g a (f x) := Real.sqrt_nonneg _
      rw [hWat, ← ENNReal.ofReal_mul (mul_nonneg hcdnn
        ((Riemannian.chartAtlasPOU I M).nonneg a (f x))),
        ← ENNReal.ofReal_mul ((Riemannian.chartAtlasPOU I M).nonneg a (f x))]
      dsimp only [fa']
      rw [hjac]
      ring_nf
    _ ≤ ∫⁻ x in K, ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(Chart.modelHaar (E := E)) :=
      lintegral_mono_set inter_subset_left

private lemma pou_term_map_eq
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn (modelWithCornersSelf ℝ E) I 1 f U)
    (hinj : Set.InjOn f K) (himg : MeasurableSet (f '' K)) (a : M) :
    ((Chart.chartLocalMeasure (I := I) g a).withDensity
        (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y))) (f '' K) =
      ∫⁻ x in K, ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(Chart.modelHaar (E := E)) := by
  classical
  let S : Set M := (chartAt H a).source
  let V : Set E := U ∩ f ⁻¹' S
  let Ka : Set E := K ∩ V
  have hVopen : IsOpen V := by
    dsimp only [V, S]
    exact hf.continuousOn.isOpen_inter_preimage hU (chartAt H a).open_source
  have hVU : V ⊆ U := by
    dsimp only [V]
    exact inter_subset_left
  have hVchart : ∀ x ∈ V, f x ∈ (chartAt H a).source := by
    intro x hx
    exact hx.2
  have hKa : MeasurableSet Ka := hK.inter hVopen.measurableSet
  let fa : E → E := V.piecewise (fun x => extChartAt I a (f x)) 0
  let fa' : E → (E →L[ℝ] E) :=
    fun x => fderiv ℝ (fun z : E => extChartAt I a (f z)) x
  let Wa : E → ℝ≥0∞ := (extChartAt I a).target.piecewise
    (fun q => ENNReal.ofReal
      (Chart.chartDensity g a ((extChartAt I a).symm q) *
        Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q))) 0
  have hfa : ∀ x ∈ V, fa x = extChartAt I a (f x) := by
    intro x hx
    dsimp only [fa]
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hWa : ∀ q ∈ (extChartAt I a).target,
      Wa q = ENNReal.ofReal
        (Chart.chartDensity g a ((extChartAt I a).symm q) *
          Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q)) := by
    intro q hq
    dsimp only [Wa]
    exact Set.piecewise_eq_of_mem _ _ _ hq
  have hcoord : ContDiffOn ℝ 1 (fun x : E => extChartAt I a (f x)) V :=
    contDiffOn_extChartAt_comp (I := I) hf hVU a hVchart
  have htarget_meas : MeasurableSet (extChartAt I a).target :=
    Riemannian.measurableSet_extChartAt_target (I := I) a
  have hderiv : ∀ x ∈ Ka, HasFDerivWithinAt fa (fa' x) Ka x := by
    intro x hx
    have hxV : x ∈ V := hx.2
    have hcd : ContDiffAt ℝ 1 (fun z : E => extChartAt I a (f z)) x :=
      (hcoord x hxV).contDiffAt (hVopen.mem_nhds hxV)
    have hfd : HasFDerivAt (fun z : E => extChartAt I a (f z))
        (fa' x) x :=
      (hcd.differentiableAt (by norm_num)).hasFDerivAt
    have heq : fa =ᶠ[nhds x] (fun z : E => extChartAt I a (f z)) :=
      eventuallyEq_of_mem (hVopen.mem_nhds hxV) (fun z hz => hfa z hz)
    exact (hfd.congr_of_eventuallyEq heq).hasFDerivWithinAt
  have hfainj : Set.InjOn fa Ka := by
    intro x hx y hy hxy
    apply hinj hx.1 hy.1
    have hfx : f x ∈ (extChartAt I a).source := by
      rw [extChartAt_source]
      exact hx.2.2
    have hfy : f y ∈ (extChartAt I a).source := by
      rw [extChartAt_source]
      exact hy.2.2
    apply (extChartAt I a).injOn hfx hfy
    rw [← hfa x hx.2, ← hfa y hy.2]
    exact hxy
  have hImgMeas : MeasurableSet (fa '' Ka) :=
    measurable_image_of_fderivWithin hKa hderiv hfainj
  have hImgTarget : fa '' Ka ⊆ (extChartAt I a).target := by
    rintro q ⟨x, hx, rfl⟩
    rw [hfa x hx.2]
    apply (extChartAt I a).map_source
    rw [extChartAt_source]
    exact hx.2.2
  have hpoU_meas : Measurable
      (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y)) :=
    ENNReal.measurable_ofReal.comp
      (Riemannian.chartAtlasPOU I M a).contMDiff.continuous.measurable
  have heq : ∀ q ∈ (extChartAt I a).target,
      ENNReal.ofReal (Chart.chartDensity g a ((extChartAt I a).symm q)) *
          (f '' K).indicator
            (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y))
            ((extChartAt I a).symm q) =
        (fa '' Ka).indicator Wa q := by
    intro q hq
    by_cases hqimg : q ∈ fa '' Ka
    · have hqmem := hqimg
      obtain ⟨x, hxKa, hxq⟩ := hqimg
      have hxV : x ∈ V := hxKa.2
      have hfxS : f x ∈ S := hxV.2
      have hfax : fa x = extChartAt I a (f x) := hfa x hxV
      have hsymmq : (extChartAt I a).symm q = f x := by
        rw [← hxq, hfax]
        exact (extChartAt I a).left_inv
          (by rw [extChartAt_source]; exact hfxS)
      have hfximg : f x ∈ f '' K := ⟨x, hxKa.1, rfl⟩
      have hcdnn : 0 ≤ Chart.chartDensity g a (f x) := Real.sqrt_nonneg _
      rw [hsymmq, Set.indicator_of_mem hfximg,
        Set.indicator_of_mem hqmem, hWa q hq, hsymmq]
      exact (ENNReal.ofReal_mul hcdnn).symm
    · rw [Set.indicator_of_notMem hqimg]
      by_contra hne
      refine hqimg ?_
      have hind : (f '' K).indicator
          (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y))
          ((extChartAt I a).symm q) ≠ 0 :=
        fun hz => hne (by rw [hz, mul_zero])
      have himgmem : (extChartAt I a).symm q ∈ f '' K := by
        by_contra hnot
        exact hind (Set.indicator_of_notMem hnot _)
      have hpou_ne : ENNReal.ofReal
          (Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q)) ≠ 0 := by
        rwa [Set.indicator_of_mem himgmem] at hind
      have hpou_pos :
          0 < Riemannian.chartAtlasPOU I M a ((extChartAt I a).symm q) :=
        ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hpou_ne)
      have hsymmS : (extChartAt I a).symm q ∈ S :=
        (Riemannian.chartAtlasPOU_isSubordinate I M) a
          (subset_tsupport _ (Function.mem_support.mpr hpou_pos.ne'))
      obtain ⟨x, hxK, hfx⟩ := himgmem
      have hxV : x ∈ V :=
        ⟨hKU hxK, by change f x ∈ S; rw [hfx]; exact hsymmS⟩
      refine ⟨x, ⟨hxK, hxV⟩, ?_⟩
      rw [hfa x hxV, hfx]
      exact (extChartAt I a).right_inv hq
  rw [withDensity_apply _ himg,
    Riemannian.chartLocalMeasure_setLintegral_indicator
      (I := I) g a himg hpoU_meas]
  calc
    ∫⁻ q in (extChartAt I a).target,
          ENNReal.ofReal
              (Chart.chartDensity g a ((extChartAt I a).symm q)) *
            (f '' K).indicator
                (fun y : M => ENNReal.ofReal (Riemannian.chartAtlasPOU I M a y))
                ((extChartAt I a).symm q)
          ∂(Chart.modelHaar (E := E)) =
        ∫⁻ q in (extChartAt I a).target,
            (fa '' Ka).indicator Wa q ∂(Chart.modelHaar (E := E)) :=
      setLIntegral_congr_fun htarget_meas heq
    _ = ∫⁻ q in fa '' Ka, Wa q ∂(Chart.modelHaar (E := E)) := by
      rw [setLIntegral_indicator hImgMeas,
        inter_eq_left.mpr hImgTarget]
    _ = ∫⁻ x in Ka,
          ENNReal.ofReal |(fa' x).det| * Wa (fa x)
          ∂(Chart.modelHaar (E := E)) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := Chart.modelHaar (E := E)) hKa hderiv hfainj Wa
    _ = ∫⁻ x in Ka,
          Wa (fa x) * ENNReal.ofReal |(fa' x).det|
          ∂(Chart.modelHaar (E := E)) := by
      refine setLIntegral_congr_fun hKa (fun x _ => ?_)
      exact mul_comm _ _
    _ = ∫⁻ x in Ka,
          ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
            ENNReal.ofReal (paramDensity (I := I) g f x)
          ∂(Chart.modelHaar (E := E)) := by
      refine setLIntegral_congr_fun hKa (fun x hx => ?_)
      have hxV : x ∈ V := hx.2
      have hfxS : f x ∈ S := hxV.2
      have hfax : fa x = extChartAt I a (f x) := hfa x hxV
      have hmap : extChartAt I a (f x) ∈ (extChartAt I a).target :=
        (extChartAt I a).map_source
          (by rw [extChartAt_source]; exact hfxS)
      have hsymm :
          (extChartAt I a).symm (extChartAt I a (f x)) = f x :=
        (extChartAt I a).left_inv
          (by rw [extChartAt_source]; exact hfxS)
      have hWat : Wa (fa x) = ENNReal.ofReal
          (Chart.chartDensity g a (f x) * Riemannian.chartAtlasPOU I M a (f x)) := by
        rw [hfax, hWa _ hmap, hsymm]
      have hmdiff :
          MDifferentiableAt (modelWithCornersSelf ℝ E) I f x :=
        (((hf.mono hVU) x hxV).contMDiffAt
          (hVopen.mem_nhds hxV)).mdifferentiableAt (by norm_num)
      have hbase :
          f x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
        rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I) a]
        exact hfxS
      have hjac := paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt
        (I := I) g f hmdiff a hbase
      have hcdnn : 0 ≤ Chart.chartDensity g a (f x) := Real.sqrt_nonneg _
      rw [hWat,
        ← ENNReal.ofReal_mul
          (mul_nonneg hcdnn ((Riemannian.chartAtlasPOU I M).nonneg a (f x))),
        ← ENNReal.ofReal_mul ((Riemannian.chartAtlasPOU I M).nonneg a (f x))]
      dsimp only [fa']
      rw [hjac]
      ring_nf
    _ = ∫⁻ x in K,
          ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
            ENNReal.ofReal (paramDensity (I := I) g f x)
          ∂(Chart.modelHaar (E := E)) := by
      rw [show Ka = K ∩ V from rfl, inter_comm,
        ← setLIntegral_indicator hVopen.measurableSet]
      refine setLIntegral_congr_fun hK (fun x hxK => ?_)
      by_cases hxV : x ∈ V
      · rw [Set.indicator_of_mem hxV]
      · rw [Set.indicator_of_notMem hxV]
        have hpou_zero : Riemannian.chartAtlasPOU I M a (f x) = 0 := by
          by_contra hne
          apply hxV
          exact ⟨hKU hxK,
            (Riemannian.chartAtlasPOU_isSubordinate I M) a
              (subset_tsupport _ (Function.mem_support.mpr hne))⟩
        rw [hpou_zero, ENNReal.ofReal_zero, zero_mul]

private lemma tsum_setLIntegral_paramDensity
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hKmeas : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) :
    (∑' a : M, ∫⁻ x in K,
      ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(Chart.modelHaar (E := E))) =
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(Chart.modelHaar (E := E)) := by
  classical
  have hfK : ContinuousOn f K := hf.continuousOn.mono hKU
  have hJacK : ContinuousOn (paramDensity (I := I) g f) K :=
    (continuousOn_paramDensity (I := I) g hU hf).mono hKU
  have hsm : ∀ a : M, AEMeasurable (fun x : E =>
      ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x))
      ((Chart.modelHaar (E := E)).restrict K) := by
    intro a
    have hpou : ContinuousOn (fun x : E => Riemannian.chartAtlasPOU I M a (f x)) K :=
      (Riemannian.chartAtlasPOU I M a).contMDiff.continuous.comp_continuousOn hfK
    have hreal : ContinuousOn (fun x : E =>
        Riemannian.chartAtlasPOU I M a (f x) * paramDensity (I := I) g f x) K :=
      hpou.mul hJacK
    have hae : AEMeasurable (fun x : E => ENNReal.ofReal
        (Riemannian.chartAtlasPOU I M a (f x) * paramDensity (I := I) g f x))
        ((Chart.modelHaar (E := E)).restrict K) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable (hreal.aemeasurable hKmeas))
    refine hae.congr (Filter.Eventually.of_forall (fun x => ?_))
    change ENNReal.ofReal
        (Riemannian.chartAtlasPOU I M a (f x) * paramDensity (I := I) g f x) =
      ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x)
    rw [ENNReal.ofReal_mul ((Riemannian.chartAtlasPOU I M).nonneg a (f x))]
  let T : Set M := {a : M | (Function.support (Riemannian.chartAtlasPOU I M a)).Nonempty}
  have hT_count : T.Countable := Riemannian.countable_nonempty_support_of_pou (I := I) (Riemannian.chartAtlasPOU I M)
  let _ : Countable T := hT_count.to_subtype
  have hsupp : Function.support (fun a : M => ∫⁻ x in K,
      ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x)) *
        ENNReal.ofReal (paramDensity (I := I) g f x) ∂(Chart.modelHaar (E := E))) ⊆ T := by
    intro a ha
    by_contra haT
    refine ha ?_
    have hzero : Function.support (Riemannian.chartAtlasPOU I M a) = ∅ := by
      change ¬ (Function.support (Riemannian.chartAtlasPOU I M a)).Nonempty at haT
      exact Set.not_nonempty_iff_eq_empty.mp haT
    have hpou_zero : ∀ x : E, Riemannian.chartAtlasPOU I M a (f x) = 0 := by
      intro x
      by_contra hne
      have : f x ∈ Function.support (Riemannian.chartAtlasPOU I M a) := hne
      rw [hzero] at this
      exact this
    simp only [hpou_zero, ENNReal.ofReal_zero, zero_mul, lintegral_zero]
  have hsupp_pou : ∀ x : E, Function.support (fun a : M =>
      ENNReal.ofReal (Riemannian.chartAtlasPOU I M a (f x))) ⊆ T := by
    intro x a ha
    refine Set.nonempty_iff_ne_empty.mpr ?_
    intro hempty
    have hzero : Riemannian.chartAtlasPOU I M a (f x) = 0 := by
      by_contra hne
      have : f x ∈ Function.support (Riemannian.chartAtlasPOU I M a) := hne
      rw [hempty] at this
      exact this
    simp only [Function.mem_support, ne_eq, hzero, ENNReal.ofReal_zero,
      not_true_eq_false] at ha
  rw [Riemannian.tsum_subtype_eq_of_support_subset hsupp,
    ← lintegral_tsum (fun a : T => hsm a.val)]
  refine lintegral_congr (fun x => ?_)
  rw [ENNReal.tsum_mul_right]
  have hone : (∑' a : T, ENNReal.ofReal (Riemannian.chartAtlasPOU I M a.val (f x))) = 1 := by
    rw [← Riemannian.tsum_subtype_eq_of_support_subset (hsupp_pou x)]
    exact Riemannian.tsum_ofReal_pou_eq_one (I := I) (Riemannian.chartAtlasPOU I M) (f x)
  rw [hone, one_mul]

theorem riemannianVolumeMeasure_image_le
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hKmeas : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn (modelWithCornersSelf ℝ E) I 1 f U)
    (himg : MeasurableSet (f '' K)) :
    Riemannian.riemannianVolumeMeasure (I := I) (M := M) g (f '' K) ≤
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(Chart.modelHaar (E := E)) := by
  rw [Riemannian.riemannianVolumeMeasure_def, Riemannian.riemannianMeasure_def, Measure.sum_apply _ himg]
  exact (tsum_le_tsum (fun a =>
    pou_term_map_le (I := I) g hU hKmeas hKU hf himg a)).trans_eq
      (tsum_setLIntegral_paramDensity (I := I) g hU hKmeas hKU hf)

theorem riemannianVolumeMeasure_image_le_of_isCompact
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) :
    Riemannian.riemannianVolumeMeasure (I := I) (M := M) g (f '' K) ≤
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(Chart.modelHaar (E := E)) := by
  exact riemannianVolumeMeasure_image_le (I := I) g hU hK.measurableSet hKU hf
    (hK.image_of_continuousOn (hf.continuousOn.mono hKU)).measurableSet

theorem riemannianVolumeMeasure_image_eq
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn (modelWithCornersSelf ℝ E) I 1 f U)
    (hinj : Set.InjOn f K) :
    Riemannian.riemannianVolumeMeasure (I := I) (M := M) g (f '' K) =
      ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := I) g f x)
        ∂(Chart.modelHaar (E := E)) := by
  have himg : MeasurableSet (f '' K) :=
    hK.image_of_continuousOn_injOn (hf.continuousOn.mono hKU) hinj
  rw [Riemannian.riemannianVolumeMeasure_def, Riemannian.riemannianMeasure_def, Measure.sum_apply _ himg]
  exact (tsum_congr (fun a =>
    pou_term_map_eq (I := I) g hU hK hKU hf hinj himg a)).trans
      (tsum_setLIntegral_paramDensity (I := I) g hU hK hKU hf)

end DifferentialGeometry.Analysis.Integration.Measure.Parametric

end

section EuclideanBody

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure.Parametric

open MeasureTheory Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] borel
local instance instBorelSpaceEuclidean_differentialGeometry : BorelSpace E := ⟨rfl⟩

theorem riemannianVolumeMeasure_euclideanMetric_image_eq
    (Ψ : E → E) {U K : Set E} (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hΨ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 Ψ U) (hinj : Set.InjOn Ψ K) :
    Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := E) (euclideanMetric (E := E)) (Ψ '' K) =
      ∫⁻ x in K, ENNReal.ofReal |(fderiv ℝ Ψ x).det| ∂(volume : Measure E) := by
  set B : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := Matrix.of fun i j =>
    inner ℝ (Multilinear.Coordinates.chartModelBasis E i) (Multilinear.Coordinates.chartModelBasis E j)
  have hvol : (volume : Measure E) = ENNReal.ofReal (Real.sqrt B.det) • Chart.modelHaar (E := E) := by
    have h := Riemannian.addHaar_withDensity_sqrt_det_gramMatrix_eq_volume
      (Multilinear.Coordinates.chartModelBasis E)
    rw [← h, Chart.modelHaar, withDensity_const]
  have hpoint : ∀ x ∈ K,
      paramDensity (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) Ψ x =
        Real.sqrt B.det * |(fderiv ℝ Ψ x).det| := by
    intro x hx
    have hxU : x ∈ U := hKU hx
    have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x :=
      (hΨ.mdifferentiableOn (by norm_num)).mdifferentiableAt (hU.mem_nhds hxU)
    have hbase : Ψ x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (Ψ x)).baseSet := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      exact mem_chart_source E (Ψ x)
    have h1 := paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt
      (I := 𝓘(ℝ, E)) (M := E) (euclideanMetric (E := E)) Ψ hmd (Ψ x) hbase
    rw [h1, Riemannian.chartDensity_euclideanMetric]
    have hchart : (fun z : E => extChartAt 𝓘(ℝ, E) (Ψ x) (Ψ z)) = Ψ := by
      funext z
      rw [extChartAt_model_space_eq_id ℝ (Ψ x)]
      rfl
    rw [hchart, mul_comm]
  rw [riemannianVolumeMeasure_image_eq (I := 𝓘(ℝ, E)) (M := E)
    (euclideanMetric (E := E)) hU hK hKU hΨ hinj]
  calc ∫⁻ x in K, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E))
        (euclideanMetric (E := E)) Ψ x) ∂Chart.modelHaar (E := E)
      = ∫⁻ x in K, ENNReal.ofReal (Real.sqrt B.det * |(fderiv ℝ Ψ x).det|)
          ∂Chart.modelHaar (E := E) := by
        refine setLIntegral_congr_fun hK fun x hx => ?_
        rw [hpoint x hx]
    _ = ∫⁻ x in K, ENNReal.ofReal (Real.sqrt B.det) *
          ENNReal.ofReal |(fderiv ℝ Ψ x).det| ∂Chart.modelHaar (E := E) := by
        refine setLIntegral_congr_fun hK fun x hx => ?_
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = ENNReal.ofReal (Real.sqrt B.det) *
          ∫⁻ x in K, ENNReal.ofReal |(fderiv ℝ Ψ x).det| ∂Chart.modelHaar (E := E) := by
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ x in K, ENNReal.ofReal |(fderiv ℝ Ψ x).det| ∂(volume : Measure E) := by
        rw [hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

end DifferentialGeometry.Analysis.Integration.Measure.Parametric

end

end EuclideanBody
