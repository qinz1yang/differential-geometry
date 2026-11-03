module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Analysis.Matrix.LoewnerDeterminant

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Matrix
open scoped Manifold ContDiff Matrix MatrixOrder Topology

namespace DifferentialGeometry.Integral.Measure

section MatrixDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_le_one_of_dotProduct
    {A : Matrix ι ι Real} (hA : A.PosSemidef)
    (hray : ∀ x : ι → Real, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x) :
    A.det ≤ 1 := by
  exact Matrix.det_le_one_of_posSemidef_of_dotProduct_le_self hA hray

private lemma det_le_of_quad_le
    {A B : Matrix ι ι Real} (hA : A.PosSemidef) (hB : B.PosDef)
    (hAB : ∀ x : ι → Real, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    A.det ≤ B.det := by
  exact Matrix.det_le_det_of_posDef_of_dotProduct_le hA hB hAB

end MatrixDet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem chartDensity_le
    (g h : SmoothRiemannianMetric I M) {Q : Real} (hQ : 0 < Q)
    (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hcomp : ∀ v : TangentSpace I x,
      h.inner x v v ≤ Q * g.inner x v v) :
    chartDensity (I := I) h x₀ x ≤
      Real.sqrt (Q ^ Module.finrank Real E) * chartDensity (I := I) g x₀ x := by
  have hA : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) h x₀ x).PosSemidef :=
    (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_posDef (I := I) h x₀ hx).posSemidef
  have hB : (Q • DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x).PosDef :=
    (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_posDef (I := I) g x₀ hx).smul hQ
  have hAB : ∀ v : Fin (Module.finrank Real E) → Real,
      v ⬝ᵥ (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) h x₀ x) *ᵥ v ≤
        v ⬝ᵥ (Q • DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x) *ᵥ v := by
    intro v
    have hh : v ⬝ᵥ (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) h x₀ x) *ᵥ v =
        h.inner x (∑ i, v i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i x)
          (∑ j, v j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j x) := by
      rw [← DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) h x₀ x v, star_trivial]
    have hg : v ⬝ᵥ (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x) *ᵥ v =
        g.inner x (∑ i, v i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i x)
          (∑ j, v j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j x) := by
      rw [← DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g x₀ x v, star_trivial]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hh, hg]
    exact hcomp (∑ i, v i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i x)
  have hdet : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) h x₀ x).det ≤
      Q ^ Module.finrank Real E * (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x).det := by
    have hle := Matrix.det_le_det_of_posDef_of_dotProduct_le hA hB hAB
    rwa [Matrix.det_smul, Fintype.card_fin] at hle
  change Real.sqrt ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) h x₀ x).det) ≤
    Real.sqrt (Q ^ Module.finrank Real E) *
      Real.sqrt ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x).det)
  rw [← Real.sqrt_mul (pow_nonneg hQ.le _)]
  exact Real.sqrt_le_sqrt hdet

section VolumeMeasure

variable [T2Space M] [SigmaCompactSpace M]

open scoped ENNReal

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance MetricComparison.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

lemma chart_setLIntegral_le
    (q h : SmoothRiemannianMetric I M) (alpha : M) (C : ℝ) (hC : 0 ≤ C)
    {s : Set M} (hs : MeasurableSet s)
    (hdensity : ∀ x ∈ tsupport
      (fun y : M => (chartAtlasPOU I M alpha : M → ℝ) y),
      x ∈ s →
      chartDensity (I := I) h alpha x ≤ C * chartDensity (I := I) q alpha x)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in s, ENNReal.ofReal ((chartAtlasPOU I M alpha : M → ℝ) x) * F x
        ∂(chartLocalMeasure (I := I) h alpha) ≤
      ENNReal.ofReal C *
        ∫⁻ x in s, ENNReal.ofReal ((chartAtlasPOU I M alpha : M → ℝ) x) * F x
          ∂(chartLocalMeasure (I := I) q alpha) := by
  let rho : M → ℝ := fun x => (chartAtlasPOU I M alpha : M → ℝ) x
  have hrho_meas : Measurable (fun x : M => ENNReal.ofReal (rho x)) :=
    ENNReal.measurable_ofReal.comp ((chartAtlasPOU I M alpha).contMDiff.continuous.measurable
      )
  have hprod_meas : Measurable (fun x : M => ENNReal.ofReal (rho x) * F x) :=
    hrho_meas.mul hF
  have hind_meas : Measurable
      (s.indicator fun x : M => ENNReal.ofReal (rho x) * F x) :=
    hprod_meas.indicator hs
  rw [← lintegral_indicator hs, ← lintegral_indicator hs,
    chartLocalMeasure_lintegral (I := I) h alpha hind_meas,
    chartLocalMeasure_lintegral (I := I) q alpha hind_meas]
  let target : Set E := (extChartAt I alpha).target
  let symm : E → M := fun y => (extChartAt I alpha).symm y
  calc
    ∫⁻ y in target,
        ENNReal.ofReal (chartDensity (I := I) h alpha (symm y)) *
          s.indicator (fun x : M => ENNReal.ofReal (rho x) * F x) (symm y)
        ∂(modelHaar (E := E)) ≤
      ∫⁻ y in target, ENNReal.ofReal C *
        (ENNReal.ofReal (chartDensity (I := I) q alpha (symm y)) *
          s.indicator (fun x : M => ENNReal.ofReal (rho x) * F x) (symm y))
        ∂(modelHaar (E := E)) := by
          refine lintegral_mono fun y => ?_
          by_cases hys : symm y ∈ s
          · rw [Set.indicator_of_mem hys]
            by_cases hrho : rho (symm y) = 0
            · simp [hrho]
            · have hsymm_tsupp : symm y ∈ tsupport rho :=
                subset_tsupport rho hrho
              have hd := hdensity (symm y) hsymm_tsupp hys
              have hd_en :
                  ENNReal.ofReal (chartDensity (I := I) h alpha (symm y)) ≤
                    ENNReal.ofReal C *
                      ENNReal.ofReal (chartDensity (I := I) q alpha (symm y)) := by
                have := ENNReal.ofReal_le_ofReal hd
                rw [ENNReal.ofReal_mul hC] at this
                exact this
              have hmul := mul_le_mul_left
                hd_en (ENNReal.ofReal (rho (symm y)) * F (symm y))
              simpa only [mul_assoc] using hmul
          · rw [Set.indicator_of_notMem hys]
            simp only [mul_zero, zero_le]
    _ = ENNReal.ofReal C *
        ∫⁻ y in target,
          ENNReal.ofReal (chartDensity (I := I) q alpha (symm y)) *
            s.indicator (fun x : M => ENNReal.ofReal (rho x) * F x) (symm y)
          ∂(modelHaar (E := E)) := by
        rw [MeasureTheory.lintegral_const_mul'
          (μ := (modelHaar (E := E)).restrict target)
          (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]

lemma chart_lintegral_le
    (q h : SmoothRiemannianMetric I M) (alpha : M) (C : ℝ) (hC : 0 ≤ C)
    (hdensity : ∀ x ∈ tsupport
      (fun y : M => (chartAtlasPOU I M alpha : M → ℝ) y),
      chartDensity (I := I) h alpha x ≤ C * chartDensity (I := I) q alpha x)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal ((chartAtlasPOU I M alpha : M → ℝ) x) * F x
        ∂(chartLocalMeasure (I := I) h alpha) ≤
      ENNReal.ofReal C *
        ∫⁻ x, ENNReal.ofReal ((chartAtlasPOU I M alpha : M → ℝ) x) * F x
          ∂(chartLocalMeasure (I := I) q alpha) := by
  simpa only [Measure.restrict_univ] using
    chart_setLIntegral_le (I := I) (M := M) q h alpha C hC MeasurableSet.univ
      (fun x hx _ ↦ hdensity x hx) hF

theorem volumeMeasure_restrict_le
    (g h : SmoothRiemannianMetric I M) {Q : Real} (hQ : 0 < Q)
    {s : Set M} (hs : MeasurableSet s)
    (hcomp : ∀ x ∈ s, ∀ v : TangentSpace I x,
      h.inner x v v ≤ Q * g.inner x v v) :
    (riemannianVolumeMeasure (I := I) (M := M) h).restrict s ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) •
        (riemannianVolumeMeasure (I := I) (M := M) g).restrict s := by
  classical
  have hbase : ∀ (x₀ : M), ∀ x ∈
      tsupport (fun y : M ↦ (chartAtlasPOU I M x₀ : M → Real) y),
      x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    intro x₀ x hx
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact (chartAtlasPOU_isSubordinate I M) x₀ hx
  have hlin : ∀ (F : M → ℝ≥0∞), Measurable F →
      (∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) h).restrict s) ≤
        ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) *
          ∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict s := by
    intro F hF
    change (∫⁻ x in s, F x ∂riemannianMeasure (I := I) h (chartAtlasPOU I M)) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) *
        ∫⁻ x in s, F x ∂riemannianMeasure (I := I) g (chartAtlasPOU I M)
    rw [← lintegral_indicator hs, ← lintegral_indicator hs,
      riemannianMeasure_lintegral_eq (I := I) h (chartAtlasPOU I M)
        (hF.indicator hs),
      riemannianMeasure_lintegral_eq (I := I) g (chartAtlasPOU I M)
        (hF.indicator hs)]
    calc
      (∑' x₀ : M, ∫⁻ x,
          ENNReal.ofReal ((chartAtlasPOU I M x₀ : M → Real) x) * s.indicator F x
            ∂(chartLocalMeasure (I := I) h x₀)) ≤
          ∑' x₀ : M, ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) *
            ∫⁻ x, ENNReal.ofReal ((chartAtlasPOU I M x₀ : M → Real) x) *
                s.indicator F x
              ∂(chartLocalMeasure (I := I) g x₀) := by
        refine ENNReal.tsum_le_tsum fun x₀ ↦ ?_
        have hlocal := chart_setLIntegral_le (I := I) (M := M) g h x₀
          (Real.sqrt (Q ^ Module.finrank Real E)) (Real.sqrt_nonneg _)
          hs (fun x hx hxs ↦
            chartDensity_le (I := I) g h hQ x₀ (hbase x₀ x hx) (hcomp x hxs)) hF
        simpa only [← lintegral_indicator hs, indicator_mul_right] using hlocal
      _ = ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) *
          ∑' x₀ : M, ∫⁻ x,
            ENNReal.ofReal ((chartAtlasPOU I M x₀ : M → Real) x) * s.indicator F x
              ∂(chartLocalMeasure (I := I) g x₀) := ENNReal.tsum_mul_left
  rw [Measure.le_iff]
  intro t ht
  have h := hlin (Set.indicator t (1 : M → ℝ≥0∞))
    (measurable_const.indicator ht)
  rw [lintegral_indicator_one ht, lintegral_indicator_one ht] at h
  simpa only [Measure.smul_apply, smul_eq_mul] using h

theorem volumeMeasure_le
    (g h : SmoothRiemannianMetric I M) {Q : Real} (hQ : 0 < Q)
    (hcomp : ∀ x : M, ∀ v : TangentSpace I x,
      h.inner x v v ≤ Q * g.inner x v v) :
    riemannianVolumeMeasure (I := I) (M := M) h ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank Real E)) •
        riemannianVolumeMeasure (I := I) (M := M) g := by
  simpa only [Measure.restrict_univ] using
    volumeMeasure_restrict_le (I := I) (M := M) g h hQ MeasurableSet.univ
      (fun x _ ↦ hcomp x)

end VolumeMeasure

end DifferentialGeometry.Integral.Measure
