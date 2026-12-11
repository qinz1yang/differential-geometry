module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle _root_.Matrix MeasureTheory
open scoped ContDiff ENNReal _root_.Manifold RealInnerProductSpace

open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Integration.Measure.Chart

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem lSourceGram_eq_gramMatrixAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) :
    lSourceGram S T x =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.gramMatrixAt
        (I := I) (M := M) (S.metric T) x := by
  ext i j
  simp only [lSourceGram, Matrix.of_apply,
    DifferentialGeometry.Geometry.Metric.PointwiseInner.gramMatrixAt_apply,
    DifferentialGeometry.Geometry.Metric.PointwiseInner.modelInnerAt_apply]
  with_unfolding_all
    simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGram_posDef
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) :
    (lSourceGram S T x).PosDef := by
  rw [lSourceGram_eq_gramMatrixAt S T x]
  exact DifferentialGeometry.Geometry.Metric.PointwiseInner.gramMatrixAt_posDef
    (I := I) (M := M) (S.metric T) x

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGram_quadraticForm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) (Z : E) :
    inner Real (toEuclidean Z)
        (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
          (𝕜 := Real) (lSourceGram S T x) (toEuclidean Z)) =
      (S.metric T).inner x Z Z := by
  have hgram : lSourceGram S T x =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric T) x x := by
    ext i j
    simp only [lSourceGram, Matrix.of_apply,
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
      DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self,
      DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_apply,
      DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply]
  have hS : (trivializationAt E (TangentSpace I) x).symmL ℝ x Z = Z := by
    change DifferentialGeometry.Geometry.Connection.trivFromE (I := I) x x Z = Z
    rw [DifferentialGeometry.Geometry.Connection.trivFromE_self_apply]
    exact DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply
      (I := I) x Z
  rw [hgram, Matrix.inner_toEuclideanCLM]
  conv_rhs => rw [← hS]
  exact (DifferentialGeometry.Geometry.Metric.inner_symmL_self_eq_dotProduct_chartGramMatrix
    (I := I) (M := M) (S.metric T) x Z).symm

noncomputable def lSourceGaussian
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) (Z : E) : Real :=
  ((Real.pi : Real) ^
      ((Module.finrank Real E : Real) / 2))⁻¹ *
    lSourceDensity S T x *
    Real.exp (-inner Real (toEuclidean Z)
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
        (𝕜 := Real) (lSourceGram S T x) (toEuclidean Z)))

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_eq_metric_norm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) (Z : E) :
    lSourceGaussian S T x Z =
      ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        lSourceDensity S T x *
        Real.exp (-(S.metric T).inner x Z Z) := by
  rw [lSourceGaussian, lSourceGram_quadraticForm]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_mass
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) :
    ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
      ∂(modelHaar (E := E)) = 1 := by
  classical
  let A := lSourceGram S T x
  let L := spdSqrtEquiv A (lSourceGram_posDef S T x)
  let f : EuclideanSpace Real (Fin (Module.finrank Real E)) → Real :=
    fun y ↦ Real.exp (-‖y‖ ^ 2)
  let q : EuclideanSpace Real (Fin (Module.finrank Real E)) → Real :=
    fun y ↦ Real.exp (-inner Real y
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
        (𝕜 := Real) A y))
  have hf : Integrable f := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace Real (Fin (Module.finrank Real E)))
      (b := (1 : Complex)) (by norm_num) (0 : Complex) 0
    have hn := hc.norm
    refine hn.congr ?_
    filter_upwards with y
    simp only [f, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.one_re, zero_mul, add_zero]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Complex.neg_im, Complex.one_im, neg_zero,
      Complex.ofReal_im, mul_zero, sub_zero, neg_one_mul]
  have hdet : LinearMap.det
      ((L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E))) :
          EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) =
      Real.sqrt A.det := spdSqrt_det A (lSourceGram_posDef S T x)
  have hdet_pos : 0 < LinearMap.det
      ((L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E))) :
          EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) := by
    rw [hdet]
    exact Real.sqrt_pos.2 (lSourceGram_posDef S T x).det_pos
  have hmap : Measure.map
      (L : EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E)))
      (volume : Measure (EuclideanSpace Real (Fin (Module.finrank Real E)))) =
        ENNReal.ofReal ((LinearMap.det
          ((L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) :
              EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
                EuclideanSpace Real (Fin (Module.finrank Real E))))⁻¹) • volume := by
    have hout := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace Real (Fin (Module.finrank Real E))))
      hdet_pos.ne'
    rw [abs_of_pos (inv_pos.mpr hdet_pos)] at hout
    exact hout
  have hq : Integrable q := by
    have hfmap : Integrable f
        (Measure.map
          (L : EuclideanSpace Real (Fin (Module.finrank Real E)) →ₗ[Real]
            EuclideanSpace Real (Fin (Module.finrank Real E))) volume) := by
      rw [hmap]
      exact hf.smul_measure (by simp)
    have hcomp := hfmap.comp_measurable
      (L : EuclideanSpace Real (Fin (Module.finrank Real E)) →L[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E))).continuous.measurable
    have heq : (f ∘ L) = q := by
      funext y
      simp only [Function.comp_apply, q, f, L]
      rw [spdSqrt_norm_sq]
    exact heq ▸ hcomp
  let c : Real := ((Real.pi : Real) ^
      ((Module.finrank Real E : Real) / 2))⁻¹ * lSourceDensity S T x
  have hc0 : 0 ≤ c := mul_nonneg
    (inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _))
    (lSourceDensity_pos S T x).le
  have hF : Integrable (fun y ↦ c * q y) := hq.const_mul c
  have hFn : ∀ y, 0 ≤ c * q y := fun y ↦ mul_nonneg hc0 (Real.exp_pos _).le
  have hFint : ∫ y, c * q y = 1 := by
    rw [integral_const_mul, integral_exp_neg_quadratic (A := A) (lSourceGram_posDef S T x)]
    simp only [c, A, Fintype.card_fin]
    rw [show lSourceDensity S T x = Real.sqrt (lSourceGram S T x).det from rfl]
    have hsqrt : Real.sqrt (lSourceGram S T x).det ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (lSourceGram_posDef S T x).det_pos)
    have hpi : (Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
    field_simp
  calc
    ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
        ∂(modelHaar (E := E)) =
        ∫⁻ Z : E, ENNReal.ofReal (c * q (toEuclidean Z))
          ∂(modelHaar (E := E)) := by
      refine lintegral_congr fun Z ↦ congrArg ENNReal.ofReal ?_
      rfl
    _ = ∫⁻ y, ENNReal.ofReal (c * q y)
          ∂(Measure.map (toEuclidean (E := E)) (modelHaar (E := E))) := by
      symm
      exact (toEuclidean (E := E)).toHomeomorph.measurableEmbedding.lintegral_map _
    _ = ∫⁻ y, ENNReal.ofReal (c * q y)
          ∂(volume : Measure (EuclideanSpace Real
            (Fin (Module.finrank Real E)))) := by
      rw [map_toEuclidean_modelHaar_eq_volume (E := E)]
    _ = ENNReal.ofReal (∫ y, c * q y) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF
        (ae_of_all _ hFn)).symm
    _ = 1 := by rw [hFint]; norm_num

end DifferentialGeometry.RicciFlow.Perelman
