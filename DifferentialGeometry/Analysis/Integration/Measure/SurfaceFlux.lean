module

public import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
public import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
public import DifferentialGeometry.Geometry.Boundary.EuclideanHalfSpaceOrientation
public import DifferentialGeometry.Geometry.Boundary.SurfaceMeasure

@[expose] public section

section

open MeasureTheory

open Bundle Manifold
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

open DifferentialGeometry.Integral.Measure

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

private noncomputable def boundaryChartBilinForm
    (g : SmoothRiemannianMetric I M) (alpha x : BoundaryManifold I M) :
    LinearMap.BilinForm Real hI.boundaryE :=
  (inducedMetricInner g x).toBilinForm.comp
    ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x).toLinearMap
    ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x).toLinearMap

private theorem boundaryChartBilinForm_toMatrix_chartModelBasis
    (g : SmoothRiemannianMetric I M) (alpha x : BoundaryManifold I M) :
    LinearMap.BilinForm.toMatrix (chartModelBasis hI.boundaryE) (boundaryChartBilinForm g alpha x) =
      chartGramMatrix (inducedMetric g) alpha x := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, chartGramMatrix_apply]
  rfl

private theorem boundaryChartBilinForm_toMatrix_finBasis
    (g : SmoothRiemannianMetric I M) (alpha x : BoundaryManifold I M)
    (hx : x ∈ (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).baseSet) :
    LinearMap.BilinForm.toMatrix (Module.finBasis Real hI.boundaryE)
        (boundaryChartBilinForm g alpha x) = boundaryGramMatrix g alpha x := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  change inducedMetricInner g x
      ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x
        (Module.finBasis Real hI.boundaryE i))
      ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x
        (Module.finBasis Real hI.boundaryE j)) = _
  simp only [Trivialization.symmL_apply _ hx, boundaryGramMatrix_apply,
    boundaryChartBasisVecFiber]

theorem chartDensity_inducedMetric_eq_abs_det_mul_sqrt_boundaryGramMatrix
    (g : SmoothRiemannianMetric I M) (alpha x : BoundaryManifold I M)
    (hx : x ∈ (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).baseSet) :
    chartDensity (inducedMetric g) alpha x =
      |(Module.finBasis Real hI.boundaryE).det (chartModelBasis hI.boundaryE)| *
        Real.sqrt (boundaryGramMatrix g alpha x).det := by
  have h := (boundaryChartBilinForm g alpha x).sqrt_det_toMatrix_basis_change
    (Module.finBasis Real hI.boundaryE) (chartModelBasis hI.boundaryE)
  rw [boundaryChartBilinForm_toMatrix_chartModelBasis,
    boundaryChartBilinForm_toMatrix_finBasis g alpha x hx] at h
  exact h

local instance instMeasurableSpaceBoundaryDensity : MeasurableSpace hI.boundaryE := borel hI.boundaryE
local instance instBorelSpaceBoundaryDensity : BorelSpace hI.boundaryE := ⟨rfl⟩

theorem chartDensity_inducedMetric_smul_modelHaar_eq_sqrt_boundaryGramMatrix_smul_addHaar
    (g : SmoothRiemannianMetric I M) (alpha x : BoundaryManifold I M)
    (hx : x ∈ (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).baseSet) :
    ENNReal.ofReal (chartDensity (inducedMetric g) alpha x) • modelHaar (E := hI.boundaryE) =
      ENNReal.ofReal (Real.sqrt (boundaryGramMatrix g alpha x).det) •
        (Module.finBasis Real hI.boundaryE).addHaar := by
  have h := (boundaryChartBilinForm g alpha x).sqrt_det_smul_addHaar_eq
    (chartModelBasis hI.boundaryE) (Module.finBasis Real hI.boundaryE)
  rw [boundaryChartBilinForm_toMatrix_chartModelBasis,
    boundaryChartBilinForm_toMatrix_finBasis g alpha x hx] at h
  exact h

local instance BoundaryDensity.instMeasurableSpaceBoundaryManifold : MeasurableSpace (BoundaryManifold I M) := borel (BoundaryManifold I M)
private local instance : BorelSpace (BoundaryManifold I M) := ⟨rfl⟩

theorem chartLocalMeasure_inducedMetric_eq_map_withDensity_boundaryGramMatrix
    (g : SmoothRiemannianMetric I M) (alpha : BoundaryManifold I M) :
    chartLocalMeasure (inducedMetric g) alpha =
      MeasureTheory.Measure.map (extChartAt hI.boundaryI alpha).symm
        (((Module.finBasis Real hI.boundaryE).addHaar.restrict
          (extChartAt hI.boundaryI alpha).target).withDensity
          (fun y => ENNReal.ofReal (Real.sqrt
            (boundaryGramMatrix g alpha ((extChartAt hI.boundaryI alpha).symm y)).det))) := by
  rw [chartLocalMeasure_def]
  congr 1
  rw [← (Module.finBasis Real hI.boundaryE).det_smul_addHaar (chartModelBasis hI.boundaryE),
    MeasureTheory.Measure.restrict_smul, MeasureTheory.withDensity_smul_measure,
    ← MeasureTheory.withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply MeasureTheory.withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_extChartAt_target alpha).measurableSet] with y hy
  have hys : (extChartAt hI.boundaryI alpha).symm y ∈
      (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [extChartAt_source] using (extChartAt hI.boundaryI alpha).map_target hy
  rw [chartDensity_inducedMetric_eq_abs_det_mul_sqrt_boundaryGramMatrix g alpha _ hys,
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

end

section

local instance BoundaryDensity.euclideanMeasurableSpace (i : Type*) :
    MeasurableSpace (EuclideanSpace Real i) := borel _
local instance BoundaryDensity.euclideanBorelSpace (i : Type*) :
    BorelSpace (EuclideanSpace Real i) := ⟨rfl⟩

variable {n : Nat} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ M]

local notation "J" => modelWithCornersEuclideanHalfSpace (n + 1)
local notation "K" => HasSmoothBoundary.boundaryModel J
local notation "EB" => HasSmoothBoundary.boundaryModelE J

theorem modelHaarScalarFactor_mul_chartDensity_chart_euclideanHalfSpace_eq_normal_mul_induced
    (g : SmoothRiemannianMetric J M) (alpha x : BoundaryManifold J M)
    (hx : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source) :
    (MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
        chartDensity g (alpha : M) (x : M) =
      Real.sqrt (g.inner (x : M) (outwardDirAt (M := M) g alpha x)
        (outwardDirAt (M := M) g alpha x)) *
        ((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
          chartDensity (inducedMetric g) alpha x) := by
  let : IsManifold K ∞ (BoundaryManifold J M) := BoundaryManifold.isManifold
  have hnonneg : 0 ≤ g.inner (x : M) (outwardDirAt (M := M) g alpha x)
      (outwardDirAt (M := M) g alpha x) := by
    by_cases h : outwardDirAt (M := M) g alpha x = 0
    · rw [h, map_zero]
    · exact (g.pos (x : M) _ h).le
  have ha := modelHaarScalarFactor_mul_chartDensity g (alpha : M) (x : M)
    (EuclideanSpace.basisFun (Fin (n + 1)) Real)
  have hb := modelHaarScalarFactor_mul_chartDensity (inducedMetric g) alpha x
    (EuclideanSpace.basisFun (Fin n) Real)
  simp only [EuclideanSpace.basisFun_apply] at ha hb
  rw [ha, hb, det_gram_chart_euclideanHalfSpace_eq_normal_sq_mul_det_induced g alpha x hx,
    Real.sqrt_mul hnonneg]
  congr 3
  ext i j
  simp only [Matrix.of_apply]
  congr 2
  · exact congrArg ((trivializationAt EB (TangentSpace K) alpha).symmL Real x)
      (EuclideanSpace.basisFun_apply (Fin n) Real i).symm
  · exact (EuclideanSpace.basisFun_apply (Fin n) Real j).symm

theorem modelHaarScalarFactor_mul_inducedDensity_mul_outwardNormal_inner_chart_euclideanHalfSpace
    (g : SmoothRiemannianMetric J M) (alpha x : BoundaryManifold J M)
    (hx : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source)
    (v : TangentSpace J (x : M)) :
    ((MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
        chartDensity (inducedMetric g) alpha x) *
        g.inner (x : M) (outwardNormal (M := M) g x) v =
      -(((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
          chartDensity g (alpha : M) (x : M)) *
        ((trivializationAt (EuclideanSpace Real (Fin (n + 1))) (TangentSpace J)
          (alpha : M)).continuousLinearMapAt Real (x : M) v) 0) := by
  rw [modelHaarScalarFactor_mul_chartDensity_chart_euclideanHalfSpace_eq_normal_mul_induced g alpha x hx,
    outwardNormal_inner_chart_euclideanHalfSpace_eq_neg_sqrt_mul_head g alpha x hx]
  ring

theorem modelHaarScalarFactor_mul_chartDensity_euclideanHalfSpace_eq_normal_mul_induced
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace (n + 1)) M)
    (x : BoundaryManifold (modelWithCornersEuclideanHalfSpace (n + 1)) M) :
    (MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
        chartDensity g (x : M) (x : M) =
      Real.sqrt (g.inner (x : M) (outwardDir (M := M) g x) (outwardDir (M := M) g x)) *
        ((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
          chartDensity (inducedMetric g) x x) := by
  simpa only [outwardDirAt_self] using
    modelHaarScalarFactor_mul_chartDensity_chart_euclideanHalfSpace_eq_normal_mul_induced
      g x x (mem_chart_source _ _)

theorem modelHaarScalarFactor_mul_inducedDensity_mul_outwardNormal_inner_euclideanHalfSpace
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace (n + 1)) M)
    (x : BoundaryManifold (modelWithCornersEuclideanHalfSpace (n + 1)) M)
    (v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) (x : M)) :
    ((MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
        chartDensity (inducedMetric g) x x) *
        g.inner (x : M) (outwardNormal (M := M) g x) v =
      -(((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
          chartDensity g (x : M) (x : M)) *
        (tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersEuclideanHalfSpace (n + 1)) (x : M) v) 0) := by
  have h := modelHaarScalarFactor_mul_inducedDensity_mul_outwardNormal_inner_chart_euclideanHalfSpace
    g x x (mem_chart_source _ _) v
  have hchart : (trivializationAt (EuclideanSpace Real (Fin (n + 1)))
      (TangentSpace J) (x : M)).continuousLinearMapAt Real (x : M) v =
      tangentSpaceModelContinuousLinearEquiv (I := J) (x : M) v := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _),
      mfderiv_extChartAt_self]
    rfl
  rw [hchart] at h
  exact h

end

end DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

end

noncomputable section

open Set Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

open DifferentialGeometry.Integral.Measure

variable {n : Nat} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local notation "J" => modelWithCornersEuclideanHalfSpace (n + 1)
local notation "K" => HasSmoothBoundary.boundaryModel J
local notation "HB" => HasSmoothBoundary.boundaryModelH J

private local instance : Nonempty HB := ⟨(0 : EuclideanSpace Real (Fin n))⟩
local instance SurfaceFlux.euclideanMeasurableSpace (i : Type*) :
    MeasurableSpace (EuclideanSpace Real i) := borel _
local instance SurfaceFlux.euclideanBorelSpace (i : Type*) :
    BorelSpace (EuclideanSpace Real i) := ⟨rfl⟩
local instance instMeasurableSpaceSurfaceFlux : MeasurableSpace (BoundaryManifold J M) := borel _
private local instance : BorelSpace (BoundaryManifold J M) := ⟨rfl⟩

theorem integral_surfaceMeasure_flux_eq_integral_chart_density
    (g : SmoothRiemannianMetric J M) (alpha : BoundaryManifold J M)
    (V : (x : BoundaryManifold J M) → TangentSpace J (x : M))
    {f : BoundaryManifold J M → Real} (hf : HasCompactSupport f)
    (hs : tsupport f ⊆ {x | (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source})
    (hm : AEStronglyMeasurable
      (fun x => f x * g.inner (x : M) (outwardNormal (M := M) g x) (V x))
      (chartLocalMeasure (inducedMetric g) alpha)) :
    ∫ x, f x * g.inner (x : M) (outwardNormal (M := M) g x) (V x) ∂surfaceMeasure g =
      -∫ z in (extChartAt K alpha).target,
        ((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
          chartDensity g (alpha : M) (((extChartAt K alpha).symm z : BoundaryManifold J M) : M)) *
          f ((extChartAt K alpha).symm z) *
          ((trivializationAt (EuclideanSpace Real (Fin (n + 1))) (TangentSpace J)
            (alpha : M)).continuousLinearMapAt Real
              (((extChartAt K alpha).symm z : BoundaryManifold J M) : M)
              (V ((extChartAt K alpha).symm z))) 0
              ∂(volume : MeasureTheory.Measure (EuclideanSpace Real (Fin n))) := by
  let : IsManifold K ∞ (BoundaryManifold J M) := BoundaryManifold.isManifold
  let F : BoundaryManifold J M → Real :=
    fun x => f x * g.inner (x : M) (outwardNormal (M := M) g x) (V x)
  have hFc : HasCompactSupport F := hf.mul_right
  have hFs : tsupport F ⊆ (chartAt HB alpha).source := by
    intro x hx
    have hxf := tsupport_mul_subset_left hx
    change x ∈ (BoundaryManifold.defaultBoundaryChart (I := J) alpha).source
    rw [BoundaryManifold.defaultBoundaryChart_eq_boundaryChart]
    exact hs hxf
  rw [surfaceMeasure_def]
  change (∫ x, F x ∂riemannianVolumeMeasure (I := K) (M := BoundaryManifold J M) (inducedMetric g)) = _
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    (inducedMetric g) alpha hFc hFs hm]
  rw [(modelHaar (E := EuclideanSpace Real (Fin n))).isAddLeftInvariant_eq_smul volume,
    MeasureTheory.Measure.restrict_smul, integral_smul_nnreal_measure]
  change (MeasureTheory.Measure.addHaarScalarFactor
    (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) * _ = _
  rw [← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun (measurableSet_extChartAt_target alpha)
  intro z hz
  let x : BoundaryManifold J M := (extChartAt K alpha).symm z
  have hxs : x ∈ (chartAt HB alpha).source := by
    simpa only [extChartAt_source] using (extChartAt K alpha).map_target hz
  have hx : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source := by
    change x ∈ (BoundaryManifold.defaultBoundaryChart (I := J) alpha).source at hxs
    rw [BoundaryManifold.defaultBoundaryChart_eq_boundaryChart] at hxs
    exact hxs
  have h := modelHaarScalarFactor_mul_inducedDensity_mul_outwardNormal_inner_chart_euclideanHalfSpace
    g alpha x hx (V x)
  change (MeasureTheory.Measure.addHaarScalarFactor
    (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
    (chartDensity (inducedMetric g) alpha x *
      (f x * g.inner (x : M) (outwardNormal g x) (V x))) = _
  nlinarith [congrArg (fun t : Real => f x * t) h]

local notation "V" => EuclideanSpace Real (Fin (n + 1))
local notation "W" => EuclideanSpace Real (Fin n)

private theorem volume_preserving_toLp_borel
    [m : MeasurableSpace W] [BorelSpace W] :
    MeasurePreserving (fun z : Fin n → Real => WithLp.toLp 2 z)
      volume (volume : MeasureTheory.Measure W) := by
  have hm : m = WithLp.measurableSpace 2 (Fin n → Real) :=
    BorelSpace.measurable_eq.trans
      (@BorelSpace.measurable_eq W _ (WithLp.measurableSpace 2 (Fin n → Real)) inferInstance).symm
  subst m
  exact PiLp.volume_preserving_toLp (Fin n)

theorem integral_surfaceMeasure_flux_eq_neg_integral_chartPullZero
    (g : SmoothRiemannianMetric J M) (alpha : BoundaryManifold J M)
    (X : Cₛ^∞⟮J; V, (TangentSpace J : M → Type _)⟯)
    {f : M → Real} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source) :
    ∫ x, f (x : M) * g.inner (x : M) (outwardNormal (M := M) g x) (X (x : M))
        ∂surfaceMeasure g =
      -((MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := V)) volume : Real) *
        ∫ z : Fin n → Real,
          chartPullZero (I := J) (alpha : M) f (WithLp.toLp 2 (Fin.cons 0 z)) *
          chartDensityOnE g (alpha : M) (WithLp.toLp 2 (Fin.cons 0 z)) *
          ((trivializationAt V (TangentSpace J) (alpha : M))
            ⟨(extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)),
              X ((extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)))⟩).2 0) := by
  have hbc : HasCompactSupport (fun x : BoundaryManifold J M => f (x : M)) :=
    hasCompactSupport_comp_boundaryInclusion hc
  have hbs : tsupport (fun x : BoundaryManifold J M => f (x : M)) ⊆
      {x | (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source} := by
    intro x hx
    exact hs (tsupport_comp_subset_preimage f continuous_subtype_val hx)
  have hcont : Continuous (fun x : BoundaryManifold J M => f (x : M) *
      g.inner (x : M) (outwardNormal g x) (X (x : M))) :=
    (hf.comp (continuous_subtype_val :
      Continuous (fun x : BoundaryManifold J M => (x : M)))).mul
      (continuous_outwardNormal_inner_smoothSection g X)
  have hm : AEStronglyMeasurable
      (fun x : BoundaryManifold J M => f (x : M) *
        g.inner (x : M) (outwardNormal g x) (X (x : M)))
      (chartLocalMeasure (inducedMetric g) alpha) :=
    hcont.measurable.aestronglyMeasurable
  rw [integral_surfaceMeasure_flux_eq_integral_chart_density
    g alpha (fun x => X (x : M)) hbc hbs hm]
  congr 1
  let F : W → Real := fun z =>
    chartPullZero (I := J) (alpha : M) f (EuclideanHalfSpaceInstance.inclEuclideanCLM (n + 1) z) *
    chartDensityOnE g (alpha : M) (EuclideanHalfSpaceInstance.inclEuclideanCLM (n + 1) z) *
    ((trivializationAt V (TangentSpace J) (alpha : M))
      ⟨(extChartAt J (alpha : M)).symm (EuclideanHalfSpaceInstance.inclEuclideanCLM (n + 1) z),
        X ((extChartAt J (alpha : M)).symm
          (EuclideanHalfSpaceInstance.inclEuclideanCLM (n + 1) z))⟩).2 0
  have hFi : (∫ z : W, F z ∂(volume : MeasureTheory.Measure W)) =
      ∫ z : Fin n → Real,
        chartPullZero (I := J) (alpha : M) f (WithLp.toLp 2 (Fin.cons 0 z)) *
        chartDensityOnE g (alpha : M) (WithLp.toLp 2 (Fin.cons 0 z)) *
        ((trivializationAt V (TangentSpace J) (alpha : M))
          ⟨(extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)),
            X ((extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)))⟩).2 0 := by
    have hp : MeasurePreserving (fun z : Fin n → Real => WithLp.toLp 2 z)
        volume (volume : MeasureTheory.Measure W) := volume_preserving_toLp_borel
    have hemb : MeasurableEmbedding (fun z : Fin n → Real => WithLp.toLp 2 z) :=
      (EuclideanSpace.equiv (Fin n) Real).symm.toHomeomorph.measurableEmbedding
    have h := hp.integral_comp hemb F
    have hFincl (z : W) : F z =
        chartPullZero (I := J) (alpha : M) f (WithLp.toLp 2 (Fin.cons 0 z)) *
        chartDensityOnE g (alpha : M) (WithLp.toLp 2 (Fin.cons 0 z)) *
        ((trivializationAt V (TangentSpace J) (alpha : M))
          ⟨(extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)),
            X ((extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)))⟩).2 0 := by
      dsimp only [F]
      rw [EuclideanHalfSpaceInstance.inclEuclideanCLM_succ_apply]
    rw [← h]
    apply integral_congr_ae
    filter_upwards with z
    exact hFincl (WithLp.toLp 2 z)
  rw [← hFi, ← integral_const_mul]
  have hzero : ∀ z : W, z ∉ (extChartAt K alpha).target → F z = 0 := by
    intro z hz
    have hz' : EuclideanHalfSpaceInstance.inclEuclideanCLM (n + 1) z ∉
        (extChartAt J (alpha : M)).target :=
      fun h => hz ((inclEuclideanCLM_mem_extChartAt_target_iff alpha z).mp h)
    simp only [F, chartPullZero_nmem (alpha : M) f hz', zero_mul]
  have hrestrict := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : MeasureTheory.Measure W))
    (f := fun z => (MeasureTheory.Measure.addHaarScalarFactor
      (modelHaar (E := V)) volume : Real) * F z)
    (fun z hz => by rw [hzero z hz, mul_zero])
  rw [← hrestrict]
  apply setIntegral_congr_fun (measurableSet_extChartAt_target alpha)
  intro z hz
  have hzt := (inclEuclideanCLM_mem_extChartAt_target_iff alpha z).mpr hz
  have hinv := extChartAt_symm_inclEuclideanCLM_eq_boundaryInclusion alpha hz
  have hxs : (((extChartAt K alpha).symm z : BoundaryManifold J M) : M) ∈
      (trivializationAt V (TangentSpace J) (alpha : M)).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    have h := (extChartAt J (alpha : M)).map_target hzt
    rw [hinv, extChartAt_source] at h
    exact h
  dsimp only [F]
  rw [chartPullZero_mem (alpha : M) f hzt, scalarOnE_def]
  unfold chartDensityOnE
  rw [hinv, boundaryInclusion_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem Real _ hxs]
  ring

end DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
