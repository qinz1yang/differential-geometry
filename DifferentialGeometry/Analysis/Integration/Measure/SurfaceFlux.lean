module

public import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
public import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
public import DifferentialGeometry.Geometry.Boundary.EuclideanHalfSpaceOrientation
public import DifferentialGeometry.Geometry.Boundary.SurfaceMeasure

@[expose] public section

section

open MeasureTheory

open Bundle Manifold
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Integration.Measure

open DifferentialGeometry.Analysis.Integration.Measure.Chart

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]

private noncomputable def boundaryChartBilinForm
    (g : SmoothRiemannianMetric I M) (alpha x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    LinearMap.BilinForm Real hI.boundaryE :=
  (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetricInner g x).toBilinForm.comp
    ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x).toLinearMap
    ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x).toLinearMap

private theorem boundaryChartBilinForm_toMatrix_chartModelBasis
    (g : SmoothRiemannianMetric I M) (alpha x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    LinearMap.BilinForm.toMatrix (chartModelBasis hI.boundaryE) (boundaryChartBilinForm g alpha x) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha x := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  rfl

private theorem boundaryChartBilinForm_toMatrix_finBasis
    (g : SmoothRiemannianMetric I M) (alpha x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (hx : x ∈ (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).baseSet) :
    LinearMap.BilinForm.toMatrix (Module.finBasis Real hI.boundaryE)
        (boundaryChartBilinForm g alpha x) = DifferentialGeometry.Geometry.Boundary.Metric.boundaryGramMatrix g alpha x := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  change DifferentialGeometry.Geometry.Boundary.Metric.inducedMetricInner g x
      ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x
        (Module.finBasis Real hI.boundaryE i))
      ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).symmL Real x
        (Module.finBasis Real hI.boundaryE j)) = _
  simp only [Trivialization.symmL_apply _ hx, DifferentialGeometry.Geometry.Boundary.Metric.boundaryGramMatrix_apply,
    DifferentialGeometry.Geometry.Boundary.Metric.boundaryChartBasisVecFiber]

theorem chartDensity_inducedMetric_eq_abs_det_mul_sqrt_boundaryGramMatrix
    (g : SmoothRiemannianMetric I M) (alpha x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (hx : x ∈ (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).baseSet) :
    chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha x =
      |(Module.finBasis Real hI.boundaryE).det (chartModelBasis hI.boundaryE)| *
        Real.sqrt (DifferentialGeometry.Geometry.Boundary.Metric.boundaryGramMatrix g alpha x).det := by
  have h := (boundaryChartBilinForm g alpha x).sqrt_det_toMatrix_basis_change
    (Module.finBasis Real hI.boundaryE) (chartModelBasis hI.boundaryE)
  rw [boundaryChartBilinForm_toMatrix_chartModelBasis,
    boundaryChartBilinForm_toMatrix_finBasis g alpha x hx] at h
  exact h

local instance instMeasurableSpaceBoundaryDensity : MeasurableSpace hI.boundaryE := borel hI.boundaryE
local instance instBorelSpaceBoundaryDensity : BorelSpace hI.boundaryE := ⟨rfl⟩

theorem chartDensity_inducedMetric_smul_modelHaar_eq_sqrt_boundaryGramMatrix_smul_addHaar
    (g : SmoothRiemannianMetric I M) (alpha x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (hx : x ∈ (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) alpha).baseSet) :
    ENNReal.ofReal (chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha x) • modelHaar (E := hI.boundaryE) =
      ENNReal.ofReal (Real.sqrt (DifferentialGeometry.Geometry.Boundary.Metric.boundaryGramMatrix g alpha x).det) •
        (Module.finBasis Real hI.boundaryE).addHaar := by
  have h := (boundaryChartBilinForm g alpha x).sqrt_det_smul_addHaar_eq
    (chartModelBasis hI.boundaryE) (Module.finBasis Real hI.boundaryE)
  rw [boundaryChartBilinForm_toMatrix_chartModelBasis,
    boundaryChartBilinForm_toMatrix_finBasis g alpha x hx] at h
  exact h

local instance SurfaceFlux.BoundaryDensity.instMeasurableSpaceBoundaryManifold : MeasurableSpace (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) := borel (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
private local instance : BorelSpace (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) := ⟨rfl⟩

theorem chartLocalMeasure_inducedMetric_eq_map_withDensity_boundaryGramMatrix
    (g : SmoothRiemannianMetric I M) (alpha : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    chartLocalMeasure (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha =
      MeasureTheory.Measure.map (extChartAt hI.boundaryI alpha).symm
        (((Module.finBasis Real hI.boundaryE).addHaar.restrict
          (extChartAt hI.boundaryI alpha).target).withDensity
          (fun y => ENNReal.ofReal (Real.sqrt
            (DifferentialGeometry.Geometry.Boundary.Metric.boundaryGramMatrix g alpha ((extChartAt hI.boundaryI alpha).symm y)).det))) := by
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

local instance SurfaceFlux.BoundaryDensity.euclideanMeasurableSpace (i : Type*) :
    MeasurableSpace (EuclideanSpace Real i) := borel _
local instance SurfaceFlux.BoundaryDensity.euclideanBorelSpace (i : Type*) :
    BorelSpace (EuclideanSpace Real i) := ⟨rfl⟩

variable {n : Nat} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ M]

local notation "J" => modelWithCornersEuclideanHalfSpace (n + 1)
local notation "K" => DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModel J
local notation "EB" => DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModelE J

theorem modelHaarScalarFactor_mul_chartDensity_chart_euclideanHalfSpace_eq_normal_mul_induced
    (g : SmoothRiemannianMetric J M) (alpha x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M)
    (hx : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source) :
    (MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
        chartDensity g (alpha : M) (x : M) =
      Real.sqrt (g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardDirAt (M := M) g alpha x)
        (DifferentialGeometry.Geometry.Boundary.Normal.outwardDirAt (M := M) g alpha x)) *
        ((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
          chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha x) := by
  let : IsManifold K ∞ (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.isManifold
  have hnonneg : 0 ≤ g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardDirAt (M := M) g alpha x)
      (DifferentialGeometry.Geometry.Boundary.Normal.outwardDirAt (M := M) g alpha x) := by
    by_cases h : DifferentialGeometry.Geometry.Boundary.Normal.outwardDirAt (M := M) g alpha x = 0
    · rw [h, map_zero]
    · exact (g.pos (x : M) _ h).le
  have ha := modelHaarScalarFactor_mul_chartDensity g (alpha : M) (x : M)
    (EuclideanSpace.basisFun (Fin (n + 1)) Real)
  have hb := modelHaarScalarFactor_mul_chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha x
    (EuclideanSpace.basisFun (Fin n) Real)
  simp only [EuclideanSpace.basisFun_apply] at ha hb
  rw [ha, hb, DifferentialGeometry.Geometry.Boundary.Model.det_gram_chart_euclideanHalfSpace_eq_normal_sq_mul_det_induced g alpha x hx,
    Real.sqrt_mul hnonneg]
  congr 3
  ext i j
  simp only [Matrix.of_apply]
  congr 2
  · exact congrArg ((trivializationAt EB (TangentSpace K) alpha).symmL Real x)
      (EuclideanSpace.basisFun_apply (Fin n) Real i).symm
  · exact (EuclideanSpace.basisFun_apply (Fin n) Real j).symm

theorem modelHaarScalarFactor_mul_inducedDensity_mul_outwardNormal_inner_chart_euclideanHalfSpace
    (g : SmoothRiemannianMetric J M) (alpha x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M)
    (hx : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source)
    (v : TangentSpace J (x : M)) :
    ((MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
        chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha x) *
        g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) v =
      -(((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
          chartDensity g (alpha : M) (x : M)) *
        ((trivializationAt (EuclideanSpace Real (Fin (n + 1))) (TangentSpace J)
          (alpha : M)).continuousLinearMapAt Real (x : M) v) 0) := by
  rw [modelHaarScalarFactor_mul_chartDensity_chart_euclideanHalfSpace_eq_normal_mul_induced g alpha x hx,
    DifferentialGeometry.Geometry.Boundary.outwardNormal_inner_chart_euclideanHalfSpace_eq_neg_sqrt_mul_head g alpha x hx]
  ring

theorem modelHaarScalarFactor_mul_chartDensity_euclideanHalfSpace_eq_normal_mul_induced
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace (n + 1)) M)
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace (n + 1)) M) :
    (MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
        chartDensity g (x : M) (x : M) =
      Real.sqrt (g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardDir (M := M) g x) (DifferentialGeometry.Geometry.Boundary.Normal.outwardDir (M := M) g x)) *
        ((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
          chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) x x) := by
  simpa only [DifferentialGeometry.Geometry.Boundary.Normal.outwardDirAt_self] using
    modelHaarScalarFactor_mul_chartDensity_chart_euclideanHalfSpace_eq_normal_mul_induced
      g x x (mem_chart_source _ _)

theorem modelHaarScalarFactor_mul_inducedDensity_mul_outwardNormal_inner_euclideanHalfSpace
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace (n + 1)) M)
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace (n + 1)) M)
    (v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) (x : M)) :
    ((MeasureTheory.Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
        chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) x x) *
        g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) v =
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

end DifferentialGeometry.Analysis.Integration.Measure

end

noncomputable section

open Set Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Integration.Measure

open DifferentialGeometry.Analysis.Integration.Measure.Chart

variable {n : Nat} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local notation "J" => modelWithCornersEuclideanHalfSpace (n + 1)
local notation "K" => DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModel J
local notation "HB" => DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModelH J

private local instance : Nonempty HB := ⟨(0 : EuclideanSpace Real (Fin n))⟩
local instance SurfaceFlux.euclideanMeasurableSpace (i : Type*) :
    MeasurableSpace (EuclideanSpace Real i) := borel _
local instance SurfaceFlux.euclideanBorelSpace (i : Type*) :
    BorelSpace (EuclideanSpace Real i) := ⟨rfl⟩
local instance instMeasurableSpaceSurfaceFlux : MeasurableSpace (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) := borel _
private local instance : BorelSpace (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) := ⟨rfl⟩

theorem integral_surfaceMeasure_flux_eq_integral_chart_density
    (g : SmoothRiemannianMetric J M) (alpha : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M)
    (V : (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) → TangentSpace J (x : M))
    {f : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M → Real} (hf : HasCompactSupport f)
    (hs : tsupport f ⊆ {x | (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source})
    (hm : AEStronglyMeasurable
      (fun x => f x * g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) (V x))
      (chartLocalMeasure (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha)) :
    ∫ x, f x * g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) (V x) ∂DifferentialGeometry.Geometry.Boundary.surfaceMeasure g =
      -∫ z in (extChartAt K alpha).target,
        ((MeasureTheory.Measure.addHaarScalarFactor
          (modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) volume : Real) *
          chartDensity g (alpha : M) (((extChartAt K alpha).symm z : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) : M)) *
          f ((extChartAt K alpha).symm z) *
          ((trivializationAt (EuclideanSpace Real (Fin (n + 1))) (TangentSpace J)
            (alpha : M)).continuousLinearMapAt Real
              (((extChartAt K alpha).symm z : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) : M)
              (V ((extChartAt K alpha).symm z))) 0
              ∂(volume : MeasureTheory.Measure (EuclideanSpace Real (Fin n))) := by
  let : IsManifold K ∞ (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.isManifold
  let F : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M → Real :=
    fun x => f x * g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) (V x)
  have hFc : HasCompactSupport F := hf.mul_right
  have hFs : tsupport F ⊆ (chartAt HB alpha).source := by
    intro x hx
    have hxf := tsupport_mul_subset_left hx
    change x ∈ (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart (I := J) alpha).source
    rw [DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart_eq_boundaryChart]
    exact hs hxf
  rw [DifferentialGeometry.Geometry.Boundary.surfaceMeasure_def]
  change (∫ x, F x ∂Riemannian.riemannianVolumeMeasure (I := K) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g)) = _
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha hFc hFs hm]
  rw [(modelHaar (E := EuclideanSpace Real (Fin n))).isAddLeftInvariant_eq_smul volume,
    MeasureTheory.Measure.restrict_smul, integral_smul_nnreal_measure]
  change (MeasureTheory.Measure.addHaarScalarFactor
    (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) * _ = _
  rw [← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun (Riemannian.measurableSet_extChartAt_target alpha)
  intro z hz
  let x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M := (extChartAt K alpha).symm z
  have hxs : x ∈ (chartAt HB alpha).source := by
    simpa only [extChartAt_source] using (extChartAt K alpha).map_target hz
  have hx : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source := by
    change x ∈ (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart (I := J) alpha).source at hxs
    rw [DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart_eq_boundaryChart] at hxs
    exact hxs
  have h := modelHaarScalarFactor_mul_inducedDensity_mul_outwardNormal_inner_chart_euclideanHalfSpace
    g alpha x hx (V x)
  change (MeasureTheory.Measure.addHaarScalarFactor
    (modelHaar (E := EuclideanSpace Real (Fin n))) volume : Real) *
    (chartDensity (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha x *
      (f x * g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal g x) (V x))) = _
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
    (g : SmoothRiemannianMetric J M) (alpha : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M)
    (X : Cₛ^∞⟮J; V, (TangentSpace J : M → Type _)⟯)
    {f : M → Real} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source) :
    ∫ x, f (x : M) * g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) (X (x : M))
        ∂DifferentialGeometry.Geometry.Boundary.surfaceMeasure g =
      -((MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := V)) volume : Real) *
        ∫ z : Fin n → Real,
          DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := J) (alpha : M) f (WithLp.toLp 2 (Fin.cons 0 z)) *
          chartDensityOnE g (alpha : M) (WithLp.toLp 2 (Fin.cons 0 z)) *
          ((trivializationAt V (TangentSpace J) (alpha : M))
            ⟨(extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)),
              X ((extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)))⟩).2 0) := by
  have hbc : HasCompactSupport (fun x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M => f (x : M)) :=
    DifferentialGeometry.Geometry.Boundary.Manifold.hasCompactSupport_comp_boundaryInclusion hc
  have hbs : tsupport (fun x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M => f (x : M)) ⊆
      {x | (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source} := by
    intro x hx
    exact hs (tsupport_comp_subset_preimage f continuous_subtype_val hx)
  have hcont : Continuous (fun x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M => f (x : M) *
      g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal g x) (X (x : M))) :=
    (hf.comp (continuous_subtype_val :
      Continuous (fun x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M => (x : M)))).mul
      (DifferentialGeometry.Geometry.Boundary.continuous_outwardNormal_inner_smoothSection g X)
  have hm : AEStronglyMeasurable
      (fun x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M => f (x : M) *
        g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal g x) (X (x : M)))
      (chartLocalMeasure (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric g) alpha) :=
    hcont.measurable.aestronglyMeasurable
  rw [integral_surfaceMeasure_flux_eq_integral_chart_density
    g alpha (fun x => X (x : M)) hbc hbs hm]
  congr 1
  let F : W → Real := fun z =>
    DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := J) (alpha : M) f (DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM (n + 1) z) *
    chartDensityOnE g (alpha : M) (DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM (n + 1) z) *
    ((trivializationAt V (TangentSpace J) (alpha : M))
      ⟨(extChartAt J (alpha : M)).symm (DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM (n + 1) z),
        X ((extChartAt J (alpha : M)).symm
          (DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM (n + 1) z))⟩).2 0
  have hFi : (∫ z : W, F z ∂(volume : MeasureTheory.Measure W)) =
      ∫ z : Fin n → Real,
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := J) (alpha : M) f (WithLp.toLp 2 (Fin.cons 0 z)) *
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
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := J) (alpha : M) f (WithLp.toLp 2 (Fin.cons 0 z)) *
        chartDensityOnE g (alpha : M) (WithLp.toLp 2 (Fin.cons 0 z)) *
        ((trivializationAt V (TangentSpace J) (alpha : M))
          ⟨(extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)),
            X ((extChartAt J (alpha : M)).symm (WithLp.toLp 2 (Fin.cons 0 z)))⟩).2 0 := by
      dsimp only [F]
      rw [DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM_succ_apply]
    rw [← h]
    apply integral_congr_ae
    filter_upwards with z
    exact hFincl (WithLp.toLp 2 z)
  rw [← hFi, ← integral_const_mul]
  have hzero : ∀ z : W, z ∉ (extChartAt K alpha).target → F z = 0 := by
    intro z hz
    have hz' : DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM (n + 1) z ∉
        (extChartAt J (alpha : M)).target :=
      fun h => hz ((DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM_mem_extChartAt_target_iff alpha z).mp h)
    simp only [F, DifferentialGeometry.Geometry.Operator.chartPullZero_nmem (alpha : M) f hz', zero_mul]
  have hrestrict := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : MeasureTheory.Measure W))
    (f := fun z => (MeasureTheory.Measure.addHaarScalarFactor
      (modelHaar (E := V)) volume : Real) * F z)
    (fun z hz => by rw [hzero z hz, mul_zero])
  rw [← hrestrict]
  apply setIntegral_congr_fun (Riemannian.measurableSet_extChartAt_target alpha)
  intro z hz
  have hzt := (DifferentialGeometry.Geometry.Boundary.Model.inclEuclideanCLM_mem_extChartAt_target_iff alpha z).mpr hz
  have hinv := DifferentialGeometry.Geometry.Boundary.Model.extChartAt_symm_inclEuclideanCLM_eq_boundaryInclusion alpha hz
  have hxs : (((extChartAt K alpha).symm z : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M) : M) ∈
      (trivializationAt V (TangentSpace J) (alpha : M)).baseSet := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    have h := (extChartAt J (alpha : M)).map_target hzt
    rw [hinv, extChartAt_source] at h
    exact h
  dsimp only [F]
  rw [DifferentialGeometry.Geometry.Operator.chartPullZero_mem (alpha : M) f hzt, DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_def]
  unfold chartDensityOnE
  rw [hinv, DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem Real _ hxs]
  ring

end DifferentialGeometry.Analysis.Integration.Measure
