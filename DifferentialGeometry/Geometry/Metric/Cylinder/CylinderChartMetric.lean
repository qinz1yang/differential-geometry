module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Product
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Koszul
public import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
public import DifferentialGeometry.Geometry.Metric.Coordinates.LowerAllUpperIndices

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Metric.Cylinder

open _root_.Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.Coordinates
  (chartCoordCLM chartGramBilin chartGramBilin_eq_innerJinv)
open DifferentialGeometry.TensorMetric (modelInnerAt_apply)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

abbrev CylinderChartMetric.SphereModel := EuclideanSpace ℝ (Fin 2)
abbrev CylinderChartMetric.CylinderModel := CylinderChartMetric.SphereModel × ℝ

private local instance cylinderSphereOneNormedGroup : NormedAddCommGroup (CylinderChartMetric.SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderSphereOneNormedSpace : NormedSpace ℝ (CylinderChartMetric.SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderSphereTwoNormedGroup : NormedAddCommGroup (CylinderChartMetric.SphereModel →L[ℝ] CylinderChartMetric.SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderSphereTwoNormedSpace : NormedSpace ℝ (CylinderChartMetric.SphereModel →L[ℝ] CylinderChartMetric.SphereModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderOneNormedGroup : NormedAddCommGroup (CylinderChartMetric.CylinderModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderOneNormedSpace : NormedSpace ℝ (CylinderChartMetric.CylinderModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderTwoNormedGroup : NormedAddCommGroup (CylinderChartMetric.CylinderModel →L[ℝ] CylinderChartMetric.CylinderModel →L[ℝ] ℝ) := inferInstance
private local instance cylinderTwoNormedSpace : NormedSpace ℝ (CylinderChartMetric.CylinderModel →L[ℝ] CylinderChartMetric.CylinderModel →L[ℝ] ℝ) := inferInstance

private theorem cylinder_chart_source (p x : SpatialNeckCylinder)
    (hx : x.1 ∈ (chartAt CylinderChartMetric.SphereModel p.1).source) :
    x ∈ (chartAt (ModelProd CylinderChartMetric.SphereModel ℝ) p).source := by
  exact ⟨hx, mem_univ x.2⟩

private theorem cylinder_mfderiv_prodMap_space (x : SpatialNeckCylinder)
    (f : SpatialNeckSphere → CylinderChartMetric.SphereModel)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, CylinderChartMetric.SphereModel) f x.1) :
    mfderiv SpatialNeckCylinderModel 𝓘(ℝ, CylinderChartMetric.CylinderModel) (Prod.map f id) x =
      (mfderiv (𝓡 2) 𝓘(ℝ, CylinderChartMetric.SphereModel) f x.1).prodMap
        (ContinuousLinearMap.id ℝ ℝ) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [mfderiv_prodMap hf mdifferentiableAt_id, mfderiv_id]
  rfl

theorem cylinder_trivToE (p x : SpatialNeckCylinder)
    (hx : x.1 ∈ (chartAt CylinderChartMetric.SphereModel p.1).source)
    (v : TangentSpace SpatialNeckCylinderModel x) :
    trivToE (I := SpatialNeckCylinderModel) p x v =
      (trivToE (I := 𝓡 2) p.1 x.1 v.1, v.2) := by
  have hprod := cylinder_chart_source p x hx
  have hfun : (extChartAt SpatialNeckCylinderModel p : SpatialNeckCylinder → CylinderChartMetric.CylinderModel) =
      Prod.map (extChartAt (𝓡 2) p.1) id := by
    rw [extChartAt_prod]
    rfl
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hprod, hfun]
  rw [cylinder_mfderiv_prodMap_space x _ (mdifferentiableAt_extChartAt hx)]
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  rfl

theorem cylinder_trivFromE (p x : SpatialNeckCylinder)
    (hx : x.1 ∈ (chartAt CylinderChartMetric.SphereModel p.1).source) (v : CylinderChartMetric.CylinderModel) :
    trivFromE (I := SpatialNeckCylinderModel) p x v =
      (trivFromE (I := 𝓡 2) p.1 x.1 v.1, v.2) := by
  have hprod : x ∈ (trivializationAt CylinderChartMetric.CylinderModel
      (TangentSpace SpatialNeckCylinderModel) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact cylinder_chart_source p x hx
  have hsphere : x.1 ∈ (trivializationAt CylinderChartMetric.SphereModel (TangentSpace (𝓡 2)) p.1).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hx
  let w := trivFromE (I := SpatialNeckCylinderModel) p x v
  have hpair : (trivToE (I := 𝓡 2) p.1 x.1 w.1, w.2) = v :=
    (cylinder_trivToE p x hx w).symm.trans
      ((trivializationAt CylinderChartMetric.CylinderModel (TangentSpace (SpatialNeckCylinderModel)) (p)).continuousLinearMapAt_symmL (R := ℝ) hprod v)
  have hsecond := congrArg (fun z : CylinderChartMetric.CylinderModel => z.2) hpair
  change (w : CylinderChartMetric.CylinderModel) = (trivFromE (I := 𝓡 2) p.1 x.1 v.1, v.2)
  apply Prod.ext
  · have hh := congrArg (trivFromE (I := 𝓡 2) p.1 x.1) (congrArg Prod.fst hpair)
    exact ((trivializationAt CylinderChartMetric.SphereModel (TangentSpace (𝓡 2)) (p.1)).symmL_continuousLinearMapAt (R := ℝ) hsphere w.1).symm.trans hh
  · exact hsecond

theorem shrinkingCylinder_chartGramBilin (s : ℝ) (hs : s < 1)
    (p x : SpatialNeckCylinder) (hx : x.1 ∈ (chartAt CylinderChartMetric.SphereModel p.1).source) :
    chartGramBilin (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p x =
      lineProductMetricForm
        (chartGramBilin (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1 x.1)
        (2 * (1 - s)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  calc
    _ = (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs).inner x
        (trivFromE (I := SpatialNeckCylinderModel) p x v)
        (trivFromE (I := SpatialNeckCylinderModel) p x w) := by
      simp only [chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    _ = 2 * (1 - s) *
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x.1
          (trivFromE (I := 𝓡 2) p.1 x.1 v.1) (trivFromE (I := 𝓡 2) p.1 x.1 w.1) +
        v.2 * w.2 := by
      rw [cylinder_trivFromE p x hx v, cylinder_trivFromE p x hx w]
      exact Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner s hs x.1 x.2 _ _ v.2 w.2
    _ = _ := by
      simp only [lineProductMetricForm_apply, chartGramBilin_eq_innerJinv,
        modelInnerAt_apply, chartJinv_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem shrinkingCylinder_chartGramBilin_in_coordinates (s : ℝ) (hs : s < 1)
    (p : SpatialNeckCylinder) (y : CylinderChartMetric.CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) :
    chartGramBilin (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p
        ((extChartAt SpatialNeckCylinderModel p).symm y) =
      lineProductMetricForm
        (chartGramBilin (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
          p.1 ((extChartAt (𝓡 2) p.1).symm y.1)) (2 * (1 - s)) := by
  have hsource := (extChartAt SpatialNeckCylinderModel p).map_target hy
  rw [extChartAt_source] at hsource
  have hx : ((extChartAt SpatialNeckCylinderModel p).symm y).1 ∈
      (chartAt CylinderChartMetric.SphereModel p.1).source := hsource.1
  have hform := shrinkingCylinder_chartGramBilin s hs p _ hx
  have hfst : ((extChartAt SpatialNeckCylinderModel p).symm y).1 =
      (extChartAt (𝓡 2) p.1).symm y.1 := by
    rw [extChartAt_prod]
    rfl
  rw [hfst] at hform
  exact hform

theorem shrinkingCylinder_chartGramBilin_hasFDerivAt (s : ℝ) (hs : s < 1)
    (p : SpatialNeckCylinder) (y : CylinderChartMetric.CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) :
    HasFDerivAt (fun u => chartGramBilin (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p
        ((extChartAt SpatialNeckCylinderModel p).symm u))
      (lineProductMetricDerivative
        (fderiv ℝ (fun u => chartGramBilin
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1
          ((extChartAt (𝓡 2) p.1).symm u)) y.1) (2 * (1 - s))) y := by
  have hyprod := hy
  rw [extChartAt_prod] at hyprod
  have hysphere : y.1 ∈ interior (extChartAt (𝓡 2) p.1).target := by
    rw [(isOpen_extChartAt_target (I := 𝓡 2) p.1).interior_eq]
    exact hyprod.1
  have hB := chartGramBilin_extChartAt_symm_differentiableAt_of_mem_interior_target
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1 hysphere
  apply (hasFDerivAt_lineProductMetricForm (x := y) hB.hasFDerivAt (2 * (1 - s))).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := SpatialNeckCylinderModel) p).mem_nhds hy]
    with u hu
  exact shrinkingCylinder_chartGramBilin_in_coordinates s hs p u hu

theorem shrinkingCylinder_chartGramBilin_fderiv (s : ℝ) (hs : s < 1)
    (p : SpatialNeckCylinder) (y : CylinderChartMetric.CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) :
    fderiv ℝ (fun u => chartGramBilin (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p
        ((extChartAt SpatialNeckCylinderModel p).symm u)) y =
      lineProductMetricDerivative
        (fderiv ℝ (fun u => chartGramBilin
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1
          ((extChartAt (𝓡 2) p.1).symm u)) y.1) (2 * (1 - s)) :=
  (shrinkingCylinder_chartGramBilin_hasFDerivAt s hs p y hy).fderiv

end DifferentialGeometry.Geometry.Metric.Cylinder
