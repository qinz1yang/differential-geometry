module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChristoffelContraction
public import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderScalarNormalization
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderConnection
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.MetricScalar

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates
open _root_.Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Cylinder
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

private abbrev CylinderCurvature.SphereModel := EuclideanSpace ℝ (Fin 2)
private abbrev CylinderCurvature.CylinderModel := CylinderCurvature.SphereModel × ℝ
local notation "sphereMetric" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

private theorem cylinder_centeredChartTangentEquiv
    (p : SpatialNeckCylinder) (v : TangentSpace SpatialNeckCylinderModel p) :
    centeredChartTangentEquiv (I := SpatialNeckCylinderModel) p v =
      (centeredChartTangentEquiv (I := 𝓡 2) p.1 v.1, v.2) := by
  exact (trivToE_self_apply (I := SpatialNeckCylinderModel) p v).symm.trans
    ((Metric.Cylinder.cylinder_trivToE p p (mem_chart_source CylinderCurvature.SphereModel p.1) v).trans
      (congrArg (fun w : CylinderCurvature.SphereModel => (w, v.2))
        (trivToE_self_apply (I := 𝓡 2) p.1 v.1)))

private theorem sphere_contraction_differentiableAt
    (p : SpatialNeckSphere) (y : CylinderCurvature.SphereModel)
    (hy : y ∈ (extChartAt (𝓡 2) p).target) (v w : CylinderCurvature.SphereModel) :
    DifferentiableAt ℝ (chartChristoffelContraction sphereMetric p v w) y := by
  classical
  have hyint : y ∈ interior (extChartAt (𝓡 2) p).target := by
    rw [(isOpen_extChartAt_target (I := 𝓡 2) p).interior_eq]
    exact hy
  have hd (i j k : Fin (Module.finrank ℝ CylinderCurvature.SphereModel)) :
      DifferentiableAt ℝ (chartChristoffel sphereMetric p i j k) y :=
    ((chartChristoffel_contDiffOn_interior sphereMetric p i j k).contDiffAt
      (isOpen_interior.mem_nhds hyint)).differentiableAt (by simp)
  unfold chartChristoffelContraction
  apply DifferentiableAt.fun_sum
  intro k _
  apply DifferentiableAt.smul_const
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((hd i j k).mul_const (chartCoord i v)).mul_const (chartCoord j w)

private theorem shrinkingCylinder_contraction_fderiv
    (s : ℝ) (hs : s < 1) (p : SpatialNeckCylinder) (y : CylinderCurvature.CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) (v w u : CylinderCurvature.CylinderModel) :
    fderiv ℝ (chartChristoffelContraction (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p v w) y u =
      (fderiv ℝ (chartChristoffelContraction sphereMetric p.1 v.1 w.1) y.1 u.1, 0) := by
  have hyprod := hy
  rw [extChartAt_prod] at hyprod
  have hlocal : chartChristoffelContraction (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p v w =ᶠ[𝓝 y]
      (fun z : CylinderCurvature.CylinderModel => (chartChristoffelContraction sphereMetric p.1 v.1 w.1 z.1, (0 : ℝ))) := by
    filter_upwards [(isOpen_extChartAt_target (I := SpatialNeckCylinderModel) p).mem_nhds hy]
      with z hz
    exact shrinkingCylinder_chartChristoffelContraction s hs p z hz v w
  have hd := ((sphere_contraction_differentiableAt p.1 y.1 hyprod.1 v.1 w.1).hasFDerivAt.comp y
    hasFDerivAt_fst).prodMk (hasFDerivAt_const (0 : ℝ) y)
  rw [hlocal.fderiv_eq]
  have heq := DFunLike.congr_fun hd.fderiv u
  simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', Function.comp_def, zero_apply] using heq

private def curvatureExpression {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E → E → E) (y v w u : E) : E :=
  fderiv ℝ (G u w) y v - fderiv ℝ (G u v) y w + G v (G u w y) y - G w (G u v y) y

private theorem native_curvature_expression
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (X Y Z : TangentSpace I p) :
    centeredChartTangentEquiv (I := I) p (chartRiemannCLM g p X Y Z) =
      curvatureExpression (chartChristoffelContraction g p) (extChartAt I p p)
        (centeredChartTangentEquiv (I := I) p X)
        (centeredChartTangentEquiv (I := I) p Y)
        (centeredChartTangentEquiv (I := I) p Z) := by
  simpa only [curvatureExpression, ContinuousLinearEquiv.symm_apply_apply] using
    chartRiemannCLM_model_eq_contractions g p
      (centeredChartTangentEquiv (I := I) p X)
      (centeredChartTangentEquiv (I := I) p Y)
      (centeredChartTangentEquiv (I := I) p Z)

private theorem cylinder_curvature_expression
    (s : ℝ) (hs : s < 1) (p : SpatialNeckCylinder) (y : CylinderCurvature.CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) (v w u : CylinderCurvature.CylinderModel) :
    curvatureExpression (chartChristoffelContraction (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p)
        y v w u =
      (curvatureExpression (chartChristoffelContraction sphereMetric p.1) y.1 v.1 w.1 u.1, 0) := by
  simp only [curvatureExpression, shrinkingCylinder_contraction_fderiv s hs p y hy,
    shrinkingCylinder_chartChristoffelContraction s hs p y hy,
    Prod.sub_def, Prod.add_def, sub_zero, add_zero]

private theorem shrinkingCylinder_chartRiemannCLM
    (s : ℝ) (hs : s < 1) (p : SpatialNeckCylinder)
    (X Y Z : TangentSpace SpatialNeckCylinderModel p) :
    chartRiemannCLM (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p X Y Z =
      (chartRiemannCLM sphereMetric p.1 X.1 Y.1 Z.1, 0) := by
  let y := extChartAt SpatialNeckCylinderModel p p
  have hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target :=
    (extChartAt SpatialNeckCylinderModel p).map_source (mem_extChartAt_source p)
  have hyfst : y.1 = extChartAt (𝓡 2) p.1 p.1 := by
    dsimp only [y]
    rw [extChartAt_prod]
    rfl
  have hc := native_curvature_expression (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p X Y Z
  have hS := native_curvature_expression sphereMetric p.1 X.1 Y.1 Z.1
  have hYZ : ((centeredChartTangentEquiv (I := SpatialNeckCylinderModel) p Y,
      centeredChartTangentEquiv (I := SpatialNeckCylinderModel) p Z) : CylinderCurvature.CylinderModel × CylinderCurvature.CylinderModel) =
      ((centeredChartTangentEquiv (I := 𝓡 2) p.1 Y.1, Y.2),
        (centeredChartTangentEquiv (I := 𝓡 2) p.1 Z.1, Z.2)) :=
    Prod.ext (cylinder_centeredChartTangentEquiv p Y) (cylinder_centeredChartTangentEquiv p Z)
  have hcoords := congrArg₂
    (fun v : CylinderCurvature.CylinderModel => fun wu : CylinderCurvature.CylinderModel × CylinderCurvature.CylinderModel =>
      curvatureExpression (chartChristoffelContraction (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p)
        y v wu.1 wu.2)
    (cylinder_centeredChartTangentEquiv p X)
    hYZ
  have hmodel := cylinder_curvature_expression s hs p y hy
    (centeredChartTangentEquiv (I := 𝓡 2) p.1 X.1, X.2)
    (centeredChartTangentEquiv (I := 𝓡 2) p.1 Y.1, Y.2)
    (centeredChartTangentEquiv (I := 𝓡 2) p.1 Z.1, Z.2)
  have htime := congrArg
    (fun z : CylinderCurvature.SphereModel =>
      (curvatureExpression (chartChristoffelContraction sphereMetric p.1) z
        (centeredChartTangentEquiv (I := 𝓡 2) p.1 X.1)
        (centeredChartTangentEquiv (I := 𝓡 2) p.1 Y.1)
        (centeredChartTangentEquiv (I := 𝓡 2) p.1 Z.1), (0 : ℝ))) hyfst
  exact (centeredChartTangentEquiv (I := SpatialNeckCylinderModel) p).injective
    (hc.trans (hcoords.trans (hmodel.trans (htime.trans
      ((congrArg (fun v : CylinderCurvature.SphereModel => (v, (0 : ℝ))) hS.symm).trans
        (cylinder_centeredChartTangentEquiv p
          (chartRiemannCLM sphereMetric p.1 X.1 Y.1 Z.1, 0)).symm)))))

private theorem shrinkingCylinder_metricRm04StdAt
    (s : ℝ) (hs : s < 1) (p : SpatialNeckCylinder)
    (X Y Z W : TangentSpace SpatialNeckCylinderModel p) :
    metricRm04StandardAt (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p X Y Z W =
      (2 * (1 - s)) * metricRm04StandardAt sphereMetric p.1 X.1 Y.1 Z.1 W.1 := by
  erw [metricRm04StandardAt_eq_chartRiemannCLM, shrinkingCylinder_chartRiemannCLM,
    metricRm04StandardAt_eq_chartRiemannCLM]
  rcases p with ⟨y, z⟩
  rcases W with ⟨w, a⟩
  erw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner]
  simp only [mul_zero, add_zero]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

local notation "SphereTwo" => SpatialNeckSphere
local notation "sphereMetric" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

private local instance cylinderScalarNativeSphereC1 : IsManifold (𝓡 2) 1 SphereTwo :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance cylinderScalarNativeCylinderC1 :
    IsManifold SpatialNeckCylinderModel 1 SpatialNeckCylinder :=
  IsManifold.of_le (n := ∞) (by decide)

private def cylinder_scalar_basis {Idx : Type*} {x : SphereTwo}
    (b : Module.Basis Idx ℝ (TangentSpace (𝓡 2) x)) (s : ℝ) :
    Module.Basis (Idx ⊕ Unit) ℝ (TangentSpace SpatialNeckCylinderModel (x, s)) := by
  with_unfolding_all exact b.prod (Module.Basis.singleton Unit ℝ)

private theorem cylinder_scalar_basis_inl {Idx : Type*} {x : SphereTwo}
    (b : Module.Basis Idx ℝ (TangentSpace (𝓡 2) x)) (s : ℝ) (i : Idx) :
    cylinder_scalar_basis b s (Sum.inl i) = (b i, 0) :=
  Prod.ext (b.prod_apply_inl_fst (Module.Basis.singleton Unit ℝ) i)
    (b.prod_apply_inl_snd (Module.Basis.singleton Unit ℝ) i)

private theorem cylinder_scalar_basis_inr {Idx : Type*} {x : SphereTwo}
    (b : Module.Basis Idx ℝ (TangentSpace (𝓡 2) x)) (s : ℝ) (i : Unit) :
    cylinder_scalar_basis b s (Sum.inr i) = (0, 1) :=
  Prod.ext (b.prod_apply_inr_fst (Module.Basis.singleton Unit ℝ) i)
    ((b.prod_apply_inr_snd (Module.Basis.singleton Unit ℝ) i).trans
      (Module.Basis.singleton_apply Unit ℝ i))

private theorem cylinder_scalar_native_from_connection (p : SpatialNeckCylinder) :
    metricScalarAt Metric.Cylinder.doubleSphereCylinderMetric p = 1 := by
  classical
  rcases p with ⟨x, s⟩
  let h := scaleMetric 2 (by norm_num) sphereMetric
  let gP := Metric.Cylinder.doubleSphereCylinderMetric
  have hproduct (y : SphereTwo) (z : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ) :
      gP.inner (y, z) (v, a) (w, c) = h.inner y v w + a * c := by
    rw [scaleMetric_inner]
    exact DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_inner y z v w a c
  obtain ⟨b, hb⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := 𝓡 2) h x
  let Idx := Fin (Module.finrank ℝ (TangentSpace (𝓡 2) x))
  let bP := cylinder_scalar_basis b s
  have hbP : ∀ i j, gP.inner (x, s) (bP i) (bP j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [bP, cylinder_scalar_basis_inl, Sum.inl.injEq]
      exact (hproduct x s (b i) (b j) 0 0).trans
        (by simpa only [zero_mul, add_zero] using hb i j)
    · simp only [bP, cylinder_scalar_basis_inl, cylinder_scalar_basis_inr,
        Sum.inl_ne_inr, ↓reduceIte]
      exact (hproduct x s (b i) 0 0 1).trans (by simp)
    · simp only [bP, cylinder_scalar_basis_inl, cylinder_scalar_basis_inr,
        Sum.inr_ne_inl, ↓reduceIte]
      exact (hproduct x s 0 (b j) 1 0).trans (by simp)
    · simp only [bP, cylinder_scalar_basis_inr, Subsingleton.elim i j, ↓reduceIte]
      exact (hproduct x s 0 0 1 1).trans (by simp)
  have hRm (i j : Idx ⊕ Unit) :
      metricRm04At gP (x, s) (vec4 (bP j) (bP i) (bP i) (bP j)) =
        metricRm04At h x (vec4 (bP j).1 (bP i).1 (bP i).1 (bP j).1) := by
    change metricRm04StandardAt gP (x, s) (bP j) (bP i) (bP i) (bP j) =
      metricRm04StandardAt h x (bP j).1 (bP i).1 (bP i).1 (bP j).1
    have hc := shrinkingCylinder_metricRm04StdAt 0 (by norm_num) (x, s)
      (bP j) (bP i) (bP i) (bP j)
    rw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero] at hc
    have hh := DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale (I := 𝓡 2) 2 (by norm_num) sphereMetric x
      (bP j).1 (bP i).1 (bP i).1 (bP j).1
    exact hc.trans (by simpa only [sub_zero, mul_one] using hh.symm)
  have htrace : metricScalarAt gP (x, s) = metricScalarAt h x := by
    rw [Metric.metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal gP bP hbP,
      Metric.metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal h b hb]
    rw [← Fintype.sum_prod_type (fun q : (Idx ⊕ Unit) × (Idx ⊕ Unit) =>
      metricRm04At gP (x, s) (vec4 (bP q.2) (bP q.1) (bP q.1) (bP q.2))),
      ← Fintype.sum_prod_type (fun q : Idx × Idx =>
        metricRm04At h x (vec4 (b q.2) (b q.1) (b q.1) (b q.2)))]
    let e : Idx × Idx → (Idx ⊕ Unit) × (Idx ⊕ Unit) :=
      fun q => (Sum.inl q.1, Sum.inl q.2)
    have he : Function.Injective e := by
      intro p q hpq
      exact Prod.ext (Sum.inl_injective (congrArg Prod.fst hpq))
        (Sum.inl_injective (congrArg Prod.snd hpq))
    symm
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · rintro ⟨i, j⟩ hnot
      rw [hRm]
      rcases i with i | i <;> rcases j with j | j
      · exact False.elim (hnot ⟨(i, j), rfl⟩)
      · apply (metricRm04At h x).map_coord_zero 0
        change (cylinder_scalar_basis b s (Sum.inr j)).1 = (0 : TangentSpace (𝓡 2) x)
        rw [cylinder_scalar_basis_inr]
        rfl
      · apply (metricRm04At h x).map_coord_zero 1
        change (cylinder_scalar_basis b s (Sum.inr i)).1 = (0 : TangentSpace (𝓡 2) x)
        rw [cylinder_scalar_basis_inr]
        rfl
      · apply (metricRm04At h x).map_coord_zero 0
        change (cylinder_scalar_basis b s (Sum.inr j)).1 = (0 : TangentSpace (𝓡 2) x)
        rw [cylinder_scalar_basis_inr]
        rfl
    · intro q
      rw [hRm]
      simp only [e, bP, cylinder_scalar_basis_inl]
  rw [htrace]
  dsimp only [h]
  rw [metricScalarAt_scaleMetric, roundSphereTwo_metricScalarAt]
  norm_num

theorem doubleSphereCylinderMetric_scalar_native (p : SpatialNeckCylinder) :
    metricScalarAt Metric.Cylinder.doubleSphereCylinderMetric p = 1 := by
  exact cylinder_scalar_native_from_connection p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
