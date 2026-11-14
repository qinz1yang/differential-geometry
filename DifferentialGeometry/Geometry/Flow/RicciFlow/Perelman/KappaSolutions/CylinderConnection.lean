module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderChartMetric
public import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Product
public import DifferentialGeometry.Geometry.Metric.Euclidean

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open Bundle Manifold Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff _root_.Topology BigOperators

abbrev CylinderConnection.SphereModel := EuclideanSpace ℝ (Fin 2)
abbrev CylinderConnection.CylinderModel := CylinderConnection.SphereModel × ℝ

private theorem scalarOneShrinkingCylinderMetric_eq_prod (s : ℝ) (hs : s < 1) :
    Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs =
      (scaleMetric (2 * (1 - s))
        (mul_pos (by norm_num) (sub_pos.mpr hs))
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := ℝ)) := by
  apply SmoothRiemannianMetric.ext_inner
  change ∀ (y : SpatialNeckCylinder) (v w : CylinderConnection.CylinderModel),
    (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs).inner y v w =
      ((scaleMetric (2 * (1 - s)) (mul_pos (by norm_num) (sub_pos.mpr hs))
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := ℝ))).inner y v w
  rintro ⟨y, z⟩ ⟨v, a⟩ ⟨w, b⟩
  rw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner s hs y z v w a b]
  rw [SmoothRiemannianMetric.prod_inner (g := scaleMetric (2 * (1 - s))
    (mul_pos (by norm_num) (sub_pos.mpr hs))
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
    (h := euclideanMetric (E := ℝ)) (x := (y, z)) (v := (v, a)) (w := (w, b))]
  have hscale : (((scaleMetric (2 * (1 - s)) (mul_pos (by norm_num) (sub_pos.mpr hs))
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).inner y) v) w =
      2 * (1 - s) * (((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y) v) w := rfl
  rw [hscale]
  have heuclid : (((euclideanMetric (E := ℝ)).inner z) a) b = a * b := by
    let a' : TangentSpace 𝓘(ℝ, ℝ) z := cast (by rfl : ℝ = TangentSpace 𝓘(ℝ, ℝ) z) a
    let b' : TangentSpace 𝓘(ℝ, ℝ) z := cast (by rfl : ℝ = TangentSpace 𝓘(ℝ, ℝ) z) b
    have h := euclideanMetric_inner (E := ℝ) z a' b'
    have ha : a' = a := rfl
    have hb : b' = b := rfl
    rw [ha, hb] at h
    exact h.trans (Real.inner_apply a b)
  rw [heuclid]

theorem shrinkingCylinder_chartChristoffelContraction (s : ℝ) (hs : s < 1)
    (p : SpatialNeckCylinder) (y : CylinderConnection.CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target) (v w : CylinderConnection.CylinderModel) :
    chartChristoffelContraction (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p v w y =
      (chartChristoffelContraction
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1 v.1 w.1 y.1, 0) := by
  rw [scalarOneShrinkingCylinderMetric_eq_prod s hs]
  let q : SpatialNeckCylinder :=
    (extChartAt SpatialNeckCylinderModel p).symm y
  have hyq : extChartAt SpatialNeckCylinderModel p q = y := by
    dsimp only [q]
    exact (extChartAt SpatialNeckCylinderModel p).right_inv hy
  have hq : q ∈ chartLeviCivitaGoodSet (I := SpatialNeckCylinderModel) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt SpatialNeckCylinderModel p).map_target hy
  have hscale := chartChristoffelContraction_prod_scale_left
    (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
    (g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (h := euclideanMetric (E := ℝ)) (c := 2 * (1 - s))
    (hc := mul_pos (by norm_num) (sub_pos.mpr hs)) p q hq v w
  rw [hyq] at hscale
  rw [hscale]
  have hyprod := hy
  rw [extChartAt_prod] at hyprod
  let q1 : SpatialNeckSphere :=
    (extChartAt (𝓡 2) p.1).symm y.1
  have hq1 : q1 ∈ chartLeviCivitaGoodSet (I := 𝓡 2) p.1 := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt (𝓡 2) p.1).map_target hyprod.1
  have hq1val : extChartAt (𝓡 2) p.1 q1 = y.1 := by
    dsimp only [q1]
    exact (extChartAt (𝓡 2) p.1).right_inv hyprod.1
  have hprod := chartChristoffelContraction_prod_euclideanMetric
    (I := 𝓡 2) (V := ℝ)
    (g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (q := q1) p.1 hq1 p.2 y.2 v w
  rw [hq1val] at hprod
  simpa only [Prod.mk.eta] using hprod

theorem shrinkingCylinder_chartChristoffel_eq (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (p : SpatialNeckCylinder) (y : CylinderConnection.CylinderModel)
    (hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target)
    (i j k : Fin (Module.finrank ℝ CylinderConnection.CylinderModel)) :
    chartChristoffel (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) p i j k y =
      chartChristoffel (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) p i j k y := by
  classical
  have hcontraction :=
    (shrinkingCylinder_chartChristoffelContraction s hs p y hy
      (chartModelBasis CylinderConnection.CylinderModel i) (chartModelBasis CylinderConnection.CylinderModel j)).trans
    (shrinkingCylinder_chartChristoffelContraction t ht p y hy
      (chartModelBasis CylinderConnection.CylinderModel i) (chartModelBasis CylinderConnection.CylinderModel j)).symm
  have hcoord := congrArg (fun v => (chartModelBasis CylinderConnection.CylinderModel).repr v k) hcontraction
  simpa only [chartChristoffelContraction, chartCoord,
    Module.Basis.repr_self_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Module.Basis.repr_sum_self] using hcoord

theorem shrinkingCylinder_leviCivita_apply_eq (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (x : SpatialNeckCylinder)
    (sigma : (y : SpatialNeckCylinder) → TangentSpace SpatialNeckCylinderModel y)
    (hsigma : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel.tangent
      (T% sigma) x) (v : TangentSpace SpatialNeckCylinderModel x) :
    leviCivitaConnection (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) sigma x v =
      leviCivitaConnection (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) sigma x v := by
  have _ : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel.tangent
      (T% sigma) x := hsigma
  rw [scalarOneShrinkingCylinderMetric_eq_prod s hs,
    scalarOneShrinkingCylinderMetric_eq_prod t ht]
  rw [leviCivita_prod_scale_left_eq (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
        (g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (h := euclideanMetric (E := ℝ)) (c := 2 * (1 - s))
        (hc := mul_pos (by norm_num) (sub_pos.mpr hs)),
    leviCivita_prod_scale_left_eq (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
        (g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (h := euclideanMetric (E := ℝ)) (c := 2 * (1 - t))
        (hc := mul_pos (by norm_num) (sub_pos.mpr ht))]

theorem shrinkingCylinder_connectionDifference_eq_zero
    (s t : ℝ) (hs : s < 1) (ht : t < 1) :
    DifferentialGeometry.RicciFlow.DeTurck.connectionDifference
      (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) = 0 := by
  classical
  funext x
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨sigma, hsigma⟩ := ContMDiffSection.exists_eq_at
    (I := SpatialNeckCylinderModel) (n := (⊤ : ℕ∞))
    (F := CylinderConnection.CylinderModel) (V := (TangentSpace SpatialNeckCylinderModel : SpatialNeckCylinder → Type _)) x w
  have hdiff := DifferentialGeometry.RicciFlow.DeTurck.connectionDifference_apply
    (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht)
    sigma.mdifferentiableAt v
  have heq := shrinkingCylinder_leviCivita_apply_eq s t hs ht x (fun y => sigma y)
    sigma.mdifferentiableAt v
  have hzero : DifferentialGeometry.RicciFlow.DeTurck.connectionDifference
      (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht)
        x (sigma x) v = 0 := hdiff.trans (sub_eq_zero.mpr heq)
  simpa only [hsigma, Pi.zero_apply, zero_apply] using hzero

theorem shrinkingCylinder_connectionEndomorphism_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1) (p : SpatialNeckCylinder) (y : CylinderConnection.CylinderModel) :
    DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL
      (leviCivitaConnection (Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs)) p y =
    DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL
      (leviCivitaConnection (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht)) p y := by
  classical
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro v
  by_cases hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target
  · rw [DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL_apply_of_mem _ p hy,
      DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL_apply_of_mem _ p hy]
    have hbase : (extChartAt SpatialNeckCylinderModel p).symm y ∈
        (trivializationAt CylinderConnection.CylinderModel (TangentSpace SpatialNeckCylinderModel) p).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt SpatialNeckCylinderModel p).map_target hy
    apply congrArg
    exact shrinkingCylinder_leviCivita_apply_eq s t hs ht _ _
      (DifferentialGeometry.TensorLieDeriv.mdifferentiableAt_tangentConstInChart_of_mem
        v hbase) _
  · rw [DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL_apply_of_notMem _ p hy,
      DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL_apply_of_notMem _ p hy]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
