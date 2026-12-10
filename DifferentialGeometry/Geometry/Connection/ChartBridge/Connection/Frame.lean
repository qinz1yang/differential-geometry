module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Coordinates.Connection.ChangeOfBasis
public import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Covariant

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection.ChartBridge


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

theorem christoffelSymbolInFrame_chartBasisVecFiber
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i j k : Fin (Module.finrank ℝ E)) :
    Coordinates.Connection.christoffelSymbolInFrame (leviCivitaConnection (I := I) g)
      (Coordinates.Frame.chartBasisVecFiber (I := I) α) (Coordinates.Frame.chartBasisVecFiber_isLocalFrame α) x i j k =
      Christoffel.chartChristoffel g α i j k (extChartAt I α x) := by
  classical
  have hx' := chartLeviCivitaGoodSet_mem_baseSet hx
  let hframe := Coordinates.Frame.chartBasisVecFiber_isLocalFrame (I := I) α
  unfold Coordinates.Connection.christoffelSymbolInFrame
  rw [leviCivitaConnection_chartBasisVec_alpha_basis_apply g α i j hx]
  change hframe.coeff k x _ = _
  have hcoeff (r : Fin (Module.finrank ℝ E)) :
      hframe.coeff k x (Coordinates.Frame.chartBasisVecFiber (I := I) α r x) =
        if r = k then 1 else 0 := by
    rw [IsLocalFrameOn.coeff, dite_eq_left hx', ← hframe.toBasisAt_coe hx' r]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [map_sum, map_smul, smul_eq_mul, hcoeff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem chartChristoffel_eq_sum_coordinateFrame
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ Coordinates.coordinateFrameSet (I := I) α)
    (i j k : Fin (Module.finrank ℝ E)) :
    Christoffel.chartChristoffel g α i j k (extChartAt I α x) =
      ∑ a, ∑ d, ∑ m,
        ((Module.finBasis ℝ E).repr (Analysis.Multilinear.Coordinates.chartModelBasis E j) a *
          (Module.finBasis ℝ E).repr (Analysis.Multilinear.Coordinates.chartModelBasis E i) d *
          (Analysis.Multilinear.Coordinates.chartModelBasis E).repr (Module.finBasis ℝ E m) k) *
        Coordinates.Connection.christoffelSymbolInFrame (leviCivitaConnection (I := I) g)
          (Coordinates.coordinateFrameAt (I := I) α) (Coordinates.coordinateFrameAt_isLocalFrame_one α)
          x d a m := by
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source, extChartAt_source]
    exact hx
  have hmodel : Coordinates.Connection.christoffelSymbolInFrame (leviCivitaConnection (I := I) g)
      ((trivializationAt E (TangentSpace I) α).localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E))
      ((trivializationAt E (TangentSpace I) α).isLocalFrameOn_localFrame_baseSet
        I 1 (Analysis.Multilinear.Coordinates.chartModelBasis E)) x i j k =
      Christoffel.chartChristoffel g α i j k (extChartAt I α x) := by
    simpa only [Coordinates.Frame.chartBasisVecFiber_eq_localFrame] using
      christoffelSymbolInFrame_chartBasisVecFiber g α hxgood i j k
  rw [← hmodel]
  exact Coordinates.Connection.christoffelSymbolInFrame_change_basis (leviCivitaConnection (I := I) g)
    (trivializationAt E (TangentSpace I) α) (Module.finBasis ℝ E) (Analysis.Multilinear.Coordinates.chartModelBasis E)
    (chartLeviCivitaGoodSet_mem_baseSet hxgood) i j k

end DifferentialGeometry.Geometry.Connection.ChartBridge
