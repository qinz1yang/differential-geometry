module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Basic

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection


open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem connOut_norm_le
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (g : SmoothRiemannianMetric I M)
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    {x : M} (alpha : TensorField.Tensor0SSpace 1 I x) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
      (TensorField.bilinearCovectorComp (I := I)
        (CovariantDerivative.difference cov cov' x) alpha)) <=
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2
        (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 alpha) := by
  change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
      (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x alpha)) <= _
  exact DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.sqrt_normSqRS_apply (I := I) g
    (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x) alpha

theorem connectionDifferenceVec_norm_le
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (g : SmoothRiemannianMetric I M)
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    {x : M} (X Y : TangentSpace I x) :
    Real.sqrt (g.inner x
        (CovariantDerivative.difference cov cov' x Y X)
        (CovariantDerivative.difference cov cov' x Y X)) <=
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2
        (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) := by
  classical
  set w : TangentSpace I x :=
    CovariantDerivative.difference cov cov' x Y X with hw
  set α : TensorField.Tensor0SSpace 1 I x :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x w) with hα
  have hαnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 α = g.inner x w w := by
    rw [hα, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_one_eq_cotangent]
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentInner_dualToCotangent_tangentFlat (I := I) g x w w
  have hww : 0 <= g.inner x w w := by
    rw [← hαnorm]; exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := I) g x 1 α
  have hkey :
      TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x α
          (fun q : Fin 2 => if q = 0 then X else Y) = g.inner x w w := by
    change TensorField.Tensor0SSpace.eval
        (TensorField.bilinearCovectorComp (I := I)
          (CovariantDerivative.difference cov cov' x) α)
        (fun q : Fin 2 => if q = 0 then X else Y) = g.inner x w w
    rw [TensorField.bilinearCovectorComp_apply_slots, hα, ← hw]
    change DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x w w = g.inner x w w
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatLinear_apply (I := I) g x w w
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := ob.toBasis
  have hON : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) (ob.toBasis i) (ob.toBasis j)]
    change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
    rw [← hinner]
    exact ob.inner_eq_ite i j
  have hprod :
      (∏ a : Fin 2, Real.sqrt (g.inner x
          ((fun q : Fin 2 => if q = 0 then X else Y) a)
          ((fun q : Fin 2 => if q = 0 then X else Y) a)))
        = Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) := by
    rw [Fin.prod_univ_two]; simp
  have habs :
      |TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x α
          (fun q : Fin 2 => if q = 0 then X else Y)| <=
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x α)) *
        (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S (I := I) g x 2 basis hON
      (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x α)
      (fun q : Fin 2 => if q = 0 then X else Y)
    rwa [hprod] at h
  have hHS :
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x α)) <=
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 α) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.sqrt_normSqRS_apply (I := I) g (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x) α
  have hchain : g.inner x w w <=
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
        Real.sqrt (g.inner x w w) := by
    calc g.inner x w w
          = |TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x α
              (fun q : Fin 2 => if q = 0 then X else Y)| := by
            rw [hkey]; exact (abs_of_nonneg hww).symm
      _ <= Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
              (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x α)) *
            (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) := habs
      _ <= (Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2
              (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)) *
            Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 α)) *
            (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) :=
          mul_le_mul_of_nonneg_right hHS (by positivity)
      _ = Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2
              (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)) *
            Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
            Real.sqrt (g.inner x w w) := by
          rw [hαnorm]; ring
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (g.inner x w w)) with h0 | hpos
  · rw [← h0]; positivity
  · have hmul : Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x w w) <=
        (Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2
            (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)) *
          Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) *
          Real.sqrt (g.inner x w w) := by
      rw [Real.mul_self_sqrt hww]; exact hchain
    exact le_of_mul_le_mul_right hmul hpos


end DifferentialGeometry.Geometry.Connection
