module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Tensor0SBundle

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
    {x : M} (alpha : Tensor0SSpace 1 I x) :
    Real.sqrt (normSq0S (I := I) g x 2
      (bilinearCovectorComp (I := I)
        (CovariantDerivative.difference cov cov' x) alpha)) <=
      Real.sqrt (normSqRS (I := I) (g := g) (x := x) 1 2
        (connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (normSq0S (I := I) g x 1 alpha) := by
  change Real.sqrt (normSq0S (I := I) g x 2
      (connectionDifferenceTensorAt (I := I) cov cov' x alpha)) <= _
  exact sqrt_normSqRS_apply (I := I) g
    (connectionDifferenceTensorAt (I := I) cov cov' x) alpha

theorem connectionDifferenceVec_norm_le
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (g : SmoothRiemannianMetric I M)
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    {x : M} (X Y : TangentSpace I x) :
    Real.sqrt (g.inner x
        (CovariantDerivative.difference cov cov' x Y X)
        (CovariantDerivative.difference cov cov' x Y X)) <=
      Real.sqrt (normSqRS (I := I) (g := g) (x := x) 1 2
        (connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) := by
  classical
  set w : TangentSpace I x :=
    CovariantDerivative.difference cov cov' x Y X with hw
  set α : Tensor0SSpace 1 I x :=
    dualToCotangent (I := I) (tangentFlatLinear (I := I) g x w) with hα
  have hαnorm : normSq0S (I := I) g x 1 α = g.inner x w w := by
    rw [hα, normSq0S_eq_inner, inner0S_one_eq_cotangent]
    exact cotangentInner_dualToCotangent_tangentFlat (I := I) g x w w
  have hww : 0 <= g.inner x w w := by
    rw [← hαnorm]; exact normSq0S_nonneg (I := I) g x 1 α
  have hkey :
      connectionDifferenceTensorAt (I := I) cov cov' x α
          (fun q : Fin 2 => if q = 0 then X else Y) = g.inner x w w := by
    change Tensor0SSpace.eval
        (bilinearCovectorComp (I := I)
          (CovariantDerivative.difference cov cov' x) α)
        (fun q : Fin 2 => if q = 0 then X else Y) = g.inner x w w
    rw [bilinearCovectorComp_apply_slots, hα, ← hw]
    change tangentFlatLinear (I := I) g x w w = g.inner x w w
    exact tangentFlatLinear_apply (I := I) g x w w
  let D := (tangentMetricData (I := I) g x).metric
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
      MetricFiberData.toCore_inner D (ob i) (ob j)
    change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
    rw [← TangentMetricData.realizes_inner
      (tangentMetricData (I := I) g x) (ob.toBasis i) (ob.toBasis j)]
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
      |connectionDifferenceTensorAt (I := I) cov cov' x α
          (fun q : Fin 2 => if q = 0 then X else Y)| <=
      Real.sqrt (normSq0S (I := I) g x 2
          (connectionDifferenceTensorAt (I := I) cov cov' x α)) *
        (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) := by
    have h := abs_apply_le_sqrt_normSq0S (I := I) g x 2 basis hON
      (connectionDifferenceTensorAt (I := I) cov cov' x α)
      (fun q : Fin 2 => if q = 0 then X else Y)
    rwa [hprod] at h
  have hHS :
      Real.sqrt (normSq0S (I := I) g x 2
          (connectionDifferenceTensorAt (I := I) cov cov' x α)) <=
      Real.sqrt (normSqRS (I := I) (g := g) (x := x) 1 2
          (connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (normSq0S (I := I) g x 1 α) :=
    sqrt_normSqRS_apply (I := I) g (connectionDifferenceTensorAt (I := I) cov cov' x) α
  have hchain : g.inner x w w <=
      Real.sqrt (normSqRS (I := I) (g := g) (x := x) 1 2
          (connectionDifferenceTensorAt (I := I) cov cov' x)) *
        Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
        Real.sqrt (g.inner x w w) := by
    calc g.inner x w w
          = |connectionDifferenceTensorAt (I := I) cov cov' x α
              (fun q : Fin 2 => if q = 0 then X else Y)| := by
            rw [hkey]; exact (abs_of_nonneg hww).symm
      _ <= Real.sqrt (normSq0S (I := I) g x 2
              (connectionDifferenceTensorAt (I := I) cov cov' x α)) *
            (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) := habs
      _ <= (Real.sqrt (normSqRS (I := I) (g := g) (x := x) 1 2
              (connectionDifferenceTensorAt (I := I) cov cov' x)) *
            Real.sqrt (normSq0S (I := I) g x 1 α)) *
            (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) :=
          mul_le_mul_of_nonneg_right hHS (by positivity)
      _ = Real.sqrt (normSqRS (I := I) (g := g) (x := x) 1 2
              (connectionDifferenceTensorAt (I := I) cov cov' x)) *
            Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
            Real.sqrt (g.inner x w w) := by
          rw [hαnorm]; ring
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (g.inner x w w)) with h0 | hpos
  · rw [← h0]; positivity
  · have hmul : Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x w w) <=
        (Real.sqrt (normSqRS (I := I) (g := g) (x := x) 1 2
            (connectionDifferenceTensorAt (I := I) cov cov' x)) *
          Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y)) *
          Real.sqrt (g.inner x w w) := by
      rw [Real.mul_self_sqrt hww]; exact hchain
    exact le_of_mul_le_mul_right hmul hpos

end Tensor0SBundle
end DifferentialGeometry
