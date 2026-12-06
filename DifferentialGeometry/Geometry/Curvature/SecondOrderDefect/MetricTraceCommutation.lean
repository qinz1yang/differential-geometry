module

public import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.PartialMetricTrace

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem tensorSecondCovDeriv_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {X Y : Π b : M, TangentSpace I b} {T T' : Π b : M, TensorRSSpace r s I b} {x : M}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (hT' : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T' y)))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    tensorSecondCovDeriv (I := I) g r s X Y (fun y : M => T y + T' y) x =
      tensorSecondCovDeriv (I := I) g r s X Y T x +
        tensorSecondCovDeriv (I := I) g r s X Y T' x := by
  classical
  let cov := tensorCov (I := I) g r s
  have hcov_local := cov.isCovariantDerivativeOn (s := (Set.univ : Set M))
  have hadd {S S' : Π b : M, TensorRSSpace r s I b}
      (hS : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (S y)))
      (hS' : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (S' y))) :
      cov.toFun (S + S') = cov.toFun S + cov.toFun S' := by
    funext y
    exact hcov_local.add (σ := S) (σ' := S')
      ((hS y).mdifferentiableAt (by simp))
      ((hS' y).mdifferentiableAt (by simp))
  have hcovApply_add : covApply cov Y (fun y : M => T y + T' y) =
      fun y : M => covApply cov Y T y + covApply cov Y T' y :=
    congrArg (fun D : Π y : M, TangentSpace I y →L[ℝ] TensorRSSpace r s I y =>
      fun y : M => D y (Y y)) (hadd hT hT')
  have hiter : cov.toFun (covApply cov Y (fun y : M => T y + T' y)) x =
      cov.toFun (covApply cov Y T) x + cov.toFun (covApply cov Y T') x :=
    (congrArg (fun S : Π b : M, TensorRSSpace r s I b =>
      cov.toFun S x) hcovApply_add).trans
      (congrFun (hadd (covApplyRS_contMDiff (I := I) g r s hT hY)
        (covApplyRS_contMDiff (I := I) g r s hT' hY)) x)
  rw [tensorSecondCovDeriv_def, tensorSecondCovDeriv_def, tensorSecondCovDeriv_def]
  refine (congrArg₂
    (fun A B : TangentSpace I x →L[ℝ] TensorRSSpace r s I x =>
      A (X x) - B _)
    hiter (congrFun (hadd hT hT') x)).trans ?_
  exact add_sub_add_comm _ _ _ _

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem metricTrace2_secondCovDeriv_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T T' : Π b : M, TensorRSSpace r s I b} (x : M)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (hT' : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T' y))) :
    metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s)
        (fun y : M => T y + T' y) x =
      metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s) T x +
        metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s) T' x := by
  classical
  rw [metricTrace2_def, metricTrace2_def, metricTrace2_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact tensorSecondCovDeriv_add (I := I) g r s hT hT'
    (smoothOrthoFrame_smooth (I := I) g x i)

end Curvature

end Geometry

end DifferentialGeometry

end
