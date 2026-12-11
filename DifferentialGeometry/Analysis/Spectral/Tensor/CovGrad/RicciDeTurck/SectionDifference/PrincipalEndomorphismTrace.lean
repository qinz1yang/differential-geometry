module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.KoszulSecondCovariantDerivative
public import DifferentialGeometry.Geometry.Metric.TensorInner.EndomorphismTrace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] in
theorem trace_eq_basis_repr_sum (G : E →ₗ[ℝ] E) :
    ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (G ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i =
      LinearMap.trace ℝ E G := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem cometricLmodel_finBasis_inner_eq_kronecker (g₁ : SmoothRiemannianMetric I M) (x : M)
    (j k : Fin (Module.finrank ℝ E)) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k))))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) j)) =
      if j = k then 1 else 0 := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  change g₁.inner x
      (e.symm ((cometricLmodel (I := I) g₁ x)
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))))
      (e.symm ((Module.finBasis ℝ E) j)) = _
  change g₁.inner x
      (inverseMetricSharpFib (I := I) g₁ x
        ((DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (I := I) 1 x).symm
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k))))
      (e.symm ((Module.finBasis ℝ E) j)) = _
  rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_apply]
  change ((Module.finBasis ℝ E).cDualBasis k) ((Module.finBasis ℝ E) j) = _
  rw [show ((Module.finBasis ℝ E).cDualBasis k) =
      LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k) from by
    rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
    congr 1
    exact congrFun (Module.Basis.coe_dualBasis (Module.finBasis ℝ E)) k]
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self]
  rw [Finsupp.single_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem trace_eq_cometricLmodel_pairing_sum (g₁ : SmoothRiemannianMetric I M) (x : M)
    (G : E →ₗ[ℝ] E) :
    ∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            (G (cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k)) =
      LinearMap.trace ℝ E G := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  set d : Fin (Module.finrank ℝ E) → E := fun k =>
    cometricLmodel (I := I) g₁ x
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis k)) with hd
  set ε : Fin (Module.finrank ℝ E) → Module.Dual ℝ E := fun k =>
    { toFun := fun m => g₁.inner x (e.symm m) (e.symm ((Module.finBasis ℝ E) k))
      map_add' := by
        intro m n
        rw [map_add, map_add, add_apply]
      map_smul' := by
        intro c m
        rw [map_smul, map_smul, smul_apply]
        rfl } with hε
  have hev_same : ∀ k, ε k (d k) = 1 := by
    intro k
    rw [hε, hd]
    change g₁.inner x (e.symm (d k)) (e.symm ((Module.finBasis ℝ E) k)) = 1
    rw [hd]
    have h := cometricLmodel_finBasis_inner_eq_kronecker (I := I) g₁ x k k
    rw [ite_eq_left rfl] at h
    with_unfolding_all exact h
  have hev_ne : Pairwise fun i j => ε i (d j) = 0 := by
    intro i j hij
    rw [hε, hd]
    change g₁.inner x (e.symm (d j)) (e.symm ((Module.finBasis ℝ E) i)) = 0
    rw [hd]
    have h := cometricLmodel_finBasis_inner_eq_kronecker (I := I) g₁ x i j
    rw [ite_eq_right hij] at h
    with_unfolding_all exact h
  have htot : ∀ {m₁ m₂ : E}, (∀ k, ε k m₁ = ε k m₂) → m₁ = m₂ := by
    intro m₁ m₂ hm
    apply e.symm.injective
    apply LeviCivita.Koszul.eq_of_inner_eq g₁ (x := x)
    intro ζ
    have hζ : e ζ = ∑ k : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).repr (e ζ) k • (Module.finBasis ℝ E) k :=
      ((Module.finBasis ℝ E).sum_repr (e ζ)).symm
    have hζ' : ζ = ∑ k : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).repr (e ζ) k • e.symm ((Module.finBasis ℝ E) k) := by
      apply e.injective
      simpa only [map_sum, map_smul, e.apply_symm_apply] using hζ
    rw [hζ']
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hm k
    rw [hε] at hk
    change (Module.finBasis ℝ E).repr (e ζ) k *
        g₁.inner x (e.symm m₁) (e.symm ((Module.finBasis ℝ E) k)) =
      (Module.finBasis ℝ E).repr (e ζ) k *
        g₁.inner x (e.symm m₂) (e.symm ((Module.finBasis ℝ E) k))
    exact congrArg ((Module.finBasis ℝ E).repr (e ζ) k * ·) hk
  have hdual : Module.DualBases d ε :=
    { eval_same := hev_same, eval_of_ne := hev_ne, total := htot }
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => g₁.inner x (e.symm u) (e.symm v))
      (fun u₁ u₂ v => by simp)
      (fun c u v => by simp)
      (fun u v₁ v₂ => by simp)
      (fun c u v => by simp)
  have hεB : ε = fun k => B.flip ((Module.finBasis ℝ E) k) := by
    funext k
    ext m
    rw [hε]
    rfl
  have hdualB : Module.DualBases d
      (fun k => B.flip ((Module.finBasis ℝ E) k)) := by
    rw [← hεB]
    exact hdual
  have hmain := DifferentialGeometry.Geometry.Metric.TensorInner.linearMap_trace_eq_sum_bilin_dualBasis
    (Module.finBasis ℝ E) G B d hdualB
  simpa only [B, LinearMap.mk₂_apply] using hmain.symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
def unitModelTangent (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g 0 s) (x : M) (m : Fin s → TangentSpace I x) : ℝ :=
  UnitModel.unitModel (I := I) (M := M) g s W x
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_eq_eval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 s)
    (x : M) (m : Fin s → TangentSpace I x) :
    SectionDifference.unitModelTangent (I := I) (M := M) g s W x m =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g s W x) m := by
  rw [SectionDifference.unitModelTangent, UnitModel.unitModel, unitEvalSection_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_update_add
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 s)
    (x : M) (m : Fin s → TangentSpace I x) (i : Fin s) (u v : TangentSpace I x) :
    SectionDifference.unitModelTangent (I := I) (M := M) g s W x (Function.update m i (u + v)) =
      SectionDifference.unitModelTangent (I := I) (M := M) g s W x (Function.update m i u) +
        SectionDifference.unitModelTangent (I := I) (M := M) g s W x (Function.update m i v) := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let A := UnitModel.unitModel (I := I) (M := M) g s W x
  change A (fun j => e (Function.update m i (u + v) j)) =
    A (fun j => e (Function.update m i u j)) +
      A (fun j => e (Function.update m i v j))
  rw [show (fun j => e (Function.update m i (u + v) j)) =
      Function.update (fun j => e (m j)) i (e u + e v) by
        funext j
        by_cases h : j = i <;> simp [h, map_add],
    A.map_update_add]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_update_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 s)
    (x : M) (m : Fin s → TangentSpace I x) (i : Fin s) (c : ℝ) (u : TangentSpace I x) :
    SectionDifference.unitModelTangent (I := I) (M := M) g s W x (Function.update m i (c • u)) =
      c • SectionDifference.unitModelTangent (I := I) (M := M) g s W x (Function.update m i u) := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let A := UnitModel.unitModel (I := I) (M := M) g s W x
  change A (fun j => e (Function.update m i (c • u) j)) =
    c • A (fun j => e (Function.update m i u j))
  rw [show (fun j => e (Function.update m i (c • u) j)) =
      Function.update (fun j => e (m j)) i (c • e u) by
        funext j
        by_cases h : j = i <;> simp [h, map_smul],
    A.map_update_smul]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma dualToCotangent_smulC {x : M} (c : ℝ) (α : Module.Dual ℝ (TangentSpace I x)) :
    dualToCotangent (I := I) (x := x) (c • α)
      = c • dualToCotangent (I := I) (x := x) α := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [map_smul, cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma dualToCotangent_subC {x : M} (α β : Module.Dual ℝ (TangentSpace I x)) :
    dualToCotangent (I := I) (x := x) (α - β)
      = dualToCotangent (I := I) (x := x) α - dualToCotangent (I := I) (x := x) β := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [map_sub, cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDualLinear_apply, cotangentToDual_dualToCotangent,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

def alignedPrincipalEndo (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : E →ₗ[ℝ] E where
  toFun := fun v => tangentSpaceModelContinuousLinearEquiv (I := I) x
    (inverseMetricSharpFib (I := I) g₁ x
      (dualToCotangent (I := I)
        (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
  map_add' := fun v v' => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((A (e.symm (v + v')) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      e (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)))) +
        e (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))
    rw [map_add, map_add]
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          (((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)) +
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_add, map_add, map_add]
  map_smul' := fun c v => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((A (e.symm (c • v)) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      c • e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))
    rw [map_smul, map_smul]
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          (c • ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_smulC, map_smul, map_smul]

private def g1PrincipalVec (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) g₁ x
    (dualToCotangent (I := I)
      (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x v :
        TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))

def alignedPrincipalCorrectionVec (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) g₁ x
    (dualToCotangent (I := I)
      (-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v)
          map_add' := by
            intro w w'
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w + w') v =
              DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v +
                DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (c • w) v =
              c • DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] private lemma alignedPrincipalEndoC_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
              (fun b => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x v :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) := by
  simp [alignedPrincipalEndo]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma g1Principal_splitC
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    g1PrincipalVec (I := I) (M := M) g₀ g₁ Z Y x v =
      inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
            (fun b => cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x v :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))
        + alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁ Z Y x v := by
  classical
  rw [g1PrincipalVec, alignedPrincipalCorrectionVec]
  rw [← map_add]
  congr 1
  rw [← dualToCotangent_add]
  congr 1
  ext w
  rw [LinearMap.add_apply]
  set Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v, smoothExtensionTangent_contMDiff (I := I) x v⟩ with hXfdef
  have hXfx : Xf x = v := smoothExtensionTangent_eq (I := I) x v
  have halign := covDerivConnectionDifference_principal_align (I := I) (M := M) g₀ g₁ Xf Y Z x w
  rw [hXfx] at halign
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, halign]
  rw [show ((-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v)
          map_add' := by
            intro w w'
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w + w') v =
              DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v +
                DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (c • w) v =
              c • DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) w)
              =
      -(cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v)) from rfl]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma alignedPrincipalEndoC_inner_secondKoszul
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v ζ : TangentSpace I x) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v))) ζ =
      (1 / 2 : ℝ) *
          (SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
              ![v, Z x, Y x, ζ]
            + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                ![v, Y x, Z x, ζ]
            - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                ![v, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
              ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, Y x, ζ]
            + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v, ζ]
            + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v, Z x, ζ]
            + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![Y x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, ζ]
            - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![ζ, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, Y x]
            - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![ζ, Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v]) := by
  classical
  let Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v, smoothExtensionTangent_contMDiff (I := I) x v⟩
  have hXfx : Xf x = v := smoothExtensionTangent_eq (I := I) x v
  rw [alignedPrincipalEndoC_apply]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [inverseMetricSharpFib_inner (I := I) g₁ x _ ζ, cotangentToDualLinear_apply]
  rw [← hXfx]
  have hbridge := koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M) g₀ g₁ S hbil Xf Y Z
    x ζ
  rw [hXfx]
  rw [hXfx] at hbridge
  convert hbridge using 1
  with_unfolding_all rfl

def secondKoszulFrameRemainder (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ k : Fin (Module.finrank ℝ E),
      (SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
          ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                (cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))), Y x,
            (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))), Z x,
              (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![Y x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k),
              (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))), Y x]
        - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k), Z x,
              (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))))])

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma alignedPrincipalEndoC_trace_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    LinearMap.trace ℝ E (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + secondKoszulFrameRemainder (I := I) (M := M) g₀ g₁ S Z Y x := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  rw [← trace_eq_cometricLmodel_pairing_sum (I := I) (M := M) g₁ x
    (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x)]
  have hcoord : (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)) =
      ![e (Z x), e (Y x)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoord]
  rw [covDerivConnectionDifference_tracedPrincipal_eq_operatorFieldApply (I := I) (M := M)
    g₀ g₁ S x ![e (Z x), e (Y x)]]
  rw [secondKoszulFrameRemainder]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d := cometricLmodel (I := I) g₁ x
    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis k))
  let b := (Module.finBasis ℝ E) k
  have h := alignedPrincipalEndoC_inner_secondKoszul (I := I) (M := M) g₀ g₁ S hbil Z Y x
    (e.symm d) (e.symm b)
  convert h using 1
  all_goals with_unfolding_all rfl

def alignedPrincipalCorrectionTrace (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁ Z Y x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))) i

def palatiniTracedPrincipalRemainder (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  secondKoszulFrameRemainder (I := I) (M := M) g₀ g₁ S Z Y x
    + alignedPrincipalCorrectionTrace (I := I) (M := M) g₀ g₁ Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipal_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x := by
  classical
  have hsumeq : (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      ∑ i : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁ Z Y x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have hsplit := g1Principal_splitC (I := I) (M := M) g₀ g₁ Z Y x
      (e.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
    unfold g1PrincipalVec at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply]
    rw [← alignedPrincipalEndoC_apply]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
  rw [hsumeq, Finset.sum_add_distrib]
  rw [trace_eq_basis_repr_sum (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x)]
  rw [alignedPrincipalEndoC_trace_eq (I := I) (M := M) g₀ g₁ S hbil Z Y x]
  rw [palatiniTracedPrincipalRemainder, alignedPrincipalCorrectionTrace]
  ring

def koszulZSlotPerm1 : Equiv.Perm (Fin 4) :=
  (Equiv.swap (0 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))

def koszulZSlotPerm2 : Equiv.Perm (Fin 4) :=
  (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)

def koszulZSlotPerm3 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2

private theorem zSlotPerm_apply :
    (koszulZSlotPerm1 0 = 2 ∧ koszulZSlotPerm1 1 = 0 ∧ koszulZSlotPerm1 2 = 3 ∧ koszulZSlotPerm1 3 =
      1) ∧
    (koszulZSlotPerm2 0 = 2 ∧ koszulZSlotPerm2 1 = 3 ∧ koszulZSlotPerm2 2 = 0 ∧ koszulZSlotPerm2 3 =
      1) ∧
    (koszulZSlotPerm3 0 = 2 ∧ koszulZSlotPerm3 1 = 1 ∧ koszulZSlotPerm3 2 = 0 ∧ koszulZSlotPerm3 3 =
      3) := by
  unfold koszulZSlotPerm1 koszulZSlotPerm2 koszulZSlotPerm3
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide

noncomputable def ricciPrincipalCoefficientPerturbationDoubleTraceModel
    (L : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E :=
  (1 / 2 : ℝ) •
    ((modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulZSlotPerm1).toContinuousLinearEquiv.toContinuousLinearMap)
      + (modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulZSlotPerm2).toContinuousLinearEquiv.toContinuousLinearMap)
      - (modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulZSlotPerm3).toContinuousLinearEquiv.toContinuousLinearMap))

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciPrincipalCoefficientPerturbationDoubleTraceModel_apply
    (L : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    ricciPrincipalCoefficientPerturbationDoubleTraceModel (E := E) L D m =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (D ![m 0, L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)), m 1, (Module.finBasis ℝ E) k]
            + D ![m 0, m 1, L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]
            - D ![m 0, (Module.finBasis ℝ E) k, L
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)), m 1]) := by
  classical
  have hcongr_eq : ∀ (σ : Equiv.Perm (Fin 4)) (D' : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E),
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          σ).toContinuousLinearEquiv.toContinuousLinearMap D' =
        ContinuousMultilinearMap.domDomCongr σ D' := by
    intro σ D'
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  have htrace : ∀ (σ : Equiv.Perm (Fin 4)) (tup : Fin (Module.finrank ℝ E) → Fin 4 → E)
      (_htup : ∀ k, (fun j =>
        (![L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k, m 0, m 1] :
          Fin 4 → E) (σ j)) = tup k),
      modelDoubleTrace (E := E) 2 L
          (ContinuousMultilinearMap.domDomCongr σ D) m =
        ∑ k : Fin (Module.finrank ℝ E), D (tup k) := by
    intro σ tup htup
    rw [DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 2 L _ m]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [show (Fin.cons (L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) m) : Fin 4 → E) =
        ![L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k, m 0, m 1] from by
      funext j; fin_cases j <;> rfl]
    rw [← htup k]
  rw [ricciPrincipalCoefficientPerturbationDoubleTraceModel]
  rw [smul_apply, smul_apply, smul_eq_mul]
  congr 1
  rw [sub_apply, sub_apply,
    add_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hcongr_eq, hcongr_eq, hcongr_eq]
  rw [htrace koszulZSlotPerm1
    (fun k => ![m 0, L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)), m 1, (Module.finBasis ℝ E) k]) (by
        intro k
        funext j
        fin_cases j <;>
          simp only [koszulZSlotPerm1, Fin.isValue, Equiv.trans_apply, Equiv.swap_apply_def] <;>
            rfl)]
  rw [htrace koszulZSlotPerm2
    (fun k => ![m 0, m 1, L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]) (by
        intro k
        funext j
        fin_cases j <;>
          simp only [koszulZSlotPerm2, Fin.isValue, Equiv.trans_apply, Equiv.swap_apply_def] <;>
            rfl)]
  rw [htrace koszulZSlotPerm3 (fun k => ![m 0, (Module.finBasis ℝ E) k,
        L (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)), m 1]) (by
        intro k
        funext j
        fin_cases j <;>
          simp only [koszulZSlotPerm3, Fin.isValue, Equiv.swap_apply_def] <;> rfl)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

noncomputable def ricciDeTurckPrincipalCoefficientZSlotFib (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) 2 x).symm.toContinuousLinearMap.comp
    ((ricciPrincipalCoefficientPerturbationDoubleTraceModel (E := E) (cometricLmodel (I := I) g₁ x)).comp
      (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) 4 x).toContinuousLinearMap)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficientZFib_toModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x D) =
      ricciPrincipalCoefficientPerturbationDoubleTraceModel (E := E) (cometricLmodel (I := I) g₁ x)
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficientZFib_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) x
        (ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun x => ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x)
  intro Y
  have hreindex : ∀ (ρ : Equiv.Perm (Fin 4))
      (Z : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
      (_hZ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x (Z x))),
      ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr ρ
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x))))) := by
    intro ρ Z hZ
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr ρ
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x))) :
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x))).mpr ?_
    have hZcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => Z x)).mp hZ
    intro τ x₀
    refine (hZcoord (τ ∘ ρ) x₀).congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with x _
    rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
    with_unfolding_all
      change (ContinuousMultilinearMap.domDomCongr ρ
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z x)))
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
              ((Module.finBasis ℝ E) (τ j)))) = _
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      rfl
  have hcdt : ∀ (ρ : Equiv.Perm (Fin 4)),
      ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              cometricDoubleTraceFib (I := I) g₁ 2 x)
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
              (ContinuousMultilinearMap.domDomCongr ρ
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x)))))) := by
    intro ρ
    exact ContMDiff.clm_bundle_apply (b := id)
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) (hreindex ρ (fun x => Y x) Y.contMDiff)
  have hcomb := (((hcdt koszulZSlotPerm1).add_section (hcdt koszulZSlotPerm2)).sub_section
    (hcdt koszulZSlotPerm3)).const_smul_section (a := (1 / 2 : ℝ))
  refine hcomb.congr (fun x => ?_)
  have hfib : ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x (Y x) =
      (1 / 2 : ℝ) •
        (((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
                cometricDoubleTraceFib (I := I) g₁ 2 x)
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr koszulZSlotPerm1
                  (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x))))
            + (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
                cometricDoubleTraceFib (I := I) g₁ 2 x)
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
                  (ContinuousMultilinearMap.domDomCongr koszulZSlotPerm2
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x)))))
          - (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              cometricDoubleTraceFib (I := I) g₁ 2 x)
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr koszulZSlotPerm3
                  (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x))))) := by
    apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
    beta_reduce
    rw [ricciDeTurckPrincipalCoefficientZFib_toModel]
    simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
    rw [ricciPrincipalCoefficientPerturbationDoubleTraceModel]
    rw [smul_apply, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) hfib.symm

noncomputable def ricciDeTurckPrincipalCoefficientZSlot (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁
          x)
      contMDiff_toFun := ricciDeTurckPrincipalCoefficientZFib_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficientZ_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x)
        := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficientZ_operatorFieldApplication_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁) W) x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0),
                cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)),
                tangentSpaceModelContinuousLinearEquiv (I := I) x (v 1),
                (Module.finBasis ℝ E) k]
            + UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (v 1),
                  cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]
            - UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0),
                  (Module.finBasis ℝ E) k, cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (v 1)]) := by
  exact ricciPrincipalCoefficientPerturbationDoubleTraceModel_apply (E := E) (cometricLmodel (I := I) g₁ x)
    (UnitModel.unitModel (I := I) (M := M) g₀ 4 W x)
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))

def secondCovGradZSlotCovec (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e : TangentSpace I x) :
    TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => (1 / 2 : ℝ) *
        (SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ]
          + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ]
          - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x])
      map_add' := by
        intro ζ ζ'
        have h1 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ + ζ'] =
            SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] +
              SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ'] := by
          rw [show (![V x, e, W x, ζ + ζ'] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, e, W x, ζ] 3 (ζ + ζ') from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_add,
            show (Function.update ![V x, e, W x, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, e, W x, ζ] from by funext j; fin_cases j <;> rfl,
            show (Function.update ![V x, e, W x, ζ] 3 ζ' : Fin 4 → TangentSpace I x) =
              ![V x, e, W x, ζ'] from by funext j; fin_cases j <;> rfl]
        have h2 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ + ζ'] =
            SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] +
              SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ'] := by
          rw [show (![V x, W x, e, ζ + ζ'] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, W x, e, ζ] 3 (ζ + ζ') from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_add,
            show (Function.update ![V x, W x, e, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, W x, e, ζ] from by funext j; fin_cases j <;> rfl,
            show (Function.update ![V x, W x, e, ζ] 3 ζ' : Fin 4 → TangentSpace I x) =
              ![V x, W x, e, ζ'] from by funext j; fin_cases j <;> rfl]
        have h3 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ + ζ', e, W x] =
            SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] +
              SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ', e, W x] := by
          rw [show (![V x, ζ + ζ', e, W x] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, ζ, e, W x] 1 (ζ + ζ') from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_add,
            show (Function.update ![V x, ζ, e, W x] 1 ζ : Fin 4 → TangentSpace I x) =
              ![V x, ζ, e, W x] from by funext j; fin_cases j <;> rfl,
            show (Function.update ![V x, ζ, e, W x] 1 ζ' : Fin 4 → TangentSpace I x) =
              ![V x, ζ', e, W x] from by funext j; fin_cases j <;> rfl]
        rw [h1, h2, h3]; ring
      map_smul' := by
        intro c ζ
        have h1 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, c • ζ] =
            c • SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] := by
          rw [show (![V x, e, W x, c • ζ] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, e, W x, ζ] 3 (c • ζ) from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_smul,
            show (Function.update ![V x, e, W x, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, e, W x, ζ] from by funext j; fin_cases j <;> rfl]
        have h2 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, c • ζ] =
            c • SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] := by
          rw [show (![V x, W x, e, c • ζ] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, W x, e, ζ] 3 (c • ζ) from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_smul,
            show (Function.update ![V x, W x, e, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, W x, e, ζ] from by funext j; fin_cases j <;> rfl]
        have h3 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, c • ζ, e, W x] =
            c • SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] := by
          rw [show (![V x, c • ζ, e, W x] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, ζ, e, W x] 1 (c • ζ) from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_smul,
            show (Function.update ![V x, ζ, e, W x] 1 ζ : Fin 4 → TangentSpace I x) =
              ![V x, ζ, e, W x] from by funext j; fin_cases j <;> rfl]
        rw [h1, h2, h3]
        simp only [smul_eq_mul, RingHom.id_apply]
        ring }

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma zPrincipalCovec_apply (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e ζ : TangentSpace I x) :
    secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e ζ =
      (1 / 2 : ℝ) *
        (SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ]
          + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ]
          - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x]) := rfl

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma zPrincipalCovec_add (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e e' : TangentSpace I x) :
    secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (e + e') =
      secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e
        + secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e' := by
  ext ζ
  rw [add_apply, zPrincipalCovec_apply, zPrincipalCovec_apply,
    zPrincipalCovec_apply]
  have h1 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e + e', W x, ζ] =
      SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] +
        SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e', W x, ζ] := by
    rw [show (![V x, e + e', W x, ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, e, W x, ζ] 1 (e + e') from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_add,
      show (Function.update ![V x, e, W x, ζ] 1 e : Fin 4 → TangentSpace I x) = ![V x, e, W x, ζ]
        from by
        funext j; fin_cases j <;> rfl,
      show (Function.update ![V x, e, W x, ζ] 1 e' : Fin 4 → TangentSpace I x) = ![V x, e', W x, ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h2 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e + e', ζ] =
      SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] +
        SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e', ζ] := by
    rw [show (![V x, W x, e + e', ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, W x, e, ζ] 2 (e + e') from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_add,
      show (Function.update ![V x, W x, e, ζ] 2 e : Fin 4 → TangentSpace I x) = ![V x, W x, e, ζ]
        from by
        funext j; fin_cases j <;> rfl,
      show (Function.update ![V x, W x, e, ζ] 2 e' : Fin 4 → TangentSpace I x) = ![V x, W x, e', ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h3 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e + e', W x] =
      SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] +
        SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e', W x] := by
    rw [show (![V x, ζ, e + e', W x] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, ζ, e, W x] 2 (e + e') from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_add,
      show (Function.update ![V x, ζ, e, W x] 2 e : Fin 4 → TangentSpace I x) = ![V x, ζ, e, W x]
        from by
        funext j; fin_cases j <;> rfl,
      show (Function.update ![V x, ζ, e, W x] 2 e' : Fin 4 → TangentSpace I x) = ![V x, ζ, e', W x]
        from by
        funext j; fin_cases j <;> rfl]
  rw [h1, h2, h3]; ring

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma zPrincipalCovec_smul (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (c : ℝ) (e : TangentSpace I x) :
    secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (c • e) =
      c • secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e := by
  ext ζ
  rw [smul_apply, zPrincipalCovec_apply, zPrincipalCovec_apply]
  have h1 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, c • e, W x, ζ] =
      c • SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] := by
    rw [show (![V x, c • e, W x, ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, e, W x, ζ] 1 (c • e) from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_smul,
      show (Function.update ![V x, e, W x, ζ] 1 e : Fin 4 → TangentSpace I x) = ![V x, e, W x, ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h2 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, c • e, ζ] =
      c • SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] := by
    rw [show (![V x, W x, c • e, ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, W x, e, ζ] 2 (c • e) from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_smul,
      show (Function.update ![V x, W x, e, ζ] 2 e : Fin 4 → TangentSpace I x) = ![V x, W x, e, ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h3 : SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, c • e, W x] =
      c • SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] := by
    rw [show (![V x, ζ, c • e, W x] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, ζ, e, W x] 2 (c • e) from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_smul,
      show (Function.update ![V x, ζ, e, W x] 2 e : Fin 4 → TangentSpace I x) = ![V x, ζ, e, W x]
        from by
        funext j; fin_cases j <;> rfl]
  rw [h1, h2, h3]
  simp only [smul_eq_mul]; ring

def alignedPrincipalEndoZSlot (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : E →ₗ[ℝ] E where
  toFun := fun e => tangentSpaceModelContinuousLinearEquiv (I := I) x
    (inverseMetricSharpFib (I := I) g₁ x
      (dualToCotangent (I := I)
        ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm e) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
  map_add' := fun e e' => by
    let m := tangentSpaceModelContinuousLinearEquiv (I := I) x
    change m (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm (e + e')) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) =
      m (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) +
        m (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e') :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
    rw [map_add]
    rw [show ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x
          (m.symm e + m.symm e') : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)) =
        ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) +
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e') :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) from by
      exact congrArg (fun A : TangentSpace I x →L[ℝ] ℝ =>
        (A : Module.Dual ℝ (TangentSpace I x)))
          (zPrincipalCovec_add (I := I) (M := M) g₀ S V W x (m.symm e) (m.symm e')),
      dualToCotangent_add, map_add, map_add]
  map_smul' := fun c e => by
    let m := tangentSpaceModelContinuousLinearEquiv (I := I) x
    change m (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm (c • e)) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) =
      c • m (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
    rw [map_smul]
    rw [show ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (c • m.symm e) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) =
        c • ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) from by
      exact congrArg (fun A : TangentSpace I x →L[ℝ] ℝ =>
        (A : Module.Dual ℝ (TangentSpace I x)))
          (zPrincipalCovec_smul (I := I) (M := M) g₀ S V W x c (m.symm e)),
      dualToCotangent_smulC, map_smul, map_smul]

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma alignedPrincipalEndoCZ_inner (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e ζ : TangentSpace I x) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x e))) ζ =
      (1 / 2 : ℝ) *
        (SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ]
          + SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ]
          - SectionDifference.unitModelTangent (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x]) := by
  change g₁.inner x (inverseMetricSharpFib (I := I) g₁ x
    (dualToCotangent (I := I)
      ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e :
        TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) ζ = _
  rw [inverseMetricSharpFib_inner (I := I) g₁ x _ ζ, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent]
  exact zPrincipalCovec_apply (I := I) (M := M) g₀ S V W x e ζ

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma alignedPrincipalEndo_metricPerturbation_trace_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    LinearMap.trace ℝ E (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  rw [← trace_eq_cometricLmodel_pairing_sum (I := I) (M := M) g₁ x
    (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x)]
  rw [ricciDeTurckPrincipalCoefficientZ_operatorFieldApplication_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d := cometricLmodel (I := I) g₁ x
    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis k))
  let b := (Module.finBasis ℝ E) k
  have h := alignedPrincipalEndoCZ_inner (I := I) (M := M) g₀ g₁ S V W x
    (e.symm d) (e.symm b)
  convert h using 1
  all_goals with_unfolding_all rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem alignedPrincipalEndo_sub_metricPerturbation_inner (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e ζ : TangentSpace I x) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndo (I := I) (M := M) g₀ g₁
              (⟨smoothExtensionTangent (I := I) x e,
                smoothExtensionTangent_contMDiff (I := I) x e⟩) W x
                (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
            - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x
                (tangentSpaceModelContinuousLinearEquiv (I := I) x e))) ζ =
      (1 / 2 : ℝ) *
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![(leviCivitaConnection (I := I) g₀).toFun
                (fun b => (⟨smoothExtensionTangent (I := I) x e,
                  smoothExtensionTangent_contMDiff (I := I) x e⟩ :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x (V x), W x, ζ]
          + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![e, (leviCivitaConnection (I := I) g₀).toFun (fun b => W b) x (V x), ζ]
          + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![(leviCivitaConnection (I := I) g₀).toFun (fun b => W b) x (V x), e, ζ]
          + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![W x, (leviCivitaConnection (I := I) g₀).toFun
                (fun b => (⟨smoothExtensionTangent (I := I) x e,
                  smoothExtensionTangent_contMDiff (I := I) x e⟩ :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x (V x), ζ]
          - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![ζ, (leviCivitaConnection (I := I) g₀).toFun
                (fun b => (⟨smoothExtensionTangent (I := I) x e,
                  smoothExtensionTangent_contMDiff (I := I) x e⟩ :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x (V x), W x]
          - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![ζ, e, (leviCivitaConnection (I := I) g₀).toFun (fun b => W b) x (V x)]) := by
  classical
  set ei : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x e, smoothExtensionTangent_contMDiff (I := I) x e⟩ with hei
  have heix : ei x = e := smoothExtensionTangent_eq (I := I) x e
  rw [map_sub, map_sub, sub_apply]
  rw [alignedPrincipalEndoC_inner_secondKoszul (I := I) (M := M) g₀ g₁ S hbil ei W x (V x) ζ]
  rw [alignedPrincipalEndoCZ_inner (I := I) (M := M) g₀ g₁ S V W x e ζ]
  simp only [unitModelTangent_eq_eval]
  rw [heix]
  ring

def palatiniTracedPrincipalZRemainder (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (alignedPrincipalEndo (I := I) (M := M) g₀ g₁
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩)
          W x (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
        - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i)
  + (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩)
          W x (V x))) i)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipal_Zslot_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZRemainder (I := I) (M := M) g₀ g₁ S V W x := by
  classical
  rw [← alignedPrincipalEndo_metricPerturbation_trace_eq (I := I) (M := M) g₀ g₁ S V W x]
  rw [← trace_eq_basis_repr_sum (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x)]
  rw [palatiniTracedPrincipalZRemainder]
  have hsumeq : ∀ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i
          + ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndo (I := I) (M := M) g₀ g₁
                  (⟨smoothExtensionTangent (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                    smoothExtensionTangent_contMDiff (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W x
                    (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  i
            + (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩) W x (V x))) i) := by
    intro i
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    set ei : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (e.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)),
        smoothExtensionTangent_contMDiff (I := I) x (e.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))⟩ with hei
    have hsplit := g1Principal_splitC (I := I) (M := M) g₀ g₁ ei W x (V x)
    unfold g1PrincipalVec at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply, ← alignedPrincipalEndoC_apply]
    rw [show (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ ei W x (e (V x))) i =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) i
        + (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ ei W x (e (V x))
              - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                i from by
      rw [map_sub, Finsupp.sub_apply]
      ring]
    rw [add_assoc]
  rw [Finset.sum_congr rfl fun i _ => hsumeq i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference

end
