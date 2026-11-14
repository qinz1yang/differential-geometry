module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantDerivativeQuadraticBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.DeTurckLieBicontraction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (connectionDifferenceCovDerivBiContrFib deTurckLieConnectionDifferenceDerivativeBiContrFib_contMDiff deTurckLieCovariantDerivativeInsertionFib deTurckLieCovariantDerivativeInsertionFib_contMDiff
    deTurckLieFib deTurckLieCoeffField deTurckLieCoeffField_toSection
    deTurckConnectionDifferenceCovDeriv connectionDifference_pairing_mdiffAt connectionDifferenceCovDerivOp deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
  (metricPerturbationPath convexPerturbation metricPerturbationPath_inner_of_mem convexPerturbation_gFibreOpBound_abs
    abs_convex_smallConstant_lt_one metricPerturbationPathDomain)
open DifferentialGeometry.SmoothRiemannianMetric
  (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (covGrad connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel)
open DifferentialGeometry.Geometry.Curvature
  (exists_covDerivConnectionDifference_gQuadratic_le_of_jetEnvelope
    abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
  (g0FlatCLM cotangentToDual_g0FlatCLM g0FlatCLM_apply)

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section DeTurckLieConnectionDifferenceDerivativeGridBrick

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

def _root_.DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower.pairTraceSlotPermutation :
    Equiv.Perm (Fin 6) :=
  ⟨fun i => (![1, 3, 4, 5, 0, 2] : Fin 6 → Fin 6) i,
   fun i => (![4, 0, 5, 1, 2, 3] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (x : M) (t : Tensor0SSpace 0 I x) :
    t = (Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0)) • unitTensor (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [show m = (fun i : Fin 0 => i.elim0 : Fin 0 → E) from by
    funext k
    exact k.elim0]
  rw [Tensor0SSpace.toModel_smul, smul_apply]
  rw [show Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x)
      (fun i : Fin 0 => i.elim0) = 1 from by
    rw [unitTensor, Tensor0SSpace.toModel_ofModel]
    rfl]
  rw [smul_eq_mul, mul_one]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma slotExtendIter_two_toModel_deTurckLieConnectionDifferenceDerivative (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x)
    (u : Fin 6 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (u i)) =
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (u 1)] *
        unitModel (I := I) (M := M) g₀ 4 X x
          (fun k : Fin 4 => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (u (Fin.natAdd 2 k))) := by
  have huncurry (n : ℕ) (F : TangentSpace I x →L[ℝ] Tensor0SSpace n I x)
      (v : TangentSpace I x) (vs : Fin n → TangentSpace I x) :
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) n x).symm F).eval
          (Fin.cons v vs) = (F v).eval vs := by
    have h := TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := n)
      (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) n x).symm F)
      (v0 := v) (vs := vs)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hu : (Fin.cons (u 0) (Matrix.vecTail u) : Fin 6 → TangentSpace I x) = u := by
    funext k
    exact Fin.cases rfl (fun i => rfl) k
  have htail : (Matrix.vecTail u : Fin 5 → TangentSpace I x) =
      Fin.cons (u 1) (fun k : Fin 4 => u (Fin.natAdd 2 k)) := by
    funext k
    refine Fin.cases rfl (fun i => ?_) k
    change u (Fin.succ (Fin.succ i)) = u (Fin.natAdd 2 i)
    congr 1
    exact Fin.ext (by simp [Fin.succ, Fin.natAdd]; omega)
  let t : Tensor0SSpace 0 I x :=
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D (u 0)) (u 1)
  rw [Tensor0SSpace.toModel_apply_tangent]
  change ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 5 x).symm
    ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 5 I x from
      (slotExtendIter (I := I) (M := M) g₀ 0 4 1 X).toSection x).comp
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D))).eval u = _
  conv_lhs => rw [← hu, huncurry 5]
  change ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 4 x).symm
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x).comp
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D (u 0))))).eval
          (Matrix.vecTail u) = _
  conv_lhs => rw [htail, huncurry 4]
  change ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
    X.toSection x) t).eval (fun k : Fin 4 => u (Fin.natAdd 2 k)) = _
  have htval : Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0) =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (u 1)] := by
    rw [show (fun i : Fin 0 => i.elim0 : Fin 0 → E) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((fun j : Fin 0 => j.elim0) i)) from Subsingleton.elim _ _]
    rw [Tensor0SSpace.toModel_apply_tangent]
    change (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D (u 0)) (u 1)).eval
        (fun i : Fin 0 => i.elim0) = _
    calc
      _ = D.eval (Fin.cons (u 0) (Fin.cons (u 1) (fun i : Fin 0 => i.elim0))) :=
        (TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 0)
          (T := tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D (u 0))
          (v0 := u 1) (vs := fun i : Fin 0 => i.elim0)).trans
          (TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 1)
            (T := D) (v0 := u 0) (vs := Fin.cons (u 1) (fun i : Fin 0 => i.elim0)))
      _ = _ := by
        rw [← Tensor0SSpace.toModel_apply_tangent]
        refine congrArg _ ?_
        funext k
        refine Fin.cases rfl (fun i => ?_) k
        refine Fin.cases rfl (fun i2 => i2.elim0) i
  have hdecomp := tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative
    (I := I) (M := M) x t
  rw [htval] at hdecomp
  rw [hdecomp, map_smul]
  rw [Tensor0SSpace.eval_smul, smul_eq_mul, ← Tensor0SSpace.toModel_apply_tangent]
  rfl

def cometricDoubleTraceSmoothCcTensor (g₀ g₁ : SmoothRiemannianMetric I M) (s : ℕ) :
    SmoothCcTensor g₀ (s + 2) s where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace (s + 2) s I x from cometricDoubleTraceFib (I := I) g₁ s x)
      contMDiff_toFun := cometricDoubleTraceFib_contMDiff (I := I) g₁ s }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma toModel_cons_sum_smul_deTurckLieConnectionDifferenceDerivative {n : ℕ}
    (Zm : Tensor0SModel (n + 1) ℝ E) (d : ℕ) (t : Fin d → ℝ)
    (u : Fin d → E) (rest : Fin n → E) :
    Zm (Fin.cons (∑ c, t c • u c) rest) =
      ∑ c, t c * Zm (Fin.cons (u c) rest) := by
  classical
  have h1 : ∀ v : E, (Fin.cons v rest : Fin (n + 1) → E) =
      Function.update (Fin.cons (0 : E) rest) 0 v := by
    intro v
    rw [Fin.update_cons_zero]
  rw [h1 (∑ c, t c • u c)]
  change (Zm.toMultilinearMap : MultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ)
      (Function.update (Fin.cons (0 : E) rest) 0 (∑ c, t c • u c)) =
    ∑ c, t c * Zm (Fin.cons (u c) rest)
  rw [MultilinearMap.map_update_sum (f := Zm.toMultilinearMap) (t := Finset.univ) (i := 0)
    (g := fun c => t c • u c) (m := Fin.cons (0 : E) rest)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MultilinearMap.map_update_smul]
  rw [← h1 (u c)]
  rw [smul_eq_mul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma toModel_cons_cons_sum_smul_deTurckLieConnectionDifferenceDerivative {n : ℕ}
    (Zm : Tensor0SModel (n + 2) ℝ E) (aa : E) (d : ℕ) (t : Fin d → ℝ)
    (u : Fin d → E) (rest : Fin n → E) :
    Zm (Fin.cons aa (Fin.cons (∑ c, t c • u c) rest)) =
      ∑ c, t c * Zm (Fin.cons aa (Fin.cons (u c) rest)) := by
  classical
  have h1 : ∀ v : E, (Fin.cons aa (Fin.cons v rest) : Fin (n + 2) → E) =
      Function.update (Fin.cons aa (Fin.cons (0 : E) rest)) 1 v := by
    intro v
    rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl]
    rw [← Fin.cons_update]
    rw [Fin.update_cons_zero]
  rw [h1 (∑ c, t c • u c)]
  change (Zm.toMultilinearMap : MultilinearMap ℝ (fun _ : Fin (n + 2) => E) ℝ)
      (Function.update (Fin.cons aa (Fin.cons (0 : E) rest)) 1 (∑ c, t c • u c)) =
    ∑ c, t c * Zm (Fin.cons aa (Fin.cons (u c) rest))
  rw [MultilinearMap.map_update_sum (f := Zm.toMultilinearMap) (t := Finset.univ) (i := 1)
    (g := fun c => t c • u c) (m := Fin.cons aa (Fin.cons (0 : E) rest))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MultilinearMap.map_update_smul]
  rw [← h1 (u c)]
  rw [smul_eq_mul]
  rfl

end DeTurckLieConnectionDifferenceDerivativeGridBrick

end DifferentialGeometry.Analysis.Sobolev

end
