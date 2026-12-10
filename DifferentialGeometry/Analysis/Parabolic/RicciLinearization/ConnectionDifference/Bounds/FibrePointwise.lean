module

public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Basic
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.KernelJetGrid
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply)
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Bounds





open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

noncomputable def tangentModel (x : M) : TangentSpace I x →L[ℝ] E :=
  tangentSpaceModelContinuousLinearEquiv (I := I) x

section UniformBound

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma flat_toModel_apply (g₀ : SmoothRiemannianMetric I M) (x : M)
    (uu : TangentSpace I x) (v : Fin 1 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x uu) v =
      g₀.inner x uu ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)) := by
  have h1 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x uu) v =
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x uu)
        (fun j : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j)) := rfl
  rw [h1]
  have h2 : (fun j : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j)) =
      (fun _ : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)) := by
    funext j
    fin_cases j
    rfl
  rw [h2]
  rw [show (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x uu)
        (fun _ : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)) =
      cotangentToDual (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x uu)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    from (cotangentToDual_apply (I := I) (x := x) _ _).symm]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma dualPair_sum_swap (g₀ : SmoothRiemannianMetric I M) (x : M)
    (F : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E → E → ℝ)
    (hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z))
    (hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z))
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a) :
    (∑ i : Fin (Module.finrank ℝ E),
        F (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i)) ((Module.finBasis ℝ E) i)) =
      ∑ a : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (e a)) := by
  classical
  let ι := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have hcdual : ∀ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i) =
        LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i) := by
    intro i
    rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
    congr 1
    exact congrFun (Module.Basis.coe_dualBasis (Module.finBasis ℝ E)) i
  have hexp : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i) =
        ∑ a : Fin n, ((Module.finBasis ℝ E).coord i (ι (e a))) •
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)) := by
    intro i
    apply ContinuousMultilinearMap.ext
    intro v
    rw [DifferentialGeometry.Geometry.TensorField.Algebra.model_covectorOfCLM_apply, hcdual i]
    have hRHS : (∑ a : Fin n, ((Module.finBasis ℝ E).coord i (ι (e a))) •
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) v =
        ∑ a : Fin n, ((Module.finBasis ℝ E).coord i (ι (e a))) *
          g₀.inner x (e a) (ι.symm (v 0)) := by
      rw [sum_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [smul_apply, flat_toModel_apply, smul_eq_mul]
    rw [hRHS]
    have hv0 : v 0 =
        ∑ a : Fin n, g₀.inner x (e a) (ι.symm (v 0)) • ι (e a) := by
      have h := congrArg ι (hrepr (ι.symm (v 0)))
      simpa only [ContinuousLinearEquiv.apply_symm_apply, map_sum, map_smul] using h
    calc LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i) (v 0)
        = (Module.finBasis ℝ E).coord i (v 0) := rfl
      _ = (Module.finBasis ℝ E).coord i
            (∑ a : Fin n, g₀.inner x (e a) (ι.symm (v 0)) • ι (e a)) := by
          exact congrArg ((Module.finBasis ℝ E).coord i) hv0
      _ = ∑ a : Fin n, g₀.inner x (e a) (ι.symm (v 0)) *
            (Module.finBasis ℝ E).coord i (ι (e a)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [map_smul, smul_eq_mul]
      _ = ∑ a : Fin n, (Module.finBasis ℝ E).coord i (ι (e a)) *
            g₀.inner x (e a) (ι.symm (v 0)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          ring
  calc (∑ i : Fin (Module.finrank ℝ E),
        F (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i)) ((Module.finBasis ℝ E) i))
      = ∑ i : Fin (Module.finrank ℝ E), ∑ a : Fin n,
          ((Module.finBasis ℝ E).coord i (ι (e a))) *
            F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) ((Module.finBasis ℝ E) i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hexp i]
        set ℓ := IsLinearMap.mk' (fun β => F β ((Module.finBasis ℝ E) i))
          (hFβ ((Module.finBasis ℝ E) i)) with hℓ
        have hFℓ : ∀ β, F β ((Module.finBasis ℝ E) i) = ℓ β := fun β => rfl
        rw [hFℓ, map_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_smul, smul_eq_mul, ← hFℓ]
    _ = ∑ a : Fin n, ∑ i : Fin (Module.finrank ℝ E),
          ((Module.finBasis ℝ E).coord i ((e a : E))) *
            F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) ((Module.finBasis ℝ E) i) :=
        Finset.sum_comm
    _ = ∑ a : Fin n,
          F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) ((e a : E)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        set ℓ := IsLinearMap.mk'
          (fun z : E => F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) z)
          (hFz (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))) with hℓ
        have hFℓ : ∀ z, F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) z = ℓ z := fun z => rfl
        calc (∑ i : Fin (Module.finrank ℝ E),
              ((Module.finBasis ℝ E).coord i (ι (e a))) *
                F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) ((Module.finBasis ℝ E) i))
            = ∑ i : Fin (Module.finrank ℝ E),
                ℓ (((Module.finBasis ℝ E).coord i (ι (e a))) • (Module.finBasis ℝ E) i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [map_smul, smul_eq_mul, ← hFℓ]
          _ = ℓ (∑ i : Fin (Module.finrank ℝ E),
                ((Module.finBasis ℝ E).coord i (ι (e a))) • (Module.finBasis ℝ E) i) :=
              (map_sum ℓ _ _).symm
          _ = F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) (ι (e a)) := by
              rw [← hFℓ]
              congr 1
              have hbe := (Module.finBasis ℝ E).sum_repr (ι (e a))
              calc (∑ i : Fin (Module.finrank ℝ E),
                    ((Module.finBasis ℝ E).coord i (ι (e a))) • (Module.finBasis ℝ E) i)
                  = ∑ i : Fin (Module.finrank ℝ E),
                      ((Module.finBasis ℝ E).repr (ι (e a)) i) • (Module.finBasis ℝ E) i := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [Module.Basis.coord_apply]
                _ = ι (e a) := hbe

def fibPointwiseBound (g₀ : SmoothRiemannianMetric I M) (x : M) (d : ℕ) (c : ℝ)
    (Z : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x) : Prop :=
  0 ≤ c ∧ ∀ w : Fin d → TangentSpace I x,
    |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z (fun j => Bounds.tangentModel (I := I) x (w j))| ≤
      c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
lemma fibPointwiseBound_coframe (g₀ : SmoothRiemannianMetric I M) (x : M) (d : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (K : Fin d → Fin n) :
    fibPointwiseBound (I := I) g₀ x d 1 (coframeS (I := I) (M := M) g₀ x d e K) := by
  refine ⟨zero_le_one, ?_⟩
  intro w
  have hval : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (coframeS (I := I) (M := M) g₀ x d e K)
        (fun j => Bounds.tangentModel (I := I) x (w j)) =
      coframeS (I := I) (M := M) g₀ x d e K (fun j => w j) := rfl
  rw [hval, coframeS_apply, one_mul, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => ?_)
  have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x (e (K j)) (w j)
  have h1 : g₀.inner x (e (K j)) (e (K j)) = 1 := by rw [horth (K j) (K j)]; simp
  rw [h1, Real.sqrt_one, one_mul] at hcs
  exact hcs

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_slotPerm (g₀ : SmoothRiemannianMetric I M) (x : M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) {c : ℝ} {Z : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x}
    (hZ : fibPointwiseBound (I := I) g₀ x d c Z) :
    fibPointwiseBound (I := I) g₀ x d c (slotPermCLM (I := I) ρ x Z) := by
  refine ⟨hZ.1, ?_⟩
  intro w
  have hsp : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (slotPermCLM (I := I) ρ x Z)
      (fun j => Bounds.tangentModel (I := I) x (w j)) =
      (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z))
        (fun j => Bounds.tangentModel (I := I) x (w j)) := by
    rw [slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
  rw [hsp, ContinuousMultilinearMap.domDomCongr_apply]
  have hb := hZ.2 (fun j => w (ρ j))
  refine le_trans hb (le_of_eq ?_)
  congr 1
  exact Equiv.prod_comp ρ (fun j => Real.sqrt (g₀.inner x (w j) (w j)))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_prod_nonneg (g₀ : SmoothRiemannianMetric I M) (x : M) {d : ℕ}
    (w : Fin d → TangentSpace I x) :
    0 ≤ ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
  Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma connectionDifference_flat_factor_bound (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    {CA : ℝ}
    (hpwA : ∀ v w : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        CA * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w))
    (a : Fin n) (v : Fin 2 → TangentSpace I x) :
    |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x)
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
        (fun j => (v j : E))| ≤
      CA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))) := by
  have h1 : DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x)
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) :=
    (toModel_tensorRS_apply (I := I) 1 2 x (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x)
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))).symm
  rw [h1]
  have h2 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
      (fun j => (v j : E)) =
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))) (fun j => v j) := rfl
  rw [h2, ConnectionDifference.connectionDifferenceFib_apply_eval]
  rw [show (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))
      (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (v 0) (v 1)) =
      cotangentToDual (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (v 0) (v 1)) from
    (cotangentToDual_apply (I := I) (x := x) _ _).symm]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x (e a)
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (v 0) (v 1))
  have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
  rw [h1a, Real.sqrt_one, one_mul] at hcs
  refine le_trans hcs (le_trans (hpwA (v 0) (v 1)) (le_of_eq ?_))
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_connContr21 (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x) {CB : ℝ} (hCB : 0 ≤ CB)
    (hB : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => Bounds.tangentModel (I := I) x (v j))| ≤
        CB * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    {c : ℝ} {D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 3 c D) :
    fibPointwiseBound (I := I) g₀ x 4 ((n : ℝ) * CB * c) (connContrCLM (I := I) 2 1 x B D) := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCB) hD.1, ?_⟩
  intro w
  rw [connContrCLM_toModel_apply (I := I) 2 1 x B D
    (fun j => Bounds.tangentModel (I := I) x (w j))]
  have hfirst : ∀ z : E,
      (Fin.cons z (fun j => Bounds.tangentModel (I := I) x (w j)) ∘ Fin.castAdd 2 : Fin 3 → E) =
        ![z, Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  have hlast : ∀ z : E,
      (Fin.cons z (fun j => Bounds.tangentModel (I := I) x (w j)) ∘ Fin.natAdd 3 : Fin 2 → E) =
        ![Bounds.tangentModel (I := I) x (w 2), Bounds.tangentModel (I := I) x (w 3)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  simp only [hfirst, hlast]
  set F : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![z, Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)] *
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B β)
        ![Bounds.tangentModel (I := I) x (w 2), Bounds.tangentModel (I := I) x (w 3)] with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add, add_apply, mul_add]
    · intro cc β
      rw [hF]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [show (![z₁ + z₂, Bounds.tangentModel (I := I) x (w 0),
          Bounds.tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons (z₁ + z₂) ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)] from rfl]
      rw [show (![z₁, Bounds.tangentModel (I := I) x (w 0),
          Bounds.tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons z₁ ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)] from rfl]
      rw [show (![z₂, Bounds.tangentModel (I := I) x (w 0),
          Bounds.tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons z₂ ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)] from rfl]
      rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons (z₁ + z₂) ![Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)]) =
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
              (Fin.cons z₁ ![Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)]) +
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
              (Fin.cons z₂ ![Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)]) from
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.cons_add _ z₁ z₂]
      ring
    · intro cc z
      rw [hF]
      simp only
      rw [show (![cc • z, Bounds.tangentModel (I := I) x (w 0),
          Bounds.tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons (cc • z) ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)] from rfl]
      rw [show (![z, Bounds.tangentModel (I := I) x (w 0),
          Bounds.tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons z ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)] from rfl]
      rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons (cc • z) ![Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)]) =
          cc • DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            (Fin.cons z ![Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)]) from
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.cons_smul _ cc z]
      rw [smul_eq_mul, smul_eq_mul]
      ring
  rw [show (∑ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![((Module.finBasis ℝ E) i),
          Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)] *
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          ![Bounds.tangentModel (I := I) x (w 2), Bounds.tangentModel (I := I) x (w 3)]) =
      ∑ a : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a)) from
    dualPair_sum_swap (I := I) g₀ x F hFβ hFz e hrepr]
  have hterm : ∀ a : Fin n,
      |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a))| ≤
        CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
    intro a
    rw [hF]
    simp only
    rw [abs_mul]
    have hDterm : |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![Bounds.tangentModel (I := I) x (e a), Bounds.tangentModel (I := I) x (w 0),
          Bounds.tangentModel (I := I) x (w 1)]| ≤
        c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
      have harg : (![Bounds.tangentModel (I := I) x (e a), Bounds.tangentModel (I := I) x (w 0),
          Bounds.tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          (fun j => Bounds.tangentModel (I := I) x
            ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      have hb := hD.2 ![e a, w 0, w 1]
      have hprod : (∏ j, Real.sqrt (g₀.inner x ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) j)
          ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) j))) =
          Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)) := by
        rw [Fin.prod_univ_three]
        have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
        rw [show ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) 0) = e a from rfl,
          show ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) 1) = w 0 from rfl,
          show ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) 2) = w 1 from rfl,
          h1a, Real.sqrt_one, one_mul]
      rw [hprod] at hb
      exact hb
    have hBterm : |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
        ![Bounds.tangentModel (I := I) x (w 2), Bounds.tangentModel (I := I) x (w 3)]| ≤
        CB * (Real.sqrt (g₀.inner x (w 2) (w 2)) * Real.sqrt (g₀.inner x (w 3) (w 3))) := by
      have harg : (![Bounds.tangentModel (I := I) x (w 2), Bounds.tangentModel (I := I) x (w 3)] : Fin 2 → E) =
          (fun j => Bounds.tangentModel (I := I) x ((![w 2, w 3] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      exact hB a ![w 2, w 3]
    calc |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![Bounds.tangentModel (I := I) x (e a), Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)]| *
          |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
              ![Bounds.tangentModel (I := I) x (w 2), Bounds.tangentModel (I := I) x (w 3)]|
        ≤ (c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)))) *
            (CB * (Real.sqrt (g₀.inner x (w 2) (w 2)) * Real.sqrt (g₀.inner x (w 3) (w 3)))) :=
          mul_le_mul hDterm hBterm (abs_nonneg _)
            (mul_nonneg hD.1 (by positivity))
      _ = CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
          rw [Fin.prod_univ_four]
          ring
  calc |∑ a : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a))|
      ≤ ∑ a : Fin n,
          |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
            (Bounds.tangentModel (I := I) x (e a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = (n : ℝ) * CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_connContr11 (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x) {CB : ℝ} (hCB : 0 ≤ CB)
    (hB : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CB * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    {c : ℝ} {D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 2 c D) :
    fibPointwiseBound (I := I) g₀ x 3 ((n : ℝ) * CB * c) (connContrCLM (I := I) 1 1 x B D) := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCB) hD.1, ?_⟩
  intro w
  rw [connContrCLM_toModel_apply (I := I) 1 1 x B D
    (fun j => Bounds.tangentModel (I := I) x (w j))]
  have hfirst : ∀ z : E,
      (Fin.cons z (fun j => Bounds.tangentModel (I := I) x (w j)) ∘ Fin.castAdd 2 : Fin 2 → E) =
        ![z, Bounds.tangentModel (I := I) x (w 0)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  have hlast : ∀ z : E,
      (Fin.cons z (fun j => Bounds.tangentModel (I := I) x (w j)) ∘ Fin.natAdd 2 : Fin 2 → E) =
        ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  simp only [hfirst, hlast]
  set F : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![z, Bounds.tangentModel (I := I) x (w 0)] *
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B β)
        ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2)] with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add, add_apply, mul_add]
    · intro cc β
      rw [hF]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [show (![z₁ + z₂, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (z₁ + z₂) ![Bounds.tangentModel (I := I) x (w 0)] from rfl,
        show (![z₁, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₁ ![Bounds.tangentModel (I := I) x (w 0)] from rfl,
        show (![z₂, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₂ ![Bounds.tangentModel (I := I) x (w 0)] from rfl]
      rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons (z₁ + z₂) ![Bounds.tangentModel (I := I) x (w 0)]) =
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
              (Fin.cons z₁ ![Bounds.tangentModel (I := I) x (w 0)]) +
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
              (Fin.cons z₂ ![Bounds.tangentModel (I := I) x (w 0)]) from
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.cons_add _ z₁ z₂]
      ring
    · intro cc z
      rw [hF]
      simp only
      rw [show (![cc • z, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (cc • z) ![Bounds.tangentModel (I := I) x (w 0)] from rfl,
        show (![z, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z ![Bounds.tangentModel (I := I) x (w 0)] from rfl]
      rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons (cc • z) ![Bounds.tangentModel (I := I) x (w 0)]) =
          cc • DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            (Fin.cons z ![Bounds.tangentModel (I := I) x (w 0)]) from
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.cons_smul _ cc z]
      rw [smul_eq_mul, smul_eq_mul]
      ring
  rw [show (∑ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![((Module.finBasis ℝ E) i), Bounds.tangentModel (I := I) x (w 0)] *
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2)]) =
      ∑ a : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a)) from
    dualPair_sum_swap (I := I) g₀ x F hFβ hFz e hrepr]
  have hterm : ∀ a : Fin n,
      |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a))| ≤
        CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
    intro a
    rw [hF]
    simp only
    rw [abs_mul]
    have hDterm : |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![Bounds.tangentModel (I := I) x (e a), Bounds.tangentModel (I := I) x (w 0)]| ≤
        c * Real.sqrt (g₀.inner x (w 0) (w 0)) := by
      have harg : (![Bounds.tangentModel (I := I) x (e a),
          Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          (fun j => Bounds.tangentModel (I := I) x
            ((![e a, w 0] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      have hb := hD.2 ![e a, w 0]
      have hprod : (∏ j, Real.sqrt (g₀.inner x ((![e a, w 0] : Fin 2 → TangentSpace I x) j)
          ((![e a, w 0] : Fin 2 → TangentSpace I x) j))) =
          Real.sqrt (g₀.inner x (w 0) (w 0)) := by
        rw [Fin.prod_univ_two]
        have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
        rw [show ((![e a, w 0] : Fin 2 → TangentSpace I x) 0) = e a from rfl,
          show ((![e a, w 0] : Fin 2 → TangentSpace I x) 1) = w 0 from rfl,
          h1a, Real.sqrt_one, one_mul]
      rw [hprod] at hb
      exact hb
    have hBterm : |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
        ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2)]| ≤
        CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2))) := by
      have harg : (![Bounds.tangentModel (I := I) x (w 1),
          Bounds.tangentModel (I := I) x (w 2)] : Fin 2 → E) =
          (fun j => Bounds.tangentModel (I := I) x
            ((![w 1, w 2] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      exact hB a ![w 1, w 2]
    calc |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![Bounds.tangentModel (I := I) x (e a), Bounds.tangentModel (I := I) x (w 0)]| *
          |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
              ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2)]|
        ≤ (c * Real.sqrt (g₀.inner x (w 0) (w 0))) *
            (CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2)))) :=
          mul_le_mul hDterm hBterm (abs_nonneg _)
            (mul_nonneg hD.1 (by positivity))
      _ = CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
          rw [Fin.prod_univ_three]
          ring
  calc |∑ a : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a))|
      ≤ ∑ a : Fin n,
          |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
            (Bounds.tangentModel (I := I) x (e a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = (n : ℝ) * CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_connContr12 (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (B : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x) {CB : ℝ} (hCB : 0 ≤ CB)
    (hB : ∀ (a : Fin n) (v : Fin 3 → TangentSpace I x),
      |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CB * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1)) *
          Real.sqrt (g₀.inner x (v 2) (v 2))))
    {c : ℝ} {D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 2 c D) :
    fibPointwiseBound (I := I) g₀ x 4 ((n : ℝ) * CB * c) (connContrCLM (I := I) 1 2 x B D) := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCB) hD.1, ?_⟩
  intro w
  rw [connContrCLM_toModel_apply (I := I) 1 2 x B D
    (fun j => Bounds.tangentModel (I := I) x (w j))]
  have hfirst : ∀ z : E,
      (Fin.cons z (fun j => Bounds.tangentModel (I := I) x (w j)) ∘ Fin.castAdd 3 : Fin 2 → E) =
        ![z, Bounds.tangentModel (I := I) x (w 0)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  have hlast : ∀ z : E,
      (Fin.cons z (fun j => Bounds.tangentModel (I := I) x (w j)) ∘ Fin.natAdd 2 : Fin 3 → E) =
        ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2),
          Bounds.tangentModel (I := I) x (w 3)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  simp only [hfirst, hlast]
  set F : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![z, Bounds.tangentModel (I := I) x (w 0)] *
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B β)
        ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2),
          Bounds.tangentModel (I := I) x (w 3)] with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add, add_apply, mul_add]
    · intro cc β
      rw [hF]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [show (![z₁ + z₂, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (z₁ + z₂) ![Bounds.tangentModel (I := I) x (w 0)] from rfl,
        show (![z₁, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₁ ![Bounds.tangentModel (I := I) x (w 0)] from rfl,
        show (![z₂, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₂ ![Bounds.tangentModel (I := I) x (w 0)] from rfl]
      rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons (z₁ + z₂) ![Bounds.tangentModel (I := I) x (w 0)]) =
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
              (Fin.cons z₁ ![Bounds.tangentModel (I := I) x (w 0)]) +
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
              (Fin.cons z₂ ![Bounds.tangentModel (I := I) x (w 0)]) from
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.cons_add _ z₁ z₂]
      ring
    · intro cc z
      rw [hF]
      simp only
      rw [show (![cc • z, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (cc • z) ![Bounds.tangentModel (I := I) x (w 0)] from rfl,
        show (![z, Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z ![Bounds.tangentModel (I := I) x (w 0)] from rfl]
      rw [show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons (cc • z) ![Bounds.tangentModel (I := I) x (w 0)]) =
          cc • DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            (Fin.cons z ![Bounds.tangentModel (I := I) x (w 0)]) from
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.cons_smul _ cc z]
      rw [smul_eq_mul, smul_eq_mul]
      ring
  rw [show (∑ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![((Module.finBasis ℝ E) i), Bounds.tangentModel (I := I) x (w 0)] *
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2),
            Bounds.tangentModel (I := I) x (w 3)]) =
      ∑ a : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a)) from
    dualPair_sum_swap (I := I) g₀ x F hFβ hFz e hrepr]
  have hterm : ∀ a : Fin n,
      |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a))| ≤
        CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
    intro a
    rw [hF]
    simp only
    rw [abs_mul]
    have hDterm : |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![Bounds.tangentModel (I := I) x (e a), Bounds.tangentModel (I := I) x (w 0)]| ≤
        c * Real.sqrt (g₀.inner x (w 0) (w 0)) := by
      have harg : (![Bounds.tangentModel (I := I) x (e a),
          Bounds.tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          (fun j => Bounds.tangentModel (I := I) x
            ((![e a, w 0] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      have hb := hD.2 ![e a, w 0]
      have hprod : (∏ j, Real.sqrt (g₀.inner x ((![e a, w 0] : Fin 2 → TangentSpace I x) j)
          ((![e a, w 0] : Fin 2 → TangentSpace I x) j))) =
          Real.sqrt (g₀.inner x (w 0) (w 0)) := by
        rw [Fin.prod_univ_two]
        have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
        rw [show ((![e a, w 0] : Fin 2 → TangentSpace I x) 0) = e a from rfl,
          show ((![e a, w 0] : Fin 2 → TangentSpace I x) 1) = w 0 from rfl,
          h1a, Real.sqrt_one, one_mul]
      rw [hprod] at hb
      exact hb
    have hBterm : |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
        ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2),
          Bounds.tangentModel (I := I) x (w 3)]| ≤
        CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2)) *
          Real.sqrt (g₀.inner x (w 3) (w 3))) := by
      have harg : (![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2),
          Bounds.tangentModel (I := I) x (w 3)] : Fin 3 → E) =
          (fun j => Bounds.tangentModel (I := I) x
            ((![w 1, w 2, w 3] : Fin 3 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      exact hB a ![w 1, w 2, w 3]
    calc |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![Bounds.tangentModel (I := I) x (e a), Bounds.tangentModel (I := I) x (w 0)]| *
          |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel B
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
              ![Bounds.tangentModel (I := I) x (w 1), Bounds.tangentModel (I := I) x (w 2),
                Bounds.tangentModel (I := I) x (w 3)]|
        ≤ (c * Real.sqrt (g₀.inner x (w 0) (w 0))) *
            (CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2)) *
              Real.sqrt (g₀.inner x (w 3) (w 3)))) :=
          mul_le_mul hDterm hBterm (abs_nonneg _)
            (mul_nonneg hD.1 (by positivity))
      _ = CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
          rw [Fin.prod_univ_four]
          ring
  calc |∑ a : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
          (Bounds.tangentModel (I := I) x (e a))|
      ≤ ∑ a : Fin n,
          |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a)))
            (Bounds.tangentModel (I := I) x (e a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = (n : ℝ) * CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma cometricDoubleTrace_toModel_bound (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    {q : ℝ}
    (hqb : ∀ b : Fin n,
      Real.sqrt (g₀.inner x
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))) ≤ q)
    {c : ℝ} {Z : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x}
    (hZ : fibPointwiseBound (I := I) g₀ x 4 c Z)
    (w : Fin 2 → TangentSpace I x) :
    |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₁ 2 x Z)
        (fun j => Bounds.tangentModel (I := I) x (w j))| ≤
      (n : ℝ) * q * c *
        (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel, DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply]
  set F : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
      (Fin.cons (cometricLmodel (I := I) g₁ x β)
        (Fin.cons z ![Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)])) with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add]
      exact (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z).toMultilinearMap.cons_add _ _ _
    · intro cc β
      rw [hF]
      simp only [map_smul]
      exact (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z).toMultilinearMap.cons_smul _ _ _
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    have hupd : ∀ z : E,
        (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons z ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)]) : Fin 4 → E) =
        Function.update (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons (0 : E) ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)])) 1 z := by
      intro z
      funext j
      fin_cases j <;> rfl
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [hupd (z₁ + z₂), hupd z₁, hupd z₂]
      exact (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z).map_update_add _ 1 z₁ z₂
    · intro cc z
      rw [hF]
      simp only
      rw [hupd (cc • z), hupd z, smul_eq_mul]
      have := (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z).map_update_smul
        (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons (0 : E) ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)])) 1 cc z
      rw [this, smul_eq_mul]
  have hswap : (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
        (Fin.cons (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k)
            (fun j => Bounds.tangentModel (I := I) x (w j))))) =
      ∑ b : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))
          (Bounds.tangentModel (I := I) x (e b)) := by
    have hargs : ∀ (z : E) (β : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E),
        (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons z (fun j => Bounds.tangentModel (I := I) x (w j))) :
          Fin 4 → E) =
        Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons z ![Bounds.tangentModel (I := I) x (w 0),
            Bounds.tangentModel (I := I) x (w 1)]) := by
      intro z β
      funext j
      fin_cases j <;> rfl
    have hpre : (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Z
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k)
              (fun j => Bounds.tangentModel (I := I) x (w j))))) =
        ∑ k : Fin (Module.finrank ℝ E),
          F (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)) ((Module.finBasis ℝ E) k) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hF]
      simp only
      rw [hargs]
    rw [hpre]
    exact dualPair_sum_swap (I := I) g₀ x F hFβ hFz e hrepr
  rw [hswap]
  have hterm : ∀ b : Fin n,
      |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))
          (Bounds.tangentModel (I := I) x (e b))| ≤
        q * c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
    intro b
    rw [hF]
    simp only
    have hcml : cometricLmodel (I := I) g₁ x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b))) =
        Bounds.tangentModel (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b))) := by
      with_unfolding_all
        change Bounds.tangentModel (I := I) x
              (inverseMetricSharpFib (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x)
                  (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b))))) = _
      rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel_toModel]
    rw [hcml]
    set qb : TangentSpace I x :=
      inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)) with hqbdef
    have harg : (Fin.cons (Bounds.tangentModel (I := I) x qb)
        (Fin.cons (Bounds.tangentModel (I := I) x (e b))
          ![Bounds.tangentModel (I := I) x (w 0), Bounds.tangentModel (I := I) x (w 1)]) : Fin 4 → E) =
        (fun j => Bounds.tangentModel (I := I) x
          ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) j)) := by
      funext j
      fin_cases j <;> rfl
    rw [harg]
    have hb := hZ.2 ![qb, e b, w 0, w 1]
    have hprod : (∏ j, Real.sqrt (g₀.inner x ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) j)
        ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) j))) =
        Real.sqrt (g₀.inner x qb qb) *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
      rw [Fin.prod_univ_four]
      have h1b : g₀.inner x (e b) (e b) = 1 := by rw [horth b b]; simp
      rw [show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 0) = qb from rfl,
        show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 1) = e b from rfl,
        show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 2) = w 0 from rfl,
        show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 3) = w 1 from rfl,
        h1b, Real.sqrt_one]
      ring
    rw [hprod] at hb
    refine le_trans hb ?_
    have hqb_le := hqb b
    rw [← hqbdef] at hqb_le
    have hwprod : 0 ≤ Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc c * (Real.sqrt (g₀.inner x qb qb) *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))))
        ≤ c * (q * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hZ.1
          exact mul_le_mul_of_nonneg_right hqb_le hwprod
      _ = q * c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
          ring
  calc |∑ b : Fin n,
        F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))
          (Bounds.tangentModel (I := I) x (e b))|
      ≤ ∑ b : Fin n,
          |F (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))
            (Bounds.tangentModel (I := I) x (e b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, q * c *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) :=
        Finset.sum_le_sum (fun b _ => hterm b)
    _ = (n : ℝ) * q * c *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma fourTrace_toModel_bound (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    {q : ℝ}
    (hqb : ∀ b : Fin n,
      Real.sqrt (g₀.inner x
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e b)))) ≤ q)
    {c : ℝ} {Z : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x}
    (hZ : fibPointwiseBound (I := I) g₀ x 4 c Z)
    (w : Fin 2 → TangentSpace I x) :
    |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (ricciCometricFourTraceCLM (I := I) g₁ x Z)
          (fun j => Bounds.tangentModel (I := I) x (w j))| ≤
      2 * (n : ℝ) * q * c *
        (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
  have hexpand : ricciCometricFourTraceCLM (I := I) g₁ x Z =
      ((1 : ℝ) / 2) •
        (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 x Z)
          + cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm x Z)
          - cometricDoubleTraceFib (I := I) g₁ 2 x Z
          - cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x Z)) := rfl
  rw [hexpand, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add]
  rw [smul_apply, sub_apply, sub_apply, add_apply]
  set t₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 x Z))
    (fun j => (w j : E)) with ht₁
  set t₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm x Z))
    (fun j => (w j : E)) with ht₂
  set t₃ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x Z) (fun j => (w j : E)) with ht₃
  set t₄ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x Z))
    (fun j => (w j : E)) with ht₄
  set W : ℝ := Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)) with hW
  have hW_nn : 0 ≤ W := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb₁ : |t₁| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hqb
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 hZ) w
  have hb₂ : |t₂| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hqb
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm hZ) w
  have hb₃ : |t₃| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hqb hZ w
  have hb₄ : |t₄| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hqb
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks hZ) w
  have htotal : |t₁ + t₂ - t₃ - t₄| ≤ 4 * ((n : ℝ) * q * c * W) := by
    have h12 : |t₁ + t₂| ≤ |t₁| + |t₂| := abs_add_le t₁ t₂
    have h123 : |t₁ + t₂ - t₃| ≤ |t₁ + t₂| + |t₃| := by
      rw [sub_eq_add_neg]
      refine le_trans (abs_add_le _ _) (le_of_eq ?_)
      rw [abs_neg]
    have h1234 : |t₁ + t₂ - t₃ - t₄| ≤ |t₁ + t₂ - t₃| + |t₄| := by
      rw [sub_eq_add_neg (t₁ + t₂ - t₃) t₄]
      refine le_trans (abs_add_le _ _) (le_of_eq ?_)
      rw [abs_neg]
    linarith
  rw [smul_eq_mul, abs_mul, show |(1 : ℝ) / 2| = 1 / 2 from by norm_num]
  calc (1 / 2 : ℝ) * |t₁ + t₂ - t₃ - t₄| ≤ (1 / 2 : ℝ) * (4 * ((n : ℝ) * q * c * W)) :=
        mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ = 2 * (n : ℝ) * q * c * W := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma fibPointwiseBound_order1CLM (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (A : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x) {CA : ℝ} (hCA : 0 ≤ CA)
    (hAf : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel A
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    {c : ℝ} {D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 3 c D) :
    fibPointwiseBound (I := I) g₀ x 4 (5 * ((n : ℝ) * CA * c))
      (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x A D) := by
  have h₁ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotCycleOneThreeTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne hD))
  have h₂ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotSwapOneTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs hD))
  have h₃ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf hD)
  have h₄ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne hD))
  have h₅ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs hD))
  have hval : linearizedRicciConnectionDifferenceOrder1CLM (I := I) x A D =
      -(slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotCycleOneThreeTwo x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x D))
        + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotSwapOneTwo x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x D))
        + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x (connContrCLM (I := I) 2 1 x A D)
        + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x D))
        + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x D))) := rfl
  refine ⟨mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCA) hD.1), ?_⟩
  intro w
  rw [hval, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_neg, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add]
  rw [neg_apply, add_apply, add_apply, add_apply, add_apply, abs_neg]
  set P4 : ℝ := ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) with hP4
  have hP4nn : 0 ≤ P4 := fibPointwiseBound_prod_nonneg (I := I) g₀ x w
  have b₁ := h₁.2 w
  have b₂ := h₂.2 w
  have b₃ := h₃.2 w
  have b₄ := h₄.2 w
  have b₅ := h₅.2 w
  rw [← hP4] at b₁ b₂ b₃ b₄ b₅
  set v₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotCycleOneThreeTwo x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x D)))
    (fun j => Bounds.tangentModel (I := I) x (w j)) with hv₁
  set v₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotSwapOneTwo x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x D)))
    (fun j => Bounds.tangentModel (I := I) x (w j)) with hv₂
  set v₃ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x (connContrCLM (I := I) 2 1 x A D))
    (fun j => Bounds.tangentModel (I := I) x (w j)) with hv₃
  set v₄ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x D)))
    (fun j => Bounds.tangentModel (I := I) x (w j)) with hv₄
  set v₅ := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
    (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x D)))
    (fun j => Bounds.tangentModel (I := I) x (w j)) with hv₅
  have habs : |v₁ + v₂ + v₃ + v₄ + v₅| ≤ |v₁| + |v₂| + |v₃| + |v₄| + |v₅| := by
    have i1 : |v₁ + v₂| ≤ |v₁| + |v₂| := abs_add_le _ _
    have i2 : |v₁ + v₂ + v₃| ≤ |v₁ + v₂| + |v₃| := abs_add_le _ _
    have i3 : |v₁ + v₂ + v₃ + v₄| ≤ |v₁ + v₂ + v₃| + |v₄| := abs_add_le _ _
    have i4 : |v₁ + v₂ + v₃ + v₄ + v₅| ≤ |v₁ + v₂ + v₃ + v₄| + |v₅| := abs_add_le _ _
    linarith
  calc |v₁ + v₂ + v₃ + v₄ + v₅| ≤ |v₁| + |v₂| + |v₃| + |v₄| + |v₅| := habs
    _ ≤ 5 * ((n : ℝ) * CA * c) * P4 := by linarith

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_add (g₀ : SmoothRiemannianMetric I M) (x : M) {d : ℕ}
    {c₁ c₂ : ℝ} {Z₁ Z₂ : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x}
    (h₁ : fibPointwiseBound (I := I) g₀ x d c₁ Z₁)
    (h₂ : fibPointwiseBound (I := I) g₀ x d c₂ Z₂) :
    fibPointwiseBound (I := I) g₀ x d (c₁ + c₂) (Z₁ + Z₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, ?_⟩
  intro w
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, add_apply]
  exact le_trans (abs_add_le _ _)
    (by simpa only [add_mul] using add_le_add (h₁.2 w) (h₂.2 w))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_sub (g₀ : SmoothRiemannianMetric I M) (x : M) {d : ℕ}
    {c₁ c₂ : ℝ} {Z₁ Z₂ : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x}
    (h₁ : fibPointwiseBound (I := I) g₀ x d c₁ Z₁)
    (h₂ : fibPointwiseBound (I := I) g₀ x d c₂ Z₂) :
    fibPointwiseBound (I := I) g₀ x d (c₁ + c₂) (Z₁ - Z₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, ?_⟩
  intro w
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub, sub_apply, sub_eq_add_neg]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg]
  simpa only [add_mul] using add_le_add (h₁.2 w) (h₂.2 w)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma fibPointwiseBound_order0CLM (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (A : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x) {CA : ℝ} (hCA : 0 ≤ CA)
    (hAf : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel A
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    (DA : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x) {CDA : ℝ} (hCDA : 0 ≤ CDA)
    (hDAf : ∀ (a : Fin n) (v : Fin 3 → TangentSpace I x),
      |(DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel DA
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CDA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1)) *
          Real.sqrt (g₀.inner x (v 2) (v 2))))
    {c : ℝ} {D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 2 c D) :
    fibPointwiseBound (I := I) g₀ x 4
      (6 * ((n : ℝ) * CA * ((n : ℝ) * CA * c)) + 2 * ((n : ℝ) * CDA * c))
      (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DA D) := by
  have hDswap := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm hD
  have hinn := fibPointwiseBound_connContr11 (I := I) g₀ x e horth hrepr A hCA hAf hD
  have hinn' := fibPointwiseBound_connContr11 (I := I) g₀ x e horth hrepr A hCA hAf hDswap
  have hu₃ := fibPointwiseBound_slotPerm (I := I) g₀ x Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne hinn))
  have hu₄ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne hinn'))
  have hu₅ := fibPointwiseBound_slotPerm (I := I) g₀ x Spectral.ricciQuadraticPermutationCycleZeroThreeTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs hinn))
  have hu₆ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf hinn')
  have hu₇ := fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf hinn)
  have hu₈ := fibPointwiseBound_slotPerm (I := I) g₀ x Spectral.ricciQuadraticPermutationSwapZeroTwo
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs hinn'))
  have hu₁ := fibPointwiseBound_slotPerm (I := I) g₀ x permutationFinFourCycleZeroThreeTwoOne
    (fibPointwiseBound_connContr12 (I := I) g₀ x e horth hrepr DA hCDA hDAf hD)
  have hu₂ := fibPointwiseBound_slotPerm (I := I) g₀ x Spectral.Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
    (fibPointwiseBound_connContr12 (I := I) g₀ x e horth hrepr DA hCDA hDAf hDswap)
  have hval : linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DA D =
      (slotPermCLM (I := I) Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x (connContrCLM (I := I) 1 1 x A D)))
        + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x
              (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x D))))
        + slotPermCLM (I := I) Spectral.ricciQuadraticPermutationCycleZeroThreeTwo x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x (connContrCLM (I := I) 1 1 x A D)))
        + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo x
          (connContrCLM (I := I) 2 1 x A
            (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x D)))
        + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo x
          (connContrCLM (I := I) 2 1 x A (connContrCLM (I := I) 1 1 x A D))
        + slotPermCLM (I := I) Spectral.ricciQuadraticPermutationSwapZeroTwo x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x
              (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x D)))))
      - slotPermCLM (I := I) permutationFinFourCycleZeroThreeTwoOne x (connContrCLM (I := I) 1 2 x DA D)
      - slotPermCLM (I := I) Spectral.Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x
          (connContrCLM (I := I) 1 2 x DA (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x D)) := rfl
  have hsum := fibPointwiseBound_add (I := I) g₀ x
    (fibPointwiseBound_add (I := I) g₀ x
      (fibPointwiseBound_add (I := I) g₀ x
        (fibPointwiseBound_add (I := I) g₀ x
          (fibPointwiseBound_add (I := I) g₀ x hu₃ hu₄) hu₅) hu₆) hu₇) hu₈
  have htotal := fibPointwiseBound_sub (I := I) g₀ x
    (fibPointwiseBound_sub (I := I) g₀ x hsum hu₁) hu₂
  have hcoeff :
      (n : ℝ) * CA * ((n : ℝ) * CA * c) + (n : ℝ) * CA * ((n : ℝ) * CA * c) +
        (n : ℝ) * CA * ((n : ℝ) * CA * c) + (n : ℝ) * CA * ((n : ℝ) * CA * c) +
        (n : ℝ) * CA * ((n : ℝ) * CA * c) + (n : ℝ) * CA * ((n : ℝ) * CA * c) +
        (n : ℝ) * CDA * c + (n : ℝ) * CDA * c =
      6 * ((n : ℝ) * CA * ((n : ℝ) * CA * c)) + 2 * ((n : ℝ) * CDA * c) := by
    ring
  rw [hcoeff] at htotal
  rw [hval]
  exact htotal

end UniformBound




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Bounds
