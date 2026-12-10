module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Core
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.TameBound
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.ConnectionDifference
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem clm0_ext {x : M}
    {φ ψ : Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 0 I x}
    (h : Tensor0SSpace.toModel
          (φ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (fun i => Fin.elim0 i) =
        Tensor0SSpace.toModel
          (ψ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (fun i => Fin.elim0 i)) :
    φ = ψ := by
  have hunit :
      φ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
        ψ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
    apply Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro slots
    have hslots : slots = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
    subst slots
    exact h
  ext D
  rw [zeroTensor_eq_smul_unit (I := I) (M := M) x D,
    map_smul, map_smul, hunit]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem traceFib_diag
    (g : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    Tensor0SSpace.toModel
        (cometricDoubleTraceFib (I := I) g 0 x D)
        (fun i : Fin 0 => Fin.elim0 i) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval D
          (vec2 (I := I)
            (smoothOrthoFrame (I := I) g x i x)
            (smoothOrthoFrame (I := I) g x i x)) := by
  classical
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
    DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) 0 (cometricLmodel (I := I) g x)]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometric_dualTrace_eq_orthoFrame_diag (I := I) g x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel D) (fun i : Fin 0 => Fin.elim0 i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Tensor0SSpace.toModel_apply_tangent]
  congr 1
  funext a
  fin_cases a <;> rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem lapTrace_diag
    (g : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    scalarLapTraceAt (I := I) g D =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval D
          (vec2 (I := I)
            (smoothOrthoFrame (I := I) g x i x)
            (smoothOrthoFrame (I := I) g x i x)) := by
  classical
  let frame : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => smoothOrthoFrame (I := I) g x i x
  have horth : ∀ i j, g.inner x (frame i) (frame j) =
      if i = j then 1 else 0 := by
    intro i j
    simpa only [frame] using
      smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hli : LinearIndependent ℝ frame := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hp : g.inner x (∑ i, c i • frame i) (frame j) = 0 := by
      rw [hc]
      simp
    rw [map_sum, sum_apply,
      Finset.sum_eq_single j] at hp
    · rw [ContinuousLinearMap.map_smul,
        smul_apply, horth j j,
        ite_eq_left rfl, smul_eq_mul, mul_one] at hp
      exact hp
    · intro i _ hij
      rw [ContinuousLinearMap.map_smul,
        smul_apply, horth i j,
        ite_eq_right (by simpa using hij), smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin]; rfl)
  have hbasis (i) : basis i = frame i := by
    simp only [basis, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
    intro i j
    constructor <;>
      simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hbasis, horth]
  rw [scalarLapTraceAt,
    metricTracePair0SAt_eq_sum_basis (I := I) g basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ E))) hinv]
  simp only [hbasis, frame]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    rw [← Tensor0SSpace.toModel_apply_tangent]
    rfl
  · intro j _ hji
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric,
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne (fun h => hji h.symm), zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem trace_eq_lap
    (a : SmoothRiemannianMetric I M) (x : M)
    (D Hs : Tensor0SSpace 2 I x)
    (hdiag : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SSpace.eval D
          (vec2 (I := I)
            (smoothOrthoFrame (I := I) a x i x)
            (smoothOrthoFrame (I := I) a x i x)) =
        Tensor0SSpace.eval Hs
          (vec2 (I := I)
            (smoothOrthoFrame (I := I) a x i x)
            (smoothOrthoFrame (I := I) a x i x))) :
    Tensor0SSpace.toModel
        (cometricDoubleTraceFib (I := I) a 0 x D)
        (fun i : Fin 0 => Fin.elim0 i) =
      scalarLapTraceAt (I := I) a Hs := by
  rw [traceFib_diag (I := I) (M := M),
    lapTrace_diag (I := I) (M := M)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hdiag i

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem lift_unit {x : M} (c : ℝ) :
    Tensor0SSpace.toModel
        ((Tensor0SSpace.toTensorRSSpace
            ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm c))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun i : Fin 0 => Fin.elim0 i) = c := by
  rw [Tensor0SSpace.toRS0_apply]
  have hu : (Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply, DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  rw [hu, one_smul]
  change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm c) = c
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem one0_eq_unit (x : M) :
    Coordinates.Field.Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) (∞ : WithTop ℕ∞) x =
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro slots
  have hone : Tensor0SSpace.toModel
      (Coordinates.Field.Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) (∞ : WithTop ℕ∞) x) slots = (1 : ℝ) :=
    Coordinates.Field.Tensor0SField.one0_apply (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (∞ : WithTop ℕ∞) x slots
  have hunit : Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) slots = (1 : ℝ) := by
    calc
      _ = Tensor0SSpace.toModel
          (Tensor0SSpace.ofModel (I := I) (x := x)
            (ContinuousMultilinearMap.constOfIsEmpty ℝ
              (fun _ : Fin 0 => E) (1 : ℝ))) slots :=
        congrArg
          (fun T : Tensor0SSpace 0 I x => Tensor0SSpace.toModel T slots)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply (I := I) (M := M) x)
      _ = ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => E) (1 : ℝ) slots :=
        congrArg
          (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ => f slots)
          (Tensor0SSpace.toModel_ofModel (I := I) (x := x)
            (ContinuousMultilinearMap.constOfIsEmpty ℝ
              (fun _ : Fin 0 => E) (1 : ℝ)))
      _ = 1 := by
        rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  exact hone.trans hunit.symm

omit [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
private theorem grad_cc_apply
    (g : SmoothRiemannianMetric I M) (U : SmoothCcTensor g 0 0)
    (x : M) (X : TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
          (iteratedCovGrad (I := I) (M := M) g 0 0 1 U).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun _ : Fin 1 => X) =
      mvfderiv (I := I)
        (Coordinates.Field.TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection) x X := by
  let f := Coordinates.Field.TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  let hf := Coordinates.Field.TensorRSField.scalar0_smooth
    (n := (∞ : WithTop ℕ∞)) U.toSection
  let A : Coordinates.Field.Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf
  have hunit (y : M) :
      (Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply, DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  have hsection :
      (fun y : M =>
        (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 0 I y from
          U.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
        fun y : M => A y := by
    funext y
    rw [← Coordinates.Field.TensorRSField.lift_scalar0
      (n := (∞ : WithTop ℕ∞)) U.toSection,
      Coordinates.Field.Tensor0SField.toRS0_apply, hunit, one_smul]
  have hscalar :
      DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M (fun y : M => A y) = f := by
    funext y
    rw [DifferentialGeometry.Geometry.Connection.Realization.scalarFn_eq_apply_zero]
    change Coordinates.Field.Tensor0SField.toScalarField ∞ A y = f y
    exact congrFun (Coordinates.Field.Tensor0SField.toScalarField_fromScalarField ∞ f hf) y
  rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g 0 0 U x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun _ : Fin 1 => X)]
  rw [tensorCovDerivAt_def,
    covDeriv_unit_eval_eq, hsection,
    TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero, hscalar]
  change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
        (mvfderiv (I := I) f x X)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem grad2_cc_diag
    (g : SmoothRiemannianMetric I M) (U : SmoothCcTensor g 0 0)
    (B : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          (iteratedCovGrad (I := I) (M := M) g 0 0 2 U).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (vec2 (I := I) (B x) (B x)) =
      Tensor0SSpace.eval (hessianSec (I := I) (leviCivitaConnection (I := I) g)
        (by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g))
        (Coordinates.Field.TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection)
        (Coordinates.Field.TensorRSField.scalar0_smooth
          (n := (∞ : WithTop ℕ∞)) U.toSection) x)
        (vec2 (I := I) (B x) (B x)) := by
  let f := Coordinates.Field.TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  let hf := Coordinates.Field.TensorRSField.scalar0_smooth
    (n := (∞ : WithTop ℕ∞)) U.toSection
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (I := I) g) ∞ := by
    exact
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let m0 : Fin 0 → TangentSpace I x := fun i => Fin.elim0 i
  have hslots :
      Fin.cons (B x) (Fin.cons (B x) m0) = vec2 (I := I) (B x) (B x) := by
    funext i
    fin_cases i <;> rfl
  have hiter :
      iteratedCovGrad (I := I) (M := M) g 0 0 2 U =
        covGrad (I := I) (M := M) g 0 1
          (covGrad (I := I) (M := M) g 0 0 U) := by
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, iteratedCovGrad_zero]
  have hbridge :=
    tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval
      (I := I) (M := M) g 0 U
      (X := fun y => B y) (Y := fun y => B y)
      B.contMDiff B.contMDiff x m0
  rw [hiter, ← hslots, hbridge]
  have hrepr : (fun y : M => U.toSection y) =
      fun y : M =>
        (Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ y := by
    funext y
    exact congrArg (fun T => T y)
      (Coordinates.Field.TensorRSField.lift_scalar0
        (n := (∞ : WithTop ℕ∞)) U.toSection).symm
  rw [hrepr]
  rw [tensorSecondCovDeriv_def,
    secondRS_scalar (I := I) (M := M) g hcov hf B x]
  rw [hslots, Tensor0SSpace.toRS0_apply]
  have hunit :
      (Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply, DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  rw [hunit, one_smul]
  change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
        (hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov f hf x
          (vec2 (I := I) (B x) (B x)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

omit [SigmaCompactSpace M] in
theorem scalarLapDiff_eq
    (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 0) (x : M) :
    Coordinates.Field.TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (scalarLapDiffCc (I := I) q h U).toSection x =
      ΔG (I := I) h ⟨_, (Coordinates.Field.TensorRSField.scalar0_smooth
            (n := (∞ : WithTop ℕ∞)) U.toSection)⟩ x -
        ΔG (I := I) q ⟨_, (Coordinates.Field.TensorRSField.scalar0_smooth
            (n := (∞ : WithTop ℕ∞)) U.toSection)⟩ x := by
  let f := Coordinates.Field.TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  let hf := Coordinates.Field.TensorRSField.scalar0_smooth
    (n := (∞ : WithTop ℕ∞)) U.toSection
  let hcovh : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (I := I) h) ∞ := by
    exact
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) h)
  let hcovq : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (I := I) q) ∞ := by
    exact
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) q)
  have hmch : IsMetricCompatible (I := I)
      (leviCivitaConnection (I := I) h) h := by
    exact
      (leviCivitaConnection_isMetricCompatible (I := I) h)
  have hmcq : IsMetricCompatible (I := I)
      (leviCivitaConnection (I := I) q) q := by
    exact
      (leviCivitaConnection_isMetricCompatible (I := I) q)
  let D2 : Tensor0SSpace 2 I x :=
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        (iteratedCovGrad (I := I) (M := M) q 0 0 2 U).toSection x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
  let D1 : Tensor0SSpace 1 I x :=
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (iteratedCovGrad (I := I) (M := M) q 0 0 1 U).toSection x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
  let Hs : Tensor0SSpace 2 I x :=
    hessianSec (I := I) (leviCivitaConnection (I := I) q) hcovq f hf x
  let CD : Tensor0SSpace 2 I x :=
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      connectionDifferenceFib (I := I) h q x) D1
  let Correction : Tensor0SSpace 2 I x :=
    bilinearCovectorComp (I := I)
      (CovariantDerivative.difference
        (leviCivitaConnection (I := I) h) (leviCivitaConnection (I := I) q) x)
      (duSec (I := I) f hf x)
  have hsecond (a : SmoothRiemannianMetric I M) :
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) a 0 x D2)
          (fun i : Fin 0 => Fin.elim0 i) =
        scalarLapTraceAt (I := I) a Hs := by
    apply trace_eq_lap (I := I) (M := M)
    intro i
    convert grad2_cc_diag (I := I) (M := M) q U
      ⟨smoothOrthoFrame (I := I) a x i,
        smoothOrthoFrame_smooth (I := I) a x i⟩ x using 1
  have hconn :
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x CD)
          (fun i : Fin 0 => Fin.elim0 i) =
        scalarLapTraceAt (I := I) h Correction := by
    apply trace_eq_lap (I := I) (M := M)
    intro i
    dsimp only [CD, D1, Correction]
    change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) h q x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
            (iteratedCovGrad (I := I) (M := M) q 0 0 1 U).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
        (vec2 (I := I)
          (smoothOrthoFrame (I := I) h x i x)
          (smoothOrthoFrame (I := I) h x i x)) =
        Tensor0SSpace.eval (bilinearCovectorComp (I := I)
          (CovariantDerivative.difference
            (leviCivitaConnection (I := I) h) (leviCivitaConnection (I := I) q) x)
          (duSec (I := I) f hf x))
          (vec2 (I := I)
            (smoothOrthoFrame (I := I) h x i x)
            (smoothOrthoFrame (I := I) h x i x))
    conv_lhs => rw [Tensor0SSpace.eval_eq]
    rw [connectionDifferenceFib_apply_eval]
    rw [show vec2 (I := I)
          (smoothOrthoFrame (I := I) h x i x)
          (smoothOrthoFrame (I := I) h x i x) 0 =
        smoothOrthoFrame (I := I) h x i x by simp only [vec2, ite_self],
      show vec2 (I := I)
          (smoothOrthoFrame (I := I) h x i x)
          (smoothOrthoFrame (I := I) h x i x) 1 =
        smoothOrthoFrame (I := I) h x i x by simp only [vec2, ite_self]]
    change Tensor0SSpace.eval D1
        (fun _ : Fin 1 => connectionDifference (I := I) h q x
          (smoothOrthoFrame (I := I) h x i x)
          (smoothOrthoFrame (I := I) h x i x)) = _
    rw [grad_cc_apply (I := I) (M := M) q U x
      (connectionDifference (I := I) h q x
        (smoothOrthoFrame (I := I) h x i x)
        (smoothOrthoFrame (I := I) h x i x))]
    have hdiff := connectionDifference_eq_difference (I := I) q h
    rw [← hdiff]
    rw [bilinearCovectorComp_apply]
    rw [duSec_apply]
    conv_rhs => rw [Tensor0SSpace.eval_eq]
    rw [differential1FormFun_apply_eq_mvfderiv]
    congr 2
  rw [Coordinates.Field.TensorRSField.scalar0, Coordinates.Field.Tensor0SField.toScalarField,
    Coordinates.Field.TensorRSField.rs0_apply, one0_eq_unit (I := I) (M := M)]
  rw [scalarLapDiff_apply (I := I) (M := M) q h U x,
    hsecond h, hsecond q, hconn]
  have hlap := lap_sub_conn (I := I) (M := M)
    (leviCivitaConnection (I := I) h) (leviCivitaConnection (I := I) q)
    hcovh hcovq h q hmch hmcq f hf x
  have hlaph := laplacian_levi_eq (I := I) h hf x
  have hlapq := laplacian_levi_eq (I := I) q hf x
  rw [hlaph, hlapq] at hlap
  simpa only [Hs, Correction, f, hf] using hlap.symm

private theorem lapDiff_unit
    (q h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) q) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 0 I x from
            (lapDiffSec (I := I) (M := M) q h v).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 0 I x from
            (scalarLapDiffCc (I := I) q h
              (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) v.1 v.2)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) := by
  rw [lapDiffSec_apply (I := I) (M := M) q h v x,
    lift_unit (I := I) (M := M)]
  have hvalue := scalarLapDiff_eq (I := I) (M := M) q h
    (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) v.1 v.2) x
  rw [Coordinates.Field.TensorRSField.scalar0, Coordinates.Field.Tensor0SField.toScalarField,
    Coordinates.Field.TensorRSField.rs0_apply, one0_eq_unit (I := I) (M := M)] at hvalue
  exact hvalue.symm

theorem lapDiffCore_eq_cc
    (q h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) q) :
    lapDiffCore (I := I) (M := M) q h v =
      SmoothCcTensor.toL2 (g := q) (r := 0) (s := 0)
        (scalarLapDiffCc (I := I) q h
          (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) v.1 v.2)) := by
  change SmoothCcTensor.toL2 (g := q) (r := 0) (s := 0)
      (lapDiffSec (I := I) (M := M) q h v) = _
  apply congrArg (fun W : SmoothCcTensor q 0 0 =>
    SmoothCcTensor.toL2 (g := q) (r := 0) (s := 0) W)
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  exact clm0_ext (I := I) (M := M) (lapDiff_unit (I := I) (M := M) q h v x)

end DifferentialGeometry.Analysis.Spectral

end
