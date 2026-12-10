module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantDerivativeQuadraticBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.DeTurckLieBicontraction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
  (connectionDifferenceCovDerivBiContrFib deTurckLieConnectionDifferenceDerivativeBiContrFib_contMDiff deTurckLieCovariantDerivativeInsertionFib deTurckLieCovariantDerivativeInsertionFib_contMDiff
    deTurckLieFib deTurckLieCoeffField deTurckLieCoeffField_toSection
    deTurckConnectionDifferenceCovDeriv connectionDifference_pairing_mdiffAt connectionDifferenceCovDerivOp deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def deTurckLieConnectionDifferenceDerivCoeffField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x))
      contMDiff_toFun := deTurckLieConnectionDifferenceDerivativeBiContrFib_contMDiff (I := I) g₁ g_bg }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckLieConnectionDifferenceDerivCoeffField_toSection
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x)) := rfl

def deTurckLieCovariantDerivativeInsertionField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x))
      contMDiff_toFun := deTurckLieCovariantDerivativeInsertionFib_contMDiff (I := I) g₁ g_bg }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
@[simp] theorem deTurckLieCovariantDerivativeInsertionField_toSection
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x)) := rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg +
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg =
      deTurckLieCoeffField (I := I) (M := M) g₀ g₁ g_bg := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    deTurckLieConnectionDifferenceDerivCoeffField_toSection, deTurckLieCovariantDerivativeInsertionField_toSection,
    deTurckLieCoeffField_toSection]
  rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifference_cocycle (gA gB gC : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x u v + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gB gC x u v =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gC x u v := by
  classical
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (smoothExtensionTangent (I := I) x u b)) x :=
    (ContMDiffSection.mdifferentiable
      (s := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
        (F := E) (V := (TangentSpace I : M → Type _)) x u).choose)) x
  have hu : smoothExtensionTangent (I := I) x u x = u :=
    smoothExtensionTangent_eq (I := I) x u
  rw [← hu]
  rw [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gA gB hσ v,
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gB gC hσ v,
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gA gC hσ v]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeA_backgroundSplit
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (X P Q : Π b : M, TangentSpace I b) (x : M)
    (hP : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b (P b)) x)
    (hQ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b (Q b)) x) :
    deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg X P Q x =
      covDerivConnectionDifference (I := I) g₀ g₁ X Q P x
        - covDerivConnectionDifference (I := I) g₀ g_bg X Q P x
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x) (Q x)) (X x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (P x) (X x)) (Q x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Q x) (X x)) := by
  classical
  have hσ := connectionDifference_pairing_mdiffAt (I := I) g₁ g_bg hP hQ
  have hσB := connectionDifference_pairing_mdiffAt (I := I) g_bg g₀ hP hQ
  have hsum : (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (P b) (Q b)) =
      (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b))
        + (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ b (P b) (Q b)) := by
    funext b
    change DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (P b) (Q b) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ b (P b) (Q b)
    exact (connectionDifference_cocycle (I := I) g₁ g_bg g₀ b (P b) (Q b)).symm
  have hadd := (leviCivitaConnection (I := I) g₀).isCovariantDerivativeOnUniv.add
    (σ := fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b))
    (σ' := fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ b (P b) (Q b)) hσ hσB
  have hsplit : (leviCivitaConnection (I := I) g₀).toFun
      (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) x (X x)
      = (leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (P b) (Q b)) x (X x)
        - (leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ b (P b) (Q b)) x (X x) := by
    have h3 : (leviCivitaConnection (I := I) g₀).toFun
        (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (P b) (Q b)) x (X x)
        = (leviCivitaConnection (I := I) g₀).toFun
            (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) x (X x)
          + (leviCivitaConnection (I := I) g₀).toFun
            (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ b (P b) (Q b)) x (X x) := by
      rw [hsum]
      have h2 := congrArg (fun L => L (X x)) hadd
      simpa using h2
    rw [h3]
    abel
  have hout' : (leviCivitaConnection (I := I) g₁).toFun
      (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) x (X x)
      = (leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) x (X x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x) (Q x)) (X x) := by
    have h : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x) (Q x)) (X x)
        = (leviCivitaConnection (I := I) g₁).toFun
            (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) x (X x)
          - (leviCivitaConnection (I := I) g₀).toFun
            (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) x (X x) :=
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀ (σ := fun b : M =>
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) hσ (X x)
    rw [h]
    abel
  have hinnP' : (leviCivitaConnection (I := I) g₁).toFun P x (X x)
      = (leviCivitaConnection (I := I) g₀).toFun P x (X x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (P x) (X x) := by
    have h : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (P x) (X x)
        = (leviCivitaConnection (I := I) g₁).toFun P x (X x)
          - (leviCivitaConnection (I := I) g₀).toFun P x (X x) :=
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀ (σ := P) hP (X x)
    rw [h]
    abel
  have hinnQ' : (leviCivitaConnection (I := I) g₁).toFun Q x (X x)
      = (leviCivitaConnection (I := I) g₀).toFun Q x (X x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Q x) (X x) := by
    have h : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Q x) (X x)
        = (leviCivitaConnection (I := I) g₁).toFun Q x (X x)
          - (leviCivitaConnection (I := I) g₀).toFun Q x (X x) :=
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀ (σ := Q) hQ (X x)
    rw [h]
    abel
  have hsplitT2 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
      ((leviCivitaConnection (I := I) g₀).toFun P x (X x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (P x) (X x)) (Q x)
      = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
          ((leviCivitaConnection (I := I) g₀).toFun P x (X x)) (Q x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (P x) (X x)) (Q x) := by
    rw [map_add]
    rfl
  have hsplitT3 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x)
      ((leviCivitaConnection (I := I) g₀).toFun Q x (X x)
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Q x) (X x))
      = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x)
          ((leviCivitaConnection (I := I) g₀).toFun Q x (X x))
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Q x) (X x)) :=
    map_add _ _ _
  have hT2c : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
      ((leviCivitaConnection (I := I) g₀).toFun P x (X x)) (Q x)
      = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((leviCivitaConnection (I := I) g₀).toFun P x (X x)) (Q x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun P x (X x)) (Q x) := by
    have h := connectionDifference_cocycle (I := I) g₁ g_bg g₀ x
      ((leviCivitaConnection (I := I) g₀).toFun P x (X x)) (Q x)
    rw [← h]
    abel
  have hT3c : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x)
      ((leviCivitaConnection (I := I) g₀).toFun Q x (X x))
      = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (P x)
          ((leviCivitaConnection (I := I) g₀).toFun Q x (X x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x (P x)
            ((leviCivitaConnection (I := I) g₀).toFun Q x (X x)) := by
    have h := connectionDifference_cocycle (I := I) g₁ g_bg g₀ x (P x)
      ((leviCivitaConnection (I := I) g₀).toFun Q x (X x))
    rw [← h]
    abel
  have hA : covDerivConnectionDifference (I := I) g₀ g₁ X Q P x
      = (leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (P b) (Q b)) x (X x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (P x)
            ((leviCivitaConnection (I := I) g₀).toFun Q x (X x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun P x (X x)) (Q x) := rfl
  have hB : covDerivConnectionDifference (I := I) g₀ g_bg X Q P x
      = (leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ b (P b) (Q b)) x (X x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x (P x)
            ((leviCivitaConnection (I := I) g₀).toFun Q x (X x))
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
            ((leviCivitaConnection (I := I) g₀).toFun P x (X x)) (Q x) := rfl
  change (leviCivitaConnection (I := I) g₁).toFun
      (fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (P b) (Q b)) x (X x)
      - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
          ((leviCivitaConnection (I := I) g₁).toFun P x (X x)) (Q x)
      - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (P x)
          ((leviCivitaConnection (I := I) g₁).toFun Q x (X x)) = _
  rw [hout', hinnP', hinnQ', hsplitT2, hsplitT3, hT2c, hT3c, hsplit, hA, hB]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (v0 p q : TangentSpace I x) :
    connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 p q =
      covDerivConnectionDifference (I := I) g₀ g₁
          (smoothExtensionTangent (I := I) x v0)
          (smoothExtensionTangent (I := I) x q)
          (smoothExtensionTangent (I := I) x p) x
        - covDerivConnectionDifference (I := I) g₀ g_bg
            (smoothExtensionTangent (I := I) x v0)
            (smoothExtensionTangent (I := I) x q)
            (smoothExtensionTangent (I := I) x p) x
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x p q) v0
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v0) q
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x p
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0) := by
  rw [deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend (I := I) g₁ g_bg x v0 p q]
  rw [deTurckLieCovariantDerivativeA_backgroundSplit (I := I) g₀ g₁ g_bg
    (smoothExtensionTangent (I := I) x v0)
    (smoothExtensionTangent (I := I) x p)
    (smoothExtensionTangent (I := I) x q) x
    ((ContMDiffSection.mdifferentiable
      (s := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
        (F := E) (V := (TangentSpace I : M → Type _)) x p).choose)) x)
    ((ContMDiffSection.mdifferentiable
      (s := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
        (F := E) (V := (TangentSpace I : M → Type _)) x q).choose)) x)]
  simp only [smoothExtensionTangent_eq]

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (metricPerturbationPath convexPerturbation metricPerturbationPath_inner_of_mem convexPerturbation_gFibreOpBound_abs
    abs_convex_smallConstant_lt_one metricPerturbationPathDomain)
open DifferentialGeometry.SmoothRiemannianMetric
  (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (exists_covDerivConnectionDifference_gQuadratic_le_of_jetEnvelope)
open DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField (abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt)
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM)
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM g0FlatCLM_apply)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem sqrt_metric_inner_sub_le (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    Real.sqrt (g.inner x (u - v) (u - v)) ≤
      Real.sqrt (g.inner x u u) + Real.sqrt (g.inner x v v) := by
  have hneg : g.inner x (-v) (-v) = g.inner x v v := by
    simp only [map_neg, neg_apply, neg_neg]
  have h := SmoothRiemannianMetric.gNorm_add_le (I := I) (M := M) g x u (-v)
  rw [← sub_eq_add_neg] at h
  rw [hneg] at h
  exact h

end DifferentialGeometry.Analysis.Sobolev

end
