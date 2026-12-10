module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainEmbedding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardForwardNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ComparisonTimeJets
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderAxialNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderTimeErrorJets
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
public import DifferentialGeometry.Geometry.Metric.Cylinder.CenteredCylinderMetric
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Topology.Sequences.Subsequence
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.Compact

@[expose] public section

@[expose] public section

open DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

def restrictedCylinderTensor
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (epsilon : ℝ) (A : Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.M) (n := ∞) 2) :
    Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2 :=
  restrictOpen0S (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) 2 (V := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (Geometry.Metric.Convergence.pullbackTensor02FieldCross e A)

theorem restrictedCylinderTensor_apply
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (epsilon : ℝ) (A : Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.M) (n := ∞) 2)
    (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    restrictedCylinderTensor e epsilon A x v = A (e x)
      (fun j => mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (v j)) :=
  (Geometry.Metric.Convergence.restrictOpenTensor02Field_apply (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (Geometry.Metric.Convergence.pullbackTensor02FieldCross e A) x v).trans
      (Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply e A (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) v)

theorem restrictedCylinderTensor_norm
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (epsilon : ℝ) (A : Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.M) (n := ∞) 2)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M) (a : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (restrictedCylinderTensor e epsilon A)
        ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e).restrictOpen
          (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon))
        ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e).restrictOpen
          (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)) x =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a A g g (e x) := by
  calc
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (Geometry.Metric.Convergence.pullbackTensor02FieldCross e A)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e)
        (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) := by
      unfold restrictedCylinderTensor
      apply Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S
    _ = _ := by
      apply Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross

def backwardMetricComparisonCylindricalRestriction
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (epsilon : ℝ) (i : ℕ) {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M}
    {K : Set L.M} {order : ℕ} {eta : ℝ}
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h (backwardScaledMetric F.S (tau (phi i)) (htau (phi i)))
      (Phi.map i) K (Icc (1 : ℝ) 3) order eta)
    (hsource : e '' (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ⊆ Phi.source i)
    (hK : ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∈ K)
    (hmetric : ∀ theta ∈ Icc (1 : ℝ) 3,
      strongNeckBackgroundMetric epsilon (1 - theta) =
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h theta) e).restrictOpen
          (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)) :
    DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
      (backwardScaledMetric F.S (tau (phi i)) (htau (phi i)))
      (fun x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon => Phi.map i (e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)))
      univ (Icc (1 : ℝ) 3) order eta := by
  let U := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon
  let pb (theta : ℝ) := restrictedCylinderTensor e epsilon (C.pullback theta)
  let J (b : ℕ) (theta : ℝ) :=
    if b = 0 then pb theta - DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (strongNeckBackgroundMetric epsilon (1 - theta))
    else restrictedCylinderTensor e epsilon (C.jet b theta)
  have hzero (theta : ℝ) (x : U) (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
      J 0 theta x v = pb theta x v -
        (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1) := by
    change (pb theta x - DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField
      (strongNeckBackgroundMetric epsilon (1 - theta)) x) v = _
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply]
  have hinner (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) (x : U)
      (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
      (strongNeckBackgroundMetric epsilon (1 - theta)).inner x v w =
        (h theta).inner (e x)
          (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) v)
          (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) w) := by
    rw [hmetric theta htheta]
    exact (SmoothRiemannianMetric.restrictOpen_inner
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h theta) e) U x v w).trans
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
          (h theta) e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) v w)
  have hJvalue (b : ℕ) (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3)
      (x : U) (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
      J b theta x v = C.jet b theta (e x)
        (fun j => mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (v j)) := by
    by_cases hb : b = 0
    · subst b
      rw [hzero, C.jet_zero, hinner theta htheta]
      exact congrArg (fun r : ℝ => r - (h theta).inner (e x)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (v 0))
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (v 1)))
          (restrictedCylinderTensor_apply e epsilon (C.pullback theta) x v)
    · simp only [J, ite_eq_right hb, restrictedCylinderTensor_apply]
  have hJfield (b : ℕ) (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      J b theta = restrictedCylinderTensor e epsilon (C.jet b theta) := by
    apply ContMDiffSection.ext
    intro x
    apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext 2 x
    intro v
    exact (hJvalue b theta htheta x v).trans
      (restrictedCylinderTensor_apply e epsilon (C.jet b theta) x v).symm
  have hd (x : U) (v : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
      mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
          (fun z : U => Phi.map i (e (z : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) x v =
        mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.map i) (e x)
          (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) v) := by
    have he := e.mdifferentiable (by decide) (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    have hval : MDifferentiableAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel
        (Subtype.val : U → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) x :=
      (contMDiff_subtype_val (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (U := U) (n := ∞)).mdifferentiable
        (by decide) x
    have hmap : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.map i) (e x) :=
      (Phi.partialDiffeomorph i).mdifferentiableAt (by decide) (hsource ⟨x, x.property, rfl⟩)
    have hcomp := mfderiv_comp x hmap (he.comp x hval)
    rw [mfderiv_comp x he hval, mfderiv_subtype_val] at hcomp
    exact DFunLike.congr_fun hcomp v
  refine {
    pullback := pb
    pullback_eq := ?_
    jet := J
    jet_zero := hzero
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }
  · intro theta x _hx v
    rw [hd x (v 0), hd x (v 1)]
    exact (restrictedCylinderTensor_apply e epsilon (C.pullback theta) x v).trans
      (C.pullback_eq theta (e x) (hK x) _)
  · intro b theta htheta x _hx v
    rw [hJvalue (b + 1) theta htheta, C.jet_succ b theta htheta (e x) (hK x)]
    exact derivWithin_congr (fun t ht => (hJvalue b t ht x v).symm)
      (hJvalue b theta htheta x v).symm
  · intro theta htheta x _hx v
    rw [hinner theta htheta]
    simpa only [pb, restrictedCylinderTensor_apply] using
      C.equivalence theta htheta (e x) (hK x)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) v)
  · intro a b hab theta htheta x _hx
    rw [hJfield b theta htheta, hmetric theta htheta]
    exact (restrictedCylinderTensor_norm e epsilon (C.jet b theta) (h theta) a x).le.trans
      (C.close a b hab theta htheta (e x) (hK x))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

set_option autoImplicit false

noncomputable section

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff

private theorem bufferedJetNorm_add_le (epsilon : ℝ)
    (gCov gNorm : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon))
    (A B : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (a : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (A + B) gCov gNorm x ≤
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a A gCov gNorm x +
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a B gCov gNorm x := by
  simp only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_add,
    ContMDiffSection.coe_add, Pi.add_apply]
  exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le gNorm x (a + 2) _ _

private def backwardForwardErrorJet (epsilon c : ℝ)
    (J : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2) (q : ℕ) (s : ℝ) :
    Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2 :=
  (c * (-c⁻¹) ^ q) • J q (1 - s / c) + cylinderTimeErrorJet epsilon c q

private theorem backwardForwardErrorJet_zero (epsilon c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon))
    (J : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (hJ : ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
      J 0 theta x v = (G theta).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1))
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    backwardForwardErrorJet epsilon c J 0 s x v =
      (scaleMetric c (lt_of_lt_of_le (by norm_num) hc) (G (1 - s / c))).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon s).inner x (v 0) (v 1) := by
  have htheta := backwardForward_time_mapsTo hc hs
  have htime : 1 - (1 - s / c) = s / c := by ring
  simp only [backwardForwardErrorJet, pow_zero, mul_one, ContMDiffSection.coe_add,
    Pi.add_apply, add_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, smul_apply, smul_eq_mul]
  rw [hJ _ htheta, htime,
    cylinderTimeErrorJet_zero epsilon c (lt_of_lt_of_le (by norm_num) hc) s hs.2,
    scaleMetric_inner, scaleMetric_inner]
  ring

private theorem backwardForwardErrorJet_hasDerivWithinAt
    (epsilon c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (J : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (hJ : ∀ q theta, theta ∈ Icc (1 : ℝ) 3 → ∀ (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
      (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x),
      HasDerivWithinAt (fun r => J q r x v) (J (q + 1) theta x v) (Icc (1 : ℝ) 3) theta)
    (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun r => backwardForwardErrorJet epsilon c J q r x v)
      (backwardForwardErrorJet epsilon c J (q + 1) s x v) (Icc (-1 : ℝ) 0) s := by
  have hmain := DifferentialGeometry.Analysis.backwardForward_time_jet_derivative (fun b r => J b r x v) c
    (backwardForward_time_mapsTo hc) (fun b r hr => hJ b r hr x v) q s hs
  have herr := cylinderTimeErrorJet_hasDerivWithinAt epsilon c q s (Icc (-1 : ℝ) 0) x v
  simpa only [backwardForwardErrorJet, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
    smul_apply, smul_eq_mul, Pi.add_def] using hmain.add herr

private theorem bufferedJetNorm_smul_add_bound (epsilon : ℝ)
    (gCov gNorm : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon))
    (A B : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (a : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (k C D : ℝ)
    (hA : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a A gCov gNorm x ≤ C)
    (hB : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a B gCov gNorm x ≤ D) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (k • A + B) gCov gNorm x ≤ |k| * C + D := by
  calc
    _ ≤ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (k • A) gCov gNorm x +
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a B gCov gNorm x :=
      bufferedJetNorm_add_le epsilon gCov gNorm (k • A) B a x
    _ = |k| * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a A gCov gNorm x +
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a B gCov gNorm x := by
      rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul]
    _ ≤ |k| * C + D :=
      add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg k)) hB

private theorem backwardForwardErrorJet_covNorm_le
    (epsilon c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (J : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (a q : ℕ) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (backwardForwardErrorJet epsilon c J q s)
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x ≤
      (|c * (-c⁻¹) ^ q| * Real.sqrt ((3 : ℝ) ^ (a + 2))) *
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (J q (1 - s / c))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c)))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c))) x +
        |c - 1| * (3 * Real.sqrt 3) := by
  have hmodel := cylinderTimeErrorJet_covNorm_le epsilon c s hs q a x
  have hreference := strongNeckBackground_backward_forward_covNorm_le epsilon
    (1 - s / c) s (backwardForward_time_mapsTo hc hs) hs (J q (1 - s / c)) a x
  have hsum := bufferedJetNorm_smul_add_bound epsilon (strongNeckBackgroundMetric epsilon s)
    (strongNeckBackgroundMetric epsilon s) (J q (1 - s / c))
    (cylinderTimeErrorJet epsilon c q) a x (c * (-c⁻¹) ^ q) _ _ hreference hmodel
  exact hsum.trans_eq
    (congrArg (fun r : ℝ => r + |c - 1| * (3 * Real.sqrt 3))
      (mul_assoc _ _ _).symm)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff _root_.Topology

private theorem backwardForwardErrorJet_control
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (c : ℝ) (hc : (1 : ℝ) / 2 ≤ c)
    (J : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (hcoeff : ∀ q ≤ Nat.ceil epsilon⁻¹, |c * (-c⁻¹) ^ q| ≤ 2)
    (hmodel : |c - 1| * (3 * Real.sqrt 3) ≤ epsilon / 4)
    (hclose : ∀ a q : ℕ, a + 2 * q ≤ Nat.ceil epsilon⁻¹ →
      ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x ∈ DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckClosedCore epsilon,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (J q theta)
          (strongNeckBackgroundMetric epsilon (1 - theta))
          (strongNeckBackgroundMetric epsilon (1 - theta)) x ≤
            epsilon / (8 * max 1 (Real.sqrt ((3 : ℝ) ^ (Nat.ceil epsilon⁻¹ + 2))))) :
    StrongNeckJetControl epsilon (backwardForwardErrorJet epsilon c J) := by
  let K : ℝ := max 1 (Real.sqrt ((3 : ℝ) ^ (Nat.ceil epsilon⁻¹ + 2)))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbudget : (2 * K) * (epsilon / (8 * K)) = epsilon / 4 := by
    field_simp [hK.ne']
    ring
  refine ⟨epsilon / 2, by positivity, by linarith, ?_⟩
  intro a q haq s hs x hx
  have hao : a ≤ Nat.ceil epsilon⁻¹ := by omega
  have hqo : q ≤ Nat.ceil epsilon⁻¹ := by omega
  have hrank : Real.sqrt ((3 : ℝ) ^ (a + 2)) ≤ K :=
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (Nat.add_le_add_right hao 2))).trans (le_max_right _ _)
  have hfactor : |c * (-c⁻¹) ^ q| * Real.sqrt ((3 : ℝ) ^ (a + 2)) ≤ 2 * K :=
    mul_le_mul (hcoeff q hqo) hrank (Real.sqrt_nonneg _) (by norm_num)
  have herror := hclose a q haq (1 - s / c) (backwardForward_time_mapsTo hc hs) x hx
  have hfirst :
      (|c * (-c⁻¹) ^ q| * Real.sqrt ((3 : ℝ) ^ (a + 2))) *
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (J q (1 - s / c))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c)))
          (strongNeckBackgroundMetric epsilon (1 - (1 - s / c))) x ≤ epsilon / 4 := by
    apply (mul_le_mul hfactor herror (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hK.le)).trans_eq
    exact hbudget
  exact (backwardForwardErrorJet_covNorm_le epsilon c hc J a q s hs x).trans
    ((add_le_add hfirst hmodel).trans_eq (by ring))

private theorem backwardForwardErrorJet_eventually_control
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (J : ℕ → ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (1 : ℝ)))
    (hconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      ∀ a q : ℕ, a + 2 * q ≤ Nat.ceil epsilon⁻¹ →
      ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x ∈ DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckClosedCore epsilon,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (J i q theta)
          (strongNeckBackgroundMetric epsilon (1 - theta))
          (strongNeckBackgroundMetric epsilon (1 - theta)) x ≤ eta) :
    ∀ᶠ i in atTop,
      StrongNeckJetControl epsilon (backwardForwardErrorJet epsilon (c i) (J i)) := by
  let order := Nat.ceil epsilon⁻¹
  let K : ℝ := max 1 (Real.sqrt ((3 : ℝ) ^ (order + 2)))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhalf : ∀ᶠ i in atTop, (1 : ℝ) / 2 ≤ c i :=
    ((tendsto_order.1 hc).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have hcoeff (q : ℕ) : ∀ᶠ i in atTop, |c i * (-(c i)⁻¹) ^ q| ≤ 2 := by
    have hlim : Tendsto (fun i => |c i * (-(c i)⁻¹) ^ q|) atTop (𝓝 (1 : ℝ)) := by
      simpa only [abs_pow, abs_neg, abs_one, one_pow] using
        (DifferentialGeometry.Topology.Sequences.tendsto_mul_neg_inv_pow_of_tendsto_one hc q).abs
    exact ((tendsto_order.1 hlim).2 2 (by norm_num)).mono fun _ hi => hi.le
  have hcoeffs : ∀ᶠ i in atTop,
      ∀ q ∈ Finset.range (order + 1), |c i * (-(c i)⁻¹) ^ q| ≤ 2 :=
    (eventually_all_finset (Finset.range (order + 1))).2 (fun q _ => hcoeff q)
  have hmodelLimit : Tendsto (fun i => |c i - 1| * (3 * Real.sqrt 3)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((hc.sub_const 1).abs.mul_const (3 * Real.sqrt 3))
  have hmodel : ∀ᶠ i in atTop, |c i - 1| * (3 * Real.sqrt 3) ≤ epsilon / 4 :=
    ((tendsto_order.1 hmodelLimit).2 (epsilon / 4) (by positivity)).mono fun _ hi => hi.le
  have heta : 0 < epsilon / (8 * K) := div_pos hepsilon (mul_pos (by norm_num) hK)
  filter_upwards [hhalf, hcoeffs, hmodel, hconv (epsilon / (8 * K)) heta]
    with i hhalf_i hcoeff_i hmodel_i hconv_i
  apply backwardForwardErrorJet_control epsilon hepsilon (c i) hhalf_i (J i) ?_ hmodel_i hconv_i
  intro q hq
  exact hcoeff_i q (Finset.mem_range.mpr (by dsimp only [order]; omega))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem backwardNeck_normalizedMetric_inner
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (tau : ℝ) (htau : 0 < tau) (q : F.M) (hQ : 0 < F.S.scalar (-tau) q)
    {epsilon : ℝ} {f : C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, F.M)}
    (hf : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f)
    (s : ℝ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    (strongNeckNormalizedMetric F.S q (-tau) hQ hf s).inner x v w =
      (scaleMetric (tau * F.S.scalar (-tau) q) (mul_pos htau hQ)
        (Geometry.Metric.immersionInducedMetric (backwardScaledMetric F.S tau htau
          (1 - s / (tau * F.S.scalar (-tau) q))) hf.isImmersion)).inner x v w := by
  rw [strongNeckNormalizedMetric_inner, scaleMetric_inner, Geometry.Metric.immersionInducedMetric_inner]
  have hmetric := congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F.M =>
      g.inner (f x) (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f x v)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f x w))
    (backwardForwardNeck_metric_eq F.S tau (F.S.scalar (-tau) q) htau hQ s)
  simpa only [rescaledMetric, scaleMetric_inner, parabolicTime, div_eq_mul_inv] using hmetric

private theorem backwardComparison_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (tau : ℝ) (htau : 0 < tau) (q : F.M) (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere)
    (f : C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, F.M))
    (hf : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f)
    (hmarked : f (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint epsilon hepsilon yStar) = q)
    (hfactor : (1 : ℝ) / 2 ≤ tau * F.S.scalar (-tau) q)
    (J : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (hzero : ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
      J 0 theta x v = (backwardScaledMetric F.S tau htau theta).inner (f x)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f x (v 0))
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f x (v 1)) -
          (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1))
    (hderiv : ∀ b theta, theta ∈ Icc (1 : ℝ) 3 → ∀ (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
      (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x),
      HasDerivWithinAt (fun r => J b r x v) (J (b + 1) theta x v) (Icc (1 : ℝ) 3) theta)
    (hclose : StrongNeckJetControl epsilon
      (backwardForwardErrorJet epsilon (tau * F.S.scalar (-tau) q) J)) :
    ∃ W : StrongNeckWitness F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar q (-tau) epsilon, W.embedding = f := by
  have hQ : 0 < F.S.scalar (-tau) q :=
    (mul_pos_iff_of_pos_left htau).mp
      ((half_pos (zero_lt_one : (0 : ℝ) < 1)).trans_le hfactor)
  let G (theta : ℝ) := Geometry.Metric.immersionInducedMetric (backwardScaledMetric F.S tau htau theta)
    hf.isImmersion
  have hG : ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
      J 0 theta x v = (G theta).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1) := by
    intro theta htheta x v
    rw [Geometry.Metric.immersionInducedMetric_inner]
    exact hzero theta htheta x v
  let W : StrongNeckWitness F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar q (-tau) epsilon := {
    dimension_three := by simp [ThreeSpace]
    isSolution := F.isSolution
    epsilon_pos := hepsilon
    epsilon_lt_one := hepsilon_one
    scalar_pos := hQ
    time_window := by
      intro t ht
      change t ≤ 0
      exact ht.2.trans (neg_nonpos.mpr htau.le)
    embedding := f
    smooth_embedding := hf
    marked := hmarked
    jet := backwardForwardErrorJet epsilon (tau * F.S.scalar (-tau) q) J
    jet_zero := by
      intro s hs x v
      have hjet := backwardForwardErrorJet_zero epsilon (tau * F.S.scalar (-tau) q)
        hfactor G J hG s hs x v
      have hmetric := backwardNeck_normalizedMetric_inner F tau htau q hQ hf s x (v 0) (v 1)
      rw [hjet, ← hmetric]
    jet_succ := backwardForwardErrorJet_hasDerivWithinAt epsilon
      (tau * F.S.scalar (-tau) q) hfactor J hderiv
    closeness := hclose }
  exact ⟨W, rfl⟩

private theorem backwardComparison_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere)
    (f : ℕ → C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, F.M))
    (J : ℕ → ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (hfactor : Tendsto (fun i => tau i * F.S.scalar (-tau i) (q i)) atTop (𝓝 (1 : ℝ)))
    (hdata : ∀ᶠ i in atTop,
      IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (f i) ∧
      f i (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint epsilon hepsilon yStar) = q i ∧
      (∀ theta ∈ Icc (1 : ℝ) 3, ∀ x v,
        J i 0 theta x v = (backwardScaledMetric F.S (tau i) (htau i) theta).inner (f i x)
          (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f i) x (v 0))
          (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f i) x (v 1)) -
            (strongNeckBackgroundMetric epsilon (1 - theta)).inner x (v 0) (v 1)) ∧
      (∀ b theta, theta ∈ Icc (1 : ℝ) 3 → ∀ (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
        (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x),
        HasDerivWithinAt (fun r => J i b r x v) (J i (b + 1) theta x v)
          (Icc (1 : ℝ) 3) theta))
    (hconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      ∀ a b : ℕ, a + 2 * b ≤ Nat.ceil epsilon⁻¹ →
      ∀ theta ∈ Icc (1 : ℝ) 3, ∀ x ∈ DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckClosedCore epsilon,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (J i b theta)
          (strongNeckBackgroundMetric epsilon (1 - theta))
          (strongNeckBackgroundMetric epsilon (1 - theta)) x ≤ eta) :
    ∀ᶠ i in atTop, ∃ W : StrongNeckWitness F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar (q i) (-tau i) epsilon,
      W.embedding = f i := by
  have hhalf : ∀ᶠ i in atTop, (1 : ℝ) / 2 ≤ tau i * F.S.scalar (-tau i) (q i) :=
    ((tendsto_order.1 hfactor).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have hcontrol := backwardForwardErrorJet_eventually_control epsilon hepsilon J hfactor hconv
  filter_upwards [hdata, hhalf, hcontrol] with i hi hhalf_i hcontrol_i
  exact backwardComparison_strongNeckWitness F epsilon hepsilon hepsilon_one (tau i) (htau i)
    (q i) yStar (f i) hi.1 hi.2.1 hhalf_i (J i) hi.2.2.1 hi.2.2.2 hcontrol_i

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Operator
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem ancientMetricTensor_contDiffOn
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Neck.ancientTimeInterval)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (x : F.M) :
    ContDiffOn ℝ ∞ (fun t => Connection.MetricCompatibility.Tensor.metricTensorField (F.S.metric t) x) (Icc a b) := by
  classical
  have hslab : Icc (a - 1) b ⊆ Neck.ancientTimeInterval.carrier := fun _ ht => ht.2.trans hb
  have hreg : Ioo (a - 1) b ⊆ Neck.ancientTimeInterval.regular := fun _ ht => ht.2.trans_le hb
  obtain ⟨V, _, hxV, _, hgram⟩ :=
    solution_chartGram_contDiffOn_closed F.S F.isSolution (a := a - 1) (c := a) (b := b)
      (by linarith) hab hslab hreg x
  have hx : x ∈ (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x).baseSet :=
    mem_baseSet_trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x
  let basis := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x hx
  have hc (slots : Fin 2 → Fin (Module.finrank ℝ ThreeSpace)) :
      ContDiffOn ℝ ∞
        (fun t => TensorField.Coordinates.component0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) basis (Connection.MetricCompatibility.Tensor.metricTensorField (F.S.metric t) x) slots)
        (Icc a b) := by
    have hm := (hgram (slots 0) (slots 1)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hxV⟩)
    apply hm.congr
    intro t _
    change (F.S.metric t).inner x (basis (slots 0)) (basis (slots 1)) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x (slots 0) (slots 1) (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x x)
    dsimp only [basis]
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply,
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply]
    simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
      (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x).left_inv (mem_extChartAt_source x)]
  have hsum : ContDiffOn ℝ ∞
      (fun t => ∑ slots, TensorField.Coordinates.component0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) basis (Connection.MetricCompatibility.Tensor.metricTensorField (F.S.metric t) x) slots •
        TensorField.Coordinates.tensor0SBasis (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) basis 2 slots) (Icc a b) :=
    ContDiffOn.sum fun slots _ => (hc slots).smul_const _
  simpa only [← TensorField.Coordinates.tensor0SBasis_repr, Module.Basis.sum_repr] using hsum

private theorem backwardMetricComparison_hasDerivWithinAt
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Neck.ancientTimeInterval)
    (tau : ℝ) (htau : 0 < tau) (epsilon : ℝ)
    {f : Neck.SpatialNeck.spatialNeckBuffer epsilon → F.M} {order : ℕ} {eta : ℝ}
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn
      (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
      (backwardScaledMetric F.S tau htau) f univ (Icc (1 : ℝ) 3) order eta)
    (q : ℕ) (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3)
    (x : Neck.SpatialNeck.spatialNeckBuffer epsilon) (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun r => C.jet q r x v) (C.jet (q + 1) theta x v)
      (Icc (1 : ℝ) 3) theta := by
  let w : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f x) :=
    fun j => mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f x (v j)
  have hsource0 : ContDiffOn ℝ ∞
      (fun t => (F.S.metric t).inner (f x) (w 0) (w 1)) (Icc (-3 * tau) (-tau)) := by
    have hh : ContDiffOn ℝ ∞
        (fun t => Connection.MetricCompatibility.Tensor.metricTensorField (F.S.metric t) (f x) w)
        (Icc (-3 * tau) (-tau)) :=
      (tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := f x) w).contDiff.comp_contDiffOn
        (ancientMetricTensor_contDiffOn F (by linarith : -3 * tau < -tau)
          (neg_nonpos.mpr htau.le) (f x))
    simpa only [Connection.MetricCompatibility.Tensor.metricTensorField_apply] using hh
  have hmap : MapsTo (fun t : ℝ => -tau * t) (Icc (1 : ℝ) 3) (Icc (-3 * tau) (-tau)) := by
    intro t ht
    constructor
    · simpa only [neg_mul, mul_neg, mul_comm] using
        mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr htau.le)
    · simpa only [mul_one] using
        mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr htau.le)
  have hsource : ContDiffOn ℝ ∞
      (fun t => (backwardScaledMetric F.S tau htau t).inner (f x) (w 0) (w 1))
      (Icc (1 : ℝ) 3) := by
    simp only [backwardScaledMetric, scaleMetric_inner]
    exact contDiffOn_const.mul (hsource0.comp (contDiffOn_const.mul contDiffOn_id) hmap)
  let horizontal := (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
    (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder).1 (v 0).1 (v 1).1
  let axial := (v 0).2 * (v 1).2
  have hlimit : ContDiffOn ℝ ∞
      (fun t => (strongNeckBackgroundMetric epsilon (1 - t)).inner x (v 0) (v 1))
      (Icc (1 : ℝ) 3) := by
    have hlinear : ContDiffOn ℝ ∞ (fun t : ℝ => 2 * t * horizontal + axial) (Icc (1 : ℝ) 3) :=
      ((contDiffOn_const.mul contDiffOn_id).mul contDiffOn_const).add contDiffOn_const
    apply hlinear.congr
    intro t ht
    rw [strongNeckBackgroundMetric_of_nonpos epsilon (1 - t) (sub_nonpos.mpr ht.1),
      SmoothRiemannianMetric.restrictOpen_inner]
    erw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner]
    dsimp only [horizontal, axial]
    ring
  have hregular : ContDiffOn ℝ ∞
      (fun r => (backwardScaledMetric F.S tau htau r).inner (f x) (w 0) (w 1) -
        (strongNeckBackgroundMetric epsilon (1 - r)).inner x (v 0) (v 1))
      (Icc (1 : ℝ) 3) := hsource.sub hlimit
  let g (b : ℕ) (t : ℝ) := iteratedDerivWithin b
    (fun r => (backwardScaledMetric F.S tau htau r).inner (f x) (w 0) (w 1) -
      (strongNeckBackgroundMetric epsilon (1 - r)).inner x (v 0) (v 1)) (Icc (1 : ℝ) 3) t
  have htimes : UniqueDiffOn ℝ (Icc (1 : ℝ) 3) := uniqueDiffOn_Icc (by norm_num)
  have hg (b : ℕ) (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 3) :
      HasDerivWithinAt (g b) (g (b + 1) t) (Icc (1 : ℝ) 3) t := by
    have hb : (b : WithTop ℕ∞) < ∞ :=
      WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top b)
    have hd := (hregular.differentiableOn_iteratedDerivWithin hb htimes t ht).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hd
    exact hd
  have hzero (t : ℝ) (_ : t ∈ Icc (1 : ℝ) 3) : C.jet 0 t x v = g 0 t := by
    rw [C.jet_zero, C.pullback_eq t x (mem_univ x)]
    simp only [g, iteratedDerivWithin_zero, w]
  have heq : ∀ b t, t ∈ Icc (1 : ℝ) 3 → C.jet b t x v = g b t :=
    DifferentialGeometry.Analysis.derivWithin_tower_eq_of_hasDerivWithinAt htimes
    (fun b t => C.jet b t x v) g (fun b t ht => C.jet_succ b t ht x (mem_univ x) v) hg hzero
  have hd : HasDerivWithinAt (g q) (C.jet (q + 1) theta x v) (Icc (1 : ℝ) 3) theta :=
    (hg q theta htheta).congr_deriv (heq (q + 1) theta htheta).symm
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun t ht => heq q t ht))
    (heq q theta htheta)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open DifferentialGeometry.Topology.Homotopy.LoopModel

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private theorem backwardMetricComparisons_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere)
    (f : ℕ → C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, F.M))
    (hfactor : Tendsto (fun i => tau i * F.S.scalar (-tau i) (q i)) atTop (𝓝 (1 : ℝ)))
    (hmaps : ∀ᶠ i in atTop, IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (f i) ∧
      f i (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint epsilon hepsilon yStar) = q i)
    (hcomparison : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
        (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
        (backwardScaledMetric F.S (tau i) (htau i)) (f i) univ
        (Icc (1 : ℝ) 3) (Nat.ceil epsilon⁻¹) eta)) :
    ∀ᶠ i in atTop, ∃ W : StrongNeckWitness F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar (q i) (-tau i) epsilon,
      W.embedding = f i := by
  let c (i : ℕ) := tau i * F.S.scalar (-tau i) (q i)
  let order := Nat.ceil epsilon⁻¹
  let K : ℝ := max 1 (Real.sqrt ((3 : ℝ) ^ (order + 2)))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhalf : ∀ᶠ i in atTop, (1 : ℝ) / 2 ≤ c i :=
    ((tendsto_order.1 hfactor).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have hcoeff (b : ℕ) : ∀ᶠ i in atTop, |c i * (-(c i)⁻¹) ^ b| ≤ 2 := by
    have hlim : Tendsto (fun i => |c i * (-(c i)⁻¹) ^ b|) atTop (𝓝 (1 : ℝ)) := by
      simpa only [abs_pow, abs_neg, abs_one, one_pow] using
        (DifferentialGeometry.Topology.Sequences.tendsto_mul_neg_inv_pow_of_tendsto_one hfactor b).abs
    exact ((tendsto_order.1 hlim).2 2 (by norm_num)).mono fun _ hi => hi.le
  have hcoeffs : ∀ᶠ i in atTop,
      ∀ b ∈ Finset.range (order + 1), |c i * (-(c i)⁻¹) ^ b| ≤ 2 :=
    (eventually_all_finset (Finset.range (order + 1))).2 (fun b _ => hcoeff b)
  have hmodelLimit : Tendsto (fun i => |c i - 1| * (3 * Real.sqrt 3)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((hfactor.sub_const 1).abs.mul_const (3 * Real.sqrt 3))
  have hmodel : ∀ᶠ i in atTop, |c i - 1| * (3 * Real.sqrt 3) ≤ epsilon / 4 :=
    ((tendsto_order.1 hmodelLimit).2 (epsilon / 4) (by positivity)).mono fun _ hi => hi.le
  have heta : 0 < epsilon / (8 * K) := div_pos hepsilon (mul_pos (by norm_num) hK)
  filter_upwards [hmaps, hhalf, hcoeffs, hmodel, hcomparison (epsilon / (8 * K)) heta]
    with i hmaps_i hhalf_i hcoeff_i hmodel_i hcomparison_i
  obtain ⟨C⟩ := hcomparison_i
  have hclose : StrongNeckJetControl epsilon (backwardForwardErrorJet epsilon (c i) C.jet) := by
    apply backwardForwardErrorJet_control epsilon hepsilon (c i) hhalf_i C.jet ?_ hmodel_i ?_
    · intro b hb
      exact hcoeff_i b (Finset.mem_range.mpr (by dsimp only [order]; omega))
    · intro a b hab theta htheta x _
      exact C.close a b hab theta htheta x (mem_univ x)
  apply backwardComparison_strongNeckWitness F epsilon hepsilon hepsilon_one
    (tau i) (htau i) (q i) yStar (f i) hmaps_i.1 hmaps_i.2 hhalf_i C.jet ?_ ?_ hclose
  · intro theta _ x v
    exact (C.jet_zero theta x v).trans
      (congrArg (fun r : ℝ => r - (strongNeckBackgroundMetric epsilon (1 - theta)).inner
        x (v 0) (v 1)) (C.pullback_eq theta x (mem_univ x) v))
  · exact backwardMetricComparison_hasDerivWithinAt F (tau i) (htau i) epsilon C

private theorem canonicalBackwardMetricComparisons_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Phi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hscalar : metricScalarAt L.metric L.basepoint = 1)
    (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (hcomparison : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
        (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i)))
        (fun x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon => Phi.map i (e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) univ
        (Icc (1 : ℝ) 3) (Nat.ceil epsilon⁻¹) eta)) :
    ∀ᶠ i in atTop,
      ∃ W : StrongNeckWitness F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar (q (phi i)) (-tau (phi i)) epsilon,
        ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, W.embedding x = Phi.map i (e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)) := by
  classical
  let U := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon
  let Kbuffer : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder :=
    (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Icc (-epsilon⁻¹ - 1) (epsilon⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (U : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ⊆ Kbuffer := by
    intro x hx
    exact ⟨mem_univ _, hx.1.le, hx.2.le⟩
  obtain ⟨i0, hi0⟩ := Phi.source_subset (hbuffer.image e.continuous)
  have hsource : ∀ᶠ i in atTop, e '' (U : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ⊆ Phi.source i :=
    eventually_atTop.2 ⟨i0, fun i hi => (image_mono hUbuffer).trans (hi0 i hi)⟩
  let f (i : ℕ) : C(U, F.M) :=
    if hU : e '' (U : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ⊆ Phi.source i then
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedDomainEmbedding Phi e U i hU
    else ContinuousMap.const U (q (phi i))
  have hmaps : ∀ᶠ i in atTop, IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (f i) ∧
      ∀ x : U, f i x = Phi.map i (e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)) := by
    filter_upwards [hsource] with i hi
    dsimp only [f]
    rw [dite_eq_left hi]
    exact ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedMaps_restrict_isSmoothEmbedding Phi e U i hi, fun _ => rfl⟩
  have hcomparison_f : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
        (fun theta => strongNeckBackgroundMetric epsilon (1 - theta))
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (f i) univ
        (Icc (1 : ℝ) 3) (Nat.ceil epsilon⁻¹) eta) := by
    intro eta heta
    filter_upwards [hcomparison eta heta, hmaps] with i hi hmaps_i
    have hfeq : (f i : U → F.M) = fun x : U => Phi.map i (e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)) :=
      funext hmaps_i.2
    rw [hfeq]
    exact hi
  have hfactor := backwardScalarFactor_tendsto_one F tau htau q Phi C hcanonical hscalar
  have hgood : ∀ᶠ i in atTop, IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (f i) ∧
      f i (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint epsilon hepsilon yStar) = q (phi i) := by
    filter_upwards [hmaps] with i hi
    refine ⟨hi.1, ?_⟩
    rw [hi.2]
    change Phi.map i (e (yStar, 0)) = q (phi i)
    rw [hmarked]
    exact Phi.basepoint_map i
  have hwitness := backwardMetricComparisons_eventually_strongNeckWitness F epsilon
    hepsilon hepsilon_one (fun i => tau (phi i)) (fun i => htau (phi i))
    (fun i => q (phi i)) yStar f hfactor hgood hcomparison_f
  filter_upwards [hwitness, hmaps] with i hi hmaps_i
  obtain ⟨W, hW⟩ := hi
  refine ⟨W, ?_⟩
  intro x
  exact (congrArg (fun g => g x) hW).trans (hmaps_i.2 x)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open DifferentialGeometry.Topology.Homotopy.LoopModel

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.DifferentialGeometry.Manifold Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private theorem backwardCylinderLimit_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Phi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hscalar : metricScalarAt L.metric L.basepoint = 1)
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h theta) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop,
      ∃ W : StrongNeckWitness F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar (q (phi i)) (-tau (phi i)) epsilon,
        ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, W.embedding x = Phi.map i (e (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)) := by
  let U := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon
  let Kbuffer : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder :=
    (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Icc (-epsilon⁻¹ - 1) (epsilon⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (U : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ⊆ Kbuffer := by
    intro x hx
    exact ⟨mem_univ _, hx.1.le, hx.2.le⟩
  have hcompact : IsCompact (e '' Kbuffer) := hbuffer.image e.continuous
  obtain ⟨i0, hi0⟩ := Phi.source_subset hcompact
  have hsource : ∀ᶠ i in atTop, e '' Kbuffer ⊆ Phi.source i :=
    eventually_atTop.2 ⟨i0, hi0⟩
  have hlocalMetric (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      strongNeckBackgroundMetric epsilon (1 - theta) =
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h theta) e).restrictOpen U := by
    rw [strongNeckBackgroundMetric_of_nonpos epsilon (1 - theta) (sub_nonpos.mpr htheta.1),
      hmetric theta htheta]
  apply canonicalBackwardMetricComparisons_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar e yStar hmarked epsilon hepsilon hepsilon_one
  intro eta heta
  filter_upwards [hsource, hconvergence (e '' Kbuffer) hcompact (Nat.ceil epsilon⁻¹) eta heta]
    with i hsource_i hcomparison_i
  obtain ⟨B⟩ := hcomparison_i
  exact ⟨backwardMetricComparisonCylindricalRestriction F tau htau q Phi e epsilon i B
    ((image_mono hUbuffer).trans hsource_i)
    (fun x => ⟨x, hUbuffer x.property, rfl⟩) hlocalMetric⟩

private theorem asymptoticCylinder_eventually_isStrongNeckCenter
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Phi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M) (htimeOne : h 1 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h theta) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop, IsStrongNeckCenter F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar (q (phi i)) (-tau (phi i)) epsilon := by
  have hzero : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e =
      Geometry.Metric.Cylinder.doubleSphereCylinderMetric := by
    simpa only [htimeOne, sub_self, Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero] using
      hmetric 1 (by norm_num)
  have hscalar : metricScalarAt L.metric L.basepoint = 1 := by
    have hcross := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross L.metric e (yStar, 0)
    rw [hzero, hmarked, DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_scalar] at hcross
    exact hcross.symm
  filter_upwards [backwardCylinderLimit_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar h hconvergence e yStar hmarked hmetric epsilon hepsilon hepsilon_one]
    with i hi
  exact ⟨hi.choose⟩

private theorem cylindricalAsymptoticLimit_eventually_strongNecks
    (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Phi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M) (htimeOne : h 1 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h theta) d =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1))) :
    ∃ yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere, ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
      ∀ᶠ i in atTop, IsStrongNeckCenter F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval yStar (q (phi i)) (-tau (phi i)) epsilon := by
  let pStar := d.symm L.basepoint
  let e := (Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2).trans d
  have hmarked : e (pStar.1, 0) = L.basepoint := by
    change d (pStar.1, (0 : ℝ) + pStar.2) = L.basepoint
    rw [zero_add]
    exact d.apply_symm_apply L.basepoint
  have hd (y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (z : ℝ) (v : TangentSpace (𝓡 2) y) (a : ℝ) :
      mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (y, z) (v, a) =
        mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel d (y, z + pStar.2) (v, a) := by
    change mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      ((d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder → L.M) ∘ Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2) (y, z) (v, a) = _
    have hcomp := mfderiv_comp_apply (y, z)
      (d.mdifferentiable (by decide) (Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2 (y, z)))
      ((Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2).mdifferentiable (by decide) (y, z)) (v, a)
    rw [Geometry.Metric.Cylinder.mfderiv_cylinderLineTranslation, Geometry.Metric.Cylinder.cylinderLineTranslation_apply] at hcomp
    exact hcomp
  have hmetric_e (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h theta) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)) := by
    apply SmoothRiemannianMetric.ext_inner
    rintro ⟨y, z⟩ ⟨v, a⟩ ⟨w, b⟩
    have hh := congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel
        DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder => g.inner (y, z + pStar.2) (v, a) (w, b)) (hmetric theta htheta)
    have htime : 1 - theta < 1 :=
      sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)
    have hpull_d := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
      (h theta) d (y, z + pStar.2) (v, a) (w, b)
    have hmodel_d := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner
      (1 - theta) htime y (z + pStar.2) v w a b
    have hform := hpull_d.symm.trans (hh.trans hmodel_d)
    have hpull_e := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
      (h theta) e (y, z) (v, a) (w, b)
    have hmodel_e := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner
      (1 - theta) htime y z v w a b
    have hderivs := congrArg₂
      (fun V W : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (d (y, z + pStar.2)) =>
        (h theta).inner (d (y, z + pStar.2)) V W)
      (hd y z v a) (hd y z w b)
    exact hpull_e.trans (hderivs.trans (hform.trans hmodel_e.symm))
  refine ⟨pStar.1, ?_⟩
  intro epsilon hepsilon hepsilon_one
  exact asymptoticCylinder_eventually_isStrongNeckCenter F tau htau q Phi C hcanonical
    h htimeOne hconvergence e pStar.1 hmarked hmetric_e epsilon hepsilon hepsilon_one

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem backwardCylinderLimit_eventually_strongNeck_with_map
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) L phi)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M) (hzero : h 0 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => h (1 - theta))
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ L.M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h t) d =
      Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) :
    let z := d.symm L.basepoint
    let e := (Geometry.Metric.Cylinder.cylinderLineTranslation z.2).trans d
    e (z.1, 0) = L.basepoint ∧
      (∀ y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
      ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
        ∃ nk : StrongNeck F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps (q (phi i)) (-tau (phi i)),
          nk.map.source = DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer eps ∧
          nk.map.target = (Phi.map i ∘ e) '' (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer eps : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∧
          nk.center = z.1 ∧
          (∀ y : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer eps, nk.map y.val = Phi.map i (e (y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) ∧
          nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
            (Phi.map i ∘ e) '' (univ ×ˢ ({0} : Set ℝ)) := by
  let z := d.symm L.basepoint
  let e := (Geometry.Metric.Cylinder.cylinderLineTranslation z.2).trans d
  obtain ⟨hmarked, hmap, hemetric⟩ := Geometry.Metric.Cylinder.cylinderLineTranslation_centered_pullback h d hmetric L.basepoint
  have hterminal : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e =
      Geometry.Metric.Cylinder.doubleSphereCylinderMetric := by
    simpa only [hzero, Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero] using hemetric 0 le_rfl
  have hscalar : metricScalarAt L.metric L.basepoint = 1 := by
    have hh := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross L.metric e (z.1, 0)
    rw [hterminal, hmarked, DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_scalar] at hh
    exact hh.symm
  refine ⟨hmarked, hmap, ?_⟩
  intro eps heps hsmall
  have hepsone : eps < 1 := hsmall.trans (by norm_num)
  have htmetric : ∀ theta : ℝ, ∀ ht : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h (1 - theta)) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one ht.1)) :=
    fun theta ht => hemetric _ (sub_nonpos.mpr ht.1)
  filter_upwards [backwardCylinderLimit_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar (fun theta => h (1 - theta)) hconvergence e z.1 hmarked htmetric
    eps heps hepsone] with i hi
  obtain ⟨W, hW⟩ := hi
  obtain ⟨nk, hsource, htarget, hcenter, hnk, hcentral⟩ := W.exists_strongNeck hsmall
  refine ⟨nk, hsource, ?_, hcenter, fun y => (hnk y).trans (hW y), ?_⟩
  · rw [htarget]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, (hW y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, hW ⟨y, hy⟩⟩
  · rw [hcentral]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, ⟨mem_univ _, hy⟩, (hW y).symm⟩
    · rintro ⟨⟨y, s⟩, ⟨_, hs⟩, rfl⟩
      have hs0 : s = 0 := hs
      let y0 := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint eps heps y
      refine ⟨y0, ?_, ?_⟩
      · change (y0 : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder).2 = 0
        rfl
      · rw [hW y0]
        change Phi.map i (e (y, 0)) = Phi.map i (e (y, s))
        rw [hs0]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
