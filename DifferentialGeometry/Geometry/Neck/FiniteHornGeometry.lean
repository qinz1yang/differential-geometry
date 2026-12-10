module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Topology.Manifold.ULift
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor MeasureTheory
open DifferentialGeometry.Topology.Manifold
open scoped _root_.Manifold ContDiff ENNReal

universe u

abbrev _root_.DifferentialGeometry.Geometry.Neck.Cylinder := Sphere 2 × ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def _root_.DifferentialGeometry.Geometry.Neck.metricDistance (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (x y : M) : ℝ :=
  (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x y).toReal

structure _root_.DifferentialGeometry.Geometry.Neck.CompactDomain (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] where
  carrier : Set M
  compact : IsCompact carrier
  connected : IsConnected carrier
  regular_closed : closure (interior carrier) = carrier
  boundary_chart : ∀ x ∈ frontier carrier,
    ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞,
      x ∈ F.source ∧ (F x) 0 = 0 ∧
      ∀ y ∈ F.source, (y ∈ carrier ↔ (F y) 0 ≤ 0)

structure _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N]
    (h : ℝ → SmoothRiemannianMetric J N) (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (F : N → M) (U : Set N) (times : Set ℝ) (order : ℕ) (eps : ℝ) where
  pullback : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2
  pullback_eq : ∀ s, ∀ y ∈ U, ∀ (v : Fin 2 → TangentSpace J y),
    pullback s y v = (g s).inner (F y)
      (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 0)) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 1))
  jet : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2
  jet_zero : ∀ s y v,
    jet 0 s y v = pullback s y v - (h s).inner y (v 0) (v 1)
  jet_succ : ∀ b s, s ∈ times → ∀ y ∈ U, ∀ v,
    jet (b + 1) s y v = derivWithin (fun a => jet b a y v) times s
  equivalence : ∀ s ∈ times, ∀ y ∈ U, ∀ v : TangentSpace J y,
    (1 - eps) * (h s).inner y v v ≤ pullback s y (fun _ => v) ∧
      pullback s y (fun _ => v) ≤ (1 + eps) * (h s).inner y v v
  close : ∀ a b, a + 2 * b ≤ order → ∀ s ∈ times, ∀ y ∈ U,
    tensor02CovDerivNormWith (I := J) a (jet b s) (h s) (h s) y ≤ eps

inductive _root_.DifferentialGeometry.Geometry.Neck.PositiveComponent (U : Set M) : Type (u + 1)
  | sphere (F : PartialDiffeomorph (𝓡 3) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Sphere 3) M ∞)
      (source_eq : F.source = Set.univ) (target_eq : F.target = U) : PositiveComponent U
  | projective (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z]
      (presentation : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation Z)
      (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞)
      (source_eq : F.source = Set.univ) (target_eq : F.target = U) : PositiveComponent U

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Geometry.Neck

open _root_.Set
open scoped Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Homotopy.LoopModel
open _root_.DifferentialGeometry.Topology
open _root_.DifferentialGeometry.Topology.Manifold

attribute [local instance] uliftChartedSpace

universe u v

private def projectivePresentationULift {Z : Type v} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
    [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ Z] (pr : ThreeManifold.ProjectivePresentation Z) :
    ThreeManifold.ProjectivePresentation (ULift.{u} Z) where
  quotient a := ULift.up (pr.quotient a)
  smooth := (uliftDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel Z : Z ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ ULift.{u} Z).contMDiff.comp pr.smooth
  onto y := by
    obtain ⟨a, ha⟩ := pr.onto y.down
    exact ⟨a, ULift.ext ha⟩
  fibers a b := by
    rw [ULift.up_inj]
    exact pr.fibers a b
  local_diffeo a := by
    have : IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ (ULift.{u} Z) := isManifold_ulift ThreeManifold.CapCore.ThreeSpaceModel Z
    let Ψ : Z ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ ULift.{u} Z := uliftDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel Z
    have hΨ : IsLocalDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel ∞ Ψ := Ψ.isLocalDiffeomorph
    have hU : MDifferentiableAt ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel Ψ (pr.quotient a) :=
      Ψ.contMDiff.mdifferentiableAt (by decide)
    have hq : MDifferentiableAt (𝓡 3) ThreeManifold.CapCore.ThreeSpaceModel pr.quotient a := pr.smooth.mdifferentiableAt (by decide)
    have hc := mfderiv_comp a hU hq
    change Function.Bijective (mfderiv (𝓡 3) ThreeManifold.CapCore.ThreeSpaceModel (Ψ ∘ pr.quotient) a)
    rw [hc, ContinuousLinearMap.coe_comp]
    refine Function.Bijective.comp ?_ (pr.local_diffeo a)
    rw [← hΨ.mfderivToContinuousLinearEquiv_coe (by decide)]
    exact (hΨ.mfderivToContinuousLinearEquiv (by decide) (pr.quotient a)).bijective

private theorem partialDiffeomorph_trans_target_local {P Q R : Type*}
    [TopologicalSpace P] [ChartedSpace ThreeSpace P]
    [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
    [TopologicalSpace R] [ChartedSpace ThreeSpace R]
    (F : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel P Q ∞)
    (e : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel Q R ∞) :
    (F.trans e).target = e '' (e.source ∩ F.target) := by
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_target'']
  rfl

private theorem partialDiffeomorph_image_trans_local {P Q R : Type*}
    [TopologicalSpace P] [ChartedSpace ThreeSpace P]
    [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
    [TopologicalSpace R] [ChartedSpace ThreeSpace R]
    (F : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel P Q ∞)
    (e : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel Q R ∞) (s : Set P) :
    (F.trans e) '' s = e '' (F '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨F x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem positiveComponent_transport_of_partialDiffeomorph_lift {P : Type v}
    {M : Type (max u v)}
    [TopologicalSpace P] [ChartedSpace ThreeSpace P]
    [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    {U : Set P} (c : PositiveComponent (M := P) U)
    (e : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel P M ∞) (he : U ⊆ e.source) :
    Nonempty (PositiveComponent (M := M) (e '' U)) := by
  cases c with
  | sphere F hsrc htgt =>
    rw [← htgt]
    refine ⟨Geometry.Neck.PositiveComponent.sphere (PartialDiffeomorph.trans F e) ?_ ?_⟩
    · rw [PartialDiffeomorph.trans_source, hsrc, univ_inter]
      exact Set.eq_univ_of_forall fun z =>
        he (htgt ▸ PartialEquiv.map_source F.toPartialEquiv (hsrc.symm ▸ Set.mem_univ z))
    · rw [partialDiffeomorph_trans_target_local, htgt]
      exact congrArg (fun s => ↑e.toPartialEquiv '' s) (Set.inter_eq_self_of_subset_right he)
  | projective Z pr F hsrc htgt =>
    have : IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ (ULift.{u} Z) := isManifold_ulift ThreeManifold.CapCore.ThreeSpaceModel Z
    let Φ : ULift.{u} Z ≃ₘ⟮ThreeManifold.CapCore.ThreeSpaceModel, ThreeManifold.CapCore.ThreeSpaceModel⟯ Z := (uliftDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel Z).symm
    have hG : (F.trans e).source = univ := by
      rw [PartialDiffeomorph.trans_source, hsrc, univ_inter]
      exact Set.eq_univ_of_forall fun z =>
        he (htgt ▸ PartialEquiv.map_source F.toPartialEquiv (hsrc.symm ▸ Set.mem_univ z))
    refine ⟨Geometry.Neck.PositiveComponent.projective (ULift.{u} Z)
      (projectivePresentationULift pr)
      (Φ.toPartialDiffeomorph.trans (F.trans e)) ?_ ?_⟩
    · rw [PartialDiffeomorph.trans_source, hG]
      exact inter_univ _
    · have ht : (Φ.toPartialDiffeomorph).target = univ := rfl
      rw [partialDiffeomorph_trans_target_local, hG, univ_inter, ht,
        partialDiffeomorph_image_trans_local, ← hsrc, F.toPartialEquiv.image_source_eq_target, htgt]

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open _root_.Set
open scoped Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Homotopy.LoopModel
open _root_.DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

universe u

variable {M N : Type u}
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
  {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {K : Set N} {J : Set ℝ}
  {order : ℕ} {eps : ℝ}

omit [SigmaCompactSpace N] in
theorem MetricComparisonOn.jet_zero_eq
    (C : MetricComparisonOn h g F K J order eps) (s : ℝ) :
    C.jet 0 s = C.pullback s - metricTensorField (h s) := by
  refine DFunLike.ext _ _ (fun y => ?_)
  have hy : (C.pullback s - metricTensorField (h s)) y =
      C.pullback s y - metricTensorField (h s) y := by
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [hy]
  exact TensorField.tensor0SSpace_ext 2 y (fun v => by
    rw [C.jet_zero, TensorField.Tensor0SSpace.sub_apply, metricTensorField_apply])

end DifferentialGeometry.Geometry.Neck
