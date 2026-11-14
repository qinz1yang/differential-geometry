module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
public import DifferentialGeometry.Topology.PuncturedConnected
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Dini

@[expose] public section

section
open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle _root_.MeasureTheory

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem CapCore.isCompact_carrier {X : Set M} (c : CapCore X) : IsCompact X := by
  cases c with
  | ball F h hx =>
    rw [← hx]
    exact (isCompact_closedBall (0 : ThreeSpace) 1).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono h)
  | projective Z pr ball hb F hc hx =>
    rw [← hx]
    have hsub : Metric.ball (0 : ThreeSpace) 1 ⊆ ball.source :=
      ((Metric.ball_subset_closedBall :
          Metric.ball (0 : ThreeSpace) 1 ⊆ Metric.closedBall (0 : ThreeSpace) 1).trans
        (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))).trans hb
    have hopen : IsOpen (ball '' Metric.ball (0 : ThreeSpace) 1) :=
      DifferentialGeometry.image_opens_isOpen ball
        (U := ⟨Metric.ball (0 : ThreeSpace) 1, Metric.isOpen_ball⟩) hsub
    exact (hopen.isClosed_compl.isCompact).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono hc)

omit [IsManifold ThreeSpaceModel ∞ M] [SigmaCompactSpace M] in
open Metric in
theorem CapCore.closure_interior_carrier {X : Set M} (cap : CapCore X) :
    closure (interior X) = X := by
  have hXclosed : IsClosed X := cap.isCompact_carrier.isClosed
  cases cap with
  | ball F hF hX =>
    rw [← hX] at hXclosed ⊢
    apply F.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hF ?_ hXclosed
    rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  | projective Z pr b hb F hF hX =>
    have hb1 : closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    have hbint : interior (b '' closedBall (0 : ThreeSpace) 1) =
        b '' Metric.ball (0 : ThreeSpace) 1 := by
      have h := b.toOpenPartialHomeomorph.image_interior_of_subset_source hb1
      change b '' interior (closedBall (0 : ThreeSpace) 1) =
        interior (b '' closedBall (0 : ThreeSpace) 1) at h
      rw [interior_closedBall _ one_ne_zero] at h
      exact h.symm
    have hbreg : closure (interior (b '' Metric.ball (0 : ThreeSpace) 1)ᶜ) =
        (b '' Metric.ball (0 : ThreeSpace) 1)ᶜ := by
      rw [interior_compl,
        DifferentialGeometry.Topology.Manifold.closure_image_ball_of_partialDiffeomorph b hb1,
        closure_compl, hbint]
    rw [← hX] at hXclosed ⊢
    exact F.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hF hbreg hXclosed

omit [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem CapCore.nonempty_carrier {X : Set M} (c : CapCore X) : X.Nonempty := by
  cases c with
  | ball F h hx =>
    rw [← hx]
    exact Set.Nonempty.image F ⟨0, by simp⟩
  | projective Z pr ball hb F hc hx =>
    rw [← hx]
    have hsource : (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) ∈ ball.source := by
      apply hb
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [PiLp.norm_single]
    have hdist : dist (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) (0 : ThreeSpace) = 2 := by
      rw [dist_eq_norm]
      simp [PiLp.norm_single]
    have hnot : ball (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) ∉
        ball '' Metric.ball (0 : ThreeSpace) 1 := by
      rintro ⟨y, hy, hzy⟩
      have hy1 : y ∈ Metric.closedBall (0 : ThreeSpace) 1 := Metric.ball_subset_closedBall hy
      have hy2 : y ∈ Metric.closedBall (0 : ThreeSpace) 2 :=
        _root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hy1
      have hys : y ∈ ball.source := hb hy2
      have hyz : y = (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) := by
        calc y = ball.symm (ball y) := (ball.left_inv' hys).symm
          _ = ball.symm (ball (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace)) := by rw [hzy]
          _ = (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) := ball.left_inv' hsource
      rw [hyz, Metric.mem_ball, hdist] at hy
      norm_num at hy
    exact ⟨F (ball (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace)), _,
      ⟨hnot, rfl⟩⟩

omit [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem CapCore.image_of_partialDiffeomorph
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    {X : Set M} (c : CapCore X) (e : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel M N ∞) (he : X ⊆ e.source) :
    Nonempty (CapCore (e '' X)) := by
  cases c with
  | ball F h hx =>
    rw [← hx]
    exact ⟨CapCore.ball (PartialDiffeomorph.trans F e)
      (fun y hy => ⟨h hy, he (hx ▸ ⟨y, hy, rfl⟩)⟩) (by rw [Set.image_image]; rfl)⟩
  | projective Z pr ball hb F hc hx =>
    rw [← hx]
    exact ⟨CapCore.projective Z pr ball hb (PartialDiffeomorph.trans F e)
      (fun y hy => ⟨hc hy, he (hx ▸ ⟨y, hy, rfl⟩)⟩) (by rw [Set.image_image]; rfl)⟩

omit [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem capCore_isConnected_image_closedBall
    (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
    (h : Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source) :
    IsConnected (F '' Metric.closedBall (0 : ThreeSpace) 1) :=
  ((convex_closedBall (0 : ThreeSpace) 1).isConnected ⟨0, by simp⟩).image (F : ThreeSpace → M)
    (F.contMDiffOn_toFun.continuousOn.mono h)

omit [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem CapCore.isConnected_carrier {K : Set M} (cap : CapCore K) : IsConnected K := by
  cases cap with
  | ball F h hK =>
    rw [← hK]
    exact capCore_isConnected_image_closedBall F h
  | projective Z pr b hb F hF hK =>
    let _ : ConnectedSpace (Sphere 3) := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4))
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
    let _ : ConnectedSpace Z := pr.onto.connectedSpace pr.smooth.continuous
    let _ : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace ThreeSpace Z
    have hb1 : Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    have hconn := DifferentialGeometry.Topology.isPathConnected_compl_image_ball
      b.toOpenPartialHomeomorph
        (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace])) hb1
    rw [← hK]
    exact hconn.isConnected.image F (F.contMDiffOn_toFun.continuousOn.mono hF)

section NeckChain

end NeckChain

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [PreconnectedSpace M]
  {D : RealTimeInterval}
  {eps t : ℝ} {p : M} {U : Set M}

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

section

open Set Metric

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
