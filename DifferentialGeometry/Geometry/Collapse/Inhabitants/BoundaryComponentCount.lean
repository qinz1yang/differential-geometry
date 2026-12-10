module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspCollars
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Collapse.CutPieceBalls
public import DifferentialGeometry.Geometry.Collapse.VolumeCollapse
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspCurvature
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspDerivativeUniform
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.FiberVolume
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspBoundaryInst
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
public import DifferentialGeometry.Topology.Connected.FinitePartitions

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.annulusComponentEquiv
    {g : SmoothRiemannianMetric annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary annulusCircleCarrier.{u} g K δ) :
    ∃ e : Fin B.count ≃ Fin 2, ∀ i, B.component i = Collapse.cuspTruncationBoundaryComponent.{u} (e i) := by
  exact DifferentialGeometry.Topology.finite_connected_partitions_equiv
    B.component Collapse.cuspTruncationBoundaryComponent B.connected doubleCuspBoundary_connected
    B.closed doubleCuspBoundary_closed B.disjoint doubleCuspBoundary_disjoint
    (B.covers.trans cuspTruncationBoundaryComponent_cover.symm)

theorem NearlyCuspidalBoundary.count_eq_two_of_annulus
    {g : SmoothRiemannianMetric annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary annulusCircleCarrier.{u} g K δ) :
    B.count = 2 := by
  obtain ⟨e, hcomponents⟩ := B.annulusComponentEquiv
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_fin] using hcard

end DifferentialGeometry.Geometry.Collapse

section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_doubleCusp_standing_sequence_ratio (K : ℕ) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧ ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, (B n).count = 2) ∧
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        ∀ n, Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) := by
  obtain ⟨A, hA, hseq⟩ := exists_doubleCusp_standing_sequence.{0} K
  refine ⟨A, hA, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨a, ha, B, hc, hvol, hder⟩ := hseq (fun n => boundaryCounterexampleRatio δ₀ (n + 1))
    (fun n => boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n))
  exact ⟨fun _ => annulusCircleCarrier.{0}, fun _ => connectedSpace_productSet (Or.inl rfl),
    fun n => doubleCuspMetric.{0} (a n) (ha n), B, hc, hvol, hder⟩

end DifferentialGeometry.Geometry.Collapse

end
