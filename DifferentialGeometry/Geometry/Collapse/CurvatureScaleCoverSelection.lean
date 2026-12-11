module

public import DifferentialGeometry.Geometry.Collapse.CurvatureScaleCoverApplications
public import DifferentialGeometry.Geometry.Metric.Covering.SupportPacking
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleMultiplicity
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleSelectionFinite
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleFiniteFamily
public import DifferentialGeometry.Geometry.Comparison.Volume.ScaledBallComparison
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Separation.CompletelyRegular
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
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Topology
open Bundle Set
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]
  [T3Space M] [ConnectedSpace M] [CompactSpace M]

end Inner

theorem closedThreeManifold_fin_subcover
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M.Carrier)
    (hneg : ¬ SectionalBoundedBelow g 0) (S : Set M.Carrier)
    {Pk : Type*} (center : Pk → M.Carrier) (plateau domain : Pk → Set M.Carrier)
    (hpacket : ∀ p ∈ S, ∃ P : Pk, center P = p ∧
      riemannianBallOf g p ((Curvature.CurvatureRadius.curvatureRadius g p).toReal / 75) ⊆ plateau P ∧
      domain P ⊆ riemannianBallOf g p ((Curvature.CurvatureRadius.curvatureRadius g p).toReal / 100)) :
    ∃ (n : ℕ) (F : Fin n → Pk), (∀ k, center (F k) ∈ S) ∧
      Function.Injective (fun k => center (F k)) ∧
      Pairwise (fun k l =>
        Disjoint (riemannianBallOf g (center (F k)) ((Curvature.CurvatureRadius.curvatureRadius g (center (F k))).toReal / 300))
          (riemannianBallOf g (center (F l)) ((Curvature.CurvatureRadius.curvatureRadius g (center (F l))).toReal / 300))) ∧
      S ⊆ ⋃ k, plateau (F k) ∧
      ∀ x : M.Carrier, (({k | x ∈ domain (F k)} : Set (Fin n)).ncard : ℝ) ≤
        modelVolume (-((3 / 11 : ℝ) ^ 2)) 3 (11 / 3) /
          modelVolume (-((3 / 11 : ℝ) ^ 2)) 3 (1 / 3) := by
  have := ClosedOrientedManifold.t2Space_tangentBundle M.toClosedOrientedManifold
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
  have hfin := Curvature.CurvatureRadius.curvatureRadius_ne_top_of_not_sectionalBoundedBelow hneg
  have h1 (p : M.Carrier) : 1 / 3 * (1 / 100 * (Curvature.CurvatureRadius.curvatureRadius g p).toReal) =
      (Curvature.CurvatureRadius.curvatureRadius g p).toReal / 300 := by ring
  have h2 (p : M.Carrier) : 4 * (1 / 3) * (1 / 100 * (Curvature.CurvatureRadius.curvatureRadius g p).toReal) =
      (Curvature.CurvatureRadius.curvatureRadius g p).toReal / 75 := by ring
  have h3 (p : M.Carrier) : 1 * (1 / 100 * (Curvature.CurvatureRadius.curvatureRadius g p).toReal) =
      (Curvature.CurvatureRadius.curvatureRadius g p).toReal / 100 := by ring
  have h := DifferentialGeometry.Geometry.Metric.exists_fin_subcover_curvatureScale g hfin S
    (c := 1 / 100) (a := 1 / 3) (C := 1) (by norm_num) (by norm_num) zero_le_one
    (by norm_num) (by norm_num) center plateau domain (by
      intro p hp
      rw [h2, h3]
      exact hpacket p hp)
  have hD : (3 : ℝ) * 1 + 2 * (1 / 3) = 11 / 3 := by norm_num
  have hq : ((11 : ℝ) / 3)⁻¹ = 3 / 11 := by norm_num
  simp only [h1, hD, hq, finrank_euclideanSpace, Fintype.card_fin] at h
  exact h

end DifferentialGeometry.Geometry.Collapse
