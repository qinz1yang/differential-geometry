import DifferentialGeometry.Geometry.Collapse.CurvatureScaleCover
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Topology
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Collapse
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closedOrientedManifold_t2Space_tangentBundle {n : ℕ}
    (M : ClosedOrientedManifold.{u} n) :
    T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.Carrier) := by
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 M.Carrier :=
    IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  infer_instance

theorem closedThreeManifold_curvatureScale_selection (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M.Carrier)
    (hneg : ¬ SectionalBoundedBelow g 0) (P : Set M.Carrier) :
    ∃ J : Set M.Carrier, J ⊆ P ∧ J.Finite ∧
      J.PairwiseDisjoint (fun p => riemannianBallOf g p ((curvatureRadius g p).toReal / 100)) ∧
      ∀ p ∈ P, ∃ i ∈ J,
        (riemannianBallOf g p ((curvatureRadius g p).toReal / 100) ∩
          riemannianBallOf g i ((curvatureRadius g i).toReal / 100)).Nonempty ∧
        (curvatureRadius g p).toReal ≤ 2 * (curvatureRadius g i).toReal ∧
        (riemannianEDistOf g p i).toReal < 3 * ((curvatureRadius g i).toReal / 100) ∧
        riemannianBallOf g p ((curvatureRadius g p).toReal / 100) ⊆
          riemannianBallOf g i (5 * ((curvatureRadius g i).toReal / 100)) := by
  have hfin := curvatureRadius_ne_top_of_not_sectionalBoundedBelow hneg
  obtain ⟨J, hJP, hJ, hdisj, hsel⟩ :=
    exists_finite_disjoint_curvatureScale_selection_riemannianBallOf g hfin P
      (by norm_num : (0 : ℝ) < 1 / 100)
  have hr (p : M.Carrier) : 1 / 100 * (curvatureRadius g p).toReal =
      (curvatureRadius g p).toReal / 100 := by ring
  simp only [hr] at hdisj hsel
  refine ⟨J, hJP, hJ, hdisj, fun p hp => ?_⟩
  obtain ⟨i, hi, hmeet, hscale, hdist, hball⟩ := hsel p hp
  exact ⟨i, hi, hmeet, by linarith, hdist, hball⟩

theorem closedThreeManifold_curvatureScale_cover (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M.Carrier)
    (hneg : ¬ SectionalBoundedBelow g 0) :
    ∃ J : Set M.Carrier, J.Finite ∧
      J.PairwiseDisjoint
        (fun p => riemannianBallOf g p ((curvatureRadius g p).toReal / 100 / 3)) ∧
      (∀ p : M.Carrier, ∃ i ∈ J,
        riemannianBallOf g p ((curvatureRadius g p).toReal / 100) ⊆
          riemannianBallOf g i (2 * ((curvatureRadius g i).toReal / 100))) ∧
      ∀ x : M.Carrier,
        ((J ∩ {i | x ∈ riemannianBallOf g i ((curvatureRadius g i).toReal / 100)}).ncard : ℝ) ≤
          modelVolume (-((3 / 11 : ℝ) ^ 2)) 3 (11 / 3) /
            modelVolume (-((3 / 11 : ℝ) ^ 2)) 3 (1 / 3) := by
  have := closedOrientedManifold_t2Space_tangentBundle M.toClosedOrientedManifold
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
  have hfin := curvatureRadius_ne_top_of_not_sectionalBoundedBelow hneg
  obtain ⟨J, -, hJ, hdisj, hcover, hmult⟩ :=
    exists_finite_curvatureScale_cover_riemannianBallOf g hfin univ
      (by norm_num : (0 : ℝ) < 1 / 100) one_pos zero_le_one (by norm_num) (by norm_num)
  have hr (p : M.Carrier) : 1 / 100 * (curvatureRadius g p).toReal =
      (curvatureRadius g p).toReal / 100 := by ring
  have hD : (3 : ℝ) + 2 * (1 / 3) = 11 / 3 := by norm_num
  have hq : ((11 : ℝ) / 3)⁻¹ = 3 / 11 := by norm_num
  simp only [hr, one_mul, mul_one, finrank_euclideanSpace, Fintype.card_fin, hD, hq]
    at hdisj hcover hmult
  exact ⟨J, hJ, hdisj, fun p => hcover p (mem_univ p), hmult⟩

theorem exists_nat_curvatureScale_cover_multiplicity :
    ∃ N : ℕ, ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
      (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M.Carrier),
      ¬ SectionalBoundedBelow g 0 →
      ∃ J : Set M.Carrier, J.Finite ∧
        J.PairwiseDisjoint
          (fun p => riemannianBallOf g p ((curvatureRadius g p).toReal / 100 / 3)) ∧
        (∀ p : M.Carrier, ∃ i ∈ J,
          riemannianBallOf g p ((curvatureRadius g p).toReal / 100) ⊆
            riemannianBallOf g i (2 * ((curvatureRadius g i).toReal / 100))) ∧
        ∀ x : M.Carrier,
          (J ∩ {i | x ∈ riemannianBallOf g i ((curvatureRadius g i).toReal / 100)}).ncard ≤ N := by
  refine ⟨⌈modelVolume (-((3 / 11 : ℝ) ^ 2)) 3 (11 / 3) /
      modelVolume (-((3 / 11 : ℝ) ^ 2)) 3 (1 / 3)⌉₊, fun M g hneg => ?_⟩
  obtain ⟨J, hJ, hdisj, hcover, hmult⟩ := closedThreeManifold_curvatureScale_cover M g hneg
  exact ⟨J, hJ, hdisj, hcover, fun x => Nat.cast_le.mp ((hmult x).trans (Nat.le_ceil _))⟩

end DifferentialGeometry.Geometry.Collapse
