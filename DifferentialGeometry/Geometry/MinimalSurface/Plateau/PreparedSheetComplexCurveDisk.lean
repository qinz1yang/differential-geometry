import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexCurve
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

set_option autoImplicit false
noncomputable section

open Set Filter Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

def curve2Disk : C(closedDisk, EcR) :=
  ⟨fun z => curve2 z, curve2_contDiff.continuous.comp continuous_subtype_val⟩

theorem curve2_smoothDiskExtension :
    SmoothDiskExtension (E := EcR) curve2Disk curve2 :=
  ⟨fun _ => rfl, univ, isOpen_univ, subset_univ _, curve2_contDiff.contMDiff.contMDiffOn⟩

theorem curve2_rank_closedDisk :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EcR) curve2 z) :=
  fun _ hz => curve2_rank hz

theorem curve2_collar_closedDisk :
    ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → curve2Disk z = curve2Disk w →
      z = w := by
  refine ⟨7 / 8, by norm_num, fun z w hz hF => Subtype.ext ?_⟩
  exact curve2_collar (mem_closedBall_zero_iff.mp z.2) (mem_closedBall_zero_iff.mp w.2) hz hF

theorem curve2_exists_vertex_of_not_surjective (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      curve2 z = curve2 w →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] EcR from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EcR) curve2 z).coprod
          (-(show ℂ →L[ℝ] EcR from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EcR) curve2 w))) →
      ∃ v ∈ T.vertices, α v = z :=
  fun _ hz _ hw hzw hF hns => absurd (curve2_all_transverse hz hw hzw hF) hns

theorem curve2_isCollisionNodalHalfOpen :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      curve2 z = curve2 w → IsCollisionNodalHalfOpen (E := EcR) curve2 z w :=
  fun _ hz _ hw hzw hF => curve2_nodal hz hw hzw hF

theorem curve2_collision_nonempty :
    ∃ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z ∧
      curve2 w = curve2 z ∧ ‖z‖ = 1 / 2 := by
  have hz : (1 / 2 : ℂ) ∈ {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (‖z‖ = 1 / 2 ∨ ‖z‖ = 3 / 4)} := by
    refine ⟨?_, Or.inl ?_⟩
    · rw [mem_closedBall_zero_iff]
      simp
      norm_num
    · simp
  rw [← curve2_collision_set] at hz
  obtain ⟨hz1, w, hw, hwz, hF⟩ := hz
  exact ⟨_, hz1, w, hw, hwz, hF, by simp⟩

end DifferentialGeometry.Geometry
