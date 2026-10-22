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
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexCurve2FIX2
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

set_option autoImplicit false
noncomputable section

open Set Filter Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

def curve2Disk_FIX2 : C(closedDisk, EcR_FIX2) :=
  ⟨fun z => curve2_FIX2 z, curve2_contDiff_FIX2.continuous.comp continuous_subtype_val⟩

theorem curve2_ext_consumer_FIX2 :
    SmoothDiskExtension (E := EcR_FIX2) curve2Disk_FIX2 curve2_FIX2 :=
  ⟨fun _ => rfl, univ, isOpen_univ, subset_univ _, curve2_contDiff_FIX2.contMDiff.contMDiffOn⟩

theorem curve2_rank_consumer_FIX2 :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EcR_FIX2) curve2_FIX2 z) :=
  fun _ hz => curve2_rank_FIX2 hz

theorem curve2_collar_consumer_FIX2 :
    ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → curve2Disk_FIX2 z = curve2Disk_FIX2 w →
      z = w := by
  refine ⟨7 / 8, by norm_num, fun z w hz hF => Subtype.ext ?_⟩
  exact curve2_collar_FIX2 (mem_closedBall_zero_iff.mp z.2) (mem_closedBall_zero_iff.mp w.2) hz hF

theorem curve2_tangency_consumer_FIX2 (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      curve2_FIX2 z = curve2_FIX2 w →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] EcR_FIX2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EcR_FIX2) curve2_FIX2 z).coprod
          (-(show ℂ →L[ℝ] EcR_FIX2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EcR_FIX2) curve2_FIX2 w))) →
      ∃ v ∈ T.vertices, α v = z :=
  fun _ hz _ hw hzw hF hns => absurd (curve2_all_transverse_FIX2 hz hw hzw hF) hns

theorem curve2_nodal_consumer_FIX2 :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      curve2_FIX2 z = curve2_FIX2 w → IsCollisionNodal_FIX2 (E := EcR_FIX2) curve2_FIX2 z w :=
  fun _ hz _ hw hzw hF => curve2_nodal_FIX2 hz hw hzw hF

theorem curve2_collision_nonempty_FIX2 :
    ∃ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z ∧
      curve2_FIX2 w = curve2_FIX2 z ∧ ‖z‖ = 1 / 2 := by
  have hz : (1 / 2 : ℂ) ∈ {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (‖z‖ = 1 / 2 ∨ ‖z‖ = 3 / 4)} := by
    refine ⟨?_, Or.inl ?_⟩
    · rw [mem_closedBall_zero_iff]
      simp
      norm_num
    · simp
  rw [← curve2_collision_set_FIX2] at hz
  obtain ⟨hz1, w, hw, hwz, hF⟩ := hz
  exact ⟨_, hz1, w, hw, hwz, hF, by simp⟩

end DifferentialGeometry.Geometry
