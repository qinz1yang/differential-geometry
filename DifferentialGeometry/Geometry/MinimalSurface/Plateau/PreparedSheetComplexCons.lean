module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.FlatLensCollapse
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexLocalLine
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexNotion

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

theorem flatDisk_collaredPrepared :
    IsCollaredPreparedSheetComplex (E := Euclidean3) flatDisk (⇑flatCLM) triComplex
      radialGrid 3 bipyramid (⇑flatAffine) bipyramidRealization where
  faces_finite := flatDisk_prepared.faces_finite
  dim_le := flatDisk_prepared.dim_le
  alpha_bij := flatDisk_prepared.alpha_bij
  alpha_cont := flatDisk_prepared.alpha_cont
  alpha_bdry := fun hz => flatDisk_prepared.alpha_bdry hz
  alpha_lip := flatDisk_prepared.alpha_lip
  alpha_smooth := flatDisk_prepared.alpha_smooth
  alpha_rank := flatDisk_prepared.alpha_rank
  ext := flatDisk_prepared.ext
  rank := flatDisk_prepared.rank
  collar := flatDisk_prepared.collar
  A_finite := flatDisk_prepared.A_finite
  A_manifold := flatDisk_prepared.A_manifold
  h_cont := flatDisk_prepared.h_cont
  h_inj := flatDisk_prepared.h_inj
  face_map := flatDisk_prepared.face_map
  factor := flatDisk_prepared.factor
  bdry_frontier := flatDisk_prepared.bdry_frontier
  int_interior := flatDisk_prepared.int_interior
  collision_subcomplex := flatDisk_prepared.collision_subcomplex
  tangency_vertices := flatDisk_prepared.tangency_vertices
  nodal := fun _ _ _ _ hzw hF => absurd (flatCLM_injective hF) hzw
  local_product := flatDisk_localProduct
  ambient_collar := flatDisk_ambientCollar

theorem line2_exists_vertex_of_not_surjective (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      line2 z = line2 w →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] RealTriple from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, RealTriple) line2 z).coprod
          (-(show ℂ →L[ℝ] RealTriple from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, RealTriple) line2 w))) →
      ∃ v ∈ T.vertices, α v = z :=
  fun _ _ _ _ hzw hF hns => absurd (line2_all_transverse hzw hF) hns

theorem line2_isCollisionNodalHalfOpen :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      line2 z = line2 w → IsCollisionNodalHalfOpen (E := RealTriple) line2 z w :=
  fun _ hz _ _ hzw hF => line2_nodal hz hzw hF

theorem line2_collision_nonempty :
    ∃ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z ∧
      line2 w = line2 z ∧ Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, RealTriple) line2 z) := by
  have hz : (⟨0, 1 / 2⟩ : ℂ) ∈ {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
      (z.im = 1 / 2 ∨ z.im = -(1 / 2))} := by
    refine ⟨?_, Or.inl rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_apply]
    simp only
    rw [Real.sqrt_le_one]
    norm_num
  rw [← line2_collision_set] at hz
  obtain ⟨hz1, w, hw, hwz, hF⟩ := hz
  exact ⟨_, hz1, w, hw, hwz, hF, line2_rank _⟩

end DifferentialGeometry.Geometry
