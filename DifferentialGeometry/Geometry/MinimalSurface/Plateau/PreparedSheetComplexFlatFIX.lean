import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexBipyramidFIX
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexFIX
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.NormalizedUniquenessR5
import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation

set_option autoImplicit false
noncomputable section

open Set Filter Metric Bundle Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology ContDiff NNReal Manifold

namespace DifferentialGeometry.Geometry

theorem flatDisk_prepared :
    IsPreparedSheetComplex (E := Euclidean3) flatDisk (⇑flatCLM) triComplex
      radialGrid 3 bipyramid (⇑flatAffine) bipyramidRealization where
  faces_finite := triComplex_faces_finite
  dim_le := triComplex_dim_le
  alpha_bij := radialGrid_bijOn
  alpha_cont := radialGrid_continuous.continuousOn
  alpha_bdry := radialGrid_bdry
  alpha_lip := radialGrid_lip
  alpha_smooth := radialGrid_smooth
  alpha_rank := radialGrid_rank
  ext := ⟨fun _ => rfl, univ, isOpen_univ, subset_univ _,
    flatCLM.contDiff.contMDiff.contMDiffOn⟩
  rank := fun z _ => by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact flatCLM_injective
  collar := ⟨0, by norm_num, fun z w _ hzw => Subtype.ext (flatCLM_injective hzw)⟩
  A_finite := bipyramid_faces_finite
  A_manifold := bipyramid_manifold
  h_cont := continuous_realization.continuousOn
  h_inj := realization_injOn
  face_map := fun s hs => ⟨
    Or.inl ((mem_coneComplex_faces_iff _).mpr (Or.inl ((mem_simplicialImage_faces_iff _ _ _ _).mpr
      ⟨s, hs, rfl⟩))),
    Finset.card_image_of_injective _ flatCLM_injective⟩
  factor := by
    intro z hz
    rw [simplicialMap_eqOn_affine _ _ hz]
    change bipyramidRealization (flatCLM z) = _
    rw [bipyramidRealization, flat, pz_flat, zero_smul, add_zero]
  bdry_frontier := fun θ => by
    rw [realization_image]
    exact flat_mem_frontier (DifferentialGeometry.Geometry.diskBoundary_norm_coe θ)
  int_interior := fun z hz => by
    rw [realization_image]
    exact flat_mem_interior hz
  collision_subcomplex := ⟨∅, empty_subset _, by
    ext z
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, image_empty,
      false_iff, not_and, not_exists, mem_ofPred_eq]
    exact fun _ w _ hwz hF => hwz (flatCLM_injective hF)⟩
  tangency_vertices := fun _ _ _ _ hzw hF => absurd (flatCLM_injective hF) hzw
  nodal := fun _ _ _ _ hzw hF => absurd (flatCLM_injective hF) hzw

instance finite_triComplex_faces : Finite triComplex.faces :=
  triComplex_faces_finite.to_subtype

theorem flatDisk_nbhd_data :
    (∃ (N' : ℕ) (Ab : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
      (hb : EuclideanSpace ℝ (Fin N') → Euclidean3), Ab.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 Ab ∧ ContinuousOn hb Ab.space ∧ InjOn hb Ab.space ∧
      hb '' Ab.space = bipyramidRealization '' bipyramid.space) ∧
    (∀ θ, flatDisk (diskBoundary θ) ∈
      frontier (bipyramidRealization '' bipyramid.space)) ∧
    (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
      flatDisk z ∈ interior (bipyramidRealization '' bipyramid.space)) :=
  flatDisk_prepared.nbhd_data

theorem flatDisk_complexity_zero :
    (vertexCollisionPairs triComplex
      (diskExtension flatDisk ∘ radialGrid)).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun s hs => ?_)
  obtain ⟨hsub, -, hninj⟩ := (mem_vertexCollisionPairs _ _ s).mp hs
  refine hninj fun x hx y hy hxy => ?_
  have hxT : x ∈ {z : ℂ | triGauge z ≤ 1} :=
    triComplex_space ▸ triComplex.vertices_subset_space (hsub hx)
  have hyT : y ∈ {z : ℂ | triGauge z ≤ 1} :=
    triComplex_space ▸ triComplex.vertices_subset_space (hsub hy)
  have hx1 : ‖radialGrid x‖ ≤ 1 := by
    rw [norm_radialGrid]
    exact hxT
  have hy1 : ‖radialGrid y‖ ≤ 1 := by
    rw [norm_radialGrid]
    exact hyT
  have h := hxy
  simp only [Function.comp_apply] at h
  rw [diskExtension_flat hx1, diskExtension_flat hy1] at h
  exact radialGrid_injective (flatCLM_injective h)

end DifferentialGeometry.Geometry
