import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceCountRowApplications
import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceCountRowInstances

set_option autoImplicit false

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

local instance factZeroLtOneApp_SCL : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

theorem sphere_band_two_disks_SCL {ι : Type*} [Fintype ι] (h : ι → Disk 2 → SphereTwo)
    (hh : ∀ i, Continuous (h i)) (hinj : ∀ i, Injective (h i))
    (hdisj : Pairwise (Disjoint on fun i => range (h i)))
    (hcover : (⋃ i, range (h i)) ∪ sphereBand_BIF = univ)
    (hAB : (⋃ i, range (h i)) ∩ sphereBand_BIF = ⋃ i, h i '' diskSphere 2)
    (hbd : ⋃ i, h i '' diskSphere 2 =
      Subtype.val '' (bandProj_SCL ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1))) :
    ∃ i j : ι, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
      range (h i) ∪ range (h j) ∪ sphereBand_BIF = univ :=
  fc40_sphere_two_disks_SRF (C := Icc (0 : ℝ) 1) (Homeomorph.refl SphereTwo) h hh hinj hdisj
    sphereBand_BIF isCompact_sphereBand_SCL bandProj_SCL continuous_bandProj_SCL
    bandProj_locallyTrivial_SCL hcover hAB hbd

theorem capParam_two_disks_SCL :
    ∃ i j : Fin 2, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
      range (capParam_BIF i) ∪ range (capParam_BIF j) ∪ sphereBand_BIF = univ :=
  sphere_band_two_disks_SCL capParam_BIF continuous_capParam_BIF injective_capParam_BIF
    capParam_disjoint_SCL capParam_cover_SCL capParam_inter_band_SCL capParam_boundary_SCL

end DifferentialGeometry.Topology.Surface
