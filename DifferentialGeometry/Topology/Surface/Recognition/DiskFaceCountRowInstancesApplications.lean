module

public import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceCountRowApplications
public import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceCountRowInstances

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

local instance factZeroLtOneApp : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

theorem sphere_band_two_disks {ι : Type*} [Fintype ι] (h : ι → Disk 2 → SphereTwo)
    (hh : ∀ i, Continuous (h i)) (hinj : ∀ i, Injective (h i))
    (hdisj : Pairwise (Disjoint on fun i => range (h i)))
    (hcover : (⋃ i, range (h i)) ∪ sphereBand = univ)
    (hAB : (⋃ i, range (h i)) ∩ sphereBand = ⋃ i, h i '' diskSphere 2)
    (hbd : ⋃ i, h i '' diskSphere 2 =
      Subtype.val '' (bandProj ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1))) :
    ∃ i j : ι, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
      range (h i) ∪ range (h j) ∪ sphereBand = univ :=
  sphere_two_disks (C := Icc (0 : ℝ) 1) (Homeomorph.refl SphereTwo) h hh hinj hdisj
    sphereBand isCompact_sphereBand bandProj continuous_bandProj
    bandProj_locallyTrivial hcover hAB hbd

theorem capParam_two_disks :
    ∃ i j : Fin 2, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
      range (capParam i) ∪ range (capParam j) ∪ sphereBand = univ :=
  sphere_band_two_disks capParam continuous_capParam injective_capParam
    capParam_disjoint capParam_cover capParam_inter_band capParam_boundary

end DifferentialGeometry.Topology.Surface
