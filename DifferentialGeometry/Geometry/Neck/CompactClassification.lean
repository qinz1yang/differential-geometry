module

public import DifferentialGeometry.Geometry.Neck.SpatialClosedNeckTube
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DoubleCylinderClosing
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleFactor

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
  (nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs)

universe u

theorem exists_spatial_neck_sphereTwoTimesCircle_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
          (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M),
          DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M →
          (∀ x : M, Nonempty (SpatialNeck g eps x)) →
          Nonempty (Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ((𝓡 2).prod (𝓡 1)) M
            DifferentialGeometry.Topology.SphereTwoTimesCircle ∞) := by
  obtain ⟨eta, heta, htubes⟩ := exists_spatial_neck_two_cylinders_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g o hall
  let p : M := Classical.choice inferInstance
  obtain ⟨initial⟩ := hall p
  obtain ⟨P, A, η, κ, hP, hA, hlower, hzero, hone, hmeet, hcover⟩ :=
    htubes eps heps M g p initial hall
  have hboundary : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)) := by
    rw [hmeet]
    rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    rcases ht with ht | ht
    · have : t = 0 := ht
      subst t
      exact Or.inl ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · have : t = 1 := ht
      subst t
      exact Or.inr ⟨(q, 1), ⟨mem_univ _, rfl⟩, rfl⟩
  exact nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs
      o A P η κ hA hP hzero hone hboundary (union_comm _ _ ▸ hcover)

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck


universe u

theorem exists_spatial_neck_standard_factor_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3,
        ∀ g : SmoothRiemannianMetric (𝓡 3) M.Carrier,
          (∀ x : M.Carrier, Nonempty (SpatialNeck g eps x)) → DifferentialGeometry.Topology.isStandardFactor M := by
  obtain ⟨eta, heta, hprod⟩ := exists_spatial_neck_sphereTwoTimesCircle_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M g hall
  let o : DifferentialGeometry.Topology.Manifold.SmoothOrientation (𝓡 3) M.Carrier :=
    DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation (𝓡 3) (by simpa using M.orientation)
  obtain ⟨D⟩ := hprod eps heps M.Carrier g o hall
  exact DifferentialGeometry.Topology.isStandardFactor_of_diffeomorph_sphereTwoTimesCircle M D

end DifferentialGeometry.Geometry.Neck
