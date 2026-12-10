module

public import DifferentialGeometry.Geometry.Neck.AxialReflection
public import DifferentialGeometry.Geometry.Neck.Spatial

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}

def SpatialNeck.axialReflection (nk : SpatialNeck g eps p) : SpatialNeck g eps p := by
  have hU : ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹,
      Geometry.Neck.cylinderAxialReflection y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro y hy
    simp only [Geometry.Neck.cylinderAxialReflection_apply, mem_prod, mem_univ, true_and, mem_Ioo]
    exact ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩
  refine {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := nk.Q_pos
    cylinder := nk.cylinder
    map := Geometry.Neck.cylinderAxialReflection.trans nk.map
    center := nk.center
    center_eq := ?_
    domain := fun y hy => ⟨mem_univ _, nk.domain (hU y hy)⟩
    comparison := ?_ }
  · change nk.map (Geometry.Neck.cylinderAxialReflection (nk.center, 0)) = p
    simpa only [Geometry.Neck.cylinderAxialReflection_apply, neg_zero] using nk.center_eq
  · apply Geometry.Neck.axialReflectionMetricComparison
      (fun s hs y v w => ?_) hU
      (fun y hy => nk.map.mdifferentiableAt (by simp) (nk.domain (hU y hy))) nk.comparison
    rw [Geometry.Neck.cylinderAxialReflection_mfderiv, Geometry.Neck.cylinderAxialReflection_mfderiv]
    exact Geometry.Neck.CylinderReference.inner_axialReflection nk.cylinder le_rfl y v w

@[simp] theorem SpatialNeck.axialReflection_apply
    (nk : SpatialNeck g eps p) (q : Sphere 2) (t : ℝ) :
    (SpatialNeck.axialReflection nk).map (q, t) = nk.map (q, -t) := rfl

theorem SpatialNeck.axialReflection_map_ne (nk : SpatialNeck g eps p) :
    nk.axialReflection.map ≠ nk.map := by
  have h1 : (1 : ℝ) < eps⁻¹ := by
    have h : (1 / 11 : ℝ)⁻¹ < eps⁻¹ :=
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 11) nk.eps_pos).2 nk.eps_small
    norm_num at h
    linarith
  have hpos : (nk.center, (1 : ℝ)) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, by linarith, h1⟩
  have hneg : (nk.center, (-1 : ℝ)) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, by linarith, by linarith⟩
  exact cylinderAxialReflection_trans_ne hpos hneg

end DifferentialGeometry.Geometry.Neck
