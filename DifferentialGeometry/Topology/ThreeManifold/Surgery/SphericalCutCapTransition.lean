module

public import DifferentialGeometry.Topology.ThreeManifold.SphericalCapping
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.ClosedBall
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Topology.Handle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

private abbrev SphericalCutCapTransition.E3 := EuclideanSpace ℝ (Fin 3)

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

@[reducible] def threeBallChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall :=
  chartedSpaceOfHomeomorph SphericalCapping.ballHomeomorph

attribute [local instance] threeBallChartedSpace

theorem threeBall_isManifold : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall :=
  isManifoldOfHomeomorph (𝓡∂ 3) SphericalCapping.ballHomeomorph

attribute [local instance] threeBall_isManifold

def threeBallDiffeomorph :
    DifferentialGeometry.Topology.ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Topology.Manifold.ThreeBall where
  toEquiv := SphericalCapping.ballHomeomorph.symm.toEquiv
  contMDiff_toFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph SphericalCapping.ballHomeomorph (𝓡∂ 3) ∞
  contMDiff_invFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph SphericalCapping.ballHomeomorph (𝓡∂ 3) ∞

theorem threeBallDiffeomorph_apply_val (x : DifferentialGeometry.Topology.ClosedCell 3) :
    (threeBallDiffeomorph x).1 = x.1 := rfl

theorem threeBallDiffeomorph_symm_apply_val (x : Topology.Manifold.ThreeBall) :
    (threeBallDiffeomorph.symm x).1 = x.1 := rfl

theorem isSmoothEmbedding_threeBall_inclusion :
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Subtype.val : Topology.Manifold.ThreeBall → ThreeSpace) := by
  have h := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
    (I := 𝓡∂ 3) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (M := DifferentialGeometry.Topology.ClosedCell 3) (N := ThreeSpace) (P := Topology.Manifold.ThreeBall)
    (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 → ThreeSpace)
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 2)
    threeBallDiffeomorph.symm
  convert h using 1
  funext x
  rfl

theorem range_sphereToThreeBall :
    Set.range Topology.Manifold.sphereToThreeBall = {x : Topology.Manifold.ThreeBall | ‖x.1‖ = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change ‖(y : SphericalCutCapTransition.E3)‖ = 1
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using y.2
  · intro hx
    change ‖(x : SphericalCutCapTransition.E3)‖ = 1 at hx
    exact ⟨⟨x.1, by simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hx⟩,
      Subtype.ext rfl⟩

theorem threeBall_boundary_eq_sphere :
    (𝓡∂ 3).boundary Topology.Manifold.ThreeBall = Set.range Topology.Manifold.sphereToThreeBall := by
  rw [range_sphereToThreeBall, ← threeBallDiffeomorph.image_boundary (by simp),
    DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ‖(threeBallDiffeomorph y).1‖ = 1
    rw [threeBallDiffeomorph_apply_val]
    exact hy
  · intro hx
    change ‖(x : SphericalCutCapTransition.E3)‖ = 1 at hx
    exact ⟨⟨x.1, by rw [hx]⟩, hx, Subtype.ext rfl⟩

variable {M Q : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}

theorem sphericalCutCap_capmap_eq (E : DifferentialGeometry.Topology.SphericalCutCapTransition M Q)
    (b : E.tubes.Boundary) :
    ⇑((E.capping.toTopological).cap b) =
      ⇑(E.capping.cap b) ∘ ⇑(threeBallDiffeomorph.symm :
        Topology.Manifold.ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯
          DifferentialGeometry.Topology.ClosedCell 3) := rfl

theorem sphericalCutCap_subtype_eq (x : Topology.Manifold.ThreeBall) :
    (Subtype.val : Topology.Manifold.ThreeBall → ThreeSpace) x =
      (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 → ThreeSpace)
        (threeBallDiffeomorph.symm x) :=
  threeBallDiffeomorph_symm_apply_val x

theorem sphericalCutCap_cap_smooth
    (E : DifferentialGeometry.Topology.SphericalCutCapTransition M Q)
    (b : E.tubes.Boundary) :
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (⇑((E.capping.toTopological).cap b)) := by
  have h := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
    (I := 𝓡∂ 3) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (M := DifferentialGeometry.Topology.ClosedCell 3) (N := E.capped.Carrier) (P := Topology.Manifold.ThreeBall)
    (E.capping.cap b) (E.capping.cap_embedding b) threeBallDiffeomorph.symm
  rw [sphericalCutCap_capmap_eq E b]
  exact h

end DifferentialGeometry.Topology.ThreeManifold.Surgery
