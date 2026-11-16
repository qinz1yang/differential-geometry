module

public import DifferentialGeometry.Geometry.Collapse.ZeroLinkOneCore
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreClosedCell

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem range_cycleBallPiece_true :
    range (cycleBallPiece true).map = cycleBallAmbient true '' closedBall (0 : E3) 1 := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, by simpa using x.property, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, by simpa using hy⟩, rfl⟩

theorem pointSoulCoreSublevel_sphereOuter :
    PointSoulCoreSublevel (M := sphereW.Carrier) E3 (range (cycleBallPiece true).map) := by
  have hd : Module.finrank ℝ ((Fin 0 → ℝ) × E3) = 2 + 1 := by simp
  have h0 : Module.finrank ℝ (Fin 0 → ℝ) = 0 := by simp
  let b₀ : Fin 0 → ℝ := 0
  let D : Diffeomorph (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, E3)) I3
      (TotalSpace E3 (Trivial (Fin 0 → ℝ) E3)) E3 ∞ :=
    VectorBundle.trivialPointDiffeomorph (IB := 𝓘(ℝ, Fin 0 → ℝ)) (B := Fin 0 → ℝ) (E := E3) b₀
  refine ⟨E3, inferInstance, inferInstance, inferInstance, Trivial (Fin 0 → ℝ) E3,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, D, hd, 1, one_pos, (cycleBallAmbient true).symm, ?_, ?_, ?_⟩
  · rw [range_cycleBallPiece_true]
    rintro _ ⟨y, -, rfl⟩
    exact (cycleBallAmbient true).map_source (by rw [cycleBallAmbient_source]; exact mem_univ _)
  · have hl : ∀ x : E3, (cycleBallAmbient true).symm (cycleBallAmbient true x) = x := fun x =>
      (cycleBallAmbient true).left_inv (by rw [cycleBallAmbient_source]; exact mem_univ x)
    rw [range_cycleBallPiece_true, image_image]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ‖((D.symm ((cycleBallAmbient true).symm (cycleBallAmbient true x))).snd)‖ ≤ 1
      rw [hl x]
      exact mem_closedBall_zero_iff.mp hx
    · intro hy
      refine ⟨y, mem_closedBall_zero_iff.mpr hy, ?_⟩
      exact hl y
  · exact VectorBundle.exists_closedCell_diffeomorph_discCore_of_subsingleton (m := 2) hd h0 D 1
      one_pos

theorem nonempty_selectedSmoothCore_sphereOuter :
    Nonempty (SelectedSmoothCore.{0, 0} (range (cycleBallPiece true).map)) :=
  nonempty_selectedSmoothCore_of_pointSoulCoreSublevel (Nc := E3) pointSoulCoreSublevel_sphereOuter

def sphereOuterSelectedCore : SelectedSmoothCore.{0, 0} (range (cycleBallPiece true).map) :=
  Classical.choice nonempty_selectedSmoothCore_sphereOuter

theorem sphereOuterSelectedCore_zeroLink :
    ZeroLink sphereId.toEquiv
      (oneCoreZero (W := sphereW) sphereOuterSelectedCore sphereId
        (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
        (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
        (sphereZeroPiece_range 1).symm sphereOuter_frontier74)
      (fun _ : Unit => range (cycleBallPiece true).map)
      (fun _ => interior (range (cycleBallPiece true).map))
      (fun _ => range (cycleBallPiece true).map) (fun _ => sphereZeroRatio 1) :=
  zeroLink_oneCore (W := sphereW) sphereOuterSelectedCore sphereId
    (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
    (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
    (sphereZeroPiece_range 1).symm sphereOuter_frontier74

end DifferentialGeometry.Geometry.Collapse
