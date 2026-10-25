import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundarySphere
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Compression
import DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseLinearTransport
import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceAtlas

set_option autoImplicit false

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology
universe u

theorem hasPLPieceAtlas_of_homeomorph {X : Type u} [TopologicalSpace X] (G : X ≃ₜ X)
    {τ : C(DifferentialGeometry.Topology.Torus, X)} (h : HasPLPieceAtlas ((G : C(X, X)).comp τ)) :
    HasPLPieceAtlas τ := by
  obtain ⟨A, hG, N, ⟨S⟩⟩ := h
  let := A
  have : HasGroupoid X (plGroupoid 3) := hG
  have hY : G ⁻¹' range ((G : C(X, X)).comp τ) = range τ := by
    ext x
    simp
  obtain ⟨S'⟩ := nonempty_plPieceIn_preimage_of_homeomorph G S
  rw [hY] at S'
  exact ⟨Handle.chartedSpaceOfHomeomorph G, hasGroupoid_chartedSpaceOfHomeomorph G, N, ⟨S'⟩⟩

theorem hasPLPieceAtlas_of_isPLHomeomorphInto {X : Type u} [TopologicalSpace X]
    (A : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (hA : letI := A; HasGroupoid X (plGroupoid 3))
    {W : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → X}
    (hf : letI := A; IsPLHomeomorphInto 3 f W) {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : IsPolyhedron Q) (hQW : Q ⊆ W) (τ : C(DifferentialGeometry.Topology.Torus, X)) (hτ : range τ = f '' Q) :
    HasPLPieceAtlas τ := by
  let := A
  have : HasGroupoid X (plGroupoid 3) := hA
  obtain ⟨T, -, -⟩ :=
    (isPLHomeomorphInto_mono_of_isPolyhedron hf hQ hQW).exists_pLPiece_of_isPolyhedron hQ
  rw [← hτ] at T
  exact ⟨A, hA, 3, ⟨T⟩⟩

end DifferentialGeometry.Topology
