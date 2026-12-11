module

public import DifferentialGeometry.Topology.Manifold.InteriorCoordinates
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.Manifold

private def torusLinear :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofFinrankEq _ _ (by simp))

private def signedCollarLinear :
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofFinrankEq _ _ (by simp))

theorem exists_signedCollarCoordinates (p : Torus × ℝ) :
    ∃ d : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ)
      (EuclideanSpace ℝ (Fin 3)) ∞, p ∈ d.source := by
  let a := PartialDiffeomorph.extendedChart (I := signedCollarModel) p
  let b : PartialDiffeomorph (modelWithCornersSelf ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)) (𝓡 3)
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)
      (EuclideanSpace ℝ (Fin 3)) ∞ :=
    { toPartialEquiv := signedCollarLinear.toDiffeomorph.toEquiv.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := signedCollarLinear.toDiffeomorph.contMDiff.contMDiffOn
      contMDiffOn_invFun := signedCollarLinear.toDiffeomorph.symm.contMDiff.contMDiffOn }
  let d := a.trans b
  exact ⟨d, mem_extChartAt_source p, mem_univ _⟩

theorem exists_torusCoordinates (t : Torus) :
    ∃ d : PartialDiffeomorph torusModel (𝓡 2) Torus (EuclideanSpace ℝ (Fin 2)) ∞,
      t ∈ d.source := by
  let a := PartialDiffeomorph.extendedChart (I := torusModel) t
  let b : PartialDiffeomorph (modelWithCornersSelf ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) (𝓡 2)
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 2)) ∞ :=
    { toPartialEquiv := torusLinear.toDiffeomorph.toEquiv.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := torusLinear.toDiffeomorph.contMDiff.contMDiffOn
      contMDiffOn_invFun := torusLinear.toDiffeomorph.symm.contMDiff.contMDiffOn }
  let d := a.trans b
  exact ⟨d, mem_extChartAt_source t, mem_univ _⟩

theorem exists_carrierInteriorCoordinates (C : CompactCarrier.{u}) {x : C.Carrier}
    (hx : x ∈ C.interior) :
    ∃ d : PartialDiffeomorph C.model (𝓡 3) C.Carrier (EuclideanSpace ℝ (Fin 3)) ∞,
      x ∈ d.source := by
  obtain ⟨d, hd, hsource, hforward, hbackward⟩ := exists_interior_coordinates hx
  exact ⟨d, hd⟩

end DifferentialGeometry.Topology.Manifold
