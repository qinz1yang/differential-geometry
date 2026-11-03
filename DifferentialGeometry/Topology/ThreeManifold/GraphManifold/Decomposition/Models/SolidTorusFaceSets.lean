module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRows

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance faceSetsCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance faceSets_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

local instance faceSetsBallCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance faceSets_ball_isManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

def ballPoint : ClosedCell 3 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩

theorem ballPoint_boundary : ballPoint ∈ (𝓡∂ 3).boundary (ClosedCell 3) := by
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  simp [ballPoint]

theorem ballBoundary_preconnected : IsPreconnected ((𝓡∂ 3).boundary (ClosedCell 3)) := by
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  have himg : (Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ''
      {x : ClosedCell 3 | ‖x.val‖ = 1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
      exact hx
    · intro hy
      have hy' : ‖y‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hy
      exact ⟨⟨y, hy'.le⟩, hy', rfl⟩
  have hs := isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)) 0 1
  rw [← himg] at hs
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image).1 hs

def ballFace : ModelBoundaryFace capPiece :=
  ⟨(𝓡∂ 3).boundary (ClosedCell 3), ballPoint, ballPoint_boundary,
    (ballBoundary_preconnected.connectedComponentIn ballPoint_boundary).symm⟩

theorem ballFace_unique (F : ModelBoundaryFace capPiece) : F = ballFace := by
  obtain ⟨K, x, hx, hK⟩ := F
  exact Subtype.ext (hK.trans
    (ballBoundary_preconnected.connectedComponentIn hx))

theorem ballFace_image :
    capPiece.map '' ballFace.1 = {p | sphereSecondRe p = 4 / 5} := by
  ext p
  have h1 : p ∈ pieceBoundary capPiece ↔ ratioBall p = 0 := by
    rw [pieceBoundary_capPiece]
    exact Iff.rfl
  rw [ratioBall_eq_zero_iff] at h1
  exact h1

theorem cuspFace_image :
    RadialBand.cuspPiece.map '' (RadialBand.radialCuspCores.internalModelFace 0).1 =
      {p | RadialBand.height p = -(1 / 4 : ℝ)} := by
  change RadialBand.cuspToCarrier '' range (RadialBand.cuspEnd true) = _
  rw [← range_comp]
  change range (fun t => RadialBand.cuspPiece.map (RadialBand.cuspEnd true t)) = _
  rw [RadialBand.cuspEnd_map_range true]
  rfl

def ball0 : Fin ballZeroDomainsL.count := ⟨0, Nat.one_pos⟩

local instance ballCountSubsingleton : Subsingleton (Fin ballZeroDomainsL.count) :=
  inferInstanceAs (Subsingleton (Fin 1))

def ballNb : NeighbourFace ballZeroDomainsL RadialBand.radialCuspCores :=
  .inl ⟨ball0, ballFace⟩

def cuspNb : NeighbourFace ballZeroDomainsL RadialBand.radialCuspCores :=
  .inr ⟨0, ⟨RadialBand.radialCuspCores.internalModelFace 0, rfl⟩⟩

theorem neighbour_cases (F : NeighbourFace ballZeroDomainsL RadialBand.radialCuspCores) :
    F = ballNb ∨ F = cuspNb := by
  cases F with
  | inl F =>
    obtain ⟨i, face⟩ := F
    have hi : i = ball0 := Subsingleton.elim _ _
    subst hi
    left
    rw [ballFace_unique face]
    rfl
  | inr F =>
    obtain ⟨b, face, hface⟩ := F
    have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
    subst hb
    subst hface
    right
    rfl

theorem neighbourSet_ball : neighbourSet ballNb = {p | sphereSecondRe p = 4 / 5} :=
  ballFace_image

theorem neighbourSet_cusp :
    neighbourSet cuspNb = {p | RadialBand.height p = -(1 / 4 : ℝ)} :=
  cuspFace_image

theorem end_false (e : slimPieces.End) : False := e.1.1.elim0

def ballRes : slimPieces.ResidualFace :=
  .inl ⟨ballNb, fun e => (end_false e).elim⟩

def cuspRes : slimPieces.ResidualFace :=
  .inl ⟨cuspNb, fun e => (end_false e).elim⟩

theorem res_cases (F : slimPieces.ResidualFace) : F = ballRes ∨ F = cuspRes := by
  cases F with
  | inl F =>
    obtain ⟨G, hG⟩ := F
    rcases neighbour_cases G with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | inr e => exact (end_false e.1).elim

theorem ballRes_ne_cuspRes : ballRes ≠ cuspRes := by
  intro h
  exact Sum.inl_ne_inr (Subtype.ext_iff.mp (Sum.inl.inj h))

theorem residualSet_ball : slimPieces.residualSet ballRes = {p | sphereSecondRe p = 4 / 5} :=
  neighbourSet_ball

theorem residualSet_cusp : slimPieces.residualSet cuspRes =
    {p | RadialBand.height p = -(1 / 4 : ℝ)} :=
  neighbourSet_cusp

theorem slimPieces_boundary_eq : slimPieces.residualBoundary =
    {p | sphereSecondRe p = 4 / 5} ∪ {p | RadialBand.height p = -(1 / 4 : ℝ)} := by
  unfold SlimPieces.residualBoundary
  ext p
  constructor
  · intro hp
    obtain ⟨F, hF⟩ := mem_iUnion.1 hp
    rcases res_cases F with h | h
    · rw [h, residualSet_ball] at hF
      exact Or.inl hF
    · rw [h, residualSet_cusp] at hF
      exact Or.inr hF
  · rintro (hp | hp)
    · exact mem_iUnion.2 ⟨ballRes, by rw [residualSet_ball]; exact hp⟩
    · exact mem_iUnion.2 ⟨cuspRes, by rw [residualSet_cusp]; exact hp⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
