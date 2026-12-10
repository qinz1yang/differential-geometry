module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusLocalFaceCases

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRims

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance rimsCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance rims_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem norm_sq_coords (c : SolidTorusRows.rows.circle.Base) :
    ‖vOf c‖ ^ 2 = vOf c 0 * vOf c 0 + vOf c 1 * vOf c 1 := by
  rw [← real_inner_self_eq_norm_sq, DifferentialGeometry.Geometry.Metric.Rank.inner_fin_two]

theorem cusp_ball (c : SolidTorusRows.rows.circle.Base) (hA : phiCusp c = 0)
    (hB : phiBall c ≤ 0) : phiBall c < 0 := by
  refine lt_of_le_of_ne hB fun h => ?_
  have hn := norm_sq_coords c
  have h0 : reL (vOf c) = 4 / 5 := by
    simp only [phiBall, gBall] at h
    linarith
  rw [reL_apply] at h0
  simp only [phiCusp, gCusp] at hA
  nlinarith [sq_nonneg (vOf c 1)]

theorem local_faces : ∀ c ∈ frontier SolidTorusRows.rows.circle.cbase,
    ∃ U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base, c ∈ U ∧
      ∃ (L : Finset Lab) (φ : Lab → SolidTorusRows.rows.circle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧
              SolidTorusRows.rows.circle.fibre c' ⊆ circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        SolidTorusRows.rows.circle.cbase ∩ (U : Set SolidTorusRows.rows.circle.Base) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  intro c hc
  obtain ⟨hcm, hact⟩ := frontier_active c hc
  obtain ⟨h1, h2, h3⟩ := mem_cbase_L.1 hcm
  have h1' : phiCusp c ≤ 0 := h1
  have h2' : phiVert c ≤ 0 := h2
  have h3' : phiBall c ≤ 0 := h3
  have hn := norm_q_sq c
  by_cases hA : phiCusp c = 0
  · have hV : phiVert c < 0 := by
      simp only [phiVert, gVert]
      simp only [phiCusp, gCusp] at hA
      linarith
    have hB : phiBall c < 0 := cusp_ball c hA h3'
    refine localFaces_single c labCusp (negOpen labVert labBall) ⟨hV, hB⟩
      hA (mfderiv_phiCusp_ne c) ?_
    intro c' hU
    rw [mem_cbase_L]
    constructor
    · rintro ⟨x, -, -⟩
      exact x
    · intro hx
      exact ⟨hx, hU.1.le, hU.2.le⟩
  · by_cases hV : phiVert c = 0
    · by_cases hB : phiBall c = 0
      · obtain ⟨U, hcU, L, φ, -, rest⟩ :=
          localFaces_corner c hV hB (lt_of_le_of_ne h1' hA)
        exact ⟨U, hcU, L, φ, rest⟩
      · refine localFaces_single c labVert (negOpen labCusp labBall)
          ⟨lt_of_le_of_ne h1' hA, lt_of_le_of_ne h3' hB⟩ hV (mfderiv_phiVert_ne c) ?_
        intro c' hU
        rw [mem_cbase_L]
        constructor
        · rintro ⟨-, x, -⟩
          exact x
        · intro hx
          exact ⟨hU.1.le, hx, hU.2.le⟩
    · have hB : phiBall c = 0 := by
        rcases hact with h | h | h
        · exact absurd h hA
        · exact absurd h hV
        · exact h
      refine localFaces_single c labBall (negOpen labCusp labVert)
        ⟨lt_of_le_of_ne h1' hA, lt_of_le_of_ne h2' hV⟩ hB (mfderiv_phiBall_ne c) ?_
      intro c' hU
      rw [mem_cbase_L]
      constructor
      · rintro ⟨-, -, x⟩
        exact x
      · intro hx
        exact ⟨hU.1.le, hU.2.le, hx⟩

def rims : JunctionRimFacts (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) SolidTorusRows.rows where
  rimBase := rimBase
  rimBase_smooth := rimBase_smooth
  rim_fibre c _ := rim_fibre c
  edge_region := edge_region
  local_faces := local_faces

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRims
