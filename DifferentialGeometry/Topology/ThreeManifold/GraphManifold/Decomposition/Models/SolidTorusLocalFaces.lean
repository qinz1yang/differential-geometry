module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCornerPoints
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRims

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusLocalFaces

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance carrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance carrierSmooth : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

local instance localFacesDecEqLab : DecidableEq Lab := Classical.decEq _

theorem eq_of_phi_zero {c : SolidTorusRows.rows.circle.Base} {f : Lab}
    (h : ∀ g : Lab, g ≠ f → phiL g c < 0) :
    ∀ g : Lab, phiL g c = 0 → g = f := by
  intro g hg
  by_contra hne
  exact (h g hne).ne hg

theorem exists_localFaces_single_of_phiL_eq_zero_and_mfderiv_ne_zero (c : SolidTorusRows.rows.circle.Base) (f : Lab)
    (U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base) (hcU : c ∈ U) (hz : phiL f c = 0)
    (hreg : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (phiL f) c ≠ 0)
    (hcb : ∀ c' ∈ U, (c' ∈ SolidTorusRows.rows.circle.cbase ↔ phiL f c' ≤ 0))
    (hother : ∀ g : Lab, g ≠ f → phiL g c < 0) :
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
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} ∧
        (∀ g : Lab, SolidTorusRows.rows.circle.fibre c ⊆
          circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge g → g ∈ L) := by
  refine ⟨U, hcU, {f}, phiL, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro g hg
    have hgf : g = f := Finset.mem_singleton.mp hg
    subst hgf
    refine ⟨(contMDiff_phiL g).contMDiffOn, hz, ?_⟩
    ext c'
    constructor
    · rintro ⟨hU, hcb', h0⟩
      exact ⟨hU, hcb', (fibre_subset_circleFaceSet_iff_phiL_eq_zero hcb').2 h0⟩
    · rintro ⟨hU, hcb', hs⟩
      exact ⟨hU, hcb', (fibre_subset_circleFaceSet_iff_phiL_eq_zero hcb').1 hs⟩
  · intro v
    obtain ⟨w, hw⟩ := Manifold.MFDeriv.surjective_of_ne_zero hreg (v ⟨f, Finset.mem_singleton_self f⟩)
    refine ⟨w, funext fun k => ?_⟩
    have hk : k = ⟨f, Finset.mem_singleton_self f⟩ := Subtype.ext (Finset.mem_singleton.mp k.2)
    rw [hk]
    exact hw
  · ext c'
    constructor
    · rintro ⟨hc', hU⟩
      refine ⟨hU, fun g hg => ?_⟩
      rw [Finset.mem_singleton.mp hg]
      exact (hcb c' hU).1 hc'
    · rintro ⟨hU, hle⟩
      exact ⟨(hcb c' hU).2 (hle f (Finset.mem_singleton_self f)), hU⟩
  · intro g hg
    have hcm : c ∈ SolidTorusRows.rows.circle.cbase := (hcb c hcU).2 hz.le
    exact Finset.mem_singleton.2 (eq_of_phi_zero hother g ((fibre_subset_circleFaceSet_iff_phiL_eq_zero hcm).1 hg))

theorem exists_localFaces_corner_of_phiVert_phiBall_eq_zero_and_phiCusp_lt_zero (c : SolidTorusRows.rows.circle.Base) (hV : phiVert c = 0)
    (hB : phiBall c = 0) (hA : phiCusp c < 0) :
    ∃ U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base, c ∈ U ∧
      ∃ (L : Finset Lab) (φ : Lab → SolidTorusRows.rows.circle.Base → ℝ),
        L = {labVert, labBall} ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧
              SolidTorusRows.rows.circle.fibre c' ⊆ circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        SolidTorusRows.rows.circle.cbase ∩ (U : Set SolidTorusRows.rows.circle.Base) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} ∧
        (∀ g : Lab, SolidTorusRows.rows.circle.fibre c ⊆
          circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge g → g ∈ L) := by
  obtain ⟨U, hcU, L, φ, hL, h1, h2, h3, h4, h5⟩ := localFaces_corner c hV hB hA
  refine ⟨U, hcU, L, φ, hL, h1, h2, h3, h4, h5, fun g hg => ?_⟩
  have hcm : c ∈ SolidTorusRows.rows.circle.cbase := mem_cbase_L.2 ⟨hA.le, hV.le, hB.le⟩
  have hz : phiL g c = 0 := (fibre_subset_circleFaceSet_iff_phiL_eq_zero hcm).1 hg
  rw [hL]
  rcases lab_cases g with rfl | rfl | rfl
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · exact absurd hz hA.ne
  · exact Finset.mem_insert_self _ _

theorem exists_localFaces_of_mem_frontier : ∀ c ∈ frontier SolidTorusRows.rows.circle.cbase,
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
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} ∧
        (∀ g : Lab, SolidTorusRows.rows.circle.fibre c ⊆
          circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge g → g ∈ L) := by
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
    have hB : phiBall c < 0 := SolidTorusRims.cusp_ball c hA h3'
    refine exists_localFaces_single_of_phiL_eq_zero_and_mfderiv_ne_zero c labCusp (negOpen labVert labBall)
      ⟨hV, hB⟩ hA (mfderiv_phiCusp_ne c) ?_ ?_
    · intro c' hU
      rw [mem_cbase_L]
      constructor
      · rintro ⟨x, -, -⟩
        exact x
      · intro hx
        exact ⟨hx, hU.1.le, hU.2.le⟩
    · intro g hg
      rcases lab_cases g with rfl | rfl | rfl
      · exact hB
      · exact absurd rfl hg
      · exact hV
  · by_cases hV : phiVert c = 0
    · by_cases hB : phiBall c = 0
      · obtain ⟨U, hcU, L, φ, -, rest⟩ :=
          exists_localFaces_corner_of_phiVert_phiBall_eq_zero_and_phiCusp_lt_zero c hV hB (lt_of_le_of_ne h1' hA)
        exact ⟨U, hcU, L, φ, rest⟩
      · have hA' : phiCusp c < 0 := lt_of_le_of_ne h1' hA
        have hB' : phiBall c < 0 := lt_of_le_of_ne h3' hB
        refine exists_localFaces_single_of_phiL_eq_zero_and_mfderiv_ne_zero c labVert (negOpen labCusp labBall)
          ⟨hA', hB'⟩ hV (mfderiv_phiVert_ne c) ?_ ?_
        · intro c' hU
          rw [mem_cbase_L]
          constructor
          · rintro ⟨-, x, -⟩
            exact x
          · intro hx
            exact ⟨hU.1.le, hx, hU.2.le⟩
        · intro g hg
          rcases lab_cases g with rfl | rfl | rfl
          · exact hB'
          · exact hA'
          · exact absurd rfl hg
    · have hB : phiBall c = 0 := by
        rcases hact with h | h | h
        · exact absurd h hA
        · exact absurd h hV
        · exact h
      have hA' : phiCusp c < 0 := lt_of_le_of_ne h1' hA
      have hV' : phiVert c < 0 := lt_of_le_of_ne h2' hV
      refine exists_localFaces_single_of_phiL_eq_zero_and_mfderiv_ne_zero c labBall (negOpen labCusp labVert)
        ⟨hA', hV'⟩ hB (mfderiv_phiBall_ne c) ?_ ?_
      · intro c' hU
        rw [mem_cbase_L]
        constructor
        · rintro ⟨-, -, x⟩
          exact x
        · intro hx
          exact ⟨hU.1.le, hU.2.le, hx⟩
      · intro g hg
        rcases lab_cases g with rfl | rfl | rfl
        · exact absurd rfl hg
        · exact hA'
        · exact hV'

theorem exists_corner_rimBase_localFaces_card_two :
    ∃ (e : SolidTorusRows.rows.edge.EdgeEnd) (U : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base),
      rimBase e.1 ∈ U ∧
      ∃ (L : Finset Lab) (φ : Lab → SolidTorusRows.rows.circle.Base → ℝ),
        L.card = 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f (rimBase e.1) = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ SolidTorusRows.rows.circle.cbase ∧
              SolidTorusRows.rows.circle.fibre c' ⊆ circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) (rimBase e.1) =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) (rimBase e.1) w) ∧
        SolidTorusRows.rows.circle.cbase ∩ (U : Set SolidTorusRows.rows.circle.Base) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} ∧
        (∀ g : Lab, SolidTorusRows.rows.circle.fibre (rimBase e.1) ⊆
          circleFaceSet SolidTorusRows.rows.slimPieces SolidTorusRows.rows.edge g → g ∈ L) := by
  obtain ⟨e, -⟩ := corner_incidences
  obtain ⟨hB, hV, hA, -⟩ := corner_labels e
  obtain ⟨U, hcU, L, φ, hL, -, -, rest⟩ := exists_localFaces_corner_of_phiVert_phiBall_eq_zero_and_phiCusp_lt_zero (rimBase e.1) hV hB hA
  refine ⟨e, U, hcU, L, φ, ?_, rest⟩
  rw [hL]
  exact Finset.card_pair labVert_ne_labBall

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusLocalFaces
