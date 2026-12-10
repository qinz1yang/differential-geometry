module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFaceFunctions
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRimFibre

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance fibreResidualCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance fibreResidual_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem mem_vertLike (T : Set SolidTorusEdgeBase.Base1) (hT : T = Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2)
    {x : Wc.Carrier} :
    x ∈ Subtype.val '' {y : SolidTorusRows.rows.edge.source | SolidTorusRows.rows.edge.proj y ∈ T ∧
      SolidTorusRows.rows.edge.height y = SolidTorusRows.rows.edge.level} ↔
      sphereSecondRe x ≤ 4 / 5 ∧ Models.height x = -(7 / 8 : ℝ) := by
  subst hT
  constructor
  · rintro ⟨y, ⟨hc, hh⟩, rfl⟩
    have hy : y.val ∈ edgeParent :=
      (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL).edge.restrictParent_le _ y.2
    have hc' : edgeProj ⟨y.val, hy⟩ ∈ SolidTorusEdgeBase.edgeC2 := hc
    have h0 : tOf (sphereSecond y.val.val) ∈ Icc (0 : ℝ) 1 := by
      rw [edgeProj_eq_single hy] at hc'
      simpa [SolidTorusEdgeBase.edgeC2] using hc'
    have hh' : ‖sphereFirst y.val.val‖ ^ 2 = 1 / 16 := hh
    refine ⟨?_, ?_⟩
    · have := (tOf_mem_Icc_iff_sphereSecondRe_le_kap hy).1 h0
      exact this
    · rw [height_eq_of_first]
      linarith
  · rintro ⟨hu, hh⟩
    have hs : ‖sphereFirst x.val‖ ^ 2 = 1 / 16 := by
      rw [height_eq_of_first] at hh
      linarith
    have hy : x ∈ edgeParent := mem_edgeParent_of_sphereSecondRe_le_and_height_le hu hh.le
    refine ⟨⟨x, (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL).edge.mem_restrictParent_of hy trivial⟩,
      ⟨?_, hs⟩, rfl⟩
    have h1 := (tOf_mem_Icc_iff_sphereSecondRe_le_kap hy).2 hu
    change edgeProj ⟨x, hy⟩ ∈ SolidTorusEdgeBase.edgeC2
    rw [edgeProj_eq_single hy]
    simpa [SolidTorusEdgeBase.edgeC2] using h1

theorem mem_vertical {x : Wc.Carrier} :
    x ∈ SolidTorusRows.rows.edge.vertical ↔ sphereSecondRe x ≤ 4 / 5 ∧ Models.height x = -(7 / 8 : ℝ) :=
  mem_vertLike (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2) rfl

theorem mem_wholeVertical (C : SolidTorusRows.rows.edge.EdgeBaseComponent) {x : Wc.Carrier} :
    x ∈ SolidTorusRows.rows.edge.wholeVertical C ↔
      sphereSecondRe x ≤ 4 / 5 ∧ Models.height x = -(7 / 8 : ℝ) := by
  have hC : C.1 = (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) := by
    rw [SolidTorusEdgeBundle.actualComponent_eq C]
    exact SolidTorusEdgeBundle.cbaseComp_val
  exact mem_vertLike C.1 hC

theorem edge_region : (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).edgeSet ∩
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₃ = SolidTorusRows.rows.edge.vertical := by
  ext p
  rw [mem_vertical, regionThree_eq_sphereSecondRe_le_and_height_mem_Icc, edgeSet_eq]
  constructor
  · rintro ⟨⟨hu, hh⟩, ⟨-, h1, -⟩⟩
    exact ⟨hu, le_antisymm hh h1⟩
  · rintro ⟨hu, hh⟩
    exact ⟨⟨hu, hh.le⟩, hu, hh.ge, by rw [hh]; norm_num⟩

theorem re_q (c : SolidTorusRows.rows.circle.Base) : (SolidTorusEdgeBase.qOfBase c.1).re = reL (vOf c) := rfl

theorem mem_cbase {c : SolidTorusRows.rows.circle.Base} :
    c ∈ SolidTorusRows.rows.circle.cbase ↔ phiCusp c ≤ 0 ∧ phiVert c ≤ 0 ∧ phiBall c ≤ 0 := by
  have hn := norm_q_sq c
  have hr := re_q c
  change (5 / 8 ≤ ‖SolidTorusEdgeBase.qOfBase c.1‖ ^ 2 ∧ ‖SolidTorusEdgeBase.qOfBase c.1‖ ^ 2 ≤ 15 / 16 ∧
    (SolidTorusEdgeBase.qOfBase c.1).re ≤ 4 / 5) ↔ _
  rw [hn, hr]
  simp only [phiCusp, phiVert, phiBall, gCusp, gVert, gBall]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem fibre_subset_residualSet_cuspRes_iff {c : SolidTorusRows.rows.circle.Base} :
    SolidTorusRows.rows.circle.fibre c ⊆ SolidTorusRows.rows.slimPieces.residualSet cuspRes ↔ phiCusp c = 0 := by
  have hn := norm_q_sq c
  rw [rows_residualSet_cusp]
  simp only [phiCusp, gCusp]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := fibre_nonempty c
    have h1 : Models.height x = -(1 / 4 : ℝ) := h hx
    rw [fibre_height c x hx] at h1
    linarith
  · intro h x hx
    change Models.height x = -(1 / 4 : ℝ)
    rw [fibre_height c x hx]
    linarith

theorem fibre_subset_residualSet_ballRes_iff {c : SolidTorusRows.rows.circle.Base} :
    SolidTorusRows.rows.circle.fibre c ⊆ SolidTorusRows.rows.slimPieces.residualSet ballRes ↔ phiBall c = 0 := by
  have hr := re_q c
  rw [rows_residualSet_ball]
  simp only [phiBall, gBall]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := fibre_nonempty c
    have h1 : sphereSecondRe x = 4 / 5 := h hx
    rw [fibre_re c x hx, hr] at h1
    linarith
  · intro h x hx
    change sphereSecondRe x = 4 / 5
    rw [fibre_re c x hx, hr]
    linarith

theorem fibre_subset_wholeVertical_iff {c : SolidTorusRows.rows.circle.Base} (hc : c ∈ SolidTorusRows.rows.circle.cbase)
    (C : SolidTorusRows.rows.edge.EdgeBaseComponent) :
    SolidTorusRows.rows.circle.fibre c ⊆ SolidTorusRows.rows.edge.wholeVertical C ↔ phiVert c = 0 := by
  have hn := norm_q_sq c
  have hb := mem_cbase.1 hc
  have hr := re_q c
  simp only [phiVert, gVert]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := fibre_nonempty c
    have h1 := ((mem_wholeVertical C).1 (h hx)).2
    rw [fibre_height c x hx] at h1
    linarith
  · intro h x hx
    rw [mem_wholeVertical]
    have hu : sphereSecondRe x ≤ 4 / 5 := by
      rw [fibre_re c x hx, hr]
      have := hb.2.2
      simp only [phiBall, gBall] at this
      linarith
    refine ⟨hu, ?_⟩
    rw [fibre_height c x hx]
    linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
