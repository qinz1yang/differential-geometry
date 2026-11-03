module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerLocal
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCornerBump
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCornerNeighborhood
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCornerPoints
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRims

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance cornersCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance corners_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem rimBase_mem_patch (e : rows.edge.EdgeEnd) : rims.rimBase e.1 ∈ patch := by
  have hτ := edgeEnd_val e
  have hn := norm_q_sq (rimBase e.1)
  have hr := re_q (rimBase e.1)
  have hq := qOfBase_rimBase e.1
  refine ⟨?_, ?_⟩
  · change 9 / 10 < ‖vOf (rimBase e.1)‖ ^ 2
    rw [← hn, hq, norm_sq_qRim]
    norm_num
  · change |reL (vOf (rimBase e.1)) - 4 / 5| < 1 / 100
    rw [← hr, hq, re_qRim hτ]
    norm_num

theorem edgeProj_coord (p : Wc.Carrier) (hx : p ∈ rows.edge.source) :
    coordE (rows.edge.proj ⟨p, hx⟩) = tOf (sphereSecond p.val) :=
  edgeProj_val ⟨p, (stageGeometry ballZeroDomainsL).edge.restrictParent_le _ hx⟩

theorem cornerT_eq (x : rows.circle.domain) (hx : x ∈ nbhd) :
    rows.cornerT x = ‖sphereFirst x.val.val‖ ^ 2 - 1 / 16 := by
  have hxS := nbhd_edgeSource x hx
  simp only [CutRows.cornerT, hxS, ↓reduceDIte]
  rfl

def descent (e : rows.edge.EdgeEnd) : CornerDescent faces rims e where
  patch := patch
  rim_mem := rimBase_mem_patch e
  Tb := fun c => 15 / 16 - ‖vOf c‖ ^ 2
  hb := fun c => ratioP (qOfBase c.1)
  Tb_smooth := (contMDiff_phi (g := fun z : EuclideanSpace ℝ (Fin 2) => 15 / 16 - ‖z‖ ^ 2)
    (contDiff_const.sub (contDiff_norm_sq ℝ))).contMDiffOn
  hb_smooth := (contMDiff_phi (g := fun z : EuclideanSpace ℝ (Fin 2) =>
    ratioP (modelPlaneComplex z))
    (contDiff_ratioP.comp modelPlaneComplex.contDiff)).contMDiffOn
  desc x hx := by
    have hxn : x ∈ nbhd := hx
    refine ⟨?_, ?_⟩
    · rw [cornerT_eq x hxn]
      have hn := norm_sphereFirst_sq_add x.val.val
      have h2 := second_proj x
      have h3 := norm_q_sq (rows.circle.proj x)
      rw [h2] at hn
      linarith
    · change ratioP (sphereSecond x.val.val) =
        ratioP (qOfBase (rows.circle.proj x).1)
      rw [second_proj x]
  center := by
    have hτ := edgeEnd_val e
    have hn := norm_q_sq (rimBase e.1)
    have hq := qOfBase_rimBase e.1
    refine ⟨?_, ?_⟩
    · change 15 / 16 - ‖vOf (rimBase e.1)‖ ^ 2 = 0
      rw [← hn, hq, norm_sq_qRim]
      norm_num
    · change ratioP (qOfBase (rimBase e.1).1) = 0
      rw [hq, ratioP, re_qRim hτ]
      norm_num [kap]

theorem component_val (C : rows.edge.EdgeBaseComponent) :
    C.1 = (Subtype.val ⁻¹' edgeC2 : Set Base1) := by
  rw [actualComponent_eq C]
  exact cbaseComp_val

theorem cornerExists (e : rows.edge.EdgeEnd) :
    ∃ K : CornerRank faces rims e, Nonempty (CornerDescended K) := by
  have hfib : ∃ p : rows.circle.domain, rows.circle.proj p = rims.rimBase e.1 := by
    obtain ⟨x, y, hy, -⟩ := fibre_nonempty (rimBase e.1)
    exact ⟨y, hy⟩
  refine exists_cornerRank_descended_of_local (F := faces) (G := rims) e
    (descent e) hfib edgeBump ⊤ trivial contMDiff_bE.contMDiffOn (mfderiv_bE_ne e)
    nbhd nbhd_open ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h : rows.circle.proj p = rims.rimBase e.1 := hp
    change rows.circle.proj p ∈ (patch : Set rows.circle.Base)
    rw [h]
    exact rimBase_mem_patch e
  · intro x hx
    refine ⟨nbhd_edgeSource x hx, ?_⟩
    change RadialBand.height x.val < 0
    linarith [nbhd_height x hx]
  · intro x hx
    have hxS := nbhd_edgeSource x hx
    refine ⟨hxS, ?_⟩
    change ratioL x.val = edgeBump (rows.edge.proj ⟨x.val, hxS⟩)
    rw [ratioL_eq_b x hx, edgeBump, edgeProj_coord x.val hxS]
  · intro x hx
    rw [regionTwo_eq_regionOneSet]
    change (sphereSecondRe x.val ≤ 4 / 5 ∧ RadialBand.height x.val ≤ -(1 / 4 : ℝ)) ↔
      0 ≤ lamMix (sphereSecond x.val.val) * ((4 / 5 : ℝ) - (sphereSecond x.val.val).re)
    have hh := nbhd_height x hx
    have hΛ := lamMix_pos (sphereSecond x.val.val)
    rw [mul_nonneg_iff_of_pos_left hΛ]
    have hu : sphereSecondRe x.val = (sphereSecond x.val.val).re := rfl
    rw [hu]
    constructor
    · rintro ⟨h, -⟩
      linarith
    · intro h
      exact ⟨by linarith, by linarith⟩
  · intro x hx
    rw [edgeSet_eq]
    change (sphereSecondRe x.val ≤ 4 / 5 ∧ RadialBand.height x.val ≤ -(7 / 8 : ℝ)) ↔
      0 ≤ lamMix (sphereSecond x.val.val) * ((4 / 5 : ℝ) - (sphereSecond x.val.val).re) ∧
        rows.cornerT x ≤ 0
    have hΛ := lamMix_pos (sphereSecond x.val.val)
    rw [mul_nonneg_iff_of_pos_left hΛ, cornerT_eq x hx]
    have hu : sphereSecondRe x.val = (sphereSecond x.val.val).re := rfl
    have hh := height_eq_of_first x.val
    rw [hu]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  · intro x hx hxS
    rw [component_val e.component]
    change (0 ≤ coordE (rows.edge.proj ⟨x.val, hxS⟩) ∧
      coordE (rows.edge.proj ⟨x.val, hxS⟩) ≤ 1) ↔
        0 ≤ edgeBump (rows.edge.proj ⟨x.val, hxS⟩)
    rw [edgeBump]
    generalize coordE (rows.edge.proj ⟨x.val, hxS⟩) = t
    constructor
    · rintro ⟨h0, h1⟩
      have := mul_nonneg h0 (sub_nonneg.2 h1)
      linarith
    · intro h
      constructor
      · by_contra hcon
        nlinarith [not_le.1 hcon]
      · by_contra hcon
        nlinarith [not_le.1 hcon]

def corners : CornerCutFacts faces rims where
  descent e := descent e
  rank e := Classical.choose (cornerExists e)
  descended e := Classical.choice (Classical.choose_spec (cornerExists e))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
