module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerLocal
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCornerPoints
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFibreResiduals
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRims

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section SolidTorusCornerBump
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance cornerBumpCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance cornerBump_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def edgeBump (c : SolidTorusRows.rows.edge.Base) : ℝ := 4 * coordE c * (1 - coordE c)

def bAmb (w : EuclideanSpace ℝ (Fin 1)) : ℝ := 4 * w 0 * (1 - w 0)

theorem bE_eq (c : SolidTorusRows.rows.edge.Base) : edgeBump c = bAmb c.val := rfl

theorem contDiff_bAmb : ContDiff ℝ ∞ bAmb := by
  have hL : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 1) => w 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul hL).mul (contDiff_const.sub hL)

theorem contMDiff_bE : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ edgeBump :=
  contDiff_bAmb.contMDiff.comp contMDiff_subtype_val

theorem mfderiv_edge {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    {g' : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ} (c : SolidTorusRows.rows.edge.Base) (v : EuclideanSpace ℝ (Fin 1))
    (hv : v = c.val) (hg : HasFDerivAt g g' v) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun y : SolidTorusRows.rows.edge.Base => g y.val) c = g' := by
  have h1 := DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) g
    (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) ⟨c.val, trivial⟩
  have h2 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g v = g' := by
    rw [mfderiv_eq_fderiv]
    exact hg.fderiv
  subst hv
  exact h1.trans h2

theorem mfderiv_bE_ne (e : SolidTorusRows.rows.edge.EdgeEnd) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) edgeBump e.1 ≠ 0 := by
  have hτ := edgeEnd_val e
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let v : EuclideanSpace ℝ (Fin 1) := e.1.val
  have hL : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => w 0) L v := L.hasFDerivAt
  have hd := (hL.const_mul (4 : ℝ)).mul (hL.const_sub (1 : ℝ))
  have hm := mfderiv_edge (g := bAmb) e.1 v rfl hd
  intro h
  have hz : ((4 * v 0) • -L + (1 - v 0) • (4 : ℝ) • L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
      0 := hm.symm.trans h
  have h2 := DFunLike.congr_fun hz (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv0 : coordE e.1 = v 0 := rfl
  rw [hv0] at hτ
  have h3 : 4 * (1 - 2 * v 0) = 0 := by
    simp [L] at h2
    linarith
  rcases hτ with hv | hv <;> (rw [hv] at h3; norm_num at h3)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end SolidTorusCornerBump

section SolidTorusCornerNeighborhood
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance cornerNeighborhoodCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance cornerNeighborhood_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def patch : TopologicalSpace.Opens SolidTorusRows.rows.circle.Base :=
  ⟨{c | 9 / 10 < ‖vOf c‖ ^ 2 ∧ |reL (vOf c) - 4 / 5| < 1 / 100},
    by
    have h1 : Continuous fun c : SolidTorusRows.rows.circle.Base => ‖vOf c‖ ^ 2 :=
      (continuous_norm.comp contMDiff_vOf.continuous).pow 2
    have h2 : Continuous fun c : SolidTorusRows.rows.circle.Base => |reL (vOf c) - 4 / 5| :=
      continuous_abs.comp ((reL.continuous.comp contMDiff_vOf.continuous).sub
        continuous_const)
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2 continuous_const)⟩

def nbhd : Set SolidTorusRows.rows.circle.domain := SolidTorusRows.rows.circle.proj ⁻¹' (patch : Set _)

theorem nbhd_open : IsOpen nbhd :=
  patch.isOpen.preimage SolidTorusRows.rows.circle.proj.continuous

theorem second_proj (x : SolidTorusRows.rows.circle.domain) :
    sphereSecond x.val.val = SolidTorusEdgeBase.qOfBase (SolidTorusRows.rows.circle.proj x).1 :=
  (mem_fibre.1 (⟨x, rfl, rfl⟩ : x.val ∈ SolidTorusRows.rows.circle.fibre (SolidTorusRows.rows.circle.proj x))).2

theorem nbhd_facts (x : SolidTorusRows.rows.circle.domain) (hx : x ∈ nbhd) :
    9 / 10 < ‖sphereSecond x.val.val‖ ^ 2 ∧ |(sphereSecond x.val.val).re - 4 / 5| < 1 / 100 := by
  have h1 : 9 / 10 < ‖vOf (SolidTorusRows.rows.circle.proj x)‖ ^ 2 := hx.1
  have h2 : |reL (vOf (SolidTorusRows.rows.circle.proj x)) - 4 / 5| < 1 / 100 := hx.2
  rw [second_proj x]
  rw [norm_q_sq, ← re_q] at *
  exact ⟨h1, h2⟩

theorem nbhd_edgeParent (x : SolidTorusRows.rows.circle.domain) (hx : x ∈ nbhd) :
    x.val ∈ edgeParent := by
  obtain ⟨h1, h2⟩ := nbhd_facts x hx
  have hn := norm_sphereFirst_sq_add x.val.val
  refine ⟨by linarith, ?_⟩
  have h3 := (abs_lt.1 h2).2
  by_contra hcon
  have h4 := not_lt.1 hcon
  have h5 := norm_nonneg (sphereSecond x.val.val)
  nlinarith

theorem nbhd_edgeSource (x : SolidTorusRows.rows.circle.domain) (hx : x ∈ nbhd) :
    x.val ∈ SolidTorusRows.rows.edge.source :=
  (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL).edge.mem_restrictParent_of
    (nbhd_edgeParent x hx) trivial

theorem nbhd_height (x : SolidTorusRows.rows.circle.domain) (hx : x ∈ nbhd) :
    Models.height x.val < -(4 / 5 : ℝ) := by
  obtain ⟨h1, -⟩ := nbhd_facts x hx
  have h := norm_second_sq x.val
  linarith

theorem ratioL_eq_b (x : SolidTorusRows.rows.circle.domain) (hx : x ∈ nbhd) :
    ratioL x.val = 4 * tOf (sphereSecond x.val.val) *
      (1 - tOf (sphereSecond x.val.val)) := by
  obtain ⟨h1, h2⟩ := nbhd_facts x hx
  have hy := nbhd_edgeParent x hx
  have hk := kap_lt_norm_of_edgeParent hy
  have hre : (sphereSecond x.val.val).re < ‖sphereSecond x.val.val‖ := hy.2
  have hcut : cut (sphereSecond x.val.val) = 1 :=
    cut_eq_one (by have := (abs_lt.1 h2).2; norm_num [kap]; linarith) (by linarith)
  change lamMix (sphereSecond x.val.val) * ((4 / 5 : ℝ) - (sphereSecond x.val.val).re) = _
  rw [lam1_eq_of_cut hcut]
  exact (four_t hk hre).symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end SolidTorusCornerNeighborhood

section SolidTorusCorners
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance cornersCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance corners_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem rimBase_mem_patch (e : SolidTorusRows.rows.edge.EdgeEnd) : SolidTorusRims.rims.rimBase e.1 ∈ patch := by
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

theorem edgeProj_coord (p : Wc.Carrier) (hx : p ∈ SolidTorusRows.rows.edge.source) :
    coordE (SolidTorusRows.rows.edge.proj ⟨p, hx⟩) = tOf (sphereSecond p.val) :=
  edgeProj_val ⟨p, (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL).edge.restrictParent_le _ hx⟩

theorem cornerT_eq (x : SolidTorusRows.rows.circle.domain) (hx : x ∈ nbhd) :
    SolidTorusRows.rows.cornerT x = ‖sphereFirst x.val.val‖ ^ 2 - 1 / 16 := by
  have hxS := nbhd_edgeSource x hx
  simp only [CutRows.cornerT, hxS, ↓reduceDIte]
  rfl

def descent (e : SolidTorusRows.rows.edge.EdgeEnd) : CornerDescent faces SolidTorusRims.rims e where
  patch := patch
  rim_mem := rimBase_mem_patch e
  Tb := fun c => 15 / 16 - ‖vOf c‖ ^ 2
  hb := fun c => ratioP (SolidTorusEdgeBase.qOfBase c.1)
  Tb_smooth := (contMDiff_phi (g := fun z : EuclideanSpace ℝ (Fin 2) => 15 / 16 - ‖z‖ ^ 2)
    (contDiff_const.sub (contDiff_norm_sq ℝ))).contMDiffOn
  hb_smooth := (contMDiff_phi (g := fun z : EuclideanSpace ℝ (Fin 2) =>
    ratioP (SolidTorus.modelPlaneComplex z))
    (contDiff_ratioP.comp SolidTorus.modelPlaneComplex.contDiff)).contMDiffOn
  desc x hx := by
    have hxn : x ∈ nbhd := hx
    refine ⟨?_, ?_⟩
    · rw [cornerT_eq x hxn]
      have hn := norm_sphereFirst_sq_add x.val.val
      have h2 := second_proj x
      have h3 := norm_q_sq (SolidTorusRows.rows.circle.proj x)
      rw [h2] at hn
      linarith
    · change ratioP (sphereSecond x.val.val) =
        ratioP (SolidTorusEdgeBase.qOfBase (SolidTorusRows.rows.circle.proj x).1)
      rw [second_proj x]
  center := by
    have hτ := edgeEnd_val e
    have hn := norm_q_sq (rimBase e.1)
    have hq := qOfBase_rimBase e.1
    refine ⟨?_, ?_⟩
    · change 15 / 16 - ‖vOf (rimBase e.1)‖ ^ 2 = 0
      rw [← hn, hq, norm_sq_qRim]
      norm_num
    · change ratioP (SolidTorusEdgeBase.qOfBase (rimBase e.1).1) = 0
      rw [hq, ratioP, re_qRim hτ]
      norm_num [kap]

theorem component_val (C : SolidTorusRows.rows.edge.EdgeBaseComponent) :
    C.1 = (Subtype.val ⁻¹' SolidTorusEdgeBase.edgeC2 : Set SolidTorusEdgeBase.Base1) := by
  rw [SolidTorusEdgeBundle.actualComponent_eq C]
  exact SolidTorusEdgeBundle.cbaseComp_val

theorem cornerExists (e : SolidTorusRows.rows.edge.EdgeEnd) :
    ∃ K : CornerRank faces SolidTorusRims.rims e, Nonempty (CornerDescended K) := by
  have hfib : ∃ p : SolidTorusRows.rows.circle.domain, SolidTorusRows.rows.circle.proj p = SolidTorusRims.rims.rimBase e.1 := by
    obtain ⟨x, y, hy, -⟩ := fibre_nonempty (rimBase e.1)
    exact ⟨y, hy⟩
  refine exists_cornerRank_descended_of_local (F := faces) (G := SolidTorusRims.rims) e
    (descent e) hfib edgeBump ⊤ trivial contMDiff_bE.contMDiffOn (mfderiv_bE_ne e)
    nbhd nbhd_open ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h : SolidTorusRows.rows.circle.proj p = SolidTorusRims.rims.rimBase e.1 := hp
    change SolidTorusRows.rows.circle.proj p ∈ (patch : Set SolidTorusRows.rows.circle.Base)
    rw [h]
    exact rimBase_mem_patch e
  · intro x hx
    refine ⟨nbhd_edgeSource x hx, ?_⟩
    change Models.height x.val < 0
    linarith [nbhd_height x hx]
  · intro x hx
    have hxS := nbhd_edgeSource x hx
    refine ⟨hxS, ?_⟩
    change ratioL x.val = edgeBump (SolidTorusRows.rows.edge.proj ⟨x.val, hxS⟩)
    rw [ratioL_eq_b x hx, edgeBump, edgeProj_coord x.val hxS]
  · intro x hx
    rw [regionTwo_eq_regionOneSet]
    change (sphereSecondRe x.val ≤ 4 / 5 ∧ Models.height x.val ≤ -(1 / 4 : ℝ)) ↔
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
    change (sphereSecondRe x.val ≤ 4 / 5 ∧ Models.height x.val ≤ -(7 / 8 : ℝ)) ↔
      0 ≤ lamMix (sphereSecond x.val.val) * ((4 / 5 : ℝ) - (sphereSecond x.val.val).re) ∧
        SolidTorusRows.rows.cornerT x ≤ 0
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
    change (0 ≤ coordE (SolidTorusRows.rows.edge.proj ⟨x.val, hxS⟩) ∧
      coordE (SolidTorusRows.rows.edge.proj ⟨x.val, hxS⟩) ≤ 1) ↔
        0 ≤ edgeBump (SolidTorusRows.rows.edge.proj ⟨x.val, hxS⟩)
    rw [edgeBump]
    generalize coordE (SolidTorusRows.rows.edge.proj ⟨x.val, hxS⟩) = t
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

def corners : CornerCutFacts faces SolidTorusRims.rims where
  descent e := descent e
  rank e := Classical.choose (cornerExists e)
  descended e := Classical.choice (Classical.choose_spec (cornerExists e))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end SolidTorusCorners

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def geometry : CutGeometry (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) where
  rows := SolidTorusRows.rows
  cover := SolidTorusRows.cover
  faces := faces
  rims := SolidTorusRims.rims
  corners := corners

theorem rows_assembled : ∃ Rw : Rows Wc Models.boundary,
    RowsDecompositionLink (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
      (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) Rw :=
  rows_of_smooth_stage_geometry74 _ _ geometry

theorem strongCertificate : Nonempty (StrongCertificate Wc Models.boundary) := by
  obtain ⟨Rw, -⟩ := rows_assembled
  exact exists_strongCertificate_of_rows Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
