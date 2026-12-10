module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBase
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRadialBlend
public import DifferentialGeometry.Analysis.Calculus.DefiningFunction
public import DifferentialGeometry.Analysis.Calculus.LocalExtrema
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance ratioCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance ratio_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

def ratioP (q : ℂ) : ℝ := lamMix q * (kap - q.re)

def ratioL (p : Wc.Carrier) : ℝ := ratioP (sphereSecond p.val)

theorem contDiff_ratioP : ContDiff ℝ ∞ ratioP := by
  unfold ratioP
  exact contDiff_lamMix.mul (contDiff_const.sub Complex.reCLM.contDiff)

theorem contMDiff_lamMixW :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun p : Wc.Carrier => lamMix (sphereSecond p.val)) :=
  (contDiff_lamMix.contMDiff.comp contMDiff_sphereSecond).comp contMDiff_solidTorus_val

theorem contMDiff_ratioL : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ratioL :=
  (contDiff_ratioP.contMDiff.comp contMDiff_sphereSecond).comp contMDiff_solidTorus_val

theorem ratioL_eq_mul :
    ratioL = (fun p : Wc.Carrier => lamMix (sphereSecond p.val)) * ratioBall := by
  funext p
  rfl

theorem ratioL_eq_zero_iff_ratioBall_eq_zero {p : Wc.Carrier} : ratioL p = 0 ↔ ratioBall p = 0 := by
  have h := (mul_pos_preserves_zero_sublevel_regular contMDiff_ratioBall
    contMDiff_lamMixW (fun p => lamMix_pos (sphereSecond p.val))).2.1
  have hp := congrArg (fun S : Set Wc.Carrier => p ∈ S) h
  simpa [ratioL_eq_mul] using hp

theorem ratioL_le_zero_iff_ratioBall_le_zero {p : Wc.Carrier} : ratioL p ≤ 0 ↔ ratioBall p ≤ 0 := by
  have h := (mul_pos_preserves_zero_sublevel_regular contMDiff_ratioBall
    contMDiff_lamMixW (fun p => lamMix_pos (sphereSecond p.val))).1
  have hp := congrArg (fun S : Set Wc.Carrier => p ∈ S) h
  simpa [ratioL_eq_mul] using hp

theorem ratioL_regular (p : Wc.Carrier) (hp : ratioL p = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ratioL p ≠ 0 := by
  have hg : ratioBall p = 0 := ratioL_eq_zero_iff_ratioBall_eq_zero.1 hp
  have h := (mul_pos_preserves_zero_sublevel_regular contMDiff_ratioBall
    contMDiff_lamMixW (fun p => lamMix_pos (sphereSecond p.val))).2.2 p hg
  rw [ratioL_eq_mul]
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
    (fun y => lamMix (sphereSecond y.val) * ratioBall y) p ≠ 0
  exact h.mpr (ratioBall_regular p hg)

def ballZeroDomainsL : ZeroDomains Wc where
  count := 1
  piece _ := capPiece
  disjoint i j h := absurd (Subsingleton.elim i j) h
  ratio _ := ratioL
  near _ := ballNear
  near_interior _ := ballNear_interior
  ratio_smooth _ := contMDiff_ratioL
  ratio_regular _ p hp := ratioL_regular p hp
  zero_subset_near _ _ hp :=
    cliffordHeight_lt_of_ratio ((ratioBall_eq_zero_iff.1 (ratioL_eq_zero_iff_ratioBall_eq_zero.1 hp)).ge)
  boundary_eq _ := by
    rw [pieceBoundary_capPiece]
    exact Set.ext fun _ => ratioL_eq_zero_iff_ratioBall_eq_zero.symm
  range_eq _ := by
    rw [range_capPiece]
    exact Set.ext fun _ => ratioL_le_zero_iff_ratioBall_le_zero.symm
  model _ := Sum.inl (.ball (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end
end

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance regionsCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance regions_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def sphereSecondRe (p : Wc.Carrier) : ℝ := (sphereSecond p.val).re

theorem continuous_uW : Continuous sphereSecondRe :=
  Complex.continuous_re.comp (contMDiff_sphereSecond.continuous.comp continuous_subtype_val)

theorem isInteriorPoint_of_height {p : Wc.Carrier} (h : Models.height p < 0) :
    (𝓡∂ 3).IsInteriorPoint p :=
  (solidTorus_isInteriorPoint_iff p).mpr h

theorem norm_second_sq (p : Wc.Carrier) :
    ‖sphereSecond p.val‖ ^ 2 = (1 - Models.height p) / 2 :=
  norm_sphereSecond_sq_eq p.val

theorem uW_le_norm (p : Wc.Carrier) : sphereSecondRe p ≤ ‖sphereSecond p.val‖ :=
  Complex.re_le_norm _

theorem frequently_lt_of_mfderiv {f : Wc.Carrier → ℝ} {p : Wc.Carrier}
    (hp : (𝓡∂ 3).IsInteriorPoint p) (hreg : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ᶠ y in nhds p, f y < f p :=
  DifferentialGeometry.frequently_lt_of_mfderiv_ne_zero hp hreg

theorem frequently_gt_of_mfderiv {f : Wc.Carrier → ℝ} {p : Wc.Carrier}
    (hp : (𝓡∂ 3).IsInteriorPoint p) (hreg : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ᶠ y in nhds p, f p < f y := by
  let g : Wc.Carrier → ℝ := fun y => -f y
  have hreg' : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p ≠ 0 := by
    have hg : g = -f := rfl
    rw [hg, mfderiv_neg]
    exact neg_ne_zero.mpr hreg
  have h := DifferentialGeometry.frequently_lt_of_mfderiv_ne_zero (f := g) hp hreg'
  simpa [g] using h

theorem ballPieces_union_cuspPieces_eq_sphereSecondRe_ge_union_height_ge :
    ((⋃ i, range (ballZeroDomainsL.piece i).map) ∪
        ⋃ b, range (RadialTorusCores.radialCuspCores.piece b).map) =
      {p | 4 / 5 ≤ sphereSecondRe p} ∪ {p | -(1 / 4 : ℝ) ≤ Models.height p} := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      have hr : p ∈ range capPiece.map := hi
      rw [range_capPiece] at hr
      exact Or.inl (ratioBall_le_zero_iff.1 hr)
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hp
      have hb' : p ∈ range RadialTorusCusp.cuspToCarrier := hb
      rw [RadialTorusCusp.cuspToCarrier_range] at hb'
      exact Or.inr hb'
  · rintro (hp | hp)
    · left
      refine mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩
      change p ∈ range capPiece.map
      rw [range_capPiece]
      exact ratioBall_le_zero_iff.2 hp
    · right
      refine mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩
      change p ∈ range RadialTorusCusp.cuspToCarrier
      rw [RadialTorusCusp.cuspToCarrier_range]
      exact hp

theorem uW_lt_kap_of_height {p : Wc.Carrier} (h : Models.height p = -(1 / 4 : ℝ)) :
    sphereSecondRe p < 4 / 5 := by
  have h1 := norm_second_sq p
  have h2 := uW_le_norm p
  have h3 := norm_nonneg (sphereSecond p.val)
  rw [h] at h1
  have h4 : ‖sphereSecond p.val‖ ^ 2 = (5 : ℝ) / 8 := by
    rw [h1]
    norm_num
  have h5 : ‖sphereSecond p.val‖ < 4 / 5 := by
    have h6 : ‖sphereSecond p.val‖ ^ 2 < ((4 : ℝ) / 5) ^ 2 := by
      rw [h4]
      norm_num
    have h7 : |‖sphereSecond p.val‖| < |(4 : ℝ) / 5| := sq_lt_sq.mp h6
    rw [abs_of_nonneg h3, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)] at h7
    exact h7
  exact lt_of_le_of_lt h2 h5

theorem height_lt_of_uW {p : Wc.Carrier} (h : sphereSecondRe p = 4 / 5) :
    Models.height p < -(1 / 4 : ℝ) := by
  have h1 := norm_second_sq p
  have h2 : sphereSecondRe p ≤ ‖sphereSecond p.val‖ := uW_le_norm p
  have h3 : (4 / 5 : ℝ) ≤ ‖sphereSecond p.val‖ := by rw [← h]; exact h2
  have h4 : ((4 : ℝ) / 5) ^ 2 ≤ ‖sphereSecond p.val‖ ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul h3 h3 (by norm_num) (norm_nonneg _)
  rw [h1] at h4
  have h5 : Models.height p ≤ -(7 / 25 : ℝ) := by
    have h6 : ((4 : ℝ) / 5) ^ 2 * 2 ≤ 1 - Models.height p :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h4
    norm_num at h6
    have h7 : Models.height p ≤ 1 - 32 / 25 := (le_sub_iff_add_le).mpr (by
      have h8 := le_sub_iff_add_le.mp h6
      rwa [add_comm] at h8)
    have h9 : (1 : ℝ) - 32 / 25 = -(7 / 25 : ℝ) := by norm_num
    rw [h9] at h7
    exact h7
  exact lt_of_le_of_lt h5 (by norm_num)

theorem zeroCuspComplement_eq_sphereSecondRe_le_and_height_le :
    zeroCuspComplement ballZeroDomainsL RadialTorusCores.radialCuspCores =
      {p | sphereSecondRe p ≤ 4 / 5 ∧ Models.height p ≤ -(1 / 4 : ℝ)} := by
  unfold zeroCuspComplement
  rw [ballPieces_union_cuspPieces_eq_sphereSecondRe_ge_union_height_ge]
  ext p
  simp only [mem_compl_iff]
  constructor
  · intro hp
    by_contra hcon
    apply hp
    have hcon' : ¬ (sphereSecondRe p ≤ 4 / 5 ∧ Models.height p ≤ -(1 / 4 : ℝ)) := hcon
    rw [not_and_or] at hcon'
    rcases hcon' with h1 | h2
    · refine mem_interior.2 ⟨{q | 4 / 5 < sphereSecondRe q}, ?_, isOpen_lt continuous_const
        continuous_uW, not_le.mp h1⟩
      intro q hq
      exact Or.inl (le_of_lt (show 4 / 5 < sphereSecondRe q from hq))
    · refine mem_interior.2 ⟨{q | -(1 / 4 : ℝ) < Models.height q}, ?_,
        isOpen_lt continuous_const Models.height_continuous, not_le.mp h2⟩
      intro q hq
      exact Or.inr (le_of_lt (show -(1 / 4 : ℝ) < Models.height q from hq))
  · rintro ⟨hu, hh⟩ hint
    have hU : ({p | 4 / 5 ≤ sphereSecondRe p} ∪ {p | -(1 / 4 : ℝ) ≤ Models.height p} :
        Set Wc.Carrier) ∈ nhds p :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hint) interior_subset
    have hpU := interior_subset hint
    rcases hpU with hpU | hpU
    · have hu' : sphereSecondRe p = 4 / 5 := le_antisymm hu hpU
      have hlt := height_lt_of_uW hu'
      have hz : ratioL p = 0 := by
        change lamMix (sphereSecond p.val) * (kap - (sphereSecond p.val).re) = 0
        have : (sphereSecond p.val).re = 4 / 5 := hu'
        rw [this]
        norm_num [kap]
      have hint0 : (𝓡∂ 3).IsInteriorPoint p :=
        isInteriorPoint_of_height (lt_trans hlt (by norm_num))
      have hf := frequently_gt_of_mfderiv hint0 (ratioL_regular p hz)
      have hev : ∀ᶠ y in nhds p, Models.height y < -(1 / 4 : ℝ) :=
        (isOpen_lt Models.height_continuous continuous_const).mem_nhds hlt
      obtain ⟨y, hy1, hy2, hy3⟩ := (hf.and_eventually (hev.and hU)).exists
      rcases hy3 with hy | hy
      · have hy1' : 0 < ratioL y := by
          have := hy1
          rw [hz] at this
          exact this
        have hpos : 0 < kap - sphereSecondRe y := by
          by_contra hc
          have hle : ratioL y ≤ 0 := by
            change lamMix (sphereSecond y.val) * (kap - (sphereSecond y.val).re) ≤ 0
            exact mul_nonpos_of_nonneg_of_nonpos (lamMix_pos _).le (not_lt.mp hc)
          exact absurd hy1' (not_lt.mpr hle)
        have h45 : (4 / 5 : ℝ) ≤ sphereSecondRe y := hy
        have hk45 : kap = 4 / 5 := rfl
        rw [hk45] at hpos
        exact absurd h45 (not_le.mpr (sub_pos.mp hpos))
      · have h14 : (-(1 / 4 : ℝ)) ≤ Models.height y := hy
        exact absurd h14 (not_le.mpr hy2)
    · have hh' : Models.height p = -(1 / 4 : ℝ) := le_antisymm hh hpU
      have hlt := uW_lt_kap_of_height hh'
      have hz : RadialTorusCores.cuspDefiner p = 0 := by
        change -(1 / 4 : ℝ) - Models.height p = 0
        rw [hh']
        norm_num
      have hint0 : (𝓡∂ 3).IsInteriorPoint p :=
        isInteriorPoint_of_height (by rw [hh']; norm_num)
      have hf := frequently_gt_of_mfderiv hint0 (RadialTorusCores.cuspDefiner_regular p hz)
      have hev : ∀ᶠ y in nhds p, sphereSecondRe y < 4 / 5 :=
        (isOpen_lt continuous_uW continuous_const).mem_nhds hlt
      obtain ⟨y, hy1, hy2, hy3⟩ := (hf.and_eventually (hev.and hU)).exists
      have hy1' : Models.height y < -(1 / 4 : ℝ) := by
        have hcd : RadialTorusCores.cuspDefiner p < RadialTorusCores.cuspDefiner y := hy1
        change -(1 / 4 : ℝ) - Models.height p < -(1 / 4 : ℝ) - Models.height y at hcd
        rw [hh'] at hcd
        rw [sub_self] at hcd
        exact sub_pos.mp hcd
      rcases hy3 with hy | hy
      · have h45 : (4 / 5 : ℝ) ≤ sphereSecondRe y := hy
        exact absurd h45 (not_le.mpr hy2)
      · have h14 : (-(1 / 4 : ℝ)) ≤ Models.height y := hy
        exact absurd h14 (not_le.mpr hy1')

theorem lam1_pos_of_re_lt_norm_and_kap_lt_norm {q : ℂ} (hre : q.re < ‖q‖) (hk : kap < ‖q‖) : 0 < lam1 q := by
  have hk0 : 0 < kap := by norm_num [kap]
  have hq0 : 0 < ‖q‖ := lt_trans hk0 hk
  unfold lam1
  exact div_pos (mul_pos (by norm_num) hq0) (mul_pos (sub_pos.mpr hre) (add_pos hq0 hk0))

theorem kap_lt_norm_of_edgeParent {w : Wc.Carrier} (hw : w ∈ edgeParent) :
    kap < ‖sphereSecond w.val‖ :=
  kap_lt_norm_second hw

theorem tOf_mem_Icc_iff_sphereSecondRe_le_kap {w : Wc.Carrier} (hw : w ∈ edgeParent) :
    tOf (sphereSecond w.val) ∈ Icc (0 : ℝ) 1 ↔ sphereSecondRe w ≤ kap := by
  have hk := kap_lt_norm_of_edgeParent hw
  have hre : (sphereSecond w.val).re < ‖sphereSecond w.val‖ := hw.2
  have hid := four_t hk hre
  have hl := lam1_pos_of_re_lt_norm_and_kap_lt_norm hre hk
  set t := tOf (sphereSecond w.val) with ht
  constructor
  · rintro ⟨h0, h1⟩
    have h4t : 0 ≤ 4 * t * (1 - t) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h0) (sub_nonneg.mpr h1)
    rw [hid] at h4t
    by_contra hcon
    have hlt : kap < (sphereSecond w.val).re := not_le.mp hcon
    have hneg : lam1 (sphereSecond w.val) * (kap - (sphereSecond w.val).re) < 0 :=
      mul_neg_of_pos_of_neg hl (sub_neg.mpr hlt)
    exact absurd h4t (not_le.mpr hneg)
  · intro hu
    have h0 : 0 ≤ lam1 (sphereSecond w.val) * (kap - (sphereSecond w.val).re) :=
      mul_nonneg hl.le (sub_nonneg.mpr hu)
    rw [← hid] at h0
    constructor
    · by_contra hcon
      have ht0 : t < 0 := not_le.mp hcon
      have hlt0 : 4 * t * (1 - t) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 4) ht0)
          (sub_pos.mpr (lt_trans ht0 zero_lt_one))
      exact absurd h0 (not_le.mpr hlt0)
    · by_contra hcon
      have ht1 : 1 < t := not_le.mp hcon
      have hlt0 : 4 * t * (1 - t) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 4) (lt_trans zero_lt_one ht1))
          (sub_neg.mpr ht1)
      exact absurd h0 (not_le.mpr hlt0)

theorem height_eq_of_first (w : Wc.Carrier) :
    Models.height w = 2 * ‖sphereFirst w.val‖ ^ 2 - 1 := by
  have h := norm_sphereFirst_sq_eq w.val
  change cliffordHeight w.val = _
  rw [h]
  ring

theorem edgeSet_eq :
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).edgeSet =
      {p | sphereSecondRe p ≤ 4 / 5 ∧ Models.height p ≤ -(7 / 8 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨hy, hc, hh⟩
    have hc' : edgeProj ⟨p, hy⟩ ∈ SolidTorusEdgeBase.edgeC2 := hc
    have hh' : ‖sphereFirst p.val‖ ^ 2 ≤ 1 / 16 := hh
    have h0 : tOf (sphereSecond p.val) ∈ Icc (0 : ℝ) 1 := by
      have := hc'
      rw [edgeProj_eq_single hy] at this
      simpa [SolidTorusEdgeBase.edgeC2] using this
    refine ⟨?_, ?_⟩
    · have h1 := (tOf_mem_Icc_iff_sphereSecondRe_le_kap hy).1 h0
      norm_num [kap] at h1
      exact h1
    · rw [height_eq_of_first]
      have h2 : 2 * ‖sphereFirst p.val‖ ^ 2 ≤ 2 * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 2)
      have h3 : 2 * (1 / 16 : ℝ) - 1 = -(7 / 8 : ℝ) := by norm_num
      rw [← h3]
      exact sub_le_sub_right h2 1
  · rintro ⟨hu, hh⟩
    have hs : ‖sphereFirst p.val‖ ^ 2 ≤ 1 / 16 := by
      have hs2 : 2 * ‖sphereFirst p.val‖ ^ 2 - 1 ≤ -(7 / 8 : ℝ) := by
        rw [← height_eq_of_first]
        exact hh
      have hs4 : 2 * ‖sphereFirst p.val‖ ^ 2 ≤ (1 : ℝ) / 8 := by
        have hs5 := sub_le_iff_le_add.mp hs2
        have hs5' : -(7 / 8 : ℝ) + 1 = (1 : ℝ) / 8 := by norm_num
        rw [hs5'] at hs5
        exact hs5
      have hs6 : ‖sphereFirst p.val‖ ^ 2 * 2 ≤ (1 : ℝ) / 8 := by
        rw [mul_comm]
        exact hs4
      have hs7 : ‖sphereFirst p.val‖ ^ 2 ≤ (1 : ℝ) / 8 / 2 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hs6
      have hs7' : (1 : ℝ) / 8 / 2 = 1 / 16 := by norm_num
      rw [hs7'] at hs7
      exact hs7
    have hn := norm_sphereFirst_sq_add p.val
    have hk : kap < ‖sphereSecond p.val‖ := by
      have h0 := norm_nonneg (sphereSecond p.val)
      change (4 : ℝ) / 5 < ‖sphereSecond p.val‖
      have h1 : (15 : ℝ) / 16 ≤ ‖sphereSecond p.val‖ ^ 2 := by
        have h2 : ‖sphereSecond p.val‖ ^ 2 = 1 - ‖sphereFirst p.val‖ ^ 2 := by
          rw [eq_sub_iff_add_eq, add_comm]
          exact hn
        rw [h2]
        have h3 : (1 : ℝ) - 1 / 16 ≤ 1 - ‖sphereFirst p.val‖ ^ 2 := sub_le_sub_left hs 1
        have h4 : (1 : ℝ) - 1 / 16 = 15 / 16 := by norm_num
        rw [← h4]
        exact h3
      have h5 : ((4 : ℝ) / 5) ^ 2 < (15 : ℝ) / 16 := by norm_num
      have h6 : ((4 : ℝ) / 5) ^ 2 < ‖sphereSecond p.val‖ ^ 2 := lt_of_lt_of_le h5 h1
      have h7 : |((4 : ℝ) / 5)| < |‖sphereSecond p.val‖| := sq_lt_sq.mp h6
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5), abs_of_nonneg h0] at h7
      exact h7
    have hy : p ∈ edgeParent := by
      refine ⟨lt_of_le_of_lt hs (by norm_num : (1 : ℝ) / 16 < 1 / 4), ?_⟩
      have hre : (sphereSecond p.val).re ≤ 4 / 5 := hu
      change (sphereSecond p.val).re < ‖sphereSecond p.val‖
      have hk45 : kap = 4 / 5 := rfl
      rw [hk45] at hk
      exact lt_of_le_of_lt hre hk
    refine ⟨hy, ?_, hs⟩
    have h1 := (tOf_mem_Icc_iff_sphereSecondRe_le_kap hy).2 hu
    change edgeProj ⟨p, hy⟩ ∈ SolidTorusEdgeBase.edgeC2
    rw [edgeProj_eq_single hy]
    simpa [SolidTorusEdgeBase.edgeC2] using h1

def regionOneSet : Set Wc.Carrier :=
  {p | sphereSecondRe p ≤ 4 / 5 ∧ Models.height p ≤ -(1 / 4 : ℝ)}

def radPath (x₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords ((1 + ε) * x₀ 0) ((1 + ε) * x₀ 1) (x₀ 2)

theorem rho2_radPath (x₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    rho2 (radPath x₀ ε) = (1 + ε) ^ 2 * rho2 x₀ := by
  simp only [rho2, radPath, ofCoords_zero, ofCoords_one]
  ring

theorem radPath_two (x₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    radPath x₀ ε 2 = x₀ 2 := by
  simp [radPath]

theorem radPath_zero (x₀ : EuclideanSpace ℝ (Fin 3)) : radPath x₀ 0 = x₀ := by
  ext i
  fin_cases i <;> simp [radPath]

theorem continuous_radPath (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (radPath x₀) := by
  have hf : Continuous fun ε : ℝ => (((1 + ε) * x₀ 0, (1 + ε) * x₀ 1, x₀ 2) : ℝ × ℝ × ℝ) := by
    fun_prop
  have hg : Continuous fun x : ℝ × ℝ × ℝ => ofCoords x.1 x.2.1 x.2.2 :=
    contDiff_ofCoords.continuous
  have hcomp := hg.comp hf
  rw [show radPath x₀ =
    (fun ε : ℝ => ofCoords ((1 + ε) * x₀ 0) ((1 + ε) * x₀ 1) (x₀ 2)) from rfl]
  exact hcomp

theorem frequently_above_level {p : Wc.Carrier} (hpu : sphereSecondRe p ≤ 4 / 5)
    (hh : Models.height p = -(7 / 8 : ℝ)) :
    ∃ᶠ y in nhds p, y ∈ regionOneSet ∧ -(7 / 8 : ℝ) < Models.height y := by
  have hs : ‖sphereFirst p.val‖ ^ 2 = 1 / 16 := by
    rw [norm_sphereFirst_sq_eq]
    change (1 + Models.height p) / 2 = 1 / 16
    rw [hh]
    norm_num
  have hn := norm_sphereFirst_sq_add p.val
  have hk : kap < ‖sphereSecond p.val‖ := by
    have h0 := norm_nonneg (sphereSecond p.val)
    change (4 : ℝ) / 5 < ‖sphereSecond p.val‖
    have h1 : ‖sphereSecond p.val‖ ^ 2 = (15 : ℝ) / 16 := by
      have h2 : ‖sphereSecond p.val‖ ^ 2 + ‖sphereFirst p.val‖ ^ 2 = 1 := by
        rw [add_comm]
        exact hn
      have h3 : ‖sphereSecond p.val‖ ^ 2 = 1 - ‖sphereFirst p.val‖ ^ 2 :=
        (eq_sub_iff_add_eq).mpr h2
      rw [h3, hs]
      norm_num
    have h5 : ((4 : ℝ) / 5) ^ 2 < (15 : ℝ) / 16 := by norm_num
    have h6 : ((4 : ℝ) / 5) ^ 2 < ‖sphereSecond p.val‖ ^ 2 := by
      rw [h1]
      exact h5
    have h7 : |((4 : ℝ) / 5)| < |‖sphereSecond p.val‖| := sq_lt_sq.mp h6
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5), abs_of_nonneg h0] at h7
    exact h7
  have hy : p ∈ edgeParent := by
    refine ⟨by rw [hs]; norm_num, ?_⟩
    have hre : (sphereSecond p.val).re ≤ 4 / 5 := hpu
    change (sphereSecond p.val).re < ‖sphereSecond p.val‖
    have hk45 : kap = 4 / 5 := rfl
    rw [hk45] at hk
    exact lt_of_le_of_lt hre hk
  set x₀ := edgeInv p.val with hx₀
  have hρ : rho2 x₀ = 1 := by
    rw [hx₀, rho2_edgeInv, hs]
    norm_num
  have hsrc : rho2 x₀ < 4 := by rw [hρ]; norm_num
  have ht0 : tOf (sphereSecond p.val) ∈ Icc (0 : ℝ) 1 :=
    (tOf_mem_Icc_iff_sphereSecondRe_le_kap hy).2 hpu
  have hpt : edgeToW x₀ = p := Subtype.ext (edgeMap_edgeInv hy)
  have hcont : ContinuousAt (fun ε => edgeToW (radPath x₀ ε)) 0 := by
    have h1 : ContinuousAt edgeToW (radPath x₀ 0) := by
      rw [radPath_zero]
      exact continuousOn_edgeToW.continuousAt (isOpen_edgeSource.mem_nhds hsrc)
    exact h1.comp (continuous_radPath x₀).continuousAt
  have htend : Filter.Tendsto (fun ε => edgeToW (radPath x₀ ε)) (nhdsWithin 0 (Ioi 0))
      (nhds p) := by
    have h0 : edgeToW (radPath x₀ 0) = p := by rw [radPath_zero]; exact hpt
    have := hcont.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine htend.frequently ?_
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  have hρε : rho2 (radPath x₀ ε) = (1 + ε) ^ 2 := by
    rw [rho2_radPath, hρ]
    ring
  have hlt : rho2 (radPath x₀ ε) < 4 := by
    rw [hρε]
    nlinarith only [hε.1, hε.2]
  have hpar := edgeToW_mem_parent hlt
  have hseq := sphereFirst_sq_edgeToW hlt
  rw [hρε] at hseq
  have hheight : Models.height (edgeToW (radPath x₀ ε)) = (1 + ε) ^ 2 / 8 - 1 := by
    rw [height_eq_of_first]
    simp only [edgeToW] at hseq ⊢
    rw [hseq]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 := (tOf_mem_Icc_iff_sphereSecondRe_le_kap hpar).1 (by
      rw [tOf_edgeToW hlt, radPath_two]
      have : x₀ 2 = tOf (sphereSecond p.val) := by rw [hx₀, edgeInv_two]
      rw [this]
      exact ht0)
    exact h1
  · rw [hheight]
    nlinarith only [hε.1, hε.2]
  · rw [hheight]
    nlinarith only [hε.1, hε.2]

theorem relInt_edge :
    Topology.relInterior regionOneSet {p | sphereSecondRe p ≤ 4 / 5 ∧ Models.height p ≤ -(7 / 8 : ℝ)} =
      {p | p ∈ regionOneSet ∧ Models.height p < -(7 / 8 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    by_contra hlt
    have hP := interior_subset hx
    have heq : Models.height x.val = -(7 / 8 : ℝ) := le_antisymm hP.2 (not_lt.mp hlt)
    have hfreq := frequently_above_level hP.1 heq
    have hnh : interior ((Subtype.val : regionOneSet → Wc.Carrier) ⁻¹'
        {p | sphereSecondRe p ≤ 4 / 5 ∧ Models.height p ≤ -(7 / 8 : ℝ)}) ∈ nhds x :=
      isOpen_interior.mem_nhds hx
    obtain ⟨V, hV, hVsub⟩ := (mem_nhds_subtype regionOneSet x _).1 hnh
    obtain ⟨y, ⟨hyM, hyh⟩, hyV⟩ := (hfreq.and_eventually hV).exists
    have h1 := interior_subset (hVsub (show (⟨y, hyM⟩ : regionOneSet) ∈ _ from hyV))
    have h2 : Models.height y ≤ -(7 / 8 : ℝ) := h1.2
    linarith
  · rintro ⟨hpM, hlt⟩
    refine ⟨⟨p, hpM⟩, ?_, rfl⟩
    refine mem_interior.2 ⟨{x : regionOneSet | Models.height x.val < -(7 / 8 : ℝ)}, ?_, ?_, hlt⟩
    · intro x hx
      exact ⟨x.2.1, le_of_lt hx⟩
    · exact isOpen_lt (Models.height_continuous.comp continuous_subtype_val) continuous_const

theorem slimSet_eq : (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).slimSet = ∅ :=
  eq_empty_of_forall_notMem fun _x ⟨h, _⟩ =>
    (TopologicalSpace.Opens.mem_bot.mp h).elim

theorem regionTwo_eq_regionOneSet : (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₂ = regionOneSet := by
  change zeroCuspComplement ballZeroDomainsL RadialTorusCores.radialCuspCores \
    Topology.relInterior (zeroCuspComplement ballZeroDomainsL RadialTorusCores.radialCuspCores)
      (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).slimSet = regionOneSet
  rw [slimSet_eq, relInterior_empty, sdiff_empty]
  exact zeroCuspComplement_eq_sphereSecondRe_le_and_height_le

theorem regionThree_eq_sphereSecondRe_le_and_height_mem_Icc : (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₃ =
    {p | sphereSecondRe p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ Models.height p ∧
      Models.height p ≤ -(1 / 4 : ℝ)} := by
  change (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₂ \
    Topology.relInterior (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₂
      (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).edgeSet = _
  rw [regionTwo_eq_regionOneSet, edgeSet_eq, relInt_edge]
  ext p
  constructor
  · rintro ⟨⟨hu, hh⟩, hn⟩
    refine ⟨hu, ?_, hh⟩
    by_contra hc
    exact hn ⟨⟨hu, hh⟩, not_le.mp hc⟩
  · rintro ⟨hu, h1, h2⟩
    exact ⟨⟨hu, h2⟩, fun hn => absurd hn.2 (not_lt.mpr h1)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
