module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRegions
public import DifferentialGeometry.Analysis.Calculus.RegularRegion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance frontierCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance frontier_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem regionOneSet_isClosed : IsClosed regionOneSet :=
  (isClosed_le continuous_uW continuous_const).inter
    (isClosed_le RadialBand.height_continuous continuous_const)

theorem frontier_regionTwo_eq_sphereSecondRe_level_union_height_level : frontier (cutChoice ballZeroDomainsL).M₂ =
    {p | sphereSecondRe p = 4 / 5} ∪ {p | RadialBand.height p = -(1 / 4 : ℝ)} := by
  rw [regionTwo_eq_regionOneSet]
  have hf_gt : ∀ p, sphereSecondRe p = 4 / 5 → ∃ᶠ y in nhds p, 4 / 5 < sphereSecondRe y := by
    intro p hp
    have hr : ratioBall p = 0 := ratioBall_eq_zero_iff.2 hp
    have hip : (𝓡∂ 3).IsInteriorPoint p :=
      isInteriorPoint_of_height (by linarith only [height_lt_of_uW hp])
    have hfreq : ∃ᶠ y in nhds p, ratioBall y < 0 := by
      simpa only [hr] using frequently_lt_of_mfderiv hip (ratioBall_regular p hr)
    exact hfreq.mono fun y hy => by
      have hy' : ratioBall y = 4 / 5 - sphereSecondRe y := rfl
      linarith only [hy, hy']
  have hg_gt : ∀ p, RadialBand.height p = -(1 / 4 : ℝ) →
      ∃ᶠ y in nhds p, -(1 / 4 : ℝ) < RadialBand.height y := by
    intro p hp
    have hip : (𝓡∂ 3).IsInteriorPoint p :=
      isInteriorPoint_of_height (by rw [hp]; norm_num)
    have hreg := RadialBand.carrier_height_regular p
      ⟨by rw [hp]; norm_num, by rw [hp]; norm_num⟩
    simpa only [hp] using frequently_gt_of_mfderiv hip hreg
  exact _root_.DifferentialGeometry.frontier_inter_sublevel_eq_union_levels
    continuous_uW RadialBand.height_continuous
    (fun p hp => height_lt_of_uW hp)
    (fun p hp => uW_lt_kap_of_height hp) hf_gt hg_gt

theorem tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths {w : Wc.Carrier} (hw : w ∈ edgeParent) :
    (tOf (sphereSecond w.val) = 0 ∨ tOf (sphereSecond w.val) = 1) ↔
      sphereSecondRe w = 4 / 5 := by
  have hk := kap_lt_norm_of_edgeParent hw
  have hre : (sphereSecond w.val).re < ‖sphereSecond w.val‖ := hw.2
  have hid := four_t hk hre
  have hl := lam1_pos_of_re_lt_norm_and_kap_lt_norm hre hk
  set t := tOf (sphereSecond w.val) with ht
  have hkap : kap = 4 / 5 := rfl
  have hu : sphereSecondRe w = (sphereSecond w.val).re := rfl
  rw [hu]
  constructor
  · intro h
    have h0 : 4 * t * (1 - t) = 0 := by rcases h with h | h <;> rw [h] <;> ring
    rw [h0] at hid
    have : kap - (sphereSecond w.val).re = 0 := by
      rcases mul_eq_zero.1 hid.symm with h1 | h1
      · exact absurd h1 hl.ne'
      · exact h1
    linarith only [this, hkap]
  · intro h
    have h0 : kap - (sphereSecond w.val).re = 0 := by linarith only [h, hkap]
    rw [h0, mul_zero] at hid
    have h1 : t * (1 - t) = 0 := by linarith only [hid]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (by linarith only [h2])

theorem frequently_sphere_above_level {p : Wc.Carrier} (hpu : sphereSecondRe p = 4 / 5)
    (hh : RadialBand.height p = -(7 / 8 : ℝ)) :
    ∃ᶠ y in nhds p, sphereSecondRe y = 4 / 5 ∧ -(7 / 8 : ℝ) < RadialBand.height y := by
  have hs : ‖sphereFirst p.val‖ ^ 2 = 1 / 16 := by
    rw [height_eq_of_first] at hh
    linarith only [hh]
  have hn := norm_sphereFirst_sq_add p.val
  have hk : kap < ‖sphereSecond p.val‖ := by
    have h0 := norm_nonneg (sphereSecond p.val)
    have h1 : ‖sphereSecond p.val‖ ^ 2 = 15 / 16 := by linarith only [hn, hs]
    rw [kap]
    nlinarith only [h0, h1]
  have hy : p ∈ edgeParent := by
    refine ⟨by linarith only [hs], ?_⟩
    have : (sphereSecond p.val).re = 4 / 5 := hpu
    rw [kap] at hk
    rw [this]
    exact hk
  set x₀ := edgeInv p.val with hx₀
  have hρ : rho2 x₀ = 1 := by
    rw [hx₀, rho2_edgeInv, hs]
    norm_num
  have hsrc : rho2 x₀ < 4 := by rw [hρ]; norm_num
  have ht0 : tOf (sphereSecond p.val) = 0 ∨ tOf (sphereSecond p.val) = 1 :=
    (tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths hy).2 hpu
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
    rw [rho2_radPath, hρ, mul_one]
  have hlt : rho2 (radPath x₀ ε) < 4 := by
    rw [hρε]
    nlinarith only [hε.1, hε.2]
  have hpar := edgeToW_mem_parent hlt
  have hseq := sphereFirst_sq_edgeToW hlt
  rw [hρε] at hseq
  have hheight : RadialBand.height (edgeToW (radPath x₀ ε)) = (1 + ε) ^ 2 / 8 - 1 := by
    rw [height_eq_of_first]
    simp only [edgeToW] at hseq ⊢
    rw [hseq]
    ring
  refine ⟨?_, ?_⟩
  · refine (tOf_eq_zero_or_one_iff_sphereSecondRe_eq_four_fifths hpar).1 ?_
    rw [tOf_edgeToW hlt, radPath_two]
    have : x₀ 2 = tOf (sphereSecond p.val) := by rw [hx₀, edgeInv_two]
    rw [this]
    exact ht0
  · rw [hheight]
    nlinarith only [hε.1, hε.2]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
