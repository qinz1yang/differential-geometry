module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.Calculus.Derivative.Monotonicity
public import DifferentialGeometry.Analysis.Calculus.LipschitzFamily
public import DifferentialGeometry.Analysis.Complex.Ray
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexCurve
public import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialChartEmbedding
public import DifferentialGeometry.Topology.PlanarJordan.BoundaryGermExtension
public import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
public import DifferentialGeometry.Topology.PlanarJordan.CoreReplacement
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsCornerGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsCornerInf
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsCornerZero
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsFoldTopology

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsCornerMaps

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem normSq_sub_half_lt_iff {w : ℂ} (hw : 0 < w.im) :
    Complex.normSq (w - 1 / 2) < 1 / 4 ↔ PantsBridges.holeX w.re w.im < -(1 / 4) := by
  have hs : 0 < w.re ^ 2 + w.im ^ 2 := by positivity
  rw [Complex.normSq_apply, PantsBridges.holeX, div_lt_iff₀ (by positivity)]
  simp only [Complex.sub_re, Complex.sub_im]
  norm_num
  constructor <;> intro h <;> nlinarith

theorem normSq_lt_iff_holeX_half {w : ℂ} (hw : 0 < w.im) :
    Complex.normSq w < 1 / 4 ↔ PantsBridges.holeX (1 / 2 - w.re) w.im < -(1 / 4) := by
  have hs : 0 < (1 / 2 - w.re) ^ 2 + w.im ^ 2 := by positivity
  rw [Complex.normSq_apply, PantsBridges.holeX, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem continuousAt_heightOne {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (fun w : ℂ => PantsBridges.heightOne w.re w.im) z := by
  unfold PantsBridges.heightOne
  have hre : Continuous fun w : ℂ => w.re := Complex.continuous_re
  have him : Continuous fun w : ℂ => w.im := Complex.continuous_im
  have h : 4 * (z.re ^ 2 + z.im ^ 2) ≠ 0 := by positivity
  fun_prop (disch := exact h)

theorem continuousAt_heightHalf {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (fun w : ℂ => PantsBridges.heightOne (1 / 2 - w.re) w.im) z := by
  unfold PantsBridges.heightOne
  have hre : Continuous fun w : ℂ => w.re := Complex.continuous_re
  have him : Continuous fun w : ℂ => w.im := Complex.continuous_im
  have h : 4 * ((1 / 2 - z.re) ^ 2 + z.im ^ 2) ≠ 0 := by positivity
  fun_prop (disch := exact h)

theorem continuousAt_holeX {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (fun w : ℂ => PantsBridges.holeX w.re w.im) z := by
  unfold PantsBridges.holeX
  have hre : Continuous fun w : ℂ => w.re := Complex.continuous_re
  have him : Continuous fun w : ℂ => w.im := Complex.continuous_im
  have h : 4 * (z.re ^ 2 + z.im ^ 2) ≠ 0 := by positivity
  fun_prop (disch := exact h)

theorem continuous_wallTwo : Continuous fun w : ℂ => PantsBridges.wallTwo w.re w.im := by
  unfold PantsBridges.wallTwo
  fun_prop

theorem foldLens_foldMirror (z : ℂ) : foldLens (foldMirror z) ↔ foldLens z := by
  have h1 : Complex.normSq (foldMirror z) = Complex.normSq (z - 1 / 2) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, foldMirror_re, foldMirror_im]
    simp only [Complex.sub_re, Complex.sub_im]
    norm_num
    ring
  have h2 : Complex.normSq (foldMirror z - 1 / 2) = Complex.normSq z := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, foldMirror_re, foldMirror_im]
    norm_num
  unfold foldLens
  rw [foldMirror_re, foldMirror_im, wallTwo_mirror, h1, h2]
  tauto

theorem heightOne_foldMirror (z : ℂ) :
    PantsBridges.heightOne (foldMirror z).re (foldMirror z).im = PantsBridges.heightOne (1 / 2 - z.re) z.im := by
  rw [foldMirror_re, foldMirror_im]

theorem heightHalf_foldMirror (z : ℂ) :
    PantsBridges.heightOne (1 / 2 - (foldMirror z).re) (foldMirror z).im = PantsBridges.heightOne z.re z.im := by
  rw [foldMirror_re, foldMirror_im, sub_sub_cancel]

theorem foldMap_foldMirror {z : ℂ} (hz : 0 < z.im) :
    foldMap (foldMirror z) = -(starRingEnd ℂ) (foldMap z) := by
  by_cases h0 : 3 / 5 < PantsBridges.heightOne z.re z.im
  · have hh := heightHalf_lt_of_heightOne (x := z.re) hz (by linarith)
    rw [foldMap_of_heightOne h0, foldMap_of_heightHalf (by rw [heightOne_foldMirror]; linarith)
      (by rw [heightHalf_foldMirror]; exact h0), cornerHalf, foldMirror_foldMirror]
  · by_cases hh : 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im
    · rw [foldMap_of_heightHalf h0 hh,
        foldMap_of_heightOne (by rw [heightOne_foldMirror]; exact hh), cornerHalf]
      simp
    · by_cases hl : foldLens z
      · rw [foldMap_of_lens h0 hh hl, foldMap_of_lens (by rw [heightOne_foldMirror]; exact hh)
          (by rw [heightHalf_foldMirror]; exact h0) ((foldLens_foldMirror z).2 hl)]
        exact PantsBridgeTwo.bridgeTwo_mirror z
      · rw [foldMap_of_not_lens h0 hh hl, foldMap_of_not_lens
          (by rw [heightOne_foldMirror]; exact hh) (by rw [heightHalf_foldMirror]; exact h0)
          (fun h => hl ((foldLens_foldMirror z).1 h))]
        exact cornerInf_foldMirror z

theorem continuous_foldMirror : Continuous foldMirror := by
  unfold foldMirror
  fun_prop

theorem eventuallyEq_of_foldMirror {Φ Ψ : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (h : foldMap =ᶠ[𝓝 (foldMirror z)] Φ)
    (hΨ : ∀ w, Ψ w = -(starRingEnd ℂ) (Φ (foldMirror w))) : foldMap =ᶠ[𝓝 z] Ψ := by
  have ht : Filter.Tendsto foldMirror (𝓝 z) (𝓝 (foldMirror z)) :=
    continuous_foldMirror.continuousAt
  have h1 := ht.eventually h
  have h2 : ∀ᶠ w in 𝓝 z, 0 < w.im := Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
  filter_upwards [h1, h2] with w hw hwi
  rw [hΨ, ← hw, foldMap_foldMirror hwi]
  simp

theorem foldMap_local_of_heightOne {z : ℂ} (hz : 0 < z.im)
    (hout : (12 / 125) ^ 2 < (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2)
    (h : 3 / 5 ≤ PantsBridges.heightOne z.re z.im) :
    (599 / 1000 < PantsBridges.heightOne z.re z.im ∧ foldMap =ᶠ[𝓝 z] cornerZero) ∨
      foldMap =ᶠ[𝓝 z] PantsBridges.bridgeTwo ∨ foldMap =ᶠ[𝓝 z] cornerInf := by
  have him : ∀ᶠ w in 𝓝 z, 0 < w.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
  have hh0 : PantsBridges.heightOne (1 / 2 - z.re) z.im < 599 / 1000 :=
    heightHalf_lt_of_heightOne hz (by linarith)
  have hhn : ∀ᶠ w in 𝓝 z, PantsBridges.heightOne (1 / 2 - w.re) w.im < 3 / 5 :=
    (continuousAt_heightHalf hz).eventually (gt_mem_nhds (by linarith))
  have h0n : ∀ᶠ w in 𝓝 z, 599 / 1000 < PantsBridges.heightOne w.re w.im :=
    (continuousAt_heightOne hz).eventually (lt_mem_nhds (by linarith))
  rcases lt_or_eq_of_le h with hlt | heq
  · left
    refine ⟨by linarith, ?_⟩
    filter_upwards [(continuousAt_heightOne hz).eventually (lt_mem_nhds hlt)] with w hw
    exact foldMap_of_heightOne hw
  rcases horocycle_zero_cases hz heq.symm hout with ⟨hX, hx, hy, hw⟩ | ⟨hX, hw, hX'⟩
  · right; right
    have hXn : ∀ᶠ w in 𝓝 z, -(31 / 100) < PantsBridges.holeX w.re w.im :=
      (continuousAt_holeX hz).eventually (lt_mem_nhds (by linarith))
    have hxn : ∀ᶠ w in 𝓝 z, w.re < 23 / 100 :=
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by linarith))
    have hyn : ∀ᶠ w in 𝓝 z, w.im < 12 / 25 :=
      Complex.continuous_im.continuousAt.eventually (gt_mem_nhds (by linarith))
    have hln : ∀ᶠ w in 𝓝 z, ¬ foldLens w := by
      rcases hw with hw | hw
      · filter_upwards [continuous_wallTwo.continuousAt.eventually (lt_mem_nhds
          (show (1 / 25 : ℝ) < PantsBridges.wallTwo z.re z.im by linarith))] with w hw' hl
        exact absurd hl.1 (not_lt.2 hw'.le)
      · filter_upwards [(continuousAt_holeX hz).eventually (lt_mem_nhds hw), him] with w hw' hwi hl
        exact absurd ((normSq_sub_half_lt_iff hwi).1 hl.2.2) (not_lt.2 hw'.le)
    filter_upwards [him, hhn, h0n, hXn, hxn, hyn, hln] with w hwi hwh hw0 hwX hwx hwy hwl
    by_cases h0w : 3 / 5 < PantsBridges.heightOne w.re w.im
    · rw [foldMap_of_heightOne h0w, cornerZero_eq_bridgeZero hwi hw0 hwX.le,
        cornerInf_eq_bridgeZero hwi hwx.le hwy.le]
    · exact foldMap_of_not_lens h0w (not_lt.2 hwh.le) hwl
  · right; left
    have hXn : ∀ᶠ w in 𝓝 z, PantsBridges.holeX w.re w.im < -(35 / 100) :=
      (continuousAt_holeX hz).eventually (gt_mem_nhds (by linarith))
    have hwn : ∀ᶠ w in 𝓝 z, PantsBridges.wallTwo w.re w.im < 1 / 25 :=
      continuous_wallTwo.continuousAt.eventually (gt_mem_nhds (by linarith))
    have hns : Complex.normSq z < 1 / 4 := by
      have hs : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
      have e1 : z.re ^ 2 + z.im ^ 2 = 5 / 12 * z.im := by
        have := heq
        unfold PantsBridges.heightOne at this
        field_simp at this
        linarith
      rw [Complex.normSq_apply]
      nlinarith
    have hnn : ∀ᶠ w in 𝓝 z, Complex.normSq w < 1 / 4 :=
      Complex.continuous_normSq.continuousAt.eventually (gt_mem_nhds hns)
    filter_upwards [him, hhn, hXn, hwn, hnn] with w hwi hwh hwX hww hwn
    by_cases h0w : 3 / 5 < PantsBridges.heightOne w.re w.im
    · rw [foldMap_of_heightOne h0w, cornerZero_eq_bridgeTwo hwi hwX.le]
    · exact foldMap_of_lens h0w (not_lt.2 hwh.le) ⟨hww, hwn,
        (normSq_sub_half_lt_iff hwi).2 (by linarith)⟩

theorem foldMap_local {z : ℂ} (hz : 0 < z.im)
    (hout : (12 / 125) ^ 2 < (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2) :
    (599 / 1000 < PantsBridges.heightOne z.re z.im ∧ foldMap =ᶠ[𝓝 z] cornerZero) ∨
      (599 / 1000 < PantsBridges.heightOne (1 / 2 - z.re) z.im ∧ foldMap =ᶠ[𝓝 z] cornerHalf) ∨
        foldMap =ᶠ[𝓝 z] PantsBridges.bridgeTwo ∨ foldMap =ᶠ[𝓝 z] cornerInf := by
  by_cases h0 : 3 / 5 ≤ PantsBridges.heightOne z.re z.im
  · rcases foldMap_local_of_heightOne hz hout h0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  by_cases hh : 3 / 5 ≤ PantsBridges.heightOne (1 / 2 - z.re) z.im
  · have hMz : 0 < (foldMirror z).im := by rw [foldMirror_im]; exact hz
    have hMout : (12 / 125) ^ 2 < ((foldMirror z).re - 1 / 4) ^ 2 +
        ((foldMirror z).im - 37 / 100) ^ 2 := by
      rw [foldMirror_re, foldMirror_im]
      nlinarith
    rcases foldMap_local_of_heightOne hMz hMout (by rw [heightOne_foldMirror]; exact hh) with
      ⟨h1, h2⟩ | h | h
    · refine Or.inr (Or.inl ⟨by rw [← heightOne_foldMirror]; exact h1, ?_⟩)
      exact eventuallyEq_of_foldMirror hz h2 fun w => rfl
    · refine Or.inr (Or.inr (Or.inl ?_))
      refine eventuallyEq_of_foldMirror hz h fun w => ?_
      rw [foldMirror, PantsBridgeTwo.bridgeTwo_mirror]
      simp
    · refine Or.inr (Or.inr (Or.inr ?_))
      refine eventuallyEq_of_foldMirror hz h fun w => ?_
      rw [cornerInf_foldMirror]
      simp
  push Not at h0 hh
  have h0n : ∀ᶠ w in 𝓝 z, ¬ 3 / 5 < PantsBridges.heightOne w.re w.im :=
    ((continuousAt_heightOne hz).eventually (gt_mem_nhds h0)).mono fun w hw => not_lt.2 hw.le
  have hhn : ∀ᶠ w in 𝓝 z, ¬ 3 / 5 < PantsBridges.heightOne (1 / 2 - w.re) w.im :=
    ((continuousAt_heightHalf hz).eventually (gt_mem_nhds hh)).mono fun w hw => not_lt.2 hw.le
  have hns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hns' : Complex.normSq (z - 1 / 2) = (z.re - 1 / 2) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    norm_num
    ring
  by_cases hin : PantsBridges.wallTwo z.re z.im < 1 / 25 ∧ Complex.normSq z < 1 / 4 ∧
      Complex.normSq (z - 1 / 2) < 1 / 4
  · refine Or.inr (Or.inr (Or.inl ?_))
    have hl : ∀ᶠ w in 𝓝 z, foldLens w :=
      (continuous_wallTwo.continuousAt.eventually (gt_mem_nhds hin.1)).and
        ((Complex.continuous_normSq.continuousAt.eventually (gt_mem_nhds hin.2.1)).and
          ((Complex.continuous_normSq.comp
            (continuous_id.sub continuous_const)).continuousAt.eventually
              (gt_mem_nhds hin.2.2)))
    filter_upwards [h0n, hhn, hl] with w hw0 hwh hwl
    exact foldMap_of_lens hw0 hwh hwl
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hout' : 1 / 25 < PantsBridges.wallTwo z.re z.im ∨ 1 / 4 < Complex.normSq z ∨
        1 / 4 < Complex.normSq (z - 1 / 2) := by
      by_contra hc
      push Not at hc
      obtain ⟨hw, hn1, hn2⟩ := hc
      rcases lt_or_eq_of_le hn1 with hn1 | hn1
      · rcases lt_or_eq_of_le hn2 with hn2 | hn2
        · rcases lt_or_eq_of_le hw with hw | hw
          · exact hin ⟨hw, hn1, hn2⟩
          · have := lens_arc_inside hz hw (by rw [← hns]; exact hn1) (by rw [← hns']; exact hn2)
              h0.le hh.le
            linarith
        · have hq : (1 / 2 - z.re) ^ 2 + z.im ^ 2 = 1 / 4 := by rw [← hn2, hns']; ring
          have := lens_boundary_heightHalf hz hq (by rw [wallTwo_mirror]; exact hw)
          rw [sub_sub_cancel] at this
          linarith
      · have := lens_boundary_heightHalf hz (by rw [← hn1, hns]) hw
        linarith
    have hl : ∀ᶠ w in 𝓝 z, ¬ foldLens w := by
      rcases hout' with h1 | h1 | h1
      · filter_upwards [continuous_wallTwo.continuousAt.eventually (lt_mem_nhds h1)] with w hw hl
        exact absurd hl.1 (not_lt.2 hw.le)
      · filter_upwards [Complex.continuous_normSq.continuousAt.eventually (lt_mem_nhds h1)]
          with w hw hl
        exact absurd hl.2.1 (not_lt.2 hw.le)
      · filter_upwards [(Complex.continuous_normSq.comp
          (continuous_id.sub continuous_const)).continuousAt.eventually (lt_mem_nhds h1)]
          with w hw hl
        exact absurd hl.2.2 (not_lt.2 hw.le)
    filter_upwards [h0n, hhn, hl] with w hw0 hwh hwl
    exact foldMap_of_not_lens hw0 hwh hwl

theorem contDiffAt_foldMap {z : ℂ} (hz : 0 < z.im)
    (hout : (12 / 125) ^ 2 < (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2) :
    ContDiffAt ℝ ∞ foldMap z := by
  rcases foldMap_local hz hout with ⟨h1, h⟩ | ⟨h1, h⟩ | h | h
  · exact (contDiffAt_cornerZero hz h1).congr_of_eventuallyEq h
  · exact (contDiffAt_cornerHalf hz h1).congr_of_eventuallyEq h
  · exact (PantsBridgeTwo.contDiffAt_bridgeTwo hz).congr_of_eventuallyEq h
  · exact (contDiffAt_cornerInf hz).congr_of_eventuallyEq h

theorem det_fderiv_foldMap_ne_zero {z : ℂ} (hz : 0 < z.im)
    (hout : (12 / 125) ^ 2 < (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2) :
    (fderiv ℝ foldMap z).det ≠ 0 := by
  rcases foldMap_local hz hout with ⟨h1, h⟩ | ⟨h1, h⟩ | h | h
  · rw [h.fderiv_eq]; exact det_fderiv_cornerZero_ne_zero hz h1
  · rw [h.fderiv_eq]; exact det_fderiv_cornerHalf_ne_zero hz h1
  · rw [h.fderiv_eq]; exact det_fderiv_bridgeTwo_ne_zero hz
  · rw [h.fderiv_eq]; exact det_fderiv_cornerInf_ne_zero hz

private theorem conj_three_halves : (starRingEnd ℂ) (3 / 2 : ℂ) = 3 / 2 := by
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]

theorem norm_bridgeZero_sub {z : ℂ} (hz : 0 < z.im) :
    ‖PantsBridges.bridgeZero z - 3 / 2‖ = PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) := by
  have h := PantsBridges.bridgeRe0_sub_sq_add_bridgeIm0_sq (x := z.re) hz
  have hs : 0 < PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) := by
    linarith [PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne z.re z.im)]
  have h2 : ‖PantsBridges.bridgeZero z - 3 / 2‖ ^ 2 = PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← h]
    simp [PantsBridges.bridgeZero_re, PantsBridges.bridgeZero_im]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) hs.le).1 h2

theorem norm_bridgeTwo_sub {z : ℂ} (hz : 0 < z.im) :
    ‖PantsBridges.bridgeTwo z - 3 / 2‖ = PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) := by
  have h := PantsBridges.bridgeRe2_sub_sq_add_bridgeIm2_sq (x := z.re) hz
  have hs : 0 < PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) := by
    linarith [PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne z.re z.im)]
  have h2 : ‖PantsBridges.bridgeTwo z - 3 / 2‖ ^ 2 = PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← h]
    simp [PantsBridges.bridgeTwo_re, PantsBridges.bridgeTwo_im]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) hs.le).1 h2

theorem norm_bridgeTwo_add {z : ℂ} (hz : 0 < z.im) :
    ‖PantsBridges.bridgeTwo z + 3 / 2‖ = PantsBridges.bridgeSigma (PantsBridges.heightOne (1 / 2 - z.re) z.im) := by
  have h := PantsBridges.bridgeRe2_add_sq_add_bridgeIm2_sq (x := z.re) hz
  have hs : 0 < PantsBridges.bridgeSigma (PantsBridges.heightOne (1 / 2 - z.re) z.im) := by
    linarith [PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne (1 / 2 - z.re) z.im)]
  have h2 : ‖PantsBridges.bridgeTwo z + 3 / 2‖ ^ 2 = PantsBridges.bridgeSigma (PantsBridges.heightOne (1 / 2 - z.re) z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← h]
    simp [PantsBridges.bridgeTwo_re, PantsBridges.bridgeTwo_im]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) hs.le).1 h2

theorem norm_bridgeTwo_le {z : ℂ} (hz : 0 < z.im) : ‖PantsBridges.bridgeTwo z‖ ≤ 2 := by
  have h1 := norm_bridgeTwo_sub hz
  have h2 := norm_bridgeTwo_add hz
  have hs1 := PantsBridges.bridgeSigma_le (PantsBridges.heightOne z.re z.im)
  have hs2 := PantsBridges.bridgeSigma_le (PantsBridges.heightOne (1 / 2 - z.re) z.im)
  have hpar : 2 * ‖PantsBridges.bridgeTwo z‖ ^ 2 =
      ‖PantsBridges.bridgeTwo z - 3 / 2‖ ^ 2 + ‖PantsBridges.bridgeTwo z + 3 / 2‖ ^ 2 - 9 / 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hn := norm_nonneg (PantsBridges.bridgeTwo z)
  have hl1 := PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne z.re z.im)
  have hl2 := PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne (1 / 2 - z.re) z.im)
  rw [h1, h2] at hpar
  have hq : ‖PantsBridges.bridgeTwo z‖ ^ 2 ≤ 4 := by nlinarith
  nlinarith

theorem norm_cornerHalf_add (z : ℂ) :
    ‖cornerHalf z + 3 / 2‖ = PantsBridges.bridgeSigma (PantsBridges.heightOne (1 / 2 - z.re) z.im) := by
  have h := norm_cornerZero_sub (foldMirror z)
  rw [foldMirror_re, foldMirror_im] at h
  rw [← h, cornerHalf, show -(starRingEnd ℂ) (cornerZero (foldMirror z)) + 3 / 2 =
    -(starRingEnd ℂ) (cornerZero (foldMirror z) - 3 / 2) by rw [map_sub, conj_three_halves]; ring,
    norm_neg, Complex.norm_conj]

def foldOuter : Set ℂ :=
  {z | z ∈ triangleSet ∧ (12 / 125) ^ 2 ≤ (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2}

theorem holeX_mem_of_mem_triangleSet {z : ℂ} (hz : z ∈ triangleSet) :
    -(1 / 2) ≤ PantsBridges.holeX z.re z.im ∧ PantsBridges.holeX z.re z.im ≤ 0 := by
  obtain ⟨hy, h0, h1, hw⟩ := hz
  have hs : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  unfold PantsBridges.holeX
  unfold PantsBridges.wallTwo at hw
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

def pantsPlus : Set ℂ := {u | planarFunction 3 u < 0 ∧ 0 ≤ u.im}

def triangleInterior : Set ℂ :=
  {w | 0 < w.im ∧ 0 < w.re ∧ w.re < 1 / 2 ∧ 0 < PantsBridges.wallTwo w.re w.im}

theorem triangleInterior_subset : triangleInterior ⊆ triangleSet := by
  intro w h
  exact ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem foldMirror_mem_triangleSet {z : ℂ} (hz : z ∈ triangleSet) : foldMirror z ∈ triangleSet := by
  obtain ⟨hy, h0, h1, hw⟩ := hz
  refine ⟨by rw [foldMirror_im]; exact hy, by rw [foldMirror_re]; linarith,
    by rw [foldMirror_re]; linarith, ?_⟩
  rw [foldMirror_re, foldMirror_im, wallTwo_mirror]
  exact hw

theorem foldMirror_mem_triangleInterior {z : ℂ} (hz : z ∈ triangleInterior) :
    foldMirror z ∈ triangleInterior := by
  obtain ⟨hy, h0, h1, hw⟩ := hz
  refine ⟨by rw [foldMirror_im]; exact hy, by rw [foldMirror_re]; linarith,
    by rw [foldMirror_re]; linarith, ?_⟩
  rw [foldMirror_re, foldMirror_im, wallTwo_mirror]
  exact hw

theorem holeX_mem_of_mem_triangleInterior {z : ℂ} (hz : z ∈ triangleInterior) :
    -(1 / 2) < PantsBridges.holeX z.re z.im ∧ PantsBridges.holeX z.re z.im < 0 := by
  obtain ⟨hy, h0, h1, hw⟩ := hz
  have hs : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  unfold PantsBridges.holeX
  unfold PantsBridges.wallTwo at hw
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem neg_conj_mem_pantsPlus_iff (u : ℂ) : -(starRingEnd ℂ) u ∈ pantsPlus ↔ u ∈ pantsPlus := by
  have e1 : ‖-(starRingEnd ℂ) u‖ = ‖u‖ := by rw [norm_neg, Complex.norm_conj]
  have e2 : ‖-(starRingEnd ℂ) u - 3 / 2‖ = ‖u + 3 / 2‖ := by
    rw [show -(starRingEnd ℂ) u - 3 / 2 = -(starRingEnd ℂ) (u + 3 / 2) by
      rw [map_add, conj_three_halves]; ring, norm_neg, Complex.norm_conj]
  have e3 : ‖-(starRingEnd ℂ) u + 3 / 2‖ = ‖u - 3 / 2‖ := by
    rw [show -(starRingEnd ℂ) u + 3 / 2 = -(starRingEnd ℂ) (u - 3 / 2) by
      rw [map_sub, conj_three_halves]; ring, norm_neg, Complex.norm_conj]
  unfold pantsPlus
  simp only [Set.mem_ofPred_eq, planarFunction_three_neg_iff, e1, e2, e3, Complex.neg_im,
    Complex.conj_im, neg_neg]
  tauto

theorem cornerZero_mem_pantsPlus {z : ℂ} (hz : z ∈ triangleSet) (h0 : 3 / 5 < PantsBridges.heightOne z.re z.im) :
    cornerZero z ∈ pantsPlus := by
  have hy := hz.1
  obtain ⟨hX0, hX1⟩ := holeX_mem_of_mem_triangleSet hz
  have hσ := bridgeSigma_three_fifths_lt
  have hn := norm_cornerZero_sub z
  have hlt : PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) < PantsBridges.bridgeSigma (3 / 5) :=
    strictAntiOn_bridgeSigma (by norm_num : (3 / 5 : ℝ) ∈ Set.Ici 0)
      (show PantsBridges.heightOne z.re z.im ∈ Set.Ici 0 from (PantsBridges.heightOne_pos hy).le) h0
  have hhalf := PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne z.re z.im)
  refine ⟨(planarFunction_three_neg_iff _).2 ⟨?_, by linarith, ?_⟩,
    cornerZero_im_nonneg hy (by linarith) hX0 hX1⟩
  · have := norm_add_le (cornerZero z - 3 / 2) (3 / 2 : ℂ)
    simp only [sub_add_cancel] at this
    have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
    linarith
  · have := norm_sub_le (cornerZero z + 3 / 2) (cornerZero z - 3 / 2)
    have h3 : cornerZero z + 3 / 2 - (cornerZero z - 3 / 2) = 3 := by ring
    rw [h3] at this
    have h33 : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith

theorem bridgeTwo_mem_pantsPlus {z : ℂ} (hz : z ∈ triangleSet) : PantsBridges.bridgeTwo z ∈ pantsPlus := by
  have hy := hz.1
  refine ⟨(planarFunction_three_neg_iff _).2 ⟨by linarith [norm_bridgeTwo_le hy], ?_, ?_⟩, ?_⟩
  · rw [norm_bridgeTwo_sub hy]; exact PantsBridges.half_lt_bridgeSigma _
  · rw [norm_bridgeTwo_add hy]; exact PantsBridges.half_lt_bridgeSigma _
  · rw [PantsBridges.bridgeTwo_im, PantsBridges.bridgeIm2]
    exact mul_nonneg hz.2.2.2 (Real.sqrt_nonneg _)

theorem cornerInf_mem_pantsPlus {z : ℂ} (hz : z ∈ triangleSet) : cornerInf z ∈ pantsPlus := by
  have hy := hz.1
  have hn := norm_cornerInf hy
  have h2 := two_lt_foldRho hy
  have h3 := foldRho_lt_three hy.le
  refine ⟨(planarFunction_three_neg_iff _).2 ⟨by linarith, ?_, ?_⟩,
    cornerInf_im_nonneg hy hz.2.1 hz.2.2.1⟩
  · have := norm_sub_norm_le (cornerInf z) (3 / 2 : ℂ)
    have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
    linarith
  · have := norm_sub_norm_le (cornerInf z) (-(3 / 2) : ℂ)
    rw [sub_neg_eq_add] at this
    have h32 : ‖(-(3 / 2) : ℂ)‖ = 3 / 2 := by norm_num
    linarith

theorem foldMap_mem_pantsPlus {z : ℂ} (hz : z ∈ triangleSet) : foldMap z ∈ pantsPlus := by
  by_cases h0 : 3 / 5 < PantsBridges.heightOne z.re z.im
  · rw [foldMap_of_heightOne h0]
    exact cornerZero_mem_pantsPlus hz h0
  by_cases hh : 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im
  · rw [foldMap_of_heightHalf h0 hh, cornerHalf, neg_conj_mem_pantsPlus_iff]
    exact cornerZero_mem_pantsPlus (foldMirror_mem_triangleSet hz)
      (by rw [heightOne_foldMirror]; exact hh)
  by_cases hl : foldLens z
  · rw [foldMap_of_lens h0 hh hl]
    exact bridgeTwo_mem_pantsPlus hz
  · rw [foldMap_of_not_lens h0 hh hl]
    exact cornerInf_mem_pantsPlus hz

theorem foldMap_im_pos {z : ℂ} (hz : z ∈ triangleInterior) : 0 < (foldMap z).im := by
  have hy := hz.1
  by_cases h0 : 3 / 5 < PantsBridges.heightOne z.re z.im
  · rw [foldMap_of_heightOne h0]
    obtain ⟨hX0, hX1⟩ := holeX_mem_of_mem_triangleInterior hz
    exact cornerZero_im_pos hy (by linarith) hX0 hX1
  by_cases hh : 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im
  · rw [foldMap_of_heightHalf h0 hh, cornerHalf]
    have hM := foldMirror_mem_triangleInterior hz
    obtain ⟨hX0, hX1⟩ := holeX_mem_of_mem_triangleInterior hM
    have := cornerZero_im_pos hM.1 (by rw [heightOne_foldMirror]; linarith) hX0 hX1
    simpa using this
  by_cases hl : foldLens z
  · rw [foldMap_of_lens h0 hh hl, PantsBridges.bridgeTwo_im, PantsBridges.bridgeIm2]
    exact mul_pos hz.2.2.2 (Real.sqrt_pos.2 (PantsBridges.bridgeTwoImagSq_pos hy))
  · rw [foldMap_of_not_lens h0 hh hl]
    exact cornerInf_im_pos hy hz.2.1 hz.2.2.1

theorem angleTwoHole_mem (x y : ℝ) :
    Real.pi / 2 < PantsBridges.angleTwoHole x y ∧ PantsBridges.angleTwoHole x y < 3 * Real.pi / 2 := by
  unfold PantsBridges.angleTwoHole
  have h1 := Real.neg_pi_div_two_lt_arctan (PantsBridges.bridgeIm2 x y / (3 / 2 - PantsBridges.bridgeRe2 x y))
  have h2 := Real.arctan_lt_pi_div_two (PantsBridges.bridgeIm2 x y / (3 / 2 - PantsBridges.bridgeRe2 x y))
  constructor <;> linarith

theorem bridgeTwo_injOn : Set.InjOn PantsBridges.bridgeTwo {z : ℂ | 0 < z.im} := by
  intro z hz z' hz' heq
  have hz0 : 0 < z.im := hz
  have hz0' : 0 < z'.im := hz'
  have hY : PantsBridges.heightOne z.re z.im = PantsBridges.heightOne z'.re z'.im := by
    have h1 := norm_bridgeTwo_sub hz0
    have h2 := norm_bridgeTwo_sub hz0'
    rw [heq, h2] at h1
    exact strictAntiOn_bridgeSigma.injOn (show PantsBridges.heightOne z'.re z'.im ∈ Set.Ici 0 from
      (PantsBridges.heightOne_pos hz0').le) (show PantsBridges.heightOne z.re z.im ∈ Set.Ici 0 from
      (PantsBridges.heightOne_pos hz0).le) h1 |>.symm
  set Y := PantsBridges.heightOne z.re z.im with hYdef
  have hYpos : 0 < Y := PantsBridges.heightOne_pos hz0
  have hp := PantsBridgeTwo.bridgeTwo_sub_eq_polar hz0
  have hp' := PantsBridgeTwo.bridgeTwo_sub_eq_polar hz0'
  rw [heq, hp', ← hY] at hp
  have hσ : (PantsBridges.bridgeSigma Y : ℂ) ≠ 0 := by
    have := PantsBridges.half_lt_bridgeSigma Y
    exact_mod_cast (by linarith : PantsBridges.bridgeSigma Y ≠ 0)
  have hexp := (mul_left_cancel₀ hσ hp).symm
  have hang : PantsBridges.angleTwoHole z.re z.im = PantsBridges.angleTwoHole z'.re z'.im := by
    refine DifferentialGeometry.Geometry.exp_I_inj hexp ?_
    obtain ⟨a1, a2⟩ := angleTwoHole_mem z.re z.im
    obtain ⟨b1, b2⟩ := angleTwoHole_mem z'.re z'.im
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have hg := _root_.DifferentialGeometry.Analysis.strictAnti_of_hasDerivAt_neg
    (fun t => PantsBridgeTwo.exists_hasDerivAt_angleTwoHole (X := t) hYpos)
  obtain ⟨e1, e2⟩ := PantsBridges.holeInv_holeX (x := z.re) hz0
  obtain ⟨f1, f2⟩ := PantsBridges.holeInv_holeX (x := z'.re) hz0'
  rw [← hY] at f1 f2
  have hX : PantsBridges.holeX z.re z.im = PantsBridges.holeX z'.re z'.im := by
    apply hg.injective
    simp only
    rw [e1, e2, f1, f2]
    exact hang
  apply Complex.ext
  · rw [← e1, ← f1, hX]
  · rw [← e2, ← f2, hX]

theorem bridgeSigma_le_of_le {t : ℝ} (h0 : 0 < t) (h : t ≤ 3 / 5) :
    PantsBridges.bridgeSigma (3 / 5) ≤ PantsBridges.bridgeSigma t :=
  strictAntiOn_bridgeSigma.antitoneOn (show t ∈ Set.Ici 0 from h0.le)
    (show (3 / 5 : ℝ) ∈ Set.Ici 0 by norm_num) h

theorem three_halves_lt_norm_bridgeZero_add {z : ℂ} (hz : 0 < z.im) :
    3 / 2 < ‖PantsBridges.bridgeZero z + 3 / 2‖ := by
  have h := Complex.re_le_norm (PantsBridges.bridgeZero z + 3 / 2)
  have hr := PantsBridges.bridgeRe0_pos (x := z.re) hz
  simp only [Complex.add_re, PantsBridges.bridgeZero_re] at h
  norm_num at h
  linarith

theorem cornerInf_bounds {z : ℂ} (hz : z ∈ foldOuter) (h0 : ¬ 3 / 5 < PantsBridges.heightOne z.re z.im)
    (hh : ¬ 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im) (hl : ¬ foldLens z) :
    PantsBridges.bridgeSigma (3 / 5) ≤ ‖cornerInf z - 3 / 2‖ ∧ PantsBridges.bridgeSigma (3 / 5) ≤ ‖cornerInf z + 3 / 2‖ := by
  obtain ⟨⟨hy, hx0, hx1, hw⟩, hR⟩ := hz
  push Not at h0 hh
  have hσ := bridgeSigma_three_fifths_lt
  have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  rcases lt_or_ge (11 / 25) z.im with hyb | hyb
  · have hn := norm_cornerInf hy
    have hmono : foldRho (11 / 25) < foldRho z.im :=
      strictMonoOn_foldRho (show (11 / 25 : ℝ) ∈ Set.Ioi 0 by norm_num) hy hyb
    rw [foldRho_eq_bridgeRho (by norm_num)] at hmono
    have hb := bridgeSigma_add_lt_bridgeRho
    have e1 := norm_sub_norm_le (cornerInf z) (3 / 2 : ℂ)
    have e2 := norm_sub_norm_le (cornerInf z) (-(3 / 2) : ℂ)
    rw [sub_neg_eq_add] at e2
    have h32' : ‖(-(3 / 2) : ℂ)‖ = 3 / 2 := by norm_num
    constructor <;> linarith
  rcases le_or_gt z.re (23 / 100) with hxa | hxa
  · rw [cornerInf_eq_bridgeZero hy hxa (by linarith), norm_bridgeZero_sub hy]
    exact ⟨bridgeSigma_le_of_le (PantsBridges.heightOne_pos hy) h0,
      le_of_lt (lt_trans hσ (three_halves_lt_norm_bridgeZero_add hy))⟩
  rcases le_or_gt (27 / 100) z.re with hxb | hxb
  · have hMy : 0 < (foldMirror z).im := by rw [foldMirror_im]; exact hy
    have hc : cornerInf z = -(starRingEnd ℂ) (cornerInf (foldMirror z)) := by
      have := cornerInf_foldMirror (foldMirror z)
      rw [foldMirror_foldMirror] at this
      exact this
    have hb : cornerInf (foldMirror z) = PantsBridges.bridgeZero (foldMirror z) :=
      cornerInf_eq_bridgeZero hMy (by rw [foldMirror_re]; linarith)
        (by rw [foldMirror_im]; linarith)
    have e1 : ‖cornerInf z - 3 / 2‖ = ‖PantsBridges.bridgeZero (foldMirror z) + 3 / 2‖ := by
      rw [hc, hb, show -(starRingEnd ℂ) (PantsBridges.bridgeZero (foldMirror z)) - 3 / 2 =
        -(starRingEnd ℂ) (PantsBridges.bridgeZero (foldMirror z) + 3 / 2) by
          rw [map_add, conj_three_halves]; ring, norm_neg, Complex.norm_conj]
    have e2 : ‖cornerInf z + 3 / 2‖ = ‖PantsBridges.bridgeZero (foldMirror z) - 3 / 2‖ := by
      rw [hc, hb, show -(starRingEnd ℂ) (PantsBridges.bridgeZero (foldMirror z)) + 3 / 2 =
        -(starRingEnd ℂ) (PantsBridges.bridgeZero (foldMirror z) - 3 / 2) by
          rw [map_sub, conj_three_halves]; ring, norm_neg, Complex.norm_conj]
    rw [e1, e2, norm_bridgeZero_sub hMy, heightOne_foldMirror]
    exact ⟨le_of_lt (lt_trans hσ (three_halves_lt_norm_bridgeZero_add hMy)),
      bridgeSigma_le_of_le (PantsBridges.heightOne_pos hy) hh⟩
  exfalso
  have hw' : 1 / 25 ≤ PantsBridges.wallTwo z.re z.im := by
    by_contra hc
    push Not at hc
    unfold foldLens at hl
    simp only [not_and_or, not_lt] at hl
    rw [Complex.normSq_apply, Complex.normSq_apply] at hl
    simp only [Complex.sub_re, Complex.sub_im] at hl
    norm_num at hl
    unfold PantsBridges.wallTwo at hc hl
    rcases hl with hl | hl | hl
    · linarith
    · nlinarith
    · nlinarith
  have := middle_box_inside hy hxa hxb hyb hw'
  linarith

theorem foldOuter_cases {z : ℂ} (hz : z ∈ foldOuter) :
    (3 / 5 < PantsBridges.heightOne z.re z.im ∧ foldMap z = cornerZero z ∧
        ‖foldMap z - 3 / 2‖ < PantsBridges.bridgeSigma (3 / 5)) ∨
      (3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im ∧ foldMap z = cornerHalf z ∧
        ‖foldMap z + 3 / 2‖ < PantsBridges.bridgeSigma (3 / 5)) ∨
      (foldMap z = PantsBridges.bridgeTwo z ∧ PantsBridges.bridgeSigma (3 / 5) ≤ ‖foldMap z - 3 / 2‖ ∧
        PantsBridges.bridgeSigma (3 / 5) ≤ ‖foldMap z + 3 / 2‖ ∧ ‖foldMap z‖ ≤ 2) ∨
      (foldMap z = cornerInf z ∧ PantsBridges.bridgeSigma (3 / 5) ≤ ‖foldMap z - 3 / 2‖ ∧
        PantsBridges.bridgeSigma (3 / 5) ≤ ‖foldMap z + 3 / 2‖ ∧ 2 < ‖foldMap z‖) := by
  have hy := hz.1.1
  by_cases h0 : 3 / 5 < PantsBridges.heightOne z.re z.im
  · refine Or.inl ⟨h0, foldMap_of_heightOne h0, ?_⟩
    rw [foldMap_of_heightOne h0, norm_cornerZero_sub]
    exact strictAntiOn_bridgeSigma (show (3 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show PantsBridges.heightOne z.re z.im ∈ Set.Ici 0 from (PantsBridges.heightOne_pos hy).le) h0
  by_cases hh : 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im
  · refine Or.inr (Or.inl ⟨hh, foldMap_of_heightHalf h0 hh, ?_⟩)
    rw [foldMap_of_heightHalf h0 hh, norm_cornerHalf_add]
    exact strictAntiOn_bridgeSigma (show (3 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show PantsBridges.heightOne (1 / 2 - z.re) z.im ∈ Set.Ici 0 from (PantsBridges.heightOne_pos hy).le) hh
  push Not at h0 hh
  by_cases hl : foldLens z
  · refine Or.inr (Or.inr (Or.inl ⟨foldMap_of_lens (not_lt.2 h0) (not_lt.2 hh) hl, ?_⟩))
    rw [foldMap_of_lens (not_lt.2 h0) (not_lt.2 hh) hl, norm_bridgeTwo_sub hy,
      norm_bridgeTwo_add hy]
    exact ⟨bridgeSigma_le_of_le (PantsBridges.heightOne_pos hy) h0,
      bridgeSigma_le_of_le (PantsBridges.heightOne_pos hy) hh, norm_bridgeTwo_le hy⟩
  · refine Or.inr (Or.inr (Or.inr ⟨foldMap_of_not_lens (not_lt.2 h0) (not_lt.2 hh) hl, ?_⟩))
    rw [foldMap_of_not_lens (not_lt.2 h0) (not_lt.2 hh) hl, norm_cornerInf hy]
    obtain ⟨b1, b2⟩ := cornerInf_bounds hz (not_lt.2 h0) (not_lt.2 hh) hl
    exact ⟨b1, b2, two_lt_foldRho hy⟩

theorem foldMap_injOn : Set.InjOn foldMap foldOuter := by
  intro z hz z' hz' heq
  have hσ := bridgeSigma_three_fifths_lt
  have hsep : ∀ u : ℂ, 3 ≤ ‖u - 3 / 2‖ + ‖u + 3 / 2‖ := fun u => by
    have := norm_sub_le (u + 3 / 2) (u - 3 / 2)
    have h3 : (u + 3 / 2) - (u - 3 / 2) = 3 := by ring
    rw [h3] at this
    have h33 : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith
  have hy := hz.1.1
  have hy' := hz'.1.1
  have hsep' := hsep (foldMap z)
  have hc' := foldOuter_cases hz'
  rw [← heq] at hc'
  rcases foldOuter_cases hz with ⟨a1, a2, a3⟩ | ⟨b1, b2, b3⟩ | ⟨c1, c2, c3, c4⟩ |
    ⟨d1, d2, d3, d4⟩ <;>
  rcases hc' with ⟨a1', a2', a3'⟩ | ⟨b1', b2', b3'⟩ | ⟨c1', c2', c3', c4'⟩ |
    ⟨d1', d2', d3', d4'⟩ <;> try linarith
  · have heq' : cornerZero z = cornerZero z' := a2.symm.trans a2'
    obtain ⟨hX0, hX1⟩ := holeX_mem_of_mem_triangleSet hz.1
    obtain ⟨hX0', hX1'⟩ := holeX_mem_of_mem_triangleSet hz'.1
    exact cornerZero_injOn ⟨hy, by linarith, hX0, hX1⟩ ⟨hy', by linarith, hX0', hX1'⟩ heq'
  · have heq' : cornerHalf z = cornerHalf z' := b2.symm.trans b2'
    rw [cornerHalf, cornerHalf, neg_inj] at heq'
    have heq'' := congrArg (starRingEnd ℂ) heq'
    simp only [Complex.conj_conj] at heq''
    have hM := foldMirror_mem_triangleSet hz.1
    have hM' := foldMirror_mem_triangleSet hz'.1
    obtain ⟨hX0, hX1⟩ := holeX_mem_of_mem_triangleSet hM
    obtain ⟨hX0', hX1'⟩ := holeX_mem_of_mem_triangleSet hM'
    have := cornerZero_injOn ⟨hM.1, by rw [heightOne_foldMirror]; linarith, hX0, hX1⟩
      ⟨hM'.1, by rw [heightOne_foldMirror]; linarith, hX0', hX1'⟩ heq''
    rw [← foldMirror_foldMirror z, this, foldMirror_foldMirror]
  · exact bridgeTwo_injOn hy hy' (c1.symm.trans c1')
  · exact cornerInf_injOn ⟨hy, hz.1.2.1, hz.1.2.2.1⟩ ⟨hy', hz'.1.2.1, hz'.1.2.2.1⟩
      (d1.symm.trans d1')

theorem sq_lt_of_norm_sub_foldCenter_gt {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : a < ‖z - foldCenter‖) :
    a ^ 2 < (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2 := by
  rw [← norm_sub_foldCenter_sq]
  exact pow_lt_pow_left₀ h ha (by norm_num)

theorem sq_le_of_norm_sub_foldCenter_le {z : ℂ} {a : ℝ} (h : ‖z - foldCenter‖ ≤ a) :
    (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2 ≤ a ^ 2 := by
  rw [← norm_sub_foldCenter_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem mem_triangleInterior_of_norm_lt {z : ℂ} (h : ‖z - foldCenter‖ < 13 / 125) :
    z ∈ triangleInterior := by
  have h2 := sq_le_of_norm_sub_foldCenter_le h.le
  have hre : |z.re - 1 / 4| ≤ 13 / 125 := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 13 / 125)]
    exact sq_le_sq.1 (by nlinarith [sq_nonneg (z.im - 37 / 100)])
  have him : |z.im - 37 / 100| ≤ 13 / 125 := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 13 / 125)]
    exact sq_le_sq.1 (by nlinarith [sq_nonneg (z.re - 1 / 4)])
  obtain ⟨a1, a2⟩ := abs_le.1 hre
  obtain ⟨b1, b2⟩ := abs_le.1 him
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  unfold PantsBridges.wallTwo
  nlinarith

theorem wallTwo_ge_of_norm_le {z : ℂ} (h : ‖z - foldCenter‖ ≤ 1 / 10) :
    1 / 100 ≤ PantsBridges.wallTwo z.re z.im := by
  have h2 := sq_le_of_norm_sub_foldCenter_le h
  have him : |z.im - 37 / 100| ≤ 1 / 10 := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    exact sq_le_sq.1 (by nlinarith [sq_nonneg (z.re - 1 / 4)])
  obtain ⟨b1, b2⟩ := abs_le.1 him
  unfold PantsBridges.wallTwo
  nlinarith [sq_nonneg (z.re - 1 / 4)]

theorem im_le_of_norm_le {z : ℂ} (h : ‖z - foldCenter‖ ≤ 1 / 10) : z.im ≤ 47 / 100 := by
  have h2 := sq_le_of_norm_sub_foldCenter_le h
  have him : |z.im - 37 / 100| ≤ 1 / 10 := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    exact sq_le_sq.1 (by nlinarith [sq_nonneg (z.re - 1 / 4)])
  linarith [(abs_le.1 him).2]

theorem norm_foldMap_le {z : ℂ} (hz : z ∈ triangleSet) (hy : z.im ≤ 47 / 100) :
    ‖foldMap z‖ ≤ foldRho (47 / 100) := by
  have hy0 := hz.1
  have hb : PantsBridges.bridgeRho (11 / 25) ≤ foldRho (47 / 100) := by
    rw [foldRho_eq_bridgeRho (by norm_num)]
    exact (strictMonoOn_bridgeRho (show (11 / 25 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (47 / 100 : ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num)).le
  have hs := bridgeSigma_add_lt_bridgeRho
  have hσ := bridgeSigma_three_fifths_lt
  have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have h2 : 2 < foldRho (47 / 100) := two_lt_foldRho (by norm_num)
  by_cases h0 : 3 / 5 < PantsBridges.heightOne z.re z.im
  · rw [foldMap_of_heightOne h0]
    have hn := norm_cornerZero_sub z
    have hlt : PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) < PantsBridges.bridgeSigma (3 / 5) :=
      strictAntiOn_bridgeSigma (show (3 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show PantsBridges.heightOne z.re z.im ∈ Set.Ici 0 from (PantsBridges.heightOne_pos hy0).le) h0
    have := norm_add_le (cornerZero z - 3 / 2) (3 / 2 : ℂ)
    simp only [sub_add_cancel] at this
    linarith
  by_cases hh : 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im
  · rw [foldMap_of_heightHalf h0 hh, cornerHalf, norm_neg, Complex.norm_conj]
    have hn := norm_cornerZero_sub (foldMirror z)
    rw [foldMirror_re, foldMirror_im] at hn
    have hlt : PantsBridges.bridgeSigma (PantsBridges.heightOne (1 / 2 - z.re) z.im) < PantsBridges.bridgeSigma (3 / 5) :=
      strictAntiOn_bridgeSigma (show (3 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show PantsBridges.heightOne (1 / 2 - z.re) z.im ∈ Set.Ici 0 from (PantsBridges.heightOne_pos hy0).le) hh
    have := norm_add_le (cornerZero (foldMirror z) - 3 / 2) (3 / 2 : ℂ)
    simp only [sub_add_cancel] at this
    linarith
  by_cases hl : foldLens z
  · rw [foldMap_of_lens h0 hh hl]
    linarith [norm_bridgeTwo_le hy0]
  · rw [foldMap_of_not_lens h0 hh hl, norm_cornerInf hy0]
    exact strictMonoOn_foldRho.monotoneOn hy0 (show (47 / 100 : ℝ) ∈ Set.Ioi 0 by norm_num) hy

theorem foldMap_quarter {Y : ℝ} (hY : 9 / 20 ≤ Y) :
    foldMap ((1 / 4 : ℝ) + (Y : ℂ) * Complex.I) =
      cornerInf ((1 / 4 : ℝ) + (Y : ℂ) * Complex.I) := by
  have hre : ((1 / 4 : ℝ) + (Y : ℂ) * Complex.I).re = 1 / 4 := by simp
  have him : ((1 / 4 : ℝ) + (Y : ℂ) * Complex.I).im = Y := by simp
  have hY0 : 0 < Y := by linarith
  have hh : ∀ a : ℝ, a = 1 / 4 → ¬ 3 / 5 < PantsBridges.heightOne a Y := by
    intro a ha
    subst ha
    unfold PantsBridges.heightOne
    rw [not_lt, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - 5 / 24)]
  refine foldMap_of_not_lens ?_ ?_ ?_
  · rw [hre, him]; exact hh _ rfl
  · rw [hre, him]; exact hh _ (by norm_num)
  · intro hl
    have := hl.1
    rw [hre, him] at this
    unfold PantsBridges.wallTwo at this
    nlinarith

theorem norm_foldMap_quarter {Y : ℝ} (hY : 9 / 20 ≤ Y) :
    ‖foldMap ((1 / 4 : ℝ) + (Y : ℂ) * Complex.I)‖ = foldRho Y := by
  rw [foldMap_quarter hY, norm_cornerInf (by simp; linarith)]
  simp

theorem sphere_subset_foldOuter : Metric.sphere foldCenter (1 / 10) ⊆ foldOuter := by
  intro w hw
  rw [mem_sphere_iff_norm] at hw
  refine ⟨triangleInterior_subset (mem_triangleInterior_of_norm_lt (by rw [hw]; norm_num)), ?_⟩
  have := norm_sub_foldCenter_sq w
  rw [hw] at this
  linarith

theorem norm_foldMap_sphere_le {w : ℂ} (hw : w ∈ Metric.sphere foldCenter (1 / 10)) :
    ‖foldMap w‖ ≤ foldRho (47 / 100) := by
  rw [mem_sphere_iff_norm] at hw
  exact norm_foldMap_le (sphere_subset_foldOuter (mem_sphere_iff_norm.2 hw)).1
    (im_le_of_norm_le hw.le)

theorem continuousAt_foldMap_of_norm {z : ℂ} (hz : 0 < z.im) (h : 1 / 10 < ‖z - foldCenter‖) :
    ContinuousAt foldMap z :=
  (contDiffAt_foldMap hz
    (by nlinarith [sq_lt_of_norm_sub_foldCenter_gt (by norm_num) h])).continuousAt

theorem mem_foldOuter_of_norm {z : ℂ} (hz : z ∈ triangleSet) (h : 1 / 10 ≤ ‖z - foldCenter‖) :
    z ∈ foldOuter := by
  refine ⟨hz, ?_⟩
  have := norm_sub_foldCenter_sq z
  nlinarith [norm_nonneg (z - foldCenter)]

theorem exists_unbounded_of_outside {z : ℂ} (hz : z ∈ triangleSet)
    (hout : 1 / 10 < ‖z - foldCenter‖) :
    ∃ S : Set ℂ, IsPreconnected S ∧ foldMap z ∈ S ∧
      Disjoint S (foldMap '' Metric.sphere foldCenter (1 / 10)) ∧ ¬ Bornology.IsBounded S := by
  set Y := max 1 z.im
  have hY1 : 1 ≤ Y := le_max_left _ _
  obtain ⟨P, hP, hzP, htop, hPΔ, hPout⟩ :=
    exists_isPreconnected_path_top hz hout hY1 (le_max_right _ _)
  set u₀ := foldMap ((1 / 4 : ℝ) + (Y : ℂ) * Complex.I)
  have hu₀ : ‖u₀‖ = foldRho Y := norm_foldMap_quarter (by linarith)
  have hgt : foldRho (47 / 100) < foldRho Y :=
    strictMonoOn_foldRho (show (47 / 100 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show Y ∈ Set.Ioi 0 from lt_of_lt_of_le one_pos hY1) (by linarith)
  have hu0 : u₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu₀
    linarith [two_lt_foldRho (show 0 < Y by linarith)]
  have hcont : ContinuousOn foldMap P := fun w hw =>
    (continuousAt_foldMap_of_norm (hPΔ hw).1 (hPout w hw)).continuousWithinAt
  refine ⟨foldMap '' P ∪ (fun t : ℝ => (t : ℂ) * u₀) '' Set.Ici 1,
    (hP.image _ hcont).union u₀ ⟨_, htop, rfl⟩ ⟨1, Set.mem_Ici.2 le_rfl, by simp⟩
      (DifferentialGeometry.Analysis.Complex.isPreconnected_ray u₀), Or.inl ⟨z, hzP, rfl⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v (⟨p, hp, rfl⟩ | hv) ⟨q, hq, hpq⟩
    · have hq' := sphere_subset_foldOuter hq
      have hp' := mem_foldOuter_of_norm (hPΔ hp) (hPout p hp).le
      have := foldMap_injOn hq' hp' hpq
      rw [mem_sphere_iff_norm] at hq
      have h2 := hPout p hp
      rw [← this, hq] at h2
      exact lt_irrefl _ h2
    · have h1 := DifferentialGeometry.Analysis.Complex.norm_mem_ray_ge hv
      have h2 := norm_foldMap_sphere_le hq
      rw [hpq] at h2
      linarith
  · intro hb
    exact DifferentialGeometry.Analysis.Complex.not_isBounded_ray hu0 (hb.subset Set.subset_union_right)

theorem foldMap_outside_ray {u : ℂ} (hu : u ∉ foldPantsUpper) :
    ∃ S : Set ℂ, IsPreconnected S ∧ u ∈ S ∧ Disjoint S foldPantsUpper ∧
      ¬ Bornology.IsBounded S := by
  have hdown : IsPreconnected ((fun t : ℝ => u - (t : ℂ) * Complex.I) '' Set.Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hdownb : ¬ Bornology.IsBounded ((fun t : ℝ => u - (t : ℂ) * Complex.I) '' Set.Ici 0) := by
    rw [isBounded_iff_forall_norm_le]
    rintro ⟨C, hC⟩
    set t : ℝ := |C| + ‖u‖ + 1
    have ht := hC (u - (t : ℂ) * Complex.I) ⟨t, Set.mem_Ici.2 (by positivity), rfl⟩
    have h1 := norm_sub_norm_le ((t : ℂ) * Complex.I) u
    rw [norm_sub_rev] at h1
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_one] at h1
    linarith [le_abs_self C]
  have hu0 : u ∈ (fun t : ℝ => u - (t : ℂ) * Complex.I) '' Set.Ici 0 :=
    ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
  by_cases him : u.im ≤ 0
  · refine ⟨_, hdown, hu0, Set.disjoint_left.2 ?_, hdownb⟩
    rintro v ⟨t, ht, rfl⟩ hv
    have := hv.2
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at this
    linarith [Set.mem_Ici.1 ht]
  push Not at him
  have hp : ¬ planarFunction 3 u < 0 := fun h => hu ⟨h, him⟩
  rw [planarFunction_three_neg_iff] at hp
  by_cases h3 : 3 ≤ ‖u‖
  · have hu00 : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h3
      linarith
    refine ⟨_, DifferentialGeometry.Analysis.Complex.isPreconnected_ray u, ⟨1, Set.mem_Ici.2 le_rfl, by simp⟩,
      Set.disjoint_left.2 ?_, DifferentialGeometry.Analysis.Complex.not_isBounded_ray hu00⟩
    intro v hv hvp
    have := DifferentialGeometry.Analysis.Complex.norm_mem_ray_ge hv
    have := ((planarFunction_three_neg_iff v).1 hvp.1).1
    linarith
  · push Not at h3
    have hhole : ‖u - 3 / 2‖ ≤ 1 / 2 ∨ ‖u + 3 / 2‖ ≤ 1 / 2 := by
      by_contra hc
      push Not at hc
      exact hp ⟨h3, hc.1, hc.2⟩
    refine ⟨_, hdown, hu0, Set.disjoint_left.2 ?_, hdownb⟩
    rintro v ⟨t, ht, rfl⟩ hv
    have ht0 := Set.mem_Ici.1 ht
    have hvim := hv.2
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hvim
    obtain ⟨-, hv1, hv2⟩ := (planarFunction_three_neg_iff _).1 hv.1
    have key : ∀ c : ℝ, ‖u - (t : ℂ) * Complex.I - c‖ ≤ ‖u - c‖ := by
      intro c
      have e1 : ‖u - (t : ℂ) * Complex.I - c‖ ^ 2 = (u.re - c) ^ 2 + (u.im - t) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      have e2 : ‖u - c‖ ^ 2 = (u.re - c) ^ 2 + u.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      have : ‖u - (t : ℂ) * Complex.I - c‖ ^ 2 ≤ ‖u - c‖ ^ 2 := by
        rw [e1, e2]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have k1 := key (3 / 2)
    have k2 := key (-(3 / 2))
    push_cast at k1 k2
    rw [sub_neg_eq_add, sub_neg_eq_add] at k2
    rcases hhole with hh | hh <;> linarith

theorem exists_foldCore :
    ∃ F : ℂ → ℂ, (∀ z, 1 / 10 ≤ ‖z - foldCenter‖ → F z = foldMap z) ∧
      (∀ z, 0 < z.im → ContDiffAt ℝ ∞ F z) ∧ (∀ z, 0 < z.im → (fderiv ℝ F z).det ≠ 0) ∧
      Set.InjOn F triangleSet ∧ Set.MapsTo F triangleSet pantsPlus ∧
      Set.MapsTo F triangleInterior foldPantsUpper := by
  have hann : ∀ z : ℂ, 1 / 10 - 1 / 250 < ‖z - foldCenter‖ → ‖z - foldCenter‖ < 1 / 10 + 1 / 250 →
      z ∈ triangleInterior ∧ z ∈ foldOuter ∧
        (12 / 125) ^ 2 < (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2 := by
    intro z h1 h2
    have hI := mem_triangleInterior_of_norm_lt (by linarith : ‖z - foldCenter‖ < 13 / 125)
    have hsq := sq_lt_of_norm_sub_foldCenter_gt (by norm_num) h1
    exact ⟨hI, ⟨triangleInterior_subset hI, by nlinarith⟩, by nlinarith⟩
  have hE : ContDiffOn ℝ ∞ foldMap
      {z | 1 / 10 - 1 / 250 < ‖z - foldCenter‖ ∧ ‖z - foldCenter‖ < 1 / 10 + 1 / 250} := by
    rintro z ⟨h1, h2⟩
    obtain ⟨hI, -, hsq⟩ := hann z h1 h2
    exact (contDiffAt_foldMap hI.1 hsq).contDiffWithinAt
  have hdet : ∀ z, 1 / 10 - 1 / 250 < ‖z - foldCenter‖ → ‖z - foldCenter‖ < 1 / 10 + 1 / 250 →
      (fderiv ℝ foldMap z).det ≠ 0 := fun z h1 h2 => by
    obtain ⟨hI, -, hsq⟩ := hann z h1 h2
    exact det_fderiv_foldMap_ne_zero hI.1 hsq
  have hinj : Set.InjOn foldMap
      {z | 1 / 10 - 1 / 250 < ‖z - foldCenter‖ ∧ ‖z - foldCenter‖ < 1 / 10 + 1 / 250} :=
    foldMap_injOn.mono fun z hz => (hann z hz.1 hz.2).2.1
  set z₀ : ℂ := foldCenter + ((51 / 500 : ℝ) : ℂ) * Complex.I
  have hz₀n : ‖z₀ - foldCenter‖ = 51 / 500 := by
    simp only [z₀, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    norm_num
  have hz₀eq : z₀ = (1 / 4 : ℝ) + ((59 / 125 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z₀, foldCenter]
    · simp [z₀, foldCenter]
      norm_num
  have hu₀ : ‖foldMap z₀‖ = foldRho (59 / 125) := by
    rw [hz₀eq]
    exact norm_foldMap_quarter (by norm_num)
  have hgt : foldRho (47 / 100) < foldRho (59 / 125) :=
    strictMonoOn_foldRho (show (47 / 100 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (59 / 125 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  have hu0 : foldMap z₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu₀
    linarith [two_lt_foldRho (show (0 : ℝ) < 59 / 125 by norm_num)]
  have hout : ∃ z₁, 1 / 10 < ‖z₁ - foldCenter‖ ∧ ‖z₁ - foldCenter‖ < 1 / 10 + 1 / 250 ∧
      ∃ S : Set ℂ, IsPreconnected S ∧ foldMap z₁ ∈ S ∧
        Disjoint S (foldMap '' Metric.sphere foldCenter (1 / 10)) ∧ ¬ Bornology.IsBounded S := by
    refine ⟨z₀, by rw [hz₀n]; norm_num, by rw [hz₀n]; norm_num, _, DifferentialGeometry.Analysis.Complex.isPreconnected_ray _,
      ⟨1, Set.mem_Ici.2 le_rfl, by simp⟩, Set.disjoint_left.2 ?_, DifferentialGeometry.Analysis.Complex.not_isBounded_ray hu0⟩
    rintro v hv ⟨q, hq, rfl⟩
    have h1 := DifferentialGeometry.Analysis.Complex.norm_mem_ray_ge hv
    have h2 := norm_foldMap_sphere_le hq
    linarith
  obtain ⟨Q, hQs, hQi, hQd, ⟨V, hVo, hsV, hQV⟩, hQc⟩ :=
    DifferentialGeometry.Topology.exists_core_replacement (by norm_num : (0 : ℝ) < 1 / 250) (by norm_num) hE hdet hinj hout
  classical
  set F : ℂ → ℂ := fun z => if ‖z - foldCenter‖ < 1 / 10 then Q z else foldMap z with hFdef
  have hF1 : ∀ z, 1 / 10 ≤ ‖z - foldCenter‖ → F z = foldMap z := fun z hz => by
    simp only [hFdef, not_lt.2 hz, ↓reduceIte]
  have hFQ : ∀ z ∈ V ∪ Metric.ball foldCenter (1 / 10), F z = Q z := by
    rintro z (hz | hz)
    · by_cases h : ‖z - foldCenter‖ < 1 / 10
      · simp only [hFdef, h, ↓reduceIte]
      · rw [hF1 z (not_lt.1 h)]
        exact (hQV hz).symm
    · rw [mem_ball_iff_norm] at hz
      simp only [hFdef, hz, ↓reduceIte]
  have hopenQ : IsOpen (V ∪ Metric.ball foldCenter (1 / 10)) := hVo.union Metric.isOpen_ball
  have hopenE : IsOpen {z : ℂ | 1 / 10 < ‖z - foldCenter‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hcover : ∀ z, z ∈ V ∪ Metric.ball foldCenter (1 / 10) ∨ 1 / 10 < ‖z - foldCenter‖ := by
    intro z
    rcases lt_trichotomy ‖z - foldCenter‖ (1 / 10) with h | h | h
    · exact Or.inl (Or.inr (mem_ball_iff_norm.2 h))
    · exact Or.inl (Or.inl (hsV (mem_sphere_iff_norm.2 h)))
    · exact Or.inr h
  have hlocal : ∀ z, 0 < z.im → (F =ᶠ[𝓝 z] Q) ∨
      (F =ᶠ[𝓝 z] foldMap ∧ (12 / 125) ^ 2 < (z.re - 1 / 4) ^ 2 + (z.im - 37 / 100) ^ 2) := by
    intro z hz
    rcases hcover z with h | h
    · exact Or.inl (Filter.eventually_of_mem (hopenQ.mem_nhds h) hFQ)
    · refine Or.inr ⟨Filter.eventually_of_mem (hopenE.mem_nhds h) fun w hw => hF1 w hw.le, ?_⟩
      nlinarith [sq_lt_of_norm_sub_foldCenter_gt (by norm_num) h]
  have hQball : Q '' Metric.ball foldCenter (1 / 10) ⊆ foldPantsUpper := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hc
    obtain ⟨S, hS, huS, hSd, hSb⟩ := foldMap_outside_ray hc
    have hΓ : Disjoint S (foldMap '' Metric.sphere foldCenter (1 / 10)) := by
      refine Set.disjoint_left.2 fun v hv ⟨q, hq, hqv⟩ => Set.disjoint_left.1 hSd hv ?_
      rw [← hqv]
      have hqI := mem_triangleInterior_of_norm_lt
        (by rw [mem_sphere_iff_norm] at hq; rw [hq]; norm_num : ‖q - foldCenter‖ < 13 / 125)
      exact ⟨(foldMap_mem_pantsPlus (triangleInterior_subset hqI)).1, foldMap_im_pos hqI⟩
    exact Set.disjoint_left.1 (hQc S hS hSb hΓ) huS ⟨z, hz, rfl⟩
  refine ⟨F, hF1, fun z hz => ?_, fun z hz => ?_, ?_, ?_, ?_⟩
  · rcases hlocal z hz with h | ⟨h, hsq⟩
    · exact (hQs.contDiffAt).congr_of_eventuallyEq h
    · exact (contDiffAt_foldMap hz hsq).congr_of_eventuallyEq h
  · rcases hlocal z hz with h | ⟨h, hsq⟩
    · rw [h.fderiv_eq]; exact hQd z
    · rw [h.fderiv_eq]; exact det_fderiv_foldMap_ne_zero hz hsq
  · intro z hz z' hz' heq
    have key : ∀ a b : ℂ, a ∈ triangleSet → b ∈ triangleSet → ‖a - foldCenter‖ < 1 / 10 →
        1 / 10 ≤ ‖b - foldCenter‖ → F a = F b → False := by
      intro a b ha hb hna hnb hab
      have hFa : F a = Q a := hFQ a (Or.inr (mem_ball_iff_norm.2 hna))
      rcases lt_or_eq_of_le hnb with hlt | heqn
      · obtain ⟨S, hS, hbS, hSd, hSb⟩ := exists_unbounded_of_outside hb hlt
        rw [← hF1 b hnb, ← hab, hFa] at hbS
        exact Set.disjoint_left.1 (hQc S hS hSb hSd) hbS ⟨a, mem_ball_iff_norm.2 hna, rfl⟩
      · have hbV : b ∈ V := hsV (mem_sphere_iff_norm.2 heqn.symm)
        have hFb : F b = Q b := hFQ b (Or.inl hbV)
        rw [hFa, hFb] at hab
        have := hQi hab
        rw [this] at hna
        linarith
    by_cases h1 : ‖z - foldCenter‖ < 1 / 10 <;> by_cases h2 : ‖z' - foldCenter‖ < 1 / 10
    · rw [hFQ z (Or.inr (mem_ball_iff_norm.2 h1)), hFQ z' (Or.inr (mem_ball_iff_norm.2 h2))]
        at heq
      exact hQi heq
    · exact (key z z' hz hz' h1 (not_lt.1 h2) heq).elim
    · exact (key z' z hz' hz h2 (not_lt.1 h1) heq.symm).elim
    · rw [hF1 z (not_lt.1 h1), hF1 z' (not_lt.1 h2)] at heq
      exact foldMap_injOn (mem_foldOuter_of_norm hz (not_lt.1 h1))
        (mem_foldOuter_of_norm hz' (not_lt.1 h2)) heq
  · intro z hz
    by_cases h : ‖z - foldCenter‖ < 1 / 10
    · rw [hFQ z (Or.inr (mem_ball_iff_norm.2 h))]
      have := hQball ⟨z, mem_ball_iff_norm.2 h, rfl⟩
      exact ⟨this.1, this.2.le⟩
    · rw [hF1 z (not_lt.1 h)]
      exact foldMap_mem_pantsPlus hz
  · intro z hz
    by_cases h : ‖z - foldCenter‖ < 1 / 10
    · rw [hFQ z (Or.inr (mem_ball_iff_norm.2 h))]
      exact hQball ⟨z, mem_ball_iff_norm.2 h, rfl⟩
    · rw [hF1 z (not_lt.1 h)]
      exact ⟨(foldMap_mem_pantsPlus (triangleInterior_subset hz)).1, foldMap_im_pos hz⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
