import DifferentialGeometry.Geometry.Collapse.FixtureC1.LatticeTorusPlaneChart
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusCircleCentres
import DifferentialGeometry.Geometry.Metric.FlatTorus.Net

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torusMetricSpace

theorem exists_lift_of_dist_lt (Λ : TorusPeriods) (x : E3) (q : Tor Λ) {r : ℝ}
    (h : dist (torPi Λ x) q < r) : ∃ y, torPi Λ y = q ∧ ‖x - y‖ < r := by
  have h' : (DifferentialGeometry.Geometry.Collapse.toFlatTorusPeriods Λ).dist ((DifferentialGeometry.Geometry.Collapse.toFlatTorusPeriods Λ).π x) q < r := by
    dsimp only [DifferentialGeometry.Geometry.Collapse.toFlatTorusPeriods, DifferentialGeometry.FlatTorus.TorusPeriods.dist]
    rwa [DifferentialGeometry.Geometry.Collapse.torusMetricSpace_dist_eq]
  obtain ⟨y, hy, hyr⟩ :=
    DifferentialGeometry.FlatTorus.TorusPeriods.exists_lift_of_dist_lt
      (T := DifferentialGeometry.Geometry.Collapse.toFlatTorusPeriods Λ) h'
  exact ⟨y, by simpa only [DifferentialGeometry.Geometry.Collapse.toFlatTorusPeriods] using hy, hyr⟩

def ellDom (Λ : TorusPeriods) (pt : E3) : Set E3 :=
  {y | ‖planeL (y - pt)‖ < planePeriod Λ / 2}

theorem isOpen_ellDom (Λ : TorusPeriods) (pt : E3) : IsOpen (ellDom Λ pt) :=
  isOpen_lt (planeL.continuous.comp (continuous_id.sub continuous_const)).norm
    continuous_const

theorem planeL_eq_of_torPi_eq (Λ : TorusPeriods) {pt y y' : E3}
    (hy : y ∈ ellDom Λ pt) (hy' : y' ∈ ellDom Λ pt)
    (h : torPi Λ y = torPi Λ y') : planeL y = planeL y' := by
  obtain ⟨n, hn⟩ := torPi_eq_iff.mp h
  by_cases hz : n.toInts 0 = 0 ∧ n.toInts 1 = 0
  · rw [hn, map_add, planeL_latticeVec_eq_zero Λ n hz.1 hz.2, add_zero]
  · exfalso
    have hp := planePeriod_le_norm_planeL_latticeVec Λ n (by tauto)
    have e : planeL (latticeVec Λ n) =
        planeL (y' - pt) - planeL (y - pt) := by
      rw [← map_sub, show y' - pt - (y - pt) = y' - y by abel, hn]; congr 1; abel
    have h2 : ‖planeL (latticeVec Λ n)‖ ≤
        ‖planeL (y' - pt)‖ + ‖planeL (y - pt)‖ := by
      rw [e]; exact norm_sub_le _ _
    have h3 : ‖planeL (y' - pt)‖ < planePeriod Λ / 2 := hy'
    have h4 : ‖planeL (y - pt)‖ < planePeriod Λ / 2 := hy
    linarith

open scoped Classical in
def ell (Λ : TorusPeriods) (pt : E3) (q : Tor Λ) : ℝ² :=
  if h : ∃ y ∈ ellDom Λ pt, torPi Λ y = q then planeL (h.choose - pt) else 0

theorem ell_torPi (Λ : TorusPeriods) {pt y : E3} (hy : y ∈ ellDom Λ pt) :
    ell Λ pt (torPi Λ y) = planeL (y - pt) := by
  have hex : ∃ y' ∈ ellDom Λ pt, torPi Λ y' = torPi Λ y := ⟨y, hy, rfl⟩
  unfold ell
  split
  · rename_i h
    obtain ⟨hc1, hc2⟩ := h.choose_spec
    rw [map_sub, map_sub, planeL_eq_of_torPi_eq Λ hc1 hy hc2]
  · rename_i h
    exact absurd hex h

theorem ell_base (Λ : TorusPeriods) (pt : E3) : ell Λ pt (torPi Λ pt) = 0 := by
  have hp : pt ∈ ellDom Λ pt := by
    change ‖planeL (pt - pt)‖ < _
    rw [sub_self, map_zero, norm_zero]
    exact half_pos (planePeriod_pos Λ)
  rw [ell_torPi Λ hp, sub_self, map_zero]

theorem contMDiffOn_ell (Λ : TorusPeriods) (pt : E3) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (ell Λ pt) (torPi Λ '' ellDom Λ pt) := by
  refine (torPi_isLocalDiffeomorph Λ).contMDiffOn_of_comp (isOpen_ellDom Λ pt) ?_
  have hs : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (fun y : E3 => planeL (y - pt)) :=
    (planeL.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  exact hs.contMDiffOn.congr fun y hy => ell_torPi Λ hy

theorem isOpen_image_ellDom (Λ : TorusPeriods) (pt : E3) :
    IsOpen (torPi Λ '' ellDom Λ pt) :=
  (torPi_isLocalDiffeomorph Λ).isLocalHomeomorph.isOpenMap _ (isOpen_ellDom Λ pt)

theorem surjective_mfderiv_ell (Λ : TorusPeriods) (pt : E3) {y : E3}
    (hy : y ∈ ellDom Λ pt) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ pt) (torPi Λ y)) := by
  have hmem : torPi Λ y ∈ torPi Λ '' ellDom Λ pt := ⟨y, hy, rfl⟩
  have hell : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ pt) (torPi Λ y) :=
    ((contMDiffOn_ell Λ pt).contMDiffAt
      ((isOpen_image_ellDom Λ pt).mem_nhds hmem)).mdifferentiableAt (by simp)
  have hpi : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) y :=
    ((contMDiff_torPi Λ) y).mdifferentiableAt (by simp)
  have hev : (ell Λ pt ∘ torPi Λ) =ᶠ[nhds y] fun z : E3 => planeL (z - pt) := by
    filter_upwards [(isOpen_ellDom Λ pt).mem_nhds hy] with z hz
    exact ell_torPi Λ hz
  have hcomp := mfderiv_comp y hell hpi
  have hD : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ pt ∘ torPi Λ) y =
      (planeL : E3 →L[ℝ] ℝ²) := by
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
    exact ((planeL.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const pt))).fderiv
  intro v
  let v' : ℝ² := v
  obtain ⟨u, hu⟩ : ∃ u : E3, planeL u = v' := by
    refine ⟨WithLp.toLp 2 ![v' 0, v' 1, 0], ?_⟩
    ext i
    fin_cases i <;> simp
  refine ⟨mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) y u, ?_⟩
  have h2 := DFunLike.congr_fun hcomp u
  rw [hD] at h2
  exact h2.symm.trans hu

theorem ell_dist_bounds (Λ : TorusPeriods) (pt : E3) (q q' : Tor Λ) {r : ℝ}
    (hr : r ≤ planePeriod Λ / 4) (hq : dist (torPi Λ pt) q < r)
    (hq' : dist (torPi Λ pt) q' < r) :
    ‖ell Λ pt q - ell Λ pt q'‖ ≤ dist q q' ∧
      dist q q' ≤ ‖ell Λ pt q - ell Λ pt q'‖ + Λ.L 2 / 2 := by
  obtain ⟨y, rfl, hy⟩ := exists_lift_of_dist_lt Λ pt q hq
  obtain ⟨y', rfl, hy'⟩ := exists_lift_of_dist_lt Λ pt q' hq'
  have hLp := planePeriod_pos Λ
  have hdy : ‖planeL (y - pt)‖ < r := by
    rw [norm_sub_rev] at hy
    exact (norm_planeL_le _).trans_lt hy
  have hdy' : ‖planeL (y' - pt)‖ < r := by
    rw [norm_sub_rev] at hy'
    exact (norm_planeL_le _).trans_lt hy'
  have hmy : y ∈ ellDom Λ pt := by
    change ‖planeL (y - pt)‖ < _
    linarith
  have hmy' : y' ∈ ellDom Λ pt := by
    change ‖planeL (y' - pt)‖ < _
    linarith
  rw [ell_torPi Λ hmy, ell_torPi Λ hmy', ← map_sub,
    show y - pt - (y' - pt) = y - y' by abel]
  have hsep : ‖planeL (y - y')‖ ≤ planePeriod Λ / 2 := by
    have e : planeL (y - y') = planeL (y - pt) - planeL (y' - pt) := by
      rw [← map_sub]; congr 1; abel
    rw [e]
    have := norm_sub_le (planeL (y - pt)) (planeL (y' - pt))
    linarith
  exact ⟨norm_planeL_le_dist_torPi Λ y y' hsep, dist_torPi_le Λ y y'⟩

theorem exists_ell_eq (Λ : TorusPeriods) (pt : E3) (u : ℝ²)
    (hu : ‖u‖ < planePeriod Λ / 2) :
    ∃ q : Tor Λ, ell Λ pt q = u ∧ dist (torPi Λ pt) q ≤ ‖u‖ := by
  let w : E3 := WithLp.toLp 2 ![u 0, u 1, 0]
  have hw : planeL w = u := by
    ext i
    fin_cases i <;> simp [w]
  have hnorm : ‖w‖ = ‖u‖ := by
    have h := norm_sq_planeL w
    have h2 : w 2 = 0 := by simp [w]
    rw [hw, h2] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h]; ring)
  have hmem : pt + w ∈ ellDom Λ pt := by
    change ‖planeL (pt + w - pt)‖ < _
    rw [add_sub_cancel_left, hw]
    exact hu
  refine ⟨torPi Λ (pt + w), ?_, ?_⟩
  · rw [ell_torPi Λ hmem, add_sub_cancel_left, hw]
  · have h := edist_torPi_le Λ pt (pt + w)
    have h2 := dist_le_of_edist_le Λ _ _ _ (norm_nonneg _) h
    rwa [show pt - (pt + w) = -w by abel, norm_neg, hnorm] at h2

end DifferentialGeometry.Geometry.Collapse
