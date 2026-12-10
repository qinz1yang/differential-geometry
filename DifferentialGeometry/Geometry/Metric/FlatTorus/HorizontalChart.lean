module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
public import DifferentialGeometry.Geometry.Metric.FlatTorus.CircleCentres

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem exists_lift_of_dist_lt (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (x : E3) (q : DifferentialGeometry.FlatTorus.Tor Λ) {r : ℝ}
    (h : dist (DifferentialGeometry.FlatTorus.torPi Λ x) q < r) : ∃ y, DifferentialGeometry.FlatTorus.torPi Λ y = q ∧ ‖x - y‖ < r := by
  have h' : (DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ).dist ((DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ).π x) q < r := by
    dsimp only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods, DifferentialGeometry.FlatTorus.TorusPeriods.dist]
    exact h
  obtain ⟨y, hy, hyr⟩ :=
    DifferentialGeometry.FlatTorus.TorusPeriods.exists_lift_of_dist_lt
      (T := DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ) h'
  exact ⟨y, by simpa only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods] using hy, hyr⟩

def ellDom (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) : Set E3 :=
  {y | ‖FlatTorus.planeL (y - pt)‖ < FlatTorus.planePeriod Λ / 2}

theorem planeL_eq_of_torPi_eq (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {pt y y' : E3}
    (hy : y ∈ ellDom Λ pt) (hy' : y' ∈ ellDom Λ pt)
    (h : DifferentialGeometry.FlatTorus.torPi Λ y = DifferentialGeometry.FlatTorus.torPi Λ y') : FlatTorus.planeL y = FlatTorus.planeL y' := by
  obtain ⟨n, hn⟩ := DifferentialGeometry.FlatTorus.torPi_eq_iff.mp h
  by_cases hz : n.toInts 0 = 0 ∧ n.toInts 1 = 0
  · rw [hn, map_add, FlatTorus.planeL_latticeVec_eq_zero Λ n hz.1 hz.2, add_zero]
  · exfalso
    have hp := FlatTorus.planePeriod_le_norm_planeL_latticeVec Λ n (by tauto)
    have e : FlatTorus.planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) =
        FlatTorus.planeL (y' - pt) - FlatTorus.planeL (y - pt) := by
      rw [← map_sub, show y' - pt - (y - pt) = y' - y by abel, hn]; congr 1; abel
    have h2 : ‖FlatTorus.planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)‖ ≤
        ‖FlatTorus.planeL (y' - pt)‖ + ‖FlatTorus.planeL (y - pt)‖ := by
      rw [e]; exact norm_sub_le _ _
    have h3 : ‖FlatTorus.planeL (y' - pt)‖ < FlatTorus.planePeriod Λ / 2 := hy'
    have h4 : ‖FlatTorus.planeL (y - pt)‖ < FlatTorus.planePeriod Λ / 2 := hy
    linarith

open scoped Classical in
def ell (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) (q : DifferentialGeometry.FlatTorus.Tor Λ) : ℝ² :=
  if h : ∃ y ∈ ellDom Λ pt, DifferentialGeometry.FlatTorus.torPi Λ y = q then FlatTorus.planeL (h.choose - pt) else 0

theorem ell_torPi (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {pt y : E3} (hy : y ∈ ellDom Λ pt) :
    ell Λ pt (DifferentialGeometry.FlatTorus.torPi Λ y) = FlatTorus.planeL (y - pt) := by
  have hex : ∃ y' ∈ ellDom Λ pt, DifferentialGeometry.FlatTorus.torPi Λ y' = DifferentialGeometry.FlatTorus.torPi Λ y := ⟨y, hy, rfl⟩
  unfold ell
  split
  · rename_i h
    obtain ⟨hc1, hc2⟩ := h.choose_spec
    rw [map_sub, map_sub, planeL_eq_of_torPi_eq Λ hc1 hy hc2]
  · rename_i h
    exact absurd hex h

theorem ell_base (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) : ell Λ pt (DifferentialGeometry.FlatTorus.torPi Λ pt) = 0 := by
  have hp : pt ∈ ellDom Λ pt := by
    change ‖FlatTorus.planeL (pt - pt)‖ < _
    rw [sub_self, map_zero, norm_zero]
    exact half_pos (lt_min (Λ.pos 0) (Λ.pos 1))
  rw [ell_torPi Λ hp, sub_self, map_zero]

theorem contMDiffOn_ell (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (ell Λ pt) (DifferentialGeometry.FlatTorus.torPi Λ '' ellDom Λ pt) := by
  refine (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).contMDiffOn_of_comp (isOpen_lt (FlatTorus.planeL.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const) ?_
  have hs : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (fun y : E3 => FlatTorus.planeL (y - pt)) :=
    (FlatTorus.planeL.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  exact hs.contMDiffOn.congr fun y hy => ell_torPi Λ hy

theorem isOpen_image_ellDom (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) :
    IsOpen (DifferentialGeometry.FlatTorus.torPi Λ '' ellDom Λ pt) :=
  (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).isLocalHomeomorph.isOpenMap _ (isOpen_lt (FlatTorus.planeL.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const)

theorem mem_torPi_image_ellDom_of_dist_lt (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) (q : DifferentialGeometry.FlatTorus.Tor Λ) {r : ℝ}
    (hr : r ≤ FlatTorus.planePeriod Λ / 2) (h : dist (DifferentialGeometry.FlatTorus.torPi Λ pt) q < r) :
    q ∈ DifferentialGeometry.FlatTorus.torPi Λ '' ellDom Λ pt := by
  obtain ⟨y, rfl, hy⟩ := exists_lift_of_dist_lt Λ pt q h
  refine ⟨y, ?_, rfl⟩
  change ‖FlatTorus.planeL (y - pt)‖ < _
  rw [norm_sub_rev] at hy
  linarith [FlatTorus.norm_planeL_le (y - pt)]

theorem surjective_mfderiv_ell (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) {y : E3}
    (hy : y ∈ ellDom Λ pt) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ pt) (DifferentialGeometry.FlatTorus.torPi Λ y)) := by
  have hmem : DifferentialGeometry.FlatTorus.torPi Λ y ∈ DifferentialGeometry.FlatTorus.torPi Λ '' ellDom Λ pt := ⟨y, hy, rfl⟩
  have hell : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ pt) (DifferentialGeometry.FlatTorus.torPi Λ y) :=
    ((contMDiffOn_ell Λ pt).contMDiffAt
      ((isOpen_image_ellDom Λ pt).mem_nhds hmem)).mdifferentiableAt (by simp)
  have hpi : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y :=
    ((DifferentialGeometry.FlatTorus.contMDiff_torPi Λ) y).mdifferentiableAt (by simp)
  have hev : (ell Λ pt ∘ DifferentialGeometry.FlatTorus.torPi Λ) =ᶠ[nhds y] fun z : E3 => FlatTorus.planeL (z - pt) := by
    filter_upwards [(isOpen_lt (FlatTorus.planeL.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const).mem_nhds hy] with z hz
    exact ell_torPi Λ hz
  have hcomp := mfderiv_comp y hell hpi
  have hD : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ pt ∘ DifferentialGeometry.FlatTorus.torPi Λ) y =
      (FlatTorus.planeL : E3 →L[ℝ] ℝ²) := by
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
    exact ((FlatTorus.planeL.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const pt))).fderiv
  intro v
  let v' : ℝ² := v
  obtain ⟨u, hu⟩ : ∃ u : E3, FlatTorus.planeL u = v' := by
    refine ⟨WithLp.toLp 2 ![v' 0, v' 1, 0], ?_⟩
    ext i
    fin_cases i <;> simp
  refine ⟨mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y u, ?_⟩
  have h2 := DFunLike.congr_fun hcomp u
  rw [hD] at h2
  exact h2.symm.trans hu

theorem ell_dist_bounds (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) (q q' : DifferentialGeometry.FlatTorus.Tor Λ) {r : ℝ}
    (hr : r ≤ FlatTorus.planePeriod Λ / 4) (hq : dist (DifferentialGeometry.FlatTorus.torPi Λ pt) q < r)
    (hq' : dist (DifferentialGeometry.FlatTorus.torPi Λ pt) q' < r) :
    ‖ell Λ pt q - ell Λ pt q'‖ ≤ dist q q' ∧
      dist q q' ≤ ‖ell Λ pt q - ell Λ pt q'‖ + Λ.L 2 / 2 := by
  obtain ⟨y, rfl, hy⟩ := exists_lift_of_dist_lt Λ pt q hq
  obtain ⟨y', rfl, hy'⟩ := exists_lift_of_dist_lt Λ pt q' hq'
  have hLp : 0 < FlatTorus.planePeriod Λ := lt_min (Λ.pos 0) (Λ.pos 1)
  have hdy : ‖FlatTorus.planeL (y - pt)‖ < r := by
    rw [norm_sub_rev] at hy
    exact (FlatTorus.norm_planeL_le _).trans_lt hy
  have hdy' : ‖FlatTorus.planeL (y' - pt)‖ < r := by
    rw [norm_sub_rev] at hy'
    exact (FlatTorus.norm_planeL_le _).trans_lt hy'
  have hmy : y ∈ ellDom Λ pt := by
    change ‖FlatTorus.planeL (y - pt)‖ < _
    linarith
  have hmy' : y' ∈ ellDom Λ pt := by
    change ‖FlatTorus.planeL (y' - pt)‖ < _
    linarith
  rw [ell_torPi Λ hmy, ell_torPi Λ hmy', ← map_sub,
    show y - pt - (y' - pt) = y - y' by abel]
  have hsep : ‖FlatTorus.planeL (y - y')‖ ≤ FlatTorus.planePeriod Λ / 2 := by
    have e : FlatTorus.planeL (y - y') = FlatTorus.planeL (y - pt) - FlatTorus.planeL (y' - pt) := by
      rw [← map_sub]; congr 1; abel
    rw [e]
    have := norm_sub_le (FlatTorus.planeL (y - pt)) (FlatTorus.planeL (y' - pt))
    linarith
  exact ⟨FlatTorus.norm_planeL_le_dist_torPi Λ y y' hsep, FlatTorus.dist_torPi_le Λ y y'⟩

theorem exists_ell_eq (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (pt : E3) (u : ℝ²)
    (hu : ‖u‖ < FlatTorus.planePeriod Λ / 2) :
    ∃ q : DifferentialGeometry.FlatTorus.Tor Λ, ell Λ pt q = u ∧ dist (DifferentialGeometry.FlatTorus.torPi Λ pt) q ≤ ‖u‖ := by
  let w : E3 := WithLp.toLp 2 ![u 0, u 1, 0]
  have hw : FlatTorus.planeL w = u := by
    ext i
    fin_cases i <;> simp [w]
  have hnorm : ‖w‖ = ‖u‖ := by
    have h := FlatTorus.norm_sq_planeL w
    have h2 : w 2 = 0 := by simp [w]
    rw [hw, h2] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h]; ring)
  have hmem : pt + w ∈ ellDom Λ pt := by
    change ‖FlatTorus.planeL (pt + w - pt)‖ < _
    rw [add_sub_cancel_left, hw]
    exact hu
  refine ⟨DifferentialGeometry.FlatTorus.torPi Λ (pt + w), ?_, ?_⟩
  · rw [ell_torPi Λ hmem, add_sub_cancel_left, hw]
  · have h := DifferentialGeometry.FlatTorus.edist_torPi_le Λ pt (pt + w)
    have h2 := DifferentialGeometry.FlatTorus.dist_le_of_edist_le Λ _ _ _ (norm_nonneg _) h
    rwa [show pt - (pt + w) = -w by abel, norm_neg, hnorm] at h2

end DifferentialGeometry.FlatTorus
