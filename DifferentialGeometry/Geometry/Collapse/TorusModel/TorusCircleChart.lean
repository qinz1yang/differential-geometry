module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.AnnularAdaptedCoordinates
public import DifferentialGeometry.Geometry.Metric.FlatTorus.HorizontalChart
public import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleChart
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

open DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

def torLift (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (j : DifferentialGeometry.FlatTorus.Tor Λ) : E3 :=
  (DifferentialGeometry.FlatTorus.torPi_surjective Λ j).choose

theorem torPi_torLift (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    DifferentialGeometry.FlatTorus.torPi Λ (torLift Λ j) = j :=
  (DifferentialGeometry.FlatTorus.torPi_surjective Λ j).choose_spec

def torEta (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (R : ℝ) (j : DifferentialGeometry.FlatTorus.Tor Λ) (q : DifferentialGeometry.FlatTorus.Tor Λ) : ℝ² :=
  R⁻¹ • ell Λ (torLift Λ j) q

theorem torEta_center (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (R : ℝ) (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    torEta Λ R j j = 0 := by
  have h := ell_base Λ (torLift Λ j)
  rw [torPi_torLift] at h
  rw [torEta, h, smul_zero]

section Chart

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} (hβ2 : 0 < β 2)
  (hβ2s : β 2 ≤ 1 / 10 ^ 7) (hL2 : Λ.L 2 ≤ R * β 2) (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ)

include hR hβ2 hβ2s hLp in
theorem torLp_ge : 8 * 10 ^ 7 * R ≤ FlatTorus.planePeriod Λ := by
  refine le_trans ?_ hLp
  rw [le_div_iff₀ hβ2]
  have : 8 * 10 ^ 7 * R * β 2 ≤ 8 * 10 ^ 7 * R * (1 / 10 ^ 7) :=
    mul_le_mul_of_nonneg_left hβ2s (mul_nonneg (by norm_num) hR.le)
  linarith

theorem mem_image_ellDom_of_dist_lt (pt : E3) (q : DifferentialGeometry.FlatTorus.Tor Λ) {r : ℝ}
    (hr : r ≤ FlatTorus.planePeriod Λ / 2) (h : dist (DifferentialGeometry.FlatTorus.torPi Λ pt) q < r) :
    q ∈ DifferentialGeometry.FlatTorus.torPi Λ '' ellDom Λ pt := by
  obtain ⟨y, rfl, hy⟩ := exists_lift_of_dist_lt Λ pt q h
  refine ⟨y, ?_, rfl⟩
  change ‖FlatTorus.planeL (y - pt)‖ < _
  rw [norm_sub_rev] at hy
  linarith [FlatTorus.norm_planeL_le (y - pt)]

include hR hβ2 hβ2s hLp in
theorem contMDiffOn_torEta (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (torEta Λ R j)
      (@ball _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace j 200) := by
  have hLp' := torLp_ge Λ hR hβ2 hβ2s hLp
  have hsm : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (torEta Λ R j)
      (DifferentialGeometry.FlatTorus.torPi Λ '' ellDom Λ (torLift Λ j)) := by
    have h := (contMDiffOn_ell Λ (torLift Λ j))
    exact ((contDiff_const_smul R⁻¹).contMDiff :
      ContMDiff 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) ∞ fun v : ℝ² => R⁻¹ • v).comp_contMDiffOn h
  refine hsm.mono fun q hq => ?_
  refine mem_image_ellDom_of_dist_lt Λ (torLift Λ j) q (r := 200 * R) (by nlinarith) ?_
  have h2 : R⁻¹ * dist q j < 200 := hq
  rw [dist_comm, torPi_torLift]
  rw [inv_mul_lt_iff₀ hR] at h2
  linarith

include hR hβ2 hβ2s hLp in
theorem torEta_dist_bounds (j q q' : DifferentialGeometry.FlatTorus.Tor Λ) (hq : dist q j < 200 * R)
    (hq' : dist q' j < 200 * R) :
    ‖torEta Λ R j q - torEta Λ R j q'‖ ≤ R⁻¹ * dist q q' ∧
      R⁻¹ * dist q q' ≤ ‖torEta Λ R j q - torEta Λ R j q'‖ + R⁻¹ * (Λ.L 2 / 2) := by
  have hLp' := torLp_ge Λ hR hβ2 hβ2s hLp
  obtain ⟨h1, h2⟩ := ell_dist_bounds Λ (torLift Λ j) q q' (r := 200 * R) (by linarith)
    (by rw [torPi_torLift, dist_comm]; exact hq)
    (by rw [torPi_torLift, dist_comm]; exact hq')
  have hRi := inv_pos.mpr hR
  have hn : ‖torEta Λ R j q - torEta Λ R j q'‖ =
      R⁻¹ * ‖ell Λ (torLift Λ j) q - ell Λ (torLift Λ j) q'‖ := by
    rw [torEta, torEta, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRi]
  rw [hn]
  refine ⟨mul_le_mul_of_nonneg_left h1 hRi.le, ?_⟩
  calc R⁻¹ * dist q q'
      ≤ R⁻¹ * (‖ell Λ (torLift Λ j) q - ell Λ (torLift Λ j) q'‖ + Λ.L 2 / 2) :=
        mul_le_mul_of_nonneg_left h2 hRi.le
    _ = R⁻¹ * ‖ell Λ (torLift Λ j) q - ell Λ (torLift Λ j) q'‖ + R⁻¹ * (Λ.L 2 / 2) :=
        mul_add R⁻¹ _ _

include hR hβ2 hβ2s hLp in
theorem surjective_mfderiv_torEta (j q : DifferentialGeometry.FlatTorus.Tor Λ) (hq : dist q j < 200 * R) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (torEta Λ R j) q) := by
  have hLp' := torLp_ge Λ hR hβ2 hβ2s hLp
  obtain ⟨y, rfl, hy⟩ := exists_lift_of_dist_lt Λ (torLift Λ j) q (r := 200 * R)
    (by rw [torPi_torLift, dist_comm]; exact hq)
  have hmem : y ∈ ellDom Λ (torLift Λ j) := by
    change ‖FlatTorus.planeL (y - torLift Λ j)‖ < _
    rw [norm_sub_rev] at hy
    nlinarith [FlatTorus.norm_planeL_le (y - torLift Λ j)]
  have hell := surjective_mfderiv_ell Λ (torLift Λ j) hmem
  have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ (torLift Λ j))
      (DifferentialGeometry.FlatTorus.torPi Λ y) :=
    ((contMDiffOn_ell Λ (torLift Λ j)).contMDiffAt
      ((isOpen_image_ellDom Λ (torLift Λ j)).mem_nhds ⟨y, hmem, rfl⟩)).mdifferentiableAt
      (by decide)
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (fun v : ℝ² => R⁻¹ • v)
      (ell Λ (torLift Λ j) (DifferentialGeometry.FlatTorus.torPi Λ y)) :=
    ((contDiff_const_smul R⁻¹ : ContDiff ℝ ∞ fun v : ℝ² => R⁻¹ • v).contMDiff.mdifferentiableAt
      (by simp))
  have hcomp := mfderiv_comp (DifferentialGeometry.FlatTorus.torPi Λ y) hL hdiff
  have hLd : mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) (fun v : ℝ² => R⁻¹ • v)
      (ell Λ (torLift Λ j) (DifferentialGeometry.FlatTorus.torPi Λ y)) =
      (R⁻¹ • ContinuousLinearMap.id ℝ ℝ² : ℝ² →L[ℝ] ℝ²) := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (ell Λ (torLift Λ j) (DifferentialGeometry.FlatTorus.torPi Λ y))).const_smul R⁻¹).fderiv
  have hη : torEta Λ R j =
      (fun v : ℝ² => R⁻¹ • v) ∘ ell Λ (torLift Λ j) := rfl
  rw [hη, hcomp, hLd]
  intro w
  let w' : ℝ² := w
  obtain ⟨u, hu⟩ := hell (R • w')
  refine ⟨u, ?_⟩
  have h3 : R⁻¹ • (R • w') = w' := by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  change R⁻¹ • mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ (torLift Λ j)) (DifferentialGeometry.FlatTorus.torPi Λ y) u = w'
  rw [hu]
  exact h3

include hR hβ2s hL2 in
theorem torEps_le : R⁻¹ * (Λ.L 2 / 2) ≤ 1 / 10 ^ 7 := by
  have hRi := inv_pos.mpr hR
  have h1 : R⁻¹ * (Λ.L 2 / 2) ≤ R⁻¹ * (R * β 2 / 2) := by
    apply mul_le_mul_of_nonneg_left _ hRi.le
    linarith
  have h2 : R⁻¹ * (R * β 2 / 2) = β 2 / 2 := by field_simp
  linarith

include hR hβ2 hβ2s hLp in
theorem torEta_dist_le (j q q' : DifferentialGeometry.FlatTorus.Tor Λ) (hq : dist q j < 200 * R)
    (hq' : dist q' j < 200 * R) :
    dist (torEta Λ R j q) (torEta Λ R j q') ≤ 2 * (R⁻¹ * dist q q') := by
  have h := (torEta_dist_bounds Λ hR hβ2 hβ2s hLp j q q' hq hq').1
  rw [dist_eq_norm]
  have : 0 ≤ R⁻¹ * dist q q' := mul_nonneg (inv_pos.mpr hR).le dist_nonneg
  linarith

include hR in
theorem torRescaledBall {x j : DifferentialGeometry.FlatTorus.Tor Λ} {r : ℝ}
    (h : @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x j < r) :
    dist x j < r * R := by
  rw [mul_comm r R]
  exact (inv_mul_lt_iff₀ hR).mp h

include hR hβ2 hβ2s hLp in
theorem torEta_lipschitz (j x y : DifferentialGeometry.FlatTorus.Tor Λ)
    (hx : @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x j < 200)
    (hy : @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist y j < 200) :
    dist (torEta Λ R j x) (torEta Λ R j y) ≤
      2 * @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x y := by
  have h := torEta_dist_le Λ hR hβ2 hβ2s hLp j x y
    (by simpa using torRescaledBall Λ hR hx)
    (by simpa using torRescaledBall Λ hR hy)
  exact h

include hR hβ2 hβ2s hL2 hLp in
theorem torEta_enclosure (j x : DifferentialGeometry.FlatTorus.Tor Λ) {a : ℝ}
    (hx : @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x j < 200)
    (h : ‖torEta Λ R j x‖ < a) :
    @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x j < a + 1 / 10 ^ 7 := by
  have hb := (torEta_dist_bounds Λ hR hβ2 hβ2s hLp j x j
    (torRescaledBall Λ hR hx)
    (by
      rw [@dist_self _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toPseudoMetricSpace j]
      exact mul_pos (by norm_num) hR)).2
  rw [torEta_center, sub_zero] at hb
  change R⁻¹ * dist x j < a + 1 / 10 ^ 7
  exact hb.trans_lt (add_lt_add_of_lt_of_le h (torEps_le Λ hR hβ2s hL2))

include hR hβ2 hβ2s hL2 hLp in
def torChart (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    letI := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    CircleChart 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) := by
  have hRi := inv_pos.mpr hR
  have hMc : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) := complete_of_compact
  have hrank : ∀ x : DifferentialGeometry.FlatTorus.Tor Λ,
      @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ hRi).toDist x j < 200 →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (torEta Λ R j) x) := fun x hx =>
    surjective_mfderiv_torEta Λ hR hβ2 hβ2s hLp j x
      (by simpa using torRescaledBall Λ hR hx)
  letI := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ hRi
  letI := radialScaledBundle (DifferentialGeometry.FlatTorus.torMetric Λ) R⁻¹ hRi
  letI : IsContinuousRiemannianBundle E3 (fun x : DifferentialGeometry.FlatTorus.Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos hRi 2) (DifferentialGeometry.FlatTorus.torMetric Λ)).toContinuousRiemannianMetric)
  letI : IsRiemannianManifold 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
    radialScaledManifold (m := DifferentialGeometry.FlatTorus.torusMetricSpace Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹ hRi
  letI : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) :=
    ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ hRi).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
    scaleMetric (R⁻¹ ^ 2) (pow_pos hRi 2) (DifferentialGeometry.FlatTorus.torMetric Λ)
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := DifferentialGeometry.FlatTorus.Tor Λ) gR :=
    isMetricNorm_of_riemannianBundle gR
  exact CircleChart.ofLocalModel gR hnR (η := torEta Λ R j) (p := j)
    (contMDiffOn_torEta Λ hR hβ2 hβ2s hLp j) (fun x hx => hrank x hx)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      have h := torEta_lipschitz Λ hR hβ2 hβ2s hLp j x y hx hy
      exact_mod_cast h)
    (torEta_center Λ R j)
    (fun x hx hlt => by
      have h := torEta_enclosure Λ hR hβ2 hβ2s hL2 hLp j x hx (a := 100) hlt
      exact lt_trans h (by norm_num))
    (fun x hx h0 => by
      have h := torEta_enclosure Λ hR hβ2 hβ2s hL2 hLp j x hx (a := 1)
        (by rw [h0, norm_zero]; norm_num)
      exact lt_trans h (by norm_num))

end Chart

end DifferentialGeometry.Geometry.Collapse
