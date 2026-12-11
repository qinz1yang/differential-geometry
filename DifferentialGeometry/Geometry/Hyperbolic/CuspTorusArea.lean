module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Basic.Real.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.HalfBallRatio
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovModelChange
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Defs
public import DifferentialGeometry.Geometry.Measure.CuspAngleDensity

open DifferentialGeometry.Geometry.Comparison.Volume.Model

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Hyperbolic


theorem torus_ricciBoundedBelow_zero (Hc : HyperbolicCusp) :
    Comparison.BonnetMyers.RicciBoundedBelow Hc.torusMetric 0 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
    ⟨by rw [finrank_torusModelSpace']; norm_num⟩
  have h := ricciBoundedBelow_of_orthonormal_sectional_bound Hc.torusMetric
    finrank_torusModelSpace'.ge (k := 0) fun x v w _ _ _ => (Hc.torus_flat x v w).ge
  rw [mul_zero] at h
  exact h

theorem torus_ballVolume_cross (Hc : HyperbolicCusp) (x : Topology.Torus) {s b : ℝ}
    (hs : 0 < s) (hsb : s ≤ b) :
    DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x b * ENNReal.ofReal (Real.pi * s ^ 2) ≤
      ENNReal.ofReal (Real.pi * b ^ 2) * DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x s := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
    ⟨by rw [finrank_torusModelSpace']; norm_num⟩
  have hRic : Comparison.BonnetMyers.RicciBoundedBelow Hc.torusMetric
      (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) - 1 : ℕ) : ℝ) *
        0) := by
    rw [mul_zero]
    exact torus_ricciBoundedBelow_zero Hc
  have h := (Comparison.Volume.bishopGromov_of_continuousLinearEquiv
    (ContinuousLinearEquiv.ofFinrankEq (finrank_torusModelSpace'.trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)) Hc.torusMetric hRic x).1 hs hsb
    (by simp)
  simpa only [finrank_torusModelSpace', modelVolume_zero 2 _ (by norm_num),
    euclideanUnitBallVolume_two] using h

theorem torus_ballVolume_le_pi_mul_sq (Hc : HyperbolicCusp) (x : Topology.Torus) (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x r ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  rcases le_or_gt r 0 with hr | hr
  · have hempty : riemannianBallOf Hc.torusMetric x r = ∅ := by
      ext y
      simp only [riemannianBallOf, mem_ofPred_eq, ENNReal.ofReal_of_nonpos hr, not_lt_zero,
        mem_empty_iff_false]
    simp only [DifferentialGeometry.Geometry.Measure.ballVolume, hempty, measure_empty, zero_le]
  · let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
      ⟨by rw [finrank_torusModelSpace']; norm_num⟩
    have hRic : Comparison.BonnetMyers.RicciBoundedBelow Hc.torusMetric
        (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) - 1 : ℕ) : ℝ) *
          0) := by
      rw [mul_zero]
      exact torus_ricciBoundedBelow_zero Hc
    have h := (Comparison.Volume.bishopGromov_of_continuousLinearEquiv
      (ContinuousLinearEquiv.ofFinrankEq (finrank_torusModelSpace'.trans
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)) Hc.torusMetric hRic x).2 hr
      (by simp)
    simpa only [finrank_torusModelSpace', modelVolume_zero 2 _ (by norm_num),
      euclideanUnitBallVolume_two] using h

theorem torus_ballVolume_ne_top (Hc : HyperbolicCusp) (x : Topology.Torus) (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x r ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (torus_ballVolume_le_pi_mul_sq Hc x r)

theorem torus_area_ratio (Hc : HyperbolicCusp) (x : Topology.Torus) {s b : ℝ} (hs : 0 < s)
    (hsb : s ≤ b) :
    let A : ℝ → ℝ := fun r => (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x r).toReal
    A b / b ^ 2 ≤ A s / s ^ 2 ∧ A s / s ^ 2 ≤ Real.pi := by
  intro A
  have hb : 0 < b := hs.trans_le hsb
  have hcross := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (torus_ballVolume_ne_top Hc x s))
    (torus_ballVolume_cross Hc x hs hsb)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hcross
  have habs := ENNReal.toReal_mono ENNReal.ofReal_ne_top (torus_ballVolume_le_pi_mul_sq Hc x s)
  rw [ENNReal.toReal_ofReal (by positivity)] at habs
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (pow_pos hb 2) (pow_pos hs 2)]
    have key : A b * s ^ 2 * Real.pi ≤ A s * b ^ 2 * Real.pi := by
      calc A b * s ^ 2 * Real.pi
          = (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x b).toReal * (Real.pi * s ^ 2) := by ring
        _ ≤ Real.pi * b ^ 2 * (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x s).toReal := hcross
        _ = A s * b ^ 2 * Real.pi := by ring
    exact le_of_mul_le_mul_right key Real.pi_pos
  · rw [div_le_iff₀ (pow_pos hs 2)]
    exact habs

private theorem torus_halfBall_div_cube_antitone_of_area_ratio (Hc : HyperbolicCusp) (x : Topology.Torus)
    (hratio : ∀ s b : ℝ, 0 < s → s ≤ b →
      (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x b).toReal / b ^ 2 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x s).toReal / s ^ 2)
    {z₁ s b : ℝ} (hz₁ : 0 ≤ z₁) (hs : 0 < s) (hsb : s ≤ b) :
    (∫ y in max (-b) (-z₁)..b, (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x (Real.sqrt (b ^ 2 - y ^ 2))).toReal) /
        b ^ 3 ≤
      (∫ y in max (-s) (-z₁)..s, (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x (Real.sqrt (s ^ 2 - y ^ 2))).toReal) /
        s ^ 3 := by
  let : MeasurableSpace Topology.Torus := borel Topology.Torus
  have hfin := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := torusModel) (M := Topology.Torus) Hc.torusMetric
  have hmono : Monotone fun r : ℝ => (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x r).toReal := by
    intro r t hrt
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_lt_ofReal_monotone _ (riemannianEDistOf Hc.torusMetric x) hrt)
  exact DifferentialGeometry.Analysis.halfBall_slice_integral_div_cube_antitone
    (fun _ => ENNReal.toReal_nonneg) hmono hratio hz₁ hs hsb

theorem torus_halfBall_div_cube_antitone (Hc : HyperbolicCusp) (x : Topology.Torus)
    {z₁ s b : ℝ} (hz₁ : 0 ≤ z₁) (hs : 0 < s) (hsb : s ≤ b) :
    (∫ y in max (-b) (-z₁)..b, (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x (Real.sqrt (b ^ 2 - y ^ 2))).toReal) /
        b ^ 3 ≤
      (∫ y in max (-s) (-z₁)..s, (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x (Real.sqrt (s ^ 2 - y ^ 2))).toReal) /
        s ^ 3 :=
  torus_halfBall_div_cube_antitone_of_area_ratio Hc x
    (fun _ _ hs' hsb' => (torus_area_ratio Hc x hs' hsb').1) hz₁ hs hsb

theorem torus_area_le_pi_mul_sq_of_dist_le (Hc : HyperbolicCusp) {D : ℝ}
    (hD : ∀ y z : Topology.Torus, riemannianEDistOf Hc.torusMetric y z ≤ ENNReal.ofReal D) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ ≤
      ENNReal.ofReal (Real.pi * D ^ 2) := by
  let x : Topology.Torus := ((1 : Circle), (1 : Circle))
  have hball (r : ℝ) (hr : |D| < r) :
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ =
        DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x r := by
    have hrpos : 0 < r := (abs_nonneg D).trans_lt hr
    have huniv : riemannianBallOf Hc.torusMetric x r = univ := by
      ext y
      simp only [riemannianBallOf, mem_ofPred_eq, mem_univ, iff_true]
      exact (hD x y).trans_lt ((ENNReal.ofReal_le_ofReal (le_abs_self D)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hrpos).2 hr))
    rw [DifferentialGeometry.Geometry.Measure.ballVolume, huniv]
  have hne : Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ ≠ ⊤ := by
    rw [hball (|D| + 1) (by linarith)]
    exact torus_ballVolume_ne_top Hc x _
  have hreal (r : ℝ) (hr : |D| < r) :
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ).toReal ≤
        Real.pi * r ^ 2 := by
    rw [hball r hr]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (torus_ballVolume_le_pi_mul_sq Hc x r)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hlim : Tendsto (fun r : ℝ => Real.pi * r ^ 2) (𝓝[>] |D|) (𝓝 (Real.pi * |D| ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto |D|).mono_left nhdsWithin_le_nhds
  have hle : (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric
      univ).toReal ≤ Real.pi * D ^ 2 := by
    rw [← sq_abs D]
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hreal r hr
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hle

theorem torus_area_le_four_pi_mul_sq_of_dist_le_two_mul (Hc : HyperbolicCusp)
    {δ : ℝ} (hδ : ∀ y z : Topology.Torus, riemannianEDistOf Hc.torusMetric y z ≤ ENNReal.ofReal (2 * δ)) :
    (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ).toReal ≤
      4 * Real.pi * δ ^ 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (torus_area_le_pi_mul_sq_of_dist_le Hc hδ)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  linarith [h, show Real.pi * (2 * δ) ^ 2 = 4 * Real.pi * δ ^ 2 by ring]

end DifferentialGeometry.Geometry.Hyperbolic
