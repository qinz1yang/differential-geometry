module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

variable {X : Type*} [MetricSpace X]

def busemannApprox (c : ℝ≥0 → X) (t : ℝ≥0) (x : X) : ℝ :=
  (t : ℝ) - dist x (c t)

def busemann (c : ℝ≥0 → X) (x : X) : ℝ :=
  ⨆ t : ℝ≥0, busemannApprox c t x

private theorem ray_dist_of_le {c : ℝ≥0 → X} (hc : Isometry c)
    {s t : ℝ≥0} (hst : s ≤ t) : dist (c s) (c t) = (t : ℝ) - s := by
  rw [hc.dist_eq]
  change |(s : ℝ) - t| = (t : ℝ) - s
  change (s : ℝ) ≤ t at hst
  rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]

theorem busemannApprox_monotone {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    Monotone (fun t => busemannApprox c t x) := by
  intro s t hst
  have h := dist_triangle x (c s) (c t)
  rw [ray_dist_of_le hc hst] at h
  dsimp only [busemannApprox]
  linarith

theorem abs_busemannApprox_le {c : ℝ≥0 → X} (hc : Isometry c) (t : ℝ≥0) (x : X) :
    |busemannApprox c t x| ≤ dist x (c 0) := by
  have hrad : dist (c 0) (c t) = (t : ℝ) := by
    simpa only [NNReal.coe_zero, sub_zero] using
      ray_dist_of_le hc (s := 0) (t := t) zero_le
  have hleft := dist_triangle x (c 0) (c t)
  have hright := dist_triangle (c 0) x (c t)
  rw [hrad] at hleft hright
  rw [dist_comm (c 0) x] at hright
  rw [abs_le]
  dsimp only [busemannApprox]
  constructor <;> linarith

private theorem busemannApprox_bddAbove {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    BddAbove (range (fun t => busemannApprox c t x)) := by
  refine ⟨dist x (c 0), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (abs_busemannApprox_le hc t x)).2

theorem busemannApprox_le_busemann {c : ℝ≥0 → X} (hc : Isometry c) (t : ℝ≥0) (x : X) :
    busemannApprox c t x ≤ busemann c x :=
  le_ciSup (busemannApprox_bddAbove hc x) t

theorem tendsto_busemannApprox {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    Tendsto (fun t => busemannApprox c t x) atTop (𝓝 (busemann c x)) :=
  tendsto_atTop_ciSup (busemannApprox_monotone hc x) (busemannApprox_bddAbove hc x)

theorem lipschitzWith_busemannApprox (c : ℝ≥0 → X) (t : ℝ≥0) :
    LipschitzWith 1 (busemannApprox c t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have heq : busemannApprox c t x - busemannApprox c t y =
      dist y (c t) - dist x (c t) := by
    dsimp only [busemannApprox]
    ring
  rw [heq]
  exact (abs_dist_sub_le y x (c t)).trans_eq (dist_comm y x)

theorem lipschitzWith_busemann {c : ℝ≥0 → X} (hc : Isometry c) :
    LipschitzWith 1 (busemann c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply le_of_tendsto ((tendsto_busemannApprox hc x).dist (tendsto_busemannApprox hc y))
  exact Filter.Eventually.of_forall fun t => (lipschitzWith_busemannApprox c t).dist_le_mul x y

theorem tendsto_busemannApprox_of_tendsto {c : ℝ≥0 → X} (hc : Isometry c)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0} {x : ι → X} {p : X}
    (ht : Tendsto t l atTop) (hx : Tendsto x l (𝓝 p)) :
    Tendsto (fun i => busemannApprox c (t i) (x i)) l (𝓝 (busemann c p)) := by
  apply ((tendsto_busemannApprox hc p).comp ht).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun i => by simpa only [Function.comp_def, NNReal.coe_one, one_mul] using
      (lipschitzWith_busemannApprox c (t i)).dist_le_mul p (x i))
  simpa only [dist_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => p) l (𝓝 p)).dist hx

theorem abs_busemann_le {c : ℝ≥0 → X} (hc : Isometry c) (x : X) :
    |busemann c x| ≤ dist x (c 0) :=
  le_of_tendsto (tendsto_busemannApprox hc x).abs
    (Filter.Eventually.of_forall fun t => abs_busemannApprox_le hc t x)

theorem busemann_ray {c : ℝ≥0 → X} (hc : Isometry c) (s : ℝ≥0) :
    busemann c (c s) = (s : ℝ) := by
  have hevent : ∀ᶠ t in atTop, busemannApprox c t (c s) = (s : ℝ) := by
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [busemannApprox, ray_dist_of_le hc ht]
    ring
  exact tendsto_nhds_unique (tendsto_busemannApprox hc (c s))
    (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hevent))

theorem tendstoUniformlyOn_busemannApprox {c : ℝ≥0 → X} (hc : Isometry c)
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (busemannApprox c) (busemann c) atTop K :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun t => (lipschitzWith_busemannApprox c t).continuous.continuousOn)
    (fun x _ => busemannApprox_monotone hc x)
    (lipschitzWith_busemann hc).continuous.continuousOn
    (fun x _ => tendsto_busemannApprox hc x)

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray


section MetricOppositeRaysMerge

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray

variable {X : Type*} [MetricSpace X]

theorem dist_eq_add_of_opposite_minimizing_rays {alpha beta : ℝ → X}
    (halpha : ∀ s t, 0 ≤ s → 0 ≤ t → dist (alpha s) (alpha t) = |s - t|)
    (hbeta : ∀ s t, 0 ≤ s → 0 ≤ t → dist (beta s) (beta t) = |s - t|)
    (hcenter : alpha 0 = beta 0)
    (hopposite : ∀ r, 0 ≤ r → dist (alpha r) (beta r) = 2 * r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (alpha s) (beta t) = s + t := by
  have hleft : dist (alpha s) (alpha 0) = s := by
    simpa only [sub_zero, abs_of_nonneg hs] using halpha s 0 hs le_rfl
  have hright : dist (beta 0) (beta t) = t := by
    simpa only [zero_sub, abs_neg, abs_of_nonneg ht] using hbeta 0 t le_rfl ht
  have hupper := dist_triangle (alpha s) (alpha 0) (beta t)
  rw [hleft, hcenter, hright] at hupper
  have hR : 0 ≤ s + t := add_nonneg hs ht
  have hfarLeft : dist (alpha (s + t)) (alpha s) = t := by
    rw [halpha (s + t) s hR hs]
    have hsub : s + t - s = t := by ring
    rw [hsub, abs_of_nonneg ht]
  have hfarRight : dist (beta t) (beta (s + t)) = s := by
    rw [hbeta t (s + t) ht hR]
    have hsub : t - (s + t) = -s := by ring
    rw [hsub, abs_neg, abs_of_nonneg hs]
  have hchain := (dist_triangle (alpha (s + t)) (alpha s) (beta (s + t))).trans
    (add_le_add_right (dist_triangle (alpha s) (beta t) (beta (s + t)))
      (dist (alpha (s + t)) (alpha s)))
  rw [hopposite (s + t) hR, hfarLeft, hfarRight] at hchain
  exact le_antisymm hupper (by linarith)

def oppositeRayLine (alpha beta : ℝ → X) (t : ℝ) : X :=
  if 0 ≤ t then alpha t else beta (-t)

omit [MetricSpace X] in
theorem oppositeRayLine_of_nonneg (alpha beta : ℝ → X) {t : ℝ} (ht : 0 ≤ t) :
    oppositeRayLine alpha beta t = alpha t := by
  simp only [oppositeRayLine, ite_eq_left ht]

omit [MetricSpace X] in
theorem oppositeRayLine_neg_of_nonneg {alpha beta : ℝ → X}
    (hcenter : alpha 0 = beta 0) {t : ℝ} (ht : 0 ≤ t) :
    oppositeRayLine alpha beta (-t) = beta t := by
  rcases eq_or_lt_of_le ht with ht0 | htpos
  · subst t
    simpa only [neg_zero, oppositeRayLine, le_refl, ite_true] using hcenter
  · have hn : ¬0 ≤ -t := by linarith
    simp only [oppositeRayLine, ite_eq_right hn, neg_neg]

theorem isometry_oppositeRayLine {alpha beta : ℝ → X}
    (halpha : ∀ s t, 0 ≤ s → 0 ≤ t → dist (alpha s) (alpha t) = |s - t|)
    (hbeta : ∀ s t, 0 ≤ s → 0 ≤ t → dist (beta s) (beta t) = |s - t|)
    (hcenter : alpha 0 = beta 0)
    (hopposite : ∀ r, 0 ≤ r → dist (alpha r) (beta r) = 2 * r) :
    Isometry (oppositeRayLine alpha beta) := by
  have hcross (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      dist (alpha u) (beta v) = u + v :=
    dist_eq_add_of_opposite_minimizing_rays halpha hbeta hcenter hopposite hu hv
  apply Isometry.of_dist_eq
  intro s t
  by_cases hs : 0 ≤ s
  · by_cases ht : 0 ≤ t
    · simpa only [oppositeRayLine, ite_eq_left hs, ite_eq_left ht, Real.dist_eq] using
        halpha s t hs ht
    · have hnt : 0 ≤ -t := by linarith
      have hst : 0 ≤ s - t := by linarith
      simp only [oppositeRayLine, ite_eq_left hs, ite_eq_right ht]
      rw [hcross s (-t) hs hnt, Real.dist_eq, abs_of_nonneg hst]
      ring
  · have hns : 0 ≤ -s := by linarith
    by_cases ht : 0 ≤ t
    · have hst : s - t ≤ 0 := by linarith
      simp only [oppositeRayLine, ite_eq_right hs, ite_eq_left ht]
      rw [dist_comm (beta (-s)) (alpha t), hcross t (-s) ht hns, Real.dist_eq,
        abs_of_nonpos hst]
      ring
    · have hnt : 0 ≤ -t := by linarith
      simp only [oppositeRayLine, ite_eq_right hs, ite_eq_right ht]
      rw [hbeta (-s) (-t) hns hnt, Real.dist_eq, neg_sub_neg, abs_sub_comm]

theorem exists_isometry_of_opposite_minimizing_rays {alpha beta : ℝ → X} {p : X}
    (halpha : ∀ s t, 0 ≤ s → 0 ≤ t → dist (alpha s) (alpha t) = |s - t|)
    (hbeta : ∀ s t, 0 ≤ s → 0 ≤ t → dist (beta s) (beta t) = |s - t|)
    (halpha0 : alpha 0 = p) (hbeta0 : beta 0 = p)
    (hopposite : ∀ r, 0 ≤ r → dist (alpha r) (beta r) = 2 * r) :
    ∃ gamma : ℝ → X, Isometry gamma ∧ gamma 0 = p ∧
      (∀ t, 0 ≤ t → gamma t = alpha t) ∧
      (∀ t, 0 ≤ t → gamma (-t) = beta t) := by
  have hcenter := halpha0.trans hbeta0.symm
  refine ⟨oppositeRayLine alpha beta,
    isometry_oppositeRayLine halpha hbeta hcenter hopposite, ?_, ?_, ?_⟩
  · simpa only [oppositeRayLine, le_refl, ite_true] using halpha0
  · intro t ht
    exact oppositeRayLine_of_nonneg alpha beta ht
  · intro t ht
    exact oppositeRayLine_neg_of_nonneg hcenter ht

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray

end

end MetricOppositeRaysMerge

end
