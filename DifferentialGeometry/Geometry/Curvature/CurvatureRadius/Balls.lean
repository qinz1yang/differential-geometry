module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.NegativePlane
public import DifferentialGeometry.Geometry.Metric.BasicBounds
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Geometry.Metric.SectionalFromCurvatureBound
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
public import DifferentialGeometry.Geometry.Metric.Scaling

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison
open Filter Set
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Geometry.Curvature.CurvatureRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem ofReal_le_curvatureRadius (g : SmoothRiemannianMetric I M) {p : M} {r : ℝ}
    (hr : 0 < r)
    (hP : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) :
    ENNReal.ofReal r ≤ curvatureRadius g p := by
  unfold curvatureRadius
  exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hP le_rfl))

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem curvatureRadius_le_iff {g : SmoothRiemannianMetric I M} {p : M} {a : ℝ≥0∞} :
    curvatureRadius g p ≤ a ↔
      ∀ r : ℝ, 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
          ENNReal.ofReal r ≤ a := by
  unfold curvatureRadius
  simp only [iSup_le_iff]

end DifferentialGeometry.Geometry.Curvature.CurvatureRadius

namespace DifferentialGeometry.Geometry.Curvature.CurvatureRadius


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem curvatureRadius_le_add_riemannianEDistOf (g : SmoothRiemannianMetric I M) (p q : M) :
    curvatureRadius g p ≤ curvatureRadius g q + riemannianEDistOf (I := I) g p q := by
  refine curvatureRadius_le_iff.mpr fun r hr hP => ?_
  by_cases hle : ENNReal.ofReal r ≤ riemannianEDistOf (I := I) g p q
  · exact hle.trans le_add_self
  · rw [not_le] at hle
    have hd : riemannianEDistOf (I := I) g p q ≠ ⊤ := ne_top_of_lt hle
    have hdeq : riemannianEDistOf (I := I) g p q =
        ENNReal.ofReal (riemannianEDistOf (I := I) g p q).toReal :=
      (ENNReal.ofReal_toReal hd).symm
    have hd0 : 0 ≤ (riemannianEDistOf (I := I) g p q).toReal := ENNReal.toReal_nonneg
    have hdr : (riemannianEDistOf (I := I) g p q).toReal < r := by
      rw [hdeq] at hle
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hle
    have hs : 0 < r - (riemannianEDistOf (I := I) g p q).toReal := sub_pos.mpr hdr
    have hP' : ∀ x ∈ riemannianBallOf g q (r - (riemannianEDistOf (I := I) g p q).toReal),
        SectionalBoundedBelowAt g x
          (-((r - (riemannianEDistOf (I := I) g p q).toReal) ^ 2)⁻¹) := by
      intro x hx
      have hxq : riemannianEDistOf (I := I) g q x <
          ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) := hx
      have hxp : x ∈ riemannianBallOf g p r := by
        change riemannianEDistOf (I := I) g p x < ENNReal.ofReal r
        calc riemannianEDistOf (I := I) g p x
            ≤ riemannianEDistOf (I := I) g p q + riemannianEDistOf (I := I) g q x :=
              riemannianEDistOf_triangle g p q x
          _ < riemannianEDistOf (I := I) g p q +
              ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) :=
              ENNReal.add_lt_add_left hd hxq
          _ = ENNReal.ofReal (riemannianEDistOf (I := I) g p q).toReal +
              ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) := by
              rw [ENNReal.ofReal_toReal hd]
          _ = ENNReal.ofReal r := by
              rw [← ENNReal.ofReal_add hd0 hs.le]
              congr 1
              ring
      refine (hP x hxp).mono ?_
      have hpow : (r - (riemannianEDistOf (I := I) g p q).toReal) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ hs.le (by linarith) 2
      have hinv : (r ^ 2)⁻¹ ≤ ((r - (riemannianEDistOf (I := I) g p q).toReal) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hpow
      linarith
    have hq := ofReal_le_curvatureRadius g hs hP'
    calc ENNReal.ofReal r
        = ENNReal.ofReal (r - (riemannianEDistOf (I := I) g p q).toReal) +
            ENNReal.ofReal (riemannianEDistOf (I := I) g p q).toReal := by
          rw [← ENNReal.ofReal_add hs.le hd0]
          congr 1
          ring
      _ ≤ curvatureRadius g q + riemannianEDistOf (I := I) g p q := by
          rw [← hdeq]
          exact add_le_add hq le_rfl

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem one_le_curvatureRadius_of_sectional_ball (g : SmoothRiemannianMetric I M) (p : M)
    (hsec : ∀ q ∈ riemannianBallOf g p 1, SectionalBoundedBelowAt g q (-1)) :
    1 ≤ curvatureRadius g p := by
  have h := ofReal_le_curvatureRadius g (p := p) (r := 1) one_pos (by
    intro q hq
    simpa only [one_pow, inv_one] using hsec q hq)
  rwa [_root_.ENNReal.ofReal_one] at h

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem exists_admissible_gt_of_ofReal_lt_curvatureRadius (g : SmoothRiemannianMetric I M)
    {p : M} {r : ℝ} (hR : ENNReal.ofReal r < curvatureRadius g p) :
    ∃ s : ℝ, r < s ∧ 0 < s ∧
      ∀ q ∈ riemannianBallOf g p s, SectionalBoundedBelowAt g q (-(s ^ 2)⁻¹) := by
  unfold curvatureRadius at hR
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hR
  obtain ⟨hspos, hs⟩ := lt_iSup_iff.mp hs
  obtain ⟨hP, hs⟩ := lt_iSup_iff.mp hs
  exact ⟨s, (ENNReal.ofReal_lt_ofReal_iff hspos).mp hs, hspos, hP⟩

end DifferentialGeometry.Geometry.Curvature.CurvatureRadius

namespace DifferentialGeometry.Geometry.Curvature.CurvatureRadius


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private theorem sectionalBoundedBelowAt_scaled
    {g : SmoothRiemannianMetric I M} {K : ℝ} {x : M}
    (hsec : SectionalBoundedBelowAt g x K) (c : ℝ) (hc : 0 < c) :
    SectionalBoundedBelowAt (scaleMetric c hc g) x (K / c) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  intro v w
  simp only [scaleMetric_inner, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale c hc g x v w w v]
  have hcoefficient :
      K / c * (c * g.inner x v v * (c * g.inner x w w) - (c * g.inner x v w) ^ 2) =
        c * (K * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) := by
    field_simp [hc.ne']
  rw [hcoefficient]
  exact mul_le_mul_of_nonneg_left (hsec v w) hc.le

private theorem mul_curvatureRadius_le_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) :
    ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p ≤
      curvatureRadius (scaleMetric c hc g) p := by
  conv_lhs => rw [curvatureRadius]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun hsec => ?_
  have hscaled : ∀ q ∈ riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c * r),
      SectionalBoundedBelowAt (scaleMetric c hc g) q (-((Real.sqrt c * r) ^ 2)⁻¹) := by
    intro q hq
    rw [riemannianBallOf_scaleMetric c hc g p r] at hq
    have h := sectionalBoundedBelowAt_scaled (hsec q hq) c hc
    have hcoefficient : -(r ^ 2)⁻¹ / c = -((Real.sqrt c * r) ^ 2)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rwa [hcoefficient] at h
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact le_iSup_of_le (Real.sqrt c * r)
    (le_iSup_of_le (mul_pos (Real.sqrt_pos.mpr hc) hr)
      (le_iSup_of_le hscaled le_rfl))

theorem curvatureRadius_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) :
    curvatureRadius (scaleMetric c hc g) p =
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p := by
  apply le_antisymm ?_ (mul_curvatureRadius_le_scaleMetric g c hc p)
  have hback := mul_curvatureRadius_le_scaleMetric (scaleMetric c hc g)
    c⁻¹ (inv_pos.mpr hc) p
  have hinverse : scaleMetric c⁻¹ (inv_pos.mpr hc) (scaleMetric c hc g) = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [hinverse] at hback
  have hfactors : ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (Real.sqrt c⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c), Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', ENNReal.ofReal_one]
  calc
    curvatureRadius (scaleMetric c hc g) p =
        (ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (Real.sqrt c⁻¹)) *
          curvatureRadius (scaleMetric c hc g) p := by rw [hfactors, one_mul]
    _ = ENNReal.ofReal (Real.sqrt c) *
        (ENNReal.ofReal (Real.sqrt c⁻¹) * curvatureRadius (scaleMetric c hc g) p) :=
      mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p :=
      mul_le_mul' le_rfl hback

theorem physical_curvatureRadius_eq_of_normalized
    (g : SmoothRiemannianMetric I M) (t : ℝ) (ht : 0 < t) (p : M) (r : ℝ)
    (hradius : curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht) g) p = ENNReal.ofReal r) :
    curvatureRadius g p = ENNReal.ofReal (Real.sqrt t * r) := by
  have hundo : scaleMetric t ht (scaleMetric t⁻¹ (inv_pos.mpr ht) g) = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have h := curvatureRadius_scaleMetric (scaleMetric t⁻¹ (inv_pos.mpr ht) g) t ht p
  rw [hundo, hradius, ← ENNReal.ofReal_mul (Real.sqrt_nonneg t)] at h
  exact h

end DifferentialGeometry.Geometry.Curvature.CurvatureRadius

namespace DifferentialGeometry.Geometry.Curvature.CurvatureRadius

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private theorem curvatureRadius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < curvatureRadius g p := by
  have hcont : Continuous (fun y : M =>
      normSq0S (I := I) g y 4 (metricRm04 (I := I) (M := M) g y)) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) g (metricRm04 (I := I) (M := M) g)
  have hU : {y : M | normSq0S (I := I) g y 4 (metricRm04 (I := I) (M := M) g y) <
      normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1} ∈ 𝓝 p :=
    hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r₀, hr₀, hsub⟩ := exists_riemannianBallOf_subset_of_mem_nhds g p hU
  have hK0 : 0 ≤ Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) :=
    Real.sqrt_nonneg _
  have hden : 0 < Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1 := by
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r₀
      (1 / (Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1)) :=
    ⟨_, rfl⟩
  have hrpos : 0 < r := by
    rw [hr]
    exact lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := by
    rw [hr]
    exact min_le_left _ _
  have hrK : r ≤ 1 / (Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1) := by
    rw [hr]
    exact min_le_right _ _
  have hr1 : r ≤ 1 := by
    refine hrK.trans ?_
    rw [div_le_one hden]
    linarith
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hmul : r * (Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1) ≤ 1 := by
    rwa [le_div_iff₀ hden] at hrK
  have hKr2 : Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) * r ^ 2 ≤ 1 := by
    nlinarith
  have hKr : Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) ≤ (r ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (pow_pos hrpos 2)]
    exact hKr2
  have hP : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
    intro q hq
    have hqU := hsub (riemannianBallOf_mono g p hrr₀ hq)
    have hqC : normSq0S (I := I) g q 4 (metricRm04At (I := I) (M := M) g q) ≤
        normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1 := by
      simp only [Set.mem_ofPred_eq, metricRm04_apply] at hqU
      exact hqU.le
    have hsec := DifferentialGeometry.Geometry.Metric.sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le
      (I := I) g q hqC
    exact hsec.mono (by linarith)
  calc (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hrpos
    _ ≤ curvatureRadius g p := by
      unfold curvatureRadius
      exact le_iSup_of_le r (le_iSup_of_le hrpos (le_iSup_of_le hP le_rfl))

theorem toReal_curvatureRadius_pos (g : SmoothRiemannianMetric I M) {p : M}
    (hfin : curvatureRadius g p ≠ ⊤) : 0 < (curvatureRadius g p).toReal :=
  ENNReal.toReal_pos (curvatureRadius_pos g p).ne' hfin

theorem sectionalBoundedBelowAt_of_curvatureRadius_ne_top (g : SmoothRiemannianMetric I M)
    {p : M} (hfin : curvatureRadius g p ≠ ⊤) :
    ∀ q ∈ riemannianBallOf g p (curvatureRadius g p).toReal,
      SectionalBoundedBelowAt g q (-(((curvatureRadius g p).toReal) ^ 2)⁻¹) := by
  have hRpos : 0 < (curvatureRadius g p).toReal :=
    ENNReal.toReal_pos (curvatureRadius_pos g p).ne' hfin
  intro q hq v w
  have hqlt : riemannianEDistOf (I := I) g p q <
      ENNReal.ofReal (curvatureRadius g p).toReal := hq
  have hd : riemannianEDistOf (I := I) g p q ≠ ⊤ := ne_top_of_lt hqlt
  have hd0 : 0 ≤ (riemannianEDistOf (I := I) g p q).toReal := ENNReal.toReal_nonneg
  have hdR : (riemannianEDistOf (I := I) g p q).toReal < (curvatureRadius g p).toReal := by
    rw [← ENNReal.ofReal_toReal hd] at hqlt
    exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mp hqlt
  have hev : ∀ᶠ r in 𝓝[<] (curvatureRadius g p).toReal,
      -(r ^ 2)⁻¹ * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2) ≤
        metricRm04StandardAt (I := I) (M := M) g q v w w v := by
    filter_upwards [Ioo_mem_nhdsLT hdR] with r hr
    have hrpos : 0 < r := lt_of_le_of_lt hd0 hr.1
    have hlt : ENNReal.ofReal r < curvatureRadius g p := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hr.2
    have hqr : q ∈ riemannianBallOf g p r := by
      change riemannianEDistOf (I := I) g p q < ENNReal.ofReal r
      rw [← ENNReal.ofReal_toReal hd]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hr.1
    exact sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hqr v w
  have hcont : ContinuousAt
      (fun r : ℝ => -(r ^ 2)⁻¹ * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2))
      (curvatureRadius g p).toReal := by
    have hne : (curvatureRadius g p).toReal ^ 2 ≠ 0 := by positivity
    exact (((continuousAt_id.pow 2).inv₀ hne).neg).mul continuousAt_const
  exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

theorem exists_pos_le_curvatureRadius [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : M, ENNReal.ofReal ρ ≤ curvatureRadius g p := by
  have hloc : ∀ p : M, ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (2 * r) < curvatureRadius g p := by
    intro p
    obtain ⟨s, hs0, hs, hsR⟩ := ENNReal.lt_iff_exists_real_btwn.mp (curvatureRadius_pos g p)
    have hspos : 0 < s := ENNReal.ofReal_pos.mp hs
    refine ⟨s / 2, by positivity, ?_⟩
    rwa [mul_div_cancel₀ s two_ne_zero]
  choose r hr0 hrR using hloc
  have hball : ∀ p q : M, q ∈ riemannianBallOf g p (r p) →
      ENNReal.ofReal (r p) ≤ curvatureRadius g q := by
    intro p q hq
    have hq' : riemannianEDistOf (I := I) g p q < ENNReal.ofReal (r p) := hq
    have hsum : ENNReal.ofReal (r p) + ENNReal.ofReal (r p) <
        curvatureRadius g q + ENNReal.ofReal (r p) :=
      calc ENNReal.ofReal (r p) + ENNReal.ofReal (r p) = ENNReal.ofReal (2 * r p) := by
            rw [← ENNReal.ofReal_add (hr0 p).le (hr0 p).le, two_mul]
        _ < curvatureRadius g p := hrR p
        _ ≤ curvatureRadius g q + riemannianEDistOf (I := I) g p q :=
            curvatureRadius_le_add_riemannianEDistOf g p q
        _ ≤ curvatureRadius g q + ENNReal.ofReal (r p) := add_le_add le_rfl hq'.le
    exact ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hsum).le
  have hself : ∀ p : M, p ∈ riemannianBallOf g p (r p) := by
    intro p
    change riemannianEDistOf (I := I) g p p < ENNReal.ofReal (r p)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (hr0 p)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p : M => riemannianBallOf g p (r p))
    (fun p _ => (Metric.isOpen_riemannianBallOf g p (r p)).mem_nhds (hself p))
  rcases t.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun p => ?_⟩
    have hp := ht (mem_univ p)
    simp [hempty] at hp
  · obtain ⟨p₀, hp₀, hmin⟩ := t.exists_min_image r hne
    refine ⟨r p₀, hr0 p₀, fun q => ?_⟩
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.mp (ht (mem_univ q))
    exact (ENNReal.ofReal_le_ofReal (hmin p hp)).trans (hball p q hq)

variable [T3Space M] [ConnectedSpace M]

omit [CompleteSpace E] [T2Space M] in
theorem lipschitzWith_curvatureScale
    (g : SmoothRiemannianMetric I M) (hfin : ∀ p, curvatureRadius g p ≠ ⊤) (c : ℝ≥0) :
    letI := inducedMetricSpace g
    LipschitzWith c (fun p => (c : ℝ) * (curvatureRadius g p).toReal) :=
  inducedMetricSpace_lipschitzWith_iff.2 fun p q => by
    have hc : 0 ≤ (c : ℝ) := c.coe_nonneg
    have key : ∀ a b : M, (curvatureRadius g a).toReal ≤
        (curvatureRadius g b).toReal + (riemannianEDistOf (I := I) g a b).toReal := by
      intro a b
      have hd : riemannianEDistOf (I := I) g a b ≠ ⊤ := riemannianEDistOf_ne_top g a b
      rw [← ENNReal.toReal_add (hfin b) hd]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin b, hd⟩)
        (curvatureRadius_le_add_riemannianEDistOf g a b)
    have habs : |(curvatureRadius g p).toReal - (curvatureRadius g q).toReal| ≤
        (riemannianEDistOf (I := I) g p q).toReal := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [key p q]
      · have h := key q p
        rw [riemannianEDistOf_comm] at h
        linarith
    calc
      |(c : ℝ) * (curvatureRadius g p).toReal - (c : ℝ) * (curvatureRadius g q).toReal|
          = (c : ℝ) * |(curvatureRadius g p).toReal - (curvatureRadius g q).toReal| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      _ ≤ (c : ℝ) * (riemannianEDistOf (I := I) g p q).toReal :=
            mul_le_mul_of_nonneg_left habs hc

omit [T2Space M] in
theorem exists_toReal_curvatureRadius_bounds [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hfin : ∀ p, curvatureRadius g p ≠ ⊤) :
    ∃ a b : ℝ, 0 < a ∧ ∀ p : M,
      a ≤ (curvatureRadius g p).toReal ∧ (curvatureRadius g p).toReal ≤ b := by
  obtain ⟨a, ha, hfloor⟩ := exists_pos_le_curvatureRadius g
  let := inducedMetricSpace g
  have hLip := lipschitzWith_curvatureScale g hfin 1
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image hLip.continuous.continuousOn
  refine ⟨a, b, ha, fun p => ⟨?_, ?_⟩⟩
  · have h := ENNReal.toReal_mono (hfin p) (hfloor p)
    rwa [ENNReal.toReal_ofReal ha.le] at h
  · have h := hb (mem_image_of_mem _ (mem_univ p))
    simpa using h

end DifferentialGeometry.Geometry.Curvature.CurvatureRadius

namespace DifferentialGeometry.Geometry.Curvature.CurvatureRadius


local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureRadius_lt_three_of_sectional_le (g : SmoothRiemannianMetric I M)
    (x : M) (hdim : 2 ≤ Module.finrank ℝ E)
    (hup : ∀ u w : TangentSpace I x, metricRm04StandardAt g x u w w u ≤
      -(1 / 8) * (g.inner x u u * g.inner x w w - g.inner x u w ^ 2)) :
    curvatureRadius g x < 3 := by
  have hdim1 : 1 < Module.finrank ℝ E := by omega
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := @exists_ne E hnt 0
  obtain ⟨w, hvw⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (R := ℝ) (M := E) hdim1 hv
  have hw : ∀ t : ℝ, w - t • v ≠ 0 := by
    intro t h
    have hzero : (-t) • v + (1 : ℝ) • w = 0 := by
      calc
        (-t) • v + (1 : ℝ) • w = (-t) • v + (1 : ℝ) • (t • v) := by
          rw [sub_eq_zero.mp h]
        _ = (-t) • v + t • v := by rw [one_smul]
        _ = (-t + t) • v := by rw [add_smul]
        _ = 0 := by simp
    exact one_ne_zero ((LinearIndependent.pair_iff.mp hvw) (-t) 1 hzero).2
  have hgram : 0 < g.inner x v v * g.inner x w w - g.inner x v w ^ 2 :=
    DifferentialGeometry.Geometry.Metric.gram_pos_of_sub_smul_ne_zero g x hv hw
  exact curvatureRadius_lt_three_of_negative_plane g x v w hgram (hup v w)

theorem sectionalBoundedBelowAt_mono_ball (g : SmoothRiemannianMetric I M) (p : M)
    {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hP : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) :
    ∀ q ∈ riemannianBallOf g p s, SectionalBoundedBelowAt g q (-(s ^ 2)⁻¹) := by
  intro q hq
  refine (hP q (riemannianBallOf_mono g p hsr hq)).mono ?_
  exact neg_le_neg (inv_anti₀ (pow_pos hs 2) (pow_le_pow_left₀ hs.le hsr 2))

theorem sectional_ball_of_buffer {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    {p : X} {r R κ : ℝ}
    (h : ∀ y ∈ _root_.Metric.ball p r, SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹)) (hR : R ≤ r)
    (hκ : κ ≤ -(r ^ 2)⁻¹) : ∀ y ∈ _root_.Metric.ball p R, SectionalBoundedBelowAt g y κ :=
  fun y hy => (h y (_root_.Metric.ball_subset_ball hR hy)).mono hκ

end DifferentialGeometry.Geometry.Curvature.CurvatureRadius
