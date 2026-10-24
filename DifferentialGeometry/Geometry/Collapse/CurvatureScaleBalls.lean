import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusBounds
import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
import DifferentialGeometry.Geometry.Collapse.CurvatureScale
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open Filter Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Collapse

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

omit [SigmaCompactSpace M] in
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
    (fun p _ => (isOpen_riemannianBallOf g p (r p)).mem_nhds (hself p))
  rcases t.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun p => ?_⟩
    have hp := ht (mem_univ p)
    simp [hempty] at hp
  · obtain ⟨p₀, hp₀, hmin⟩ := t.exists_min_image r hne
    refine ⟨r p₀, hr0 p₀, fun q => ?_⟩
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.mp (ht (mem_univ q))
    exact (ENNReal.ofReal_le_ofReal (hmin p hp)).trans (hball p q hq)

omit [SigmaCompactSpace M] in
theorem sectionalBoundedBelowAt_scaleMetric_iff {c : ℝ} (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {x : M} {K : ℝ} :
    SectionalBoundedBelowAt (scaleMetric c hc g) x K ↔ SectionalBoundedBelowAt g x (K * c) := by
  constructor
  · intro h v w
    have h1 := h v w
    simp only [scaleMetric_inner,
      DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale c hc g x v w w v] at h1
    have heq : K * (c * g.inner x v v * (c * g.inner x w w) - (c * g.inner x v w) ^ 2) =
        c * (K * c * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) := by
      ring
    rw [heq] at h1
    exact le_of_mul_le_mul_left h1 hc
  · intro h
    have h1 := DifferentialGeometry.RicciFlow.sectionalBoundedBelowAt_scaleMetric h c hc
    rwa [mul_div_cancel_right₀ K hc.ne'] at h1

omit [SigmaCompactSpace M] in
theorem curvatureRadius_scaleMetric_le (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (p : M) :
    curvatureRadius (scaleMetric c hc g) p ≤
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine curvatureRadius_le_iff.mpr fun s hs hP => ?_
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, s = Real.sqrt c * r :=
    ⟨s / Real.sqrt c, by field_simp⟩
  have hr : 0 < r := (mul_pos_iff_of_pos_left hsc).mp hs
  have hPg : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
    intro q hq
    have hq' : q ∈ riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c * r) := by
      rw [riemannianBallOf_scaleMetric]
      exact hq
    have h1 := (sectionalBoundedBelowAt_scaleMetric_iff hc).mp (hP q hq')
    have hK : -((Real.sqrt c * r) ^ 2)⁻¹ * c = -(r ^ 2)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      field_simp
    rwa [hK] at h1
  calc ENNReal.ofReal (Real.sqrt c * r)
      = ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal r := ENNReal.ofReal_mul hsc.le
    _ ≤ ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p :=
        mul_le_mul' le_rfl (ofReal_le_curvatureRadius g hr hPg)

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem abs_toReal_curvatureRadius_sub_le [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hfin : ∀ p, curvatureRadius g p ≠ ⊤) (p q : M) :
    |(curvatureRadius g p).toReal - (curvatureRadius g q).toReal| ≤
      (riemannianEDistOf (I := I) g p q).toReal := by
  have key : ∀ a b : M, (curvatureRadius g a).toReal ≤
      (curvatureRadius g b).toReal + (riemannianEDistOf (I := I) g a b).toReal := by
    intro a b
    have hd : riemannianEDistOf (I := I) g a b ≠ ⊤ := riemannianEDistOf_ne_top g a b
    rw [← ENNReal.toReal_add (hfin b) hd]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin b, hd⟩)
      (curvatureRadius_le_add_riemannianEDistOf g a b)
  rw [abs_sub_le_iff]
  constructor
  · linarith [key p q]
  · have h := key q p
    rw [riemannianEDistOf_comm] at h
    linarith

end DifferentialGeometry.Geometry.Collapse
