module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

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
    have h1 := Curvature.sectionalBoundedBelowAt_scaleMetric h c hc
    rwa [mul_div_cancel_right₀ K hc.ne'] at h1

omit [SigmaCompactSpace M] in
theorem curvatureRadius_scaleMetric_le (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (p : M) :
    curvatureRadius (scaleMetric c hc g) p ≤
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius g p :=
  (curvatureRadius_scaleMetric g c hc p).le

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
