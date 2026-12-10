module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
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
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitVolumeLimit

open DifferentialGeometry.Topology.Homotopy.LoopModel

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Static

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem scalar_neg_of_defect (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (p : M)
    (hdef : sSup (defectSet g p) < 1) : metricScalarAt g p < 0 := by
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) = 3 := finrank_euclideanSpace_fin
  obtain ⟨basis, -, -, -, horth, -⟩ := exists_orthonormal_curvature_eigenframe g p hdim
  have hON : ∀ i j, g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [horth i j]
    fin_cases i <;> fin_cases j <;> simp [delta3]
  have hneg : ∀ i, ricciTensor g p (basis i) (basis i) < 0 := by
    intro i
    have h1 := defect_quad_le g p (basis i)
    simp only [hON i i, ite_true, mul_one] at h1
    have := (abs_le.mp h1).2
    linarith
  rw [metricScalarAt_eq_orthonormal_trace g p basis hON, Fin.sum_univ_three]
  linarith [hneg 0, hneg 1, hneg 2]

end Static

theorem physSeed {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (s : RegularSlice F.observation) (p : s.stage.Carrier)
    {a v : ℝ} (ha : 0 < a) (h : HasNormalizedSeed s p a v) :
    (∀ q ∈ riemannianBallOf s.metric p (a * Real.sqrt s.time),
        SectionalBoundedBelowAt s.metric q (-((a * Real.sqrt s.time) ^ 2)⁻¹)) ∧
      ENNReal.ofReal (v * (a * Real.sqrt s.time) ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume s.metric p (a * Real.sqrt s.time) := by
  have ht := s.positive
  have hst : 0 < Real.sqrt s.time := Real.sqrt_pos.mpr ht
  have hc : 0 < s.time⁻¹ := inv_pos.mpr ht
  have hs : Real.sqrt s.time⁻¹ * (a * Real.sqrt s.time) = a := by
    rw [Real.sqrt_inv]; field_simp
  have hb := riemannianBallOf_scaleMetric (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) s.time⁻¹ hc s.metric p
    (a * Real.sqrt s.time)
  rw [hs] at hb
  refine ⟨fun q hq => ?_, ?_⟩
  · have hq' : q ∈ riemannianBallOf s.normalizedMetric p a := by
      rw [show s.normalizedMetric = scaleMetric s.time⁻¹ hc s.metric from rfl, hb]; exact hq
    have h1 := (SectionalBoundedBelowAt.scaleMetric_iff hc).mp (h.1 q hq')
    have hK : -(a ^ 2)⁻¹ * s.time⁻¹ = -((a * Real.sqrt s.time) ^ 2)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt ht.le]; field_simp
    rwa [hK] at h1
  · have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
    have h2 := h.2
    rw [← hs] at h2
    exact (DifferentialGeometry.Geometry.Metric.Scaling.le_ballVolume_scaleMetric_iff hdim s.time⁻¹ hc).mp h2

theorem hasSmall_of_traced {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {ρ τ K r : ℝ} (h : H.isTracedRegion t p ρ τ K)
    (hr : 0 < r) (hrρ : r ≤ ρ) (hrτ : r ^ 2 ≤ τ) (hK0 : 0 ≤ K)
    (hK : K ≤ ((Real.sqrt 3 * r) ^ 2)⁻¹) :
    hasSmallParabolicCurvature H t p r := by
  have h' := h.mono hr hrρ (by positivity) hrτ hK0 hK
  obtain ⟨-, -, a, hat, ha, htr⟩ := h'
  have hr3 : 0 < Real.sqrt 3 * r := by positivity
  refine ⟨hr, a, hat, ha, fun x hx => ?_⟩
  obtain ⟨A, hA⟩ := htr x hx
  exact ⟨A, (A.isRmControlled_iff_isRmBoundedBy hr3).2 hA⟩

theorem ball_norm_eq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (s : RegularSlice F.observation) (p : s.stage.Carrier)
    (b : ℝ) :
    riemannianBallOf s.normalizedMetric p b =
      riemannianBallOf s.metric p (b * Real.sqrt s.time) := by
  have ht := s.positive
  have hst : 0 < Real.sqrt s.time := Real.sqrt_pos.mpr ht
  have hc : 0 < s.time⁻¹ := inv_pos.mpr ht
  have hs : Real.sqrt s.time⁻¹ * (b * Real.sqrt s.time) = b := by
    rw [Real.sqrt_inv]; field_simp
  have hb := riemannianBallOf_scaleMetric (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) s.time⁻¹ hc s.metric p
    (b * Real.sqrt s.time)
  rw [hs] at hb
  exact hb

theorem normSeed_of_phys {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (s : RegularSlice F.observation) (p : s.stage.Carrier)
    {b w : ℝ}
    (hsec : ∀ q ∈ riemannianBallOf s.metric p (b * Real.sqrt s.time),
        SectionalBoundedBelowAt s.metric q (-((b * Real.sqrt s.time) ^ 2)⁻¹))
    (hvol : ENNReal.ofReal (w * (b * Real.sqrt s.time) ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume s.metric p (b * Real.sqrt s.time)) :
    HasNormalizedSeed s p b w := by
  have ht := s.positive
  have hc : 0 < s.time⁻¹ := inv_pos.mpr ht
  have hs : Real.sqrt s.time⁻¹ * (b * Real.sqrt s.time) = b := by
    have hst : 0 < Real.sqrt s.time := Real.sqrt_pos.mpr ht
    rw [Real.sqrt_inv]; field_simp
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [show s.normalizedMetric = scaleMetric s.time⁻¹ hc s.metric from rfl,
      SectionalBoundedBelowAt.scaleMetric_iff hc]
    have hq' : q ∈ riemannianBallOf s.metric p (b * Real.sqrt s.time) := by
      rw [← ball_norm_eq]; exact hq
    have h1 := hsec q hq'
    have hK : -(b ^ 2)⁻¹ * s.time⁻¹ = -((b * Real.sqrt s.time) ^ 2)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt ht.le]; field_simp
    rwa [hK]
  · have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
    rw [show s.normalizedMetric = scaleMetric s.time⁻¹ hc s.metric from rfl]
    have := (DifferentialGeometry.Geometry.Metric.Scaling.le_ballVolume_scaleMetric_iff hdim s.time⁻¹ hc (g := s.metric) (p := p) (w := w)
      (t := b * Real.sqrt s.time)).mpr hvol
    rwa [hs] at this

theorem seed_of_witness {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} (s : RegularSlice F.observation)
    (z : s.stage.Carrier) (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric ε C1 C2 z) {κ b : ℝ}
    (hκ : ∀ r : ℝ, 0 < r → r ^ 4 * normSq0S s.metric z 4 (metricRm04At s.metric z) ≤ 1 →
      ENNReal.ofReal (κ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric z r)
    (hb : 0 < b) (hbQ : b ^ 2 * C2 * (s.time * metricScalarAt s.metric z) ≤ 1) :
    HasNormalizedSeed s z b κ := by
  have ht := s.positive
  have hQ := W.Q_pos
  have hC2 : 1 ≤ C2 := W.one_le_comparison_constant
  have hsQ : 0 < Real.sqrt (metricScalarAt s.metric z) := Real.sqrt_pos.mpr hQ
  have hsQsq := Real.sq_sqrt hQ.le
  set Q := metricScalarAt s.metric z with hQdef
  set ρ : ℝ := b * Real.sqrt s.time with hρ
  have hρpos : 0 < ρ := by positivity
  have hρsq : ρ ^ 2 = b ^ 2 * s.time := by rw [hρ, mul_pow, Real.sq_sqrt ht.le]
  have hρQ : ρ ^ 2 * C2 * Q ≤ 1 := by rw [hρsq]; nlinarith
  have hρ1 : ρ * Real.sqrt Q ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < (ρ * Real.sqrt Q) ^ 2 := by nlinarith
    rw [mul_pow, hsQsq] at this
    nlinarith [mul_pos hρpos hρpos]
  have hρrad : ρ ≤ W.radius := by
    refine le_trans ?_ W.radius_lower
    rw [← one_div, le_div_iff₀ hsQ]; exact hρ1
  have hsub : riemannianBallOf s.metric z ρ ⊆ W.domain.carrier :=
    (riemannianBallOf_mono s.metric z hρrad).trans W.ball_inside
  have hCQ : C2 * Q ≤ (ρ ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; nlinarith
  refine normSeed_of_phys s z (b := b) (w := κ) (fun q hq => ?_) ?_
  · have hrm := W.rm_bound q (hsub hq)
    have := sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le s.metric q hrm
    exact this.mono (by linarith)
  · refine hκ ρ hρpos ?_
    have hrm := W.rm_bound z (interior_subset W.center_inside)
    have hC2Q : 0 ≤ C2 * Q := by positivity
    have hN := (Real.sqrt_le_iff.mp hrm).2
    calc ρ ^ 4 * normSq0S s.metric z 4 (metricRm04At s.metric z)
        ≤ ρ ^ 4 * (C2 * Q) ^ 2 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (ρ ^ 2 * C2 * Q) ^ 2 := by ring
      _ ≤ 1 := by
        have h0 : 0 ≤ ρ ^ 2 * C2 * Q := by positivity
        nlinarith

end DifferentialGeometry.RicciFlow.LongTime
