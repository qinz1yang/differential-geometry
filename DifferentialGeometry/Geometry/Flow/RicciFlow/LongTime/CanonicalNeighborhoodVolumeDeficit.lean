module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.InducedVolumeComparison
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
public import DifferentialGeometry.Geometry.Measure.RoundCylinderVolume
public import DifferentialGeometry.Geometry.Neck.BallVolume
public import DifferentialGeometry.Geometry.Neck.SpatialOverlap
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

public section


set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem neck_case_O10 {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps C1 C2 L : ℝ} {x v : M}
    (heps : eps < 1 / 100) (nk : Geometry.Neck.SpatialNeck g eps v) (hR : 0 < metricScalarAt g x)
    (hC2 : 0 < C2) (hRv : C2⁻¹ * metricScalarAt g x ≤ metricScalarAt g v)
    (hdist : riemannianEDistOf g x v ≤ ENNReal.ofReal (2 * C1 / Real.sqrt (metricScalarAt g x)))
    (hL1 : 30 * Real.sqrt C2 ≤ L) (hL2 : 2 * C1 ≤ L) :
    ∃ z : M, ∃ ρ : ℝ, riemannianEDistOf g x z ≤
        ENNReal.ofReal (L / Real.sqrt (metricScalarAt g x)) ∧
      0 < ρ ∧ ρ ≤ L / Real.sqrt (metricScalarAt g x) ∧
      ballVolume g z ρ < ENNReal.ofReal (ρ ^ 3) := by
  have hsR : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr hR
  have hRv0 : 0 < metricScalarAt g v := nk.Q_pos
  have hsRv : 0 < Real.sqrt (metricScalarAt g v) := Real.sqrt_pos.mpr hRv0
  refine ⟨v, 30 / Real.sqrt (metricScalarAt g v), ?_, div_pos (by norm_num) hsRv, ?_,
    DifferentialGeometry.Geometry.Neck.spatialNeck_ball_volume_lt nk heps⟩
  · exact hdist.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hL2 hsR.le))
  · have hRR : metricScalarAt g x ≤ C2 * metricScalarAt g v := by
      have := mul_le_mul_of_nonneg_left hRv hC2.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC2.ne', one_mul] at this
    have hsq : Real.sqrt (metricScalarAt g x) ≤
        Real.sqrt C2 * Real.sqrt (metricScalarAt g v) := by
      rw [← Real.sqrt_mul hC2.le]
      exact Real.sqrt_le_sqrt hRR
    rw [div_le_div_iff₀ hsRv hsR]
    calc 30 * Real.sqrt (metricScalarAt g x)
        ≤ 30 * (Real.sqrt C2 * Real.sqrt (metricScalarAt g v)) := by linarith
      _ = (30 * Real.sqrt C2) * Real.sqrt (metricScalarAt g v) := by ring
      _ ≤ L * Real.sqrt (metricScalarAt g v) := mul_le_mul_of_nonneg_right hL1 hsRv.le

omit [T2Space M] [SigmaCompactSpace M] in
private theorem mem_ball_mono_O10 {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x y : M} {r s : ℝ}
    (hy : y ∈ riemannianBallOf g x r) (hrs : r ≤ s) : y ∈ riemannianBallOf g x s :=
  lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hrs)

private theorem component_case_O10 {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    (hg : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g) {eps C1 C2 L : ℝ} {x : M}
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)
    (hwhole : W.domain.carrier = connectedComponent x) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2)
    (hL : 8 * C1 * Real.exp (4 * C1 * Real.sqrt C2) ≤ L) :
    ∃ z : M, ∃ ρ : ℝ, riemannianEDistOf g x z ≤
        ENNReal.ofReal (L / Real.sqrt (metricScalarAt g x)) ∧
      0 < ρ ∧ ρ ≤ L / Real.sqrt (metricScalarAt g x) ∧
      ballVolume g z ρ < ENNReal.ofReal (ρ ^ 3) := by
  set R := metricScalarAt g x with hRdef
  have hR : 0 < R := W.Q_pos
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  set E := Real.exp (4 * C1 * Real.sqrt C2) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set s := 2 * C1 / Real.sqrt R with hs
  have hspos : 0 < s := by positivity
  have hball_dom : ∀ r : ℝ, 0 < r → riemannianBallOf g x r ⊆ W.domain.carrier := by
    intro r hr
    rw [hwhole]
    exact (isPathConnected_riemannianBallOf g x hr).isConnected.isPreconnected.subset_connectedComponent
      (by
        change riemannianEDistOf g x x < ENNReal.ofReal r
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr hr)
  have hdom_s : W.domain.carrier ⊆ riemannianBallOf g x s := by
    intro y hy
    refine mem_ball_mono_O10 (W.inside_ball hy) ?_
    have := W.radius_upper
    rw [hs, mul_div_assoc]
    linarith
  refine ⟨x, L / Real.sqrt R, by rw [riemannianEDistOf_self]; exact zero_le,
    div_pos hLpos hsR, le_rfl, ?_⟩
  have hsub : riemannianBallOf g x (L / Real.sqrt R) ⊆ riemannianBallOf g x s :=
    (hball_dom _ (by positivity)).trans hdom_s
  have hC2R : 0 ≤ C2 * R := by positivity
  have hsec : ∀ q ∈ riemannianBallOf g x s,
      SectionalBoundedBelowAt g q (-(Real.sqrt (C2 * R)) ^ 2) := by
    intro q hq
    have hqd := hball_dom s hspos hq
    rw [Real.sq_sqrt hC2R]
    exact sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le g q (W.rm_bound q hqd)
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hBG := DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_le_modelVolume_three g hg x
    (κ := Real.sqrt (C2 * R) ^ 2) (by positivity) hspos hsec
  have hmodel :=
    DifferentialGeometry.Geometry.Comparison.modelVolume_neg_sq_le_euclidean_mul_exp
      (n := 3) (by norm_num) (Real.sqrt_nonneg (C2 * R)) hspos.le
  norm_num only [Nat.reduceSub, Nat.cast_ofNat] at hmodel
  have hqs : 2 * Real.sqrt (C2 * R) * s = 4 * C1 * Real.sqrt C2 := by
    rw [hs, Real.sqrt_mul (by linarith : (0 : ℝ) ≤ C2)]
    field_simp
    ring
  rw [hqs, Volume.euclideanUnitBallVolume_three_eq] at hmodel
  have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hs3 : s ^ 3 = (2 * C1) ^ 3 / Real.sqrt R ^ 3 := by rw [hs, div_pow]
  have hρ3 : (L / Real.sqrt R) ^ 3 = L ^ 3 / Real.sqrt R ^ 3 := div_pow _ _ _
  have hkey : 4 * Real.pi / 3 * s ^ 3 * E < (L / Real.sqrt R) ^ 3 := by
    rw [hs3, hρ3]
    have hR3 : 0 < Real.sqrt R ^ 3 := by positivity
    rw [show 4 * Real.pi / 3 * ((2 * C1) ^ 3 / Real.sqrt R ^ 3) * E =
      (4 * Real.pi / 3 * (2 * C1) ^ 3 * E) / Real.sqrt R ^ 3 by ring]
    apply div_lt_div_of_pos_right _ hR3
    have h8 : (8 * C1 * E) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hL 3
    have hC13 : 1 ≤ C1 ^ 3 := one_le_pow₀ hC1
    have hE3 : E ≤ E ^ 3 := by
      have h1 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
      calc E = E * 1 := by ring
        _ ≤ E * E ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = E ^ 3 := by ring
    have hpos : 0 < C1 ^ 3 * E := by positivity
    nlinarith [Real.pi_pos]
  calc ballVolume g x (L / Real.sqrt R)
      ≤ ballVolume g x s := measure_mono hsub
    _ ≤ ENNReal.ofReal (Volume.Model.modelVolume (-(Real.sqrt (C2 * R) ^ 2)) 3 s) := hBG
    _ ≤ ENNReal.ofReal (4 * Real.pi / 3 * s ^ 3 * E) := ENNReal.ofReal_le_ofReal hmodel
    _ < ENNReal.ofReal ((L / Real.sqrt R) ^ 3) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hkey

theorem canonical_volume_deficit (C1 C2 : ℝ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
        [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M),
        RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g → ∀ {eps : ℝ}, eps < 1 / 100 →
        ∀ {x : M} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x), W.capTubeHasNeckChart eps →
        ∃ z : M, ∃ ρ : ℝ, riemannianEDistOf g x z ≤
            ENNReal.ofReal (L / Real.sqrt (metricScalarAt g x)) ∧
          0 < ρ ∧ ρ ≤ L / Real.sqrt (metricScalarAt g x) ∧
          ballVolume g z ρ < ENNReal.ofReal (ρ ^ 3) := by
  set C1' := max C1 1
  set C2' := max C2 1
  set L := 8 * C1' * Real.exp (4 * C1' * Real.sqrt C2') + 30 * Real.sqrt C2' + 2 * C1'
  have hC1' : 1 ≤ C1' := le_max_right _ _
  have hC2' : 1 ≤ C2' := le_max_right _ _
  have hE := Real.exp_pos (4 * C1' * Real.sqrt C2')
  have hsC2 := Real.sqrt_nonneg C2'
  refine ⟨L, by positivity, ?_⟩
  intro M _ _ _ _ _ g hg eps heps x W hW
  have hR : 0 < metricScalarAt g x := W.Q_pos
  have hsR : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr hR
  have hxdom : x ∈ W.domain.carrier := interior_subset W.center_inside
  have hC2 : 1 ≤ C2 := by
    have h := (W.scalar_bounds x hxdom).2
    by_contra hc
    push Not at hc
    have : C2 * metricScalarAt g x < 1 * metricScalarAt g x := mul_lt_mul_of_pos_right hc hR
    linarith
  have hC1 : 1 ≤ C1 := by
    have h := W.radius_lower.trans W.radius_upper
    rw [div_eq_mul_inv] at h
    have hi : 0 < (Real.sqrt (metricScalarAt g x))⁻¹ := inv_pos.mpr hsR
    nlinarith
  have hC1e : C1' = C1 := max_eq_left hC1
  have hC2e : C2' = C2 := max_eq_left hC2
  have hL1 : 30 * Real.sqrt C2 ≤ L := by rw [← hC2e]; nlinarith
  have hL2 : 2 * C1 ≤ L := by rw [← hC1e]; nlinarith
  have hL3 : 8 * C1 * Real.exp (4 * C1 * Real.sqrt C2) ≤ L := by
    rw [← hC1e, ← hC2e]; nlinarith
  have hdist : ∀ v ∈ W.domain.carrier, riemannianEDistOf g x v ≤
      ENNReal.ofReal (2 * C1 / Real.sqrt (metricScalarAt g x)) := by
    intro v hv
    refine (W.inside_ball hv).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have := W.radius_upper
    rw [mul_div_assoc]
    linarith
  have hneck : ∀ v ∈ W.domain.carrier, Geometry.Neck.SpatialNeck g eps v →
      ∃ z : M, ∃ ρ : ℝ, riemannianEDistOf g x z ≤
          ENNReal.ofReal (L / Real.sqrt (metricScalarAt g x)) ∧
        0 < ρ ∧ ρ ≤ L / Real.sqrt (metricScalarAt g x) ∧
        ballVolume g z ρ < ENNReal.ofReal (ρ ^ 3) := fun v hv nk =>
    neck_case_O10 heps nk hR (by linarith) (W.scalar_bounds v hv).1 (hdist v hv) hL1 hL2
  cases hA : W.alternative with
  | neck data => exact hneck x hxdom data.neck
  | cap data deep =>
    obtain ⟨v, nk, hmap⟩ := hW data deep hA
    have hvt : v ∈ data.tube := by
      rw [← data.tube_eq, ← nk.center_eq, ← hmap]
      exact mem_image_of_mem _ ⟨mem_univ _, by norm_num, by norm_num⟩
    have hvd : v ∈ W.domain.carrier := by
      rw [data.union_eq]
      exact Or.inr hvt
    exact hneck v hvd nk
  | positive whole data sec => exact component_case_O10 hg W whole hC1 hC2 hL3
  | round whole data => exact component_case_O10 hg W whole hC1 hC2 hL3

end DifferentialGeometry.RicciFlow.LongTime
