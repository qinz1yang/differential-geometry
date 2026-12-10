module

public import DifferentialGeometry.Geometry.Comparison.RankThreeComparison
public import DifferentialGeometry.Geometry.Comparison.UniformLocalVolumeCubes
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.PointedLimit
public import DifferentialGeometry.Geometry.Comparison.Volume.RescaledVolumeNoncollapseLower
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Geodesic.Rescaling
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.UniformZeroWitnesses
public import DifferentialGeometry.Geometry.Comparison.SmallModelGeometry
public import DifferentialGeometry.Geometry.Collapse.SmallRadial
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Collapse.ClosedCutGeometry
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossSymmetry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveLocalVolumeRescaledCubes

open Set Metric Filter Real
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation
namespace DifferentialGeometry.Geometry.Collapse
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Z : ℕ → Type u} [mZ : ∀ n, MetricSpace (Z n)]
  [∀ n, ChartedSpace H (Z n)] [∀ n, IsManifold I ∞ (Z n)]
  [∀ n, SigmaCompactSpace (Z n)] [∀ n, CompleteSpace (Z n)]

theorem exists_uniform_rescaled_volume_cubes
    (g : ∀ n, SmoothRiemannianMetric I (Z n))
    (hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b))
    (p : ∀ n, Z n) {ρ L : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hL : Tendsto L atTop atTop)
    (hsec : ∀ n, ∀ y ∈ riemannianBallOf (g n) (p n) (L n * ρ n),
      SectionalBoundedBelowAt (g n) y (-((L n * ρ n) ^ 2)⁻¹))
    {Y : Type v} [MetricSpace Y] {x : Y}
    (hconv : @PointedGHConverges Z
      (fun n => (mZ n).rescale (ρ n)⁻¹ (inv_pos.mpr (hρ n))) Y _ p x)
    {q : Y} {a b : Fin 3 → Y}
    (hpacket : PairedAngleComparison (1 / 320000) {q} a b)
    (hq : dist q x < 1 / 4) :
    letI : ∀ n, MetricSpace (Z n) := fun n =>
      (mZ n).rescale (ρ n)⁻¹ (inv_pos.mpr (hρ n))
    ∃ a₀ A r R : ℝ, 0 < a₀ ∧ a₀ ≤ A ∧ 0 < r ∧ r < 1 / 4 ∧ 0 < R ∧
      9 / 10 ≤ (1 - 3 * (1 / 600) ^ 2 - 12 * (1 / 600) : ℝ) ∧
      0 < localVolumeCubeRadius a₀ A r ∧ ∀ᶠ n in atTop,
      ∃ y : Z n, ∃ c d : Fin 3 → Z n,
        dist y (p n) < 1 / 2 ∧
        fourPointComparison 1
          (riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) (p n) R) ∧
        range c ∪ range d ⊆
          riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) (p n) R ∧
        riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (2 * r) ⊆
          riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) (p n) R ∧
        PairedAngleComparison (1 / 600)
          (riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (2 * r)) c d ∧
        IsComplete (closedBall y r) ∧
        (∀ z ∈ riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (2 * r),
          ∀ w ∈ range c ∪ range d, dist z w ∈ Icc (a₀ / 2) (A + 1)) ∧
        Function.Injective (Sum.elim c d) ∧ y ∉ range c ∪ range d ∧
        {w : EuclideanSpace ℝ (Fin 3) |
          ∀ j, |w j - dist y (c j)| ≤ localVolumeCubeRadius a₀ A r / 4} ⊆
          distanceCoordinates 2 c ''
            riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (r / 2) ∧
        LipschitzWith (NNReal.sqrt 3) (distanceCoordinates 2 c)
 := by
  let m' : ∀ n, MetricSpace (Z n) := fun n =>
    (mZ n).rescale (ρ n)⁻¹ (inv_pos.mpr (hρ n))
  have : ∀ n, CompleteSpace (Z n) := fun n =>
    ((mZ n).rescale_completeSpace_iff (ρ n)⁻¹ (inv_pos.mpr (hρ n))).mpr inferInstance
  obtain ⟨a₀, A, r, R, ha₀, haA, hr, hrsmall, hR, he, htail⟩ :=
    exists_uniform_local_volume_cubes hconv
      (exists_arbitrarily_short_rescaled_curve (mX := mZ) g hmetric hρ)
      (fun R _ =>
        eventually_fourPointComparison_rescaled_ball (mX := mZ) g hmetric p hρ hL hsec R)
      hpacket hq
  refine ⟨a₀, A, r, R, ha₀, haA, hr, hrsmall, hR, by norm_num, he, ?_⟩
  filter_upwards [htail] with n hn
  obtain ⟨y, c, d, hy, hcn, hanc, hbuf, hp, hc, hb, hcube, hlip⟩ := hn
  have hpy : PairedAngleComparison (1 / 600) {y} c d :=
    hp.mono (singleton_subset_iff.mpr (mem_ball_self (mul_pos (by norm_num) hr)))
  have hquality : (1 / 600 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hinj := hpy.injective_anchors hquality
  have hne : y ∉ range c ∪ range d := hpy.not_mem_anchors (by simp) hquality
  have hball (v : Z n) (s : ℝ) :
      riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) v s = ball v s := by
    ext w
    change riemannianEDistOf (scaleMetric ((ρ n)⁻¹ ^ 2)
      (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) v w < ENNReal.ofReal s ↔ dist w v < s
    rw [riemannianEDistOf_scaleMetric_inv_sq_eq_rescale
      (m := mZ n) (g n) (hmetric n) (hρ n), dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg
  simpa only [hball] using
    ⟨y, c, d, hy, hcn, hanc, hbuf, hp, hc, hb, hinj, hne, hcube, hlip⟩

theorem exists_uniform_rescaled_volume_cubes_of_dimH_gt_two
    (hdim : Module.finrank ℝ E = 3)
    (g : ∀ n, SmoothRiemannianMetric I (Z n))
    (hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b))
    (p : ∀ n, Z n) {ρ L : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hL : Tendsto L atTop atTop)
    (hsec : ∀ n, ∀ y ∈ riemannianBallOf (g n) (p n) (L n * ρ n),
      SectionalBoundedBelowAt (g n) y (-((L n * ρ n) ^ 2)⁻¹))
    {Y : Type v} [MetricSpace Y] {x : Y}
    (hconv : @PointedGHConverges Z
      (fun n => (mZ n).rescale (ρ n)⁻¹ (inv_pos.mpr (hρ n))) Y _ p x)
    (hdimY : 2 < dimH (univ : Set Y)) :
    letI : ∀ n, MetricSpace (Z n) := fun n =>
      (mZ n).rescale (ρ n)⁻¹ (inv_pos.mpr (hρ n))
    ∃ q ∈ ball x (1 / 4), ∃ a b : Fin 3 → Y,
      PairedAngleComparison (1 / 320000) {q} a b ∧
      Function.Injective (Sum.elim a b) ∧ q ∉ range a ∪ range b ∧
    ∃ a₀ A r R : ℝ, 0 < a₀ ∧ a₀ ≤ A ∧ 0 < r ∧ r < 1 / 4 ∧ 0 < R ∧
      9 / 10 ≤ (1 - 3 * (1 / 600) ^ 2 - 12 * (1 / 600) : ℝ) ∧
      0 < localVolumeCubeRadius a₀ A r ∧ ∀ᶠ n in atTop,
      ∃ y : Z n, ∃ c d : Fin 3 → Z n,
        dist y (p n) < 1 / 2 ∧
        fourPointComparison 1
          (riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) (p n) R) ∧
        range c ∪ range d ⊆
          riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) (p n) R ∧
        riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (2 * r) ⊆
          riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) (p n) R ∧
        PairedAngleComparison (1 / 600)
          (riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (2 * r)) c d ∧
        IsComplete (closedBall y r) ∧
        (∀ z ∈ riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (2 * r),
          ∀ w ∈ range c ∪ range d, dist z w ∈ Icc (a₀ / 2) (A + 1)) ∧
        Function.Injective (Sum.elim c d) ∧ y ∉ range c ∪ range d ∧
        {w : EuclideanSpace ℝ (Fin 3) |
          ∀ j, |w j - dist y (c j)| ≤ localVolumeCubeRadius a₀ A r / 4} ⊆
          distanceCoordinates 2 c ''
            riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (r / 2) ∧
        LipschitzWith (NNReal.sqrt 3) (distanceCoordinates 2 c)
 := by
  let m' : ∀ n, MetricSpace (Z n) := fun n =>
    (mZ n).rescale (ρ n)⁻¹ (inv_pos.mpr (hρ n))
  have : ∀ n, CompleteSpace (Z n) := fun n =>
    ((mZ n).rescale_completeSpace_iff (ρ n)⁻¹ (inv_pos.mpr (hρ n))).mpr inferInstance
  have hκ : ∀ n, 0 ≤ (L n ^ 2)⁻¹ := fun n => inv_nonneg.mpr (sq_nonneg _)
  have hκzero : Tendsto (fun n => (L n ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hL)
  have hcompY : fourPointComparison 0 (univ : Set Y) :=
    hconv.fourPointComparison_zero_of_eventual_comparison hκ hκzero fun R _ =>
      eventually_fourPointComparison_rescaled_ball_buffer (mX := mZ) g hmetric p hρ hL hsec R
  have hdimle : dimH (univ : Set Y) ≤ 3 := by
    have h := hconv.dimH_le_of_ceil_covering (Module.finrank ℝ E)
      (fun R => 4 * (2 : ℝ) ^ 2 * Real.sqrt (Module.finrank ℝ E) * Real.sinh (2 * R))
      (fun R hR => by positivity)
      (fun R hR η hη _ =>
        DifferentialGeometry.Geometry.Comparison.Volume.eventually_rescaled_ceil_nets
          (mX := mZ) g hmetric p hρ hL hsec R hR η hη)
    rwa [hdim, Nat.cast_ofNat] at h
  have : CompleteSpace Y := hconv.complete_space
  obtain ⟨q, hq, a, b, hp, hinj, hne⟩ := exists_local_paired_angle_anchors
    (hconv.arbitrarily_short_curves
      (exists_arbitrarily_short_rescaled_curve (mX := mZ) g hmetric hρ))
    hcompY hdimY hdimle x
  exact ⟨q, hq, a, b, hp, hinj, hne,
    exists_uniform_rescaled_volume_cubes (mZ := mZ) g hmetric p hρ hL hsec hconv hp
      (mem_ball.mp hq)⟩

end DifferentialGeometry.Geometry.Collapse

end MoveLocalVolumeRescaledCubes

section MoveSmallZeroRows

open DifferentialGeometry DifferentialGeometry.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric.Approximation Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology
universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓡 3
namespace DifferentialGeometry.Geometry.Collapse
def smallThreeModel (M : Type u) [i1 : MetricSpace M] [i2 : ChartedSpace E3 M]
    [i3 : IsManifold I3 ∞ M] [i4 : SigmaCompactSpace M] : SmallManifoldModel (I := I3) M := by
  exact smallManifoldModel
theorem finite_joint_zero_compactness_smallSources
    (K : ℕ) (hK : 10 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [cX : ∀ i, ChartedSpace E3 (X i)]
    [sX : ∀ i, IsManifold I3 ∞ (X i)] [scX : ∀ i, SigmaCompactSpace (X i)]
    [hXc : ∀ i, CompleteSpace (X i)]
    [connX : ∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I3 (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i))
    {δ ε e T : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e)
    (he1 : e < 1 / 40) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ R : ℝ, T ≤ R ∧ ∃ hR : 0 < R,
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace E3 N),
      letI := cN
      ∃ (_modelSmooth : IsManifold I3 ∞ N)
        (G : ContMDiffRiemannianMetric I3 ((K - 1 : ℕ) : ℕ∞ω) E3 (TangentSpace I3 : N → Type _))
        (q : N),
        ProperSpace N ∧ ConnectedSpace N ∧
        (letI _limitBundle : RiemannianBundle (fun x : N => TangentSpace I3 x) :=
           ⟨G.toRiemannianMetric⟩
         IsRiemannianManifold I3 N) ∧
        (∀ (x : N) (v w : TangentSpace I3 x), 0 ≤ G.sectionalCurvature x v w) ∧
        PointedGHConverges (fun j => p (k j)) q ∧
        ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (DifferentialGeometry.Geometry.Metric.RadialConeData o) ∧
          (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R' : ℝ, ∀ hR' : 0 < R', R₀ ≤ R' →
            Nonempty (@KleinerLottApproximation.KleinerLottApprox N C (mN.rescale R'⁻¹ (inv_pos.mpr hR')) mC q o τ)) ∧
        ∃ (Ns : Type) (_modelTopology : TopologicalSpace Ns) (_modelCharts : ChartedSpace E3 Ns)
          (_modelSmooth : IsManifold I3 ∞ Ns) (_modelHomeomorph : Ns ≃ₜ N),
        ∀ᶠ j in atTop,
          Nonempty (@KleinerLottApproximation.KleinerLottApprox (X (k j)) C
            ((mX (k j)).rescale R⁻¹ (inv_pos.mpr hR)) mC (p (k j)) o δ) ∧
          (letI _sourceRescaled := (mX (k j)).rescale R⁻¹ (inv_pos.mpr hR)
          let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (g (k j))
          ∃ F : X (k j) → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
            (∃ O : Set (X (k j)), IsOpen O ∧
              {x : X (k j) | 1 / 10 ≤ dist x (p (k j)) ∧ dist x (p (k j)) ≤ 10} ⊆ O ∧
              ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O) ∧
            (∀ x, |F x - Metric.infDist x {p (k j)}| < e) ∧
            (∀ x, x ∉ {x : X (k j) | 1 / 20 < dist x (p (k j)) ∧ dist x (p (k j)) < 20} →
              F x = Metric.infDist x {p (k j)}) ∧
            (∀ x y, |(F x - Metric.infDist x {p (k j)}) - (F y - Metric.infDist y {p (k j)})| ≤
              ε * dist x y) ∧
            (∀ x, 0 ≤ F x) ∧ F (p (k j)) = 0 ∧
            (∀ q' ∈ {x : X (k j) | 1 / 10 ≤ dist x (p (k j)) ∧ dist x (p (k j)) ≤ 10},
              1 - ε ≤ Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ∧
                Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ≤ 1 + ε) ∧
            (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x (p (k j)) ∧
              dist x (p (k j)) < 2 + e) ∧
            F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆
              {x : X (k j) | 1 / 10 ≤ dist x (p (k j)) ∧ dist x (p (k j)) ≤ 10} ∧
            (∃ O' : Set (X (k j)), IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
              ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q' ∈ O', gradFun gR F q' ≠ 0) ∧
            ∃ L' : ℝ, 0 ≤ L' ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L') ∧
              ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
              (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
              (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
              tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
                {x : X (k j) | 1 / 5 - e < dist x (p (k j)) ∧ dist x (p (k j)) < 9 / 10 + e} ∧
              ∀ q', Real.sqrt (gR.inner q'
                (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')
                (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')) ≤ L' * (1 + ε)) ∧
          ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I3 I3 (X (k j)) Ns ∞,
            Ψ.source = Metric.ball (p (k j)) (ρ' * R) ∧ Ψ.target = univ := by
  let S := fun i => smallThreeModel (X i)
  let Y := fun i => (S i).Carrier
  let mY := fun i => (S i).metricSpace
  let smallMetrics := mY
  let smallCharts := fun i => (S i).charts
  let smallSmooth := fun i => (S i).smooth
  let smallSigma : ∀ i, SigmaCompactSpace (Y i) := fun i => smallModelSigmaCompact (S i)
  let smallComplete : ∀ i, CompleteSpace (Y i) :=
    fun i => (S i).isometryEquiv.completeSpace
  let smallConnected : ∀ i, ConnectedSpace (Y i) :=
    fun i => (S i).diffeo.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let gY := fun i => (S i).metric (g i)
  let pY := fun i => (S i).diffeo.symm (p i)
  have hm : ∀ i a b, riemannianEDistOf (gY i) a b = ENNReal.ofReal (dist a b) :=
    fun i => (S i).metric_aligned (g i) (hmetric i)
  have hvY : ∀ᶠ i in atTop, ENNReal.ofReal v ≤ DifferentialGeometry.Geometry.Measure.ballVolume (gY i) (pY i) r := by
    filter_upwards [hvol] with i hi
    rw [smallModel_ballVolume, Diffeomorph.apply_symm_apply]
    exact hi
  have hcY : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (gY i) (pY i) R, curvDerivNorm k (gY i) y ≤ A R := by
    intro R hR
    filter_upwards [hcurv R hR] with i hi
    intro k hk y hy
    rw [smallModel_curvDerivNorm]
    apply hi k hk ((S i).diffeo y)
    rw [smallModel_ball_preimage] at hy
    simpa only [mem_preimage, pY, Diffeomorph.apply_symm_apply] using hy
  have hsY : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (gY i) (pY i) (L i),
      SectionalBoundedBelowAt (gY i) y (-η i) := by
    filter_upwards [hsec] with i hi
    intro y hy
    apply Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross (g i) (S i).diffeo y
    apply hi ((S i).diffeo y)
    rw [smallModel_ball_preimage] at hy
    simpa only [mem_preimage, pY, Diffeomorph.apply_symm_apply] using hy
  obtain ⟨k, hk, R, hTR, hR, N, mN, cN, sN, G, q, hproper, hconnected, hriem,
    hsecN, hGH, C, mC, o, hcone, hlim, Ns, tNs, cNs, sNs, hhome, hpackets⟩ :=
    finite_joint_zero_compactness K hK hr hv A gY hm pY hvY hcY hη hL hsY
      hδ hδ1 hε hε1 he he1
  let limitMetric := mN
  let limitCharts := cN
  let limitSmooth := sN
  let coneMetric := mC
  let modelTopology := tNs
  let modelCharts := cNs
  let modelSmooth := sNs
  have hGHOriginal : PointedGHConverges (fun j => p (k j)) q :=
    hGH.comap_source_isometry (fun j => (S (k j)).isometryEquiv.symm) (fun j => rfl)
  refine ⟨k, hk, R, hTR, hR, N, mN, cN, sN, G, q, hproper, hconnected, hriem,
    hsecN, hGHOriginal, C, mC, o, hcone, hlim, Ns, tNs, cNs, sNs, hhome, ?_⟩
  filter_upwards [hpackets] with j hj
  rcases hj with ⟨happrox, hradial, hcharts⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases happrox with ⟨approx⟩
    have transported := smallModelBackKleinerLottApprox (mM := mX (k j)) (S (k j))
      (pY (k j)) R⁻¹ (inv_pos.mpr hR) approx
    simpa only [pY, Diffeomorph.apply_symm_apply] using Nonempty.intro transported
  · rcases hradial with ⟨F, hF⟩
    refine ⟨smallModelBackFunction (mM := mX (k j)) (S (k j)) F, ?_⟩
    have ht := smallModel_radial_spec_back (mM := mX (k j)) (S (k j)) (g (k j))
      R hR (pY (k j)) F ε e (1 / 10) 10 le_rfl le_rfl hF
    simpa only [pY, Diffeomorph.apply_symm_apply, mem_ofPred_eq] using ht
  · intro level hlevel
    obtain ⟨chart, hsource, htarget⟩ := hcharts level hlevel
    refine ⟨smallModelBackPartialDiffeomorph (mM := mX (k j)) (S (k j)) chart, ?_, ?_⟩
    · have ht := smallModelBackPartialDiffeomorph_ball_source (mM := mX (k j)) (S (k j))
        chart (pY (k j)) (level * R) hsource
      simpa only [pY, Diffeomorph.apply_symm_apply] using ht
    · rw [smallModelBackPartialDiffeomorph_target, htarget]
def smallCompactThreeModel (M : Type u) [i5 : MetricSpace M] [i6 : ChartedSpace E3 M]
    [i7 : IsManifold I3 ∞ M] [i8 : CompactSpace M] : SmallManifoldModel (I := I3) M := by
  exact smallManifoldModel
theorem uniform_joint_zero_witnesses_smallSources
    {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [cX : ∀ i, ChartedSpace E3 (X i)]
    [sX : ∀ i, IsManifold I3 ∞ (X i)] [cptX : ∀ i, CompactSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
      CurvatureRadius.curvatureRadius (g i) p) (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v)
    (hder : ∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
        curvatureDerivativeNorm (g i) k y ≤
          A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    {ε δ' e T : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ' : 0 < δ') (he : 0 < e)
    (he1 : e < 1 / 40) :
    ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ i in atTop, ∀ (p : X i) (r : ℝ) (hr : 0 < r),
      r ≤ 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
      ∃ s ∈ Icc T V, ∃ hs : 0 < s,
      ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace E3 N),
        letI := cN
        ∃ (_limitSmooth : IsManifold I3 ∞ N)
          (G : ContMDiffRiemannianMetric I3 ((K - 1 : ℕ) : ℕ∞ω) E3 (TangentSpace I3 : N → Type _))
          (q : N),
          ProperSpace N ∧ ConnectedSpace N ∧
          (letI _limitBundle : RiemannianBundle (fun x : N => TangentSpace I3 x) :=
           ⟨G.toRiemannianMetric⟩
           IsRiemannianManifold I3 N) ∧
          (∀ (x : N) (u₁ u₂ : TangentSpace I3 x), 0 ≤ G.sectionalCurvature x u₁ u₂) ∧
          fourPointComparison 0 (univ : Set N) ∧
          (∀ x y : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧
            f ⟨1, by norm_num⟩ = y ∧ ∀ t₁ t₂, dist (f t₁) (f t₂) = dist x y * dist t₁ t₂) ∧
          ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (DifferentialGeometry.Geometry.Metric.RadialConeData o) ∧
            ProperSpace C ∧
            (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R' : ℝ, ∀ hR' : 0 < R', R₀ ≤ R' →
              Nonempty (@KleinerLottApproximation.KleinerLottApprox N C (mN.rescale R'⁻¹ (inv_pos.mpr hR')) mC q o τ)) ∧
          ∃ (Ns : Type) (_modelTopology : TopologicalSpace Ns) (_modelCharts : ChartedSpace E3 Ns)
            (_modelSmooth : IsManifold I3 ∞ Ns) (_modelHomeomorph : Ns ≃ₜ N),
            (∀ y ∈ Metric.ball p (400 * (s * r)),
              SectionalBoundedBelowAt (g i) y (-((1 / 60) ^ 2 * (s * r)⁻¹ ^ 2))) ∧
            Nonempty (@KleinerLottApproximation.KleinerLottApprox (X i) C
              ((mX i).rescale (s * r)⁻¹ (inv_pos.mpr (mul_pos hs hr))) mC p o δ) ∧
            (letI _sourceRescaled := (mX i).rescale (s * r)⁻¹ (inv_pos.mpr (mul_pos hs hr))
            let gR := scaleMetric ((s * r)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (mul_pos hs hr)) 2) (g i)
            ∃ F : X i → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
              (∃ O : Set (X i), IsOpen O ∧ {x : X i | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
                ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O) ∧
              (∀ x, |F x - Metric.infDist x {p}| < e) ∧
              (∀ x, x ∉ {x : X i | 1 / 20 < dist x p ∧ dist x p < 20} →
                F x = Metric.infDist x {p}) ∧
              (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤
                ε * dist x y) ∧
              (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
              (∀ q' ∈ {x : X i | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
                1 - ε ≤ Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ∧
                  Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ≤ 1 + ε) ∧
              (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x p ∧ dist x p < 2 + e) ∧
              F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : X i | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
              (∃ O' : Set (X i), IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
                ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q' ∈ O', gradFun gR F q' ≠ 0) ∧
              ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
                ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
                (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
                (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
                tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
                  {x : X i | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
                ∀ q', Real.sqrt (gR.inner q'
                  (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')
                  (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')) ≤ L * (1 + ε)) ∧
            ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I3 I3 (X i) Ns ∞,
              Ψ.source = Metric.ball p (ρ' * (s * r)) ∧ Ψ.target = univ := by
  let S := fun i => smallCompactThreeModel (X i)
  clear_value S
  let Y := fun i => (S i).Carrier
  let mY := fun i => (S i).metricSpace
  let smallMetrics := mY
  let smallCharts := fun i => (S i).charts
  let smallSmooth := fun i => (S i).smooth
  let smallCompact : ∀ i, CompactSpace (Y i) :=
    fun i => (S i).diffeo.toHomeomorph.symm.compactSpace
  let gY := fun i => (S i).metric (g i)
  have hm : ∀ i a b, riemannianEDistOf (gY i) a b = ENNReal.ofReal (dist a b) :=
    fun i => (S i).metric_aligned (g i) (hmetric i)
  have hs : ∀ i (p : Y i),
      ENNReal.ofReal (α i * Volume.firstVolumeScale (gY i) p (α i)⁻¹) ≤
        CurvatureRadius.curvatureRadius (gY i) p := by
    intro i p
    rw [smallModel_firstVolumeScale, smallModel_curvatureRadius]
    exact hstand i ((S i).diffeo p)
  have hd : ∀ i (p : Y i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (gY i) p (C * Volume.firstVolumeScale (gY i) p v),
        curvatureDerivativeNorm (gY i) k y ≤
          A C v * (Volume.firstVolumeScale (gY i) p v ^ (k + 2))⁻¹ := by
    intro i p v hv hvc hav C hC hCa k hk y hy
    rw [smallModel_curvatureDerivativeNorm, smallModel_firstVolumeScale]
    apply hder i ((S i).diffeo p) v hv hvc hav C hC hCa k hk ((S i).diffeo y)
    rw [smallModel_ball_preimage, smallModel_firstVolumeScale] at hy
    exact hy
  obtain ⟨V, hTV, δ, hδ, hδδ', hpackets⟩ :=
    uniform_joint_zero_witnesses (T := T) gY hm hα hs K hK A hA hd hΛ hw hwc
      hε hε1 hδ' he he1
  refine ⟨V, hTV, δ, hδ, hδδ', ?_⟩
  refine hpackets.mono ?_
  intro i hi p r hr hbound
  have hboundY : r ≤ 2 * Volume.firstVolumeScale (gY i) ((S i).diffeo.symm p)
      (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := by
    rw [smallModel_firstVolumeScale, Diffeomorph.apply_symm_apply]
    exact hbound
  obtain ⟨scale, hscale, hscalePos, N, mN, cN, sN, G, q, hproper, hconnected,
    hriem, hsec, hfour, hsegments, C, mC, o, hcone, hproperC, hlim,
    Ns, tNs, cNs, sNs, hhome, hcurvature, happrox, hradial, hcharts⟩ :=
    hi ((S i).diffeo.symm p) r hr hboundY
  let limitMetric := mN
  let limitCharts := cN
  let limitSmooth := sN
  let coneMetric := mC
  let modelTopology := tNs
  let modelCharts := cNs
  let modelSmooth := sNs
  refine ⟨scale, hscale, hscalePos, N, mN, cN, sN, G, q, hproper, hconnected,
    hriem, hsec, hfour, hsegments, C, mC, o, hcone, hproperC, hlim,
    Ns, tNs, cNs, sNs, hhome, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyS : (S i).diffeo.symm y ∈ Metric.ball ((S i).diffeo.symm p)
        (400 * (scale * r)) := by
      exact ((S i).isometryEquiv.symm.dist_eq y p).le.trans_lt hy
    have hb := hcurvature ((S i).diffeo.symm y) hyS
    have hmetricBack :
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gY i) (S i).diffeo.symm = g i := by
      dsimp only [gY]
      rw [SmallManifoldModel.metric, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,
        Diffeomorph.symm_trans_self, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
    exact hmetricBack ▸
      Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross (gY i) (S i).diffeo.symm y hb
  · rcases happrox with ⟨approx⟩
    have transported := smallModelBackKleinerLottApprox (mM := mX i) (S i)
      ((S i).diffeo.symm p) (scale * r)⁻¹ (inv_pos.mpr (mul_pos hscalePos hr)) approx
    exact (S i).diffeo.apply_symm_apply p ▸ Nonempty.intro transported
  · rcases hradial with ⟨F, hF⟩
    refine ⟨smallModelBackFunction (mM := mX i) (S i) F, ?_⟩
    have ht := smallModel_radial_spec_back (mM := mX i) (S i) (g i)
      (scale * r) (mul_pos hscalePos hr) ((S i).diffeo.symm p) F ε e
      (3 / 40) 11 (by norm_num) (by norm_num) hF
    exact (S i).diffeo.apply_symm_apply p ▸ ht
  · intro level hlevel
    obtain ⟨chart, hsource, htarget⟩ := hcharts level hlevel
    refine ⟨smallModelBackPartialDiffeomorph (mM := mX i) (S i) chart, ?_, ?_⟩
    · have ht := smallModelBackPartialDiffeomorph_ball_source (mM := mX i) (S i)
        chart ((S i).diffeo.symm p) (level * (scale * r)) hsource
      exact (S i).diffeo.apply_symm_apply p ▸ ht
    · rw [smallModelBackPartialDiffeomorph_target, htarget]
end DifferentialGeometry.Geometry.Collapse

end MoveSmallZeroRows

end
