module

public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedAVR
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedBallVolumeUpper
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianSequenceVolume
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.PointedLimit
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Comparison.RankThreeComparison
public import DifferentialGeometry.Geometry.Comparison.UniformLocalVolumeCubes
public import DifferentialGeometry.Geometry.Geodesic.Rescaling
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
public import DifferentialGeometry.Geometry.Collapse.SmallScaleCompactness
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
import DifferentialGeometry.Geometry.Comparison.Volume.PointedAVR
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Rat
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Instances.Rat
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Order.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ} {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}

local instance fixedBallLimitTopology : TopologicalSpace L.M := L.topology
local instance fixedBallLimitCharted : ChartedSpace H L.M := L.charted
local instance fixedBallLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance fixedBallLimitT2 : T2Space L.M := L.t2
local instance fixedBallLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact
private local instance fixedBallLimitMeasurable : MeasurableSpace L.M := borel L.M
private local instance fixedBallLimitBorel : BorelSpace L.M := ⟨rfl⟩

local instance fixedBallSourceTopology (i : ℕ) : TopologicalSpace (X.obj i).M :=
  (X.obj i).topology
local instance fixedBallSourceCharted (i : ℕ) : ChartedSpace H (X.obj i).M :=
  (X.obj i).charted
local instance fixedBallSourceSmooth (i : ℕ) : IsManifold I ∞ (X.obj i).M :=
  (X.obj i).smooth
private local instance fixedBallSourceOne (i : ℕ) : IsManifold I 1 (X.obj i).M :=
  IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
local instance fixedBallSourceT2 (i : ℕ) : T2Space (X.obj i).M := (X.obj i).t2
local instance fixedBallSourceSigma (i : ℕ) : SigmaCompactSpace (X.obj i).M :=
  (X.obj i).sigmaCompact
private local instance fixedBallSourceTangentT2 (i : ℕ) :
    T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
private local instance fixedBallSourceMeasurable (i : ℕ) : MeasurableSpace (X.obj i).M :=
  borel (X.obj i).M
private local instance fixedBallSourceBorel (i : ℕ) : BorelSpace (X.obj i).M := ⟨rfl⟩

theorem pointed_ball_volume_lower_of_eventually_at_radius
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : MetricComplete (I := I) L)
    (hsourceComplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.obj i).M)
    (hRic : ∀ i : ℕ, RicciBoundedBelow (I := I) (X.obj i).metric 0)
    {r : ℝ} (hr : 0 < r) (V : ℝ≥0∞)
    (hsource : ∀ᶠ k : ℕ in atTop, V ≤
      riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M)
        (X.obj (subseq k)).metric
        (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint r)) :
    V ≤ riemannianVolumeMeasure (I := I) (M := L.M) L.metric
      (riemannianBallOf L.metric L.basepoint r) := by
  have hreference (k : ℕ) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    rw [hcanonical k]
    rfl
  let n := Module.finrank ℝ E
  let mu := riemannianVolumeMeasure (I := I) (M := L.M) L.metric
  let A := riemannianBallOf L.metric L.basepoint r
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let s : ℕ → ℝ := fun j => r / (1 + epsilon j) ^ 2
  have hepsilon : Tendsto epsilon atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hone : Tendsto (fun j => 1 + epsilon j) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hepsilon
  have hs : Tendsto s atTop (𝓝 r) := by
    simpa only [s, Pi.div_def, one_pow, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).div
        (hone.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hR0 : ENNReal.ofReal (r ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
  have hpow : Tendsto (fun j => ENNReal.ofReal ((s j) ^ n)) atTop
      (𝓝 (ENNReal.ofReal (r ^ n))) := ENNReal.tendsto_ofReal (hs.pow n)
  have hleft := ENNReal.Tendsto.const_mul (a := V) hpow (Or.inl hR0)
  have hsqrt : Tendsto (fun j => Real.sqrt ((1 + epsilon j) ^ n)) atTop
      (𝓝 (1 : ℝ)) := by
    simpa only [one_pow, Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hone.pow n)
  have hcoef : Tendsto (fun j => ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [_root_.ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  have hvol : Tendsto (fun j =>
      ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)) * mu A) atTop (𝓝 (mu A)) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hcoef (Or.inl one_ne_zero)
  have hright : Tendsto (fun j =>
      (ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)) * mu A) * ENNReal.ofReal (r ^ n))
      atTop (𝓝 (mu A * ENNReal.ofReal (r ^ n))) :=
    ENNReal.Tendsto.mul_const hvol (Or.inr ENNReal.ofReal_ne_top)
  have hcross : V * ENNReal.ofReal (r ^ n) ≤ mu A * ENNReal.ofReal (r ^ n) := by
    apply le_of_tendsto_of_tendsto' hleft hright
    intro j
    have he : 0 < epsilon j := by dsimp only [epsilon]; positivity
    have h1 : 0 < 1 + epsilon j := by linarith
    have hsj : 0 < s j := div_pos hr (sq_pos_of_pos h1)
    have hbuffer : (1 + epsilon j) * s j < r := by
      calc
        (1 + epsilon j) * s j = r / (1 + epsilon j) := by
          dsimp only [s]
          field_simp [ne_of_gt h1]
        _ < r := (div_lt_iff₀ h1).2 (by nlinarith)
    have hsjr : s j ≤ r := by
      have hstep : s j ≤ (1 + epsilon j) * s j := by
        nlinarith [mul_nonneg he.le hsj.le]
      exact hstep.trans hbuffer.le
    obtain ⟨k0, hk0⟩ := DifferentialGeometry.Geometry.Comparison.Volume.exists_pointed_buffered_ball_volume_le
      C hreference hcomplete hsj he hbuffer he
    obtain ⟨k1, hk1⟩ := eventually_atTop.mp hsource
    let k := max k0 k1
    let _ : ConnectedSpace (X.obj (subseq k)).M := hconnected (subseq k)
    have hg : RiemannianMetricComplete (I := I) (X.obj (subseq k)).metric :=
      ⟨MetricComplete.complete (I := I) (X.obj (subseq k))
        (hsourceComplete.complete (subseq k))⟩
    have hbishop := (DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_bishop_nonnegative
      (I := I) (M := (X.obj (subseq k)).M) (X.obj (subseq k)).metric hg
      (hRic (subseq k)) (X.obj (subseq k)).basepoint).1 (s j) r hsj hsjr
    calc
      V * ENNReal.ofReal ((s j) ^ n) ≤
          riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M)
            (X.obj (subseq k)).metric
            (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint r) *
              ENNReal.ofReal ((s j) ^ n) :=
        mul_le_mul_left (hk1 k (Nat.le_max_right _ _)) _
      _ ≤ ENNReal.ofReal (r ^ n) *
          riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M)
            (X.obj (subseq k)).metric
            (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint (s j)) :=
        hbishop
      _ ≤ ENNReal.ofReal (r ^ n) *
          (ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)) * mu A) :=
        mul_le_mul_right (hk0 k (Nat.le_max_left _ _)) _
      _ = (ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)) * mu A) *
          ENNReal.ofReal (r ^ n) := mul_comm _ _
  exact (ENNReal.mul_le_mul_iff_left hR0 ENNReal.ofReal_ne_top).1 hcross

theorem pointed_ball_volume_eq_of_eventually_eq
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : MetricComplete (I := I) L)
    (hsourceComplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.obj i).M)
    (hRic : ∀ i : ℕ, RicciBoundedBelow (I := I) (X.obj i).metric 0)
    {r : ℝ} (hr : 0 < r) (V : ℝ≥0∞)
    (hsource : ∀ᶠ k : ℕ in atTop,
      riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M)
        (X.obj (subseq k)).metric
        (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint r) = V) :
    riemannianVolumeMeasure (I := I) (M := L.M) L.metric
      (riemannianBallOf L.metric L.basepoint r) = V := by
  apply le_antisymm
  · exact DifferentialGeometry.Geometry.Comparison.Volume.pointed_ball_volume_upper_of_eventually C hcanonical hcomplete hr V
      (hsource.mono fun _ h => h.le)
  · exact pointed_ball_volume_lower_of_eventually_at_radius C hcanonical hcomplete
      hsourceComplete hconnected hRic hr V (hsource.mono fun _ h => h.ge)

theorem tendsto_pointed_ball_volume_of_eventually_eq
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : MetricComplete (I := I) L)
    (hsourceComplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.obj i).M)
    (hRic : ∀ i : ℕ, RicciBoundedBelow (I := I) (X.obj i).metric 0)
    {r : ℝ} (hr : 0 < r) (V : ℝ≥0∞)
    (hsource : ∀ᶠ k : ℕ in atTop,
      riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M)
        (X.obj (subseq k)).metric
        (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint r) = V) :
    Tendsto (fun k : ℕ =>
      riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M)
        (X.obj (subseq k)).metric
        (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint r))
      atTop (𝓝 (riemannianVolumeMeasure (I := I) (M := L.M) L.metric
        (riemannianBallOf L.metric L.basepoint r))) := by
  rw [pointed_ball_volume_eq_of_eventually_eq C hcanonical hcomplete
    hsourceComplete hconnected hRic hr V hsource]
  exact tendsto_const_nhds.congr' (hsource.mono fun _ h => h.symm)

end DifferentialGeometry.Geometry.Comparison.Volume

end

section

noncomputable section
open Set Metric Filter Real
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov DifferentialGeometry.MetricGeometry
namespace DifferentialGeometry.Geometry.Collapse
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Z : ℕ → Type u} [mZ : ∀ n, MetricSpace (Z n)]
  [∀ n, ChartedSpace H (Z n)] [∀ n, IsManifold I ∞ (Z n)]
  [∀ n, SigmaCompactSpace (Z n)] [∀ n, CompleteSpace (Z n)]

theorem exists_rescaled_cubes_and_volume_on_original_sequence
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
    ∃ r e v : ℝ, 0 < r ∧ r < 1 / 4 ∧ 0 < e ∧ 0 < v ∧
      letI : ∀ n, MetricSpace (Z n) := fun n =>
        (mZ n).rescale (ρ n)⁻¹ (inv_pos.mpr (hρ n))
      ∀ᶠ n in atTop, ∃ y : Z n, ∃ c d : Fin 3 → Z n,
        dist y (p n) < 1 / 2 ∧ Function.Injective (Sum.elim c d) ∧
        y ∉ range c ∪ range d ∧
        {w : EuclideanSpace ℝ (Fin 3) | ∀ j, |w j - dist y (c j)| ≤ e / 4} ⊆
          distanceCoordinates 2 c ''
            riemannianBallOf (scaleMetric ((ρ n)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) y (r / 2) ∧
        LipschitzWith (NNReal.sqrt 3) (distanceCoordinates 2 c) ∧
        ENNReal.ofReal v ≤ ballVolume (scaleMetric ((ρ n)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (hρ n)) 2) (g n)) (p n) 2
 := by
  obtain ⟨_, _, _, _, _, _, _, a₀, A, r, _, _, _, hr, hrsmall, _, _, he, htail⟩ :=
    exists_uniform_rescaled_volume_cubes_of_dimH_gt_two (mZ := mZ)
      hdim g hmetric p hρ hL hsec hconv hdimY
  obtain ⟨v, hv, hvol⟩ :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.eventually_rescaled_ballVolume_lower_of_dimH_gt_two
      (X := fun n => Z n) (mX := mZ) hdim g hmetric p hρ hL hsec hconv hdimY
  refine ⟨r, localVolumeCubeRadius a₀ A r, v, hr, hrsmall, he, hv, ?_⟩
  filter_upwards [htail, hvol] with n hn hnv
  obtain ⟨y, c, d, hy, _, _, _, _, _, _, hcdi, hyanc, hcube, hlip⟩ := hn
  exact ⟨y, c, d, hy, hcdi, hyanc, hcube, hlip, hnv⟩

theorem exists_rescaled_pointed_limit_with_local_cubes_and_volume
    (hdim : Module.finrank ℝ E = 3)
    (g : ∀ n, SmoothRiemannianMetric I (Z n))
    (hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b))
    (p : ∀ n, Z n) {ρ L : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hL : Tendsto L atTop atTop)
    (hsec : ∀ n, ∀ y ∈ riemannianBallOf (g n) (p n) (L n * ρ n),
      SectionalBoundedBelowAt (g n) y (-((L n * ρ n) ^ 2)⁻¹))
    : ∃ (Y : Type) (m : MetricSpace Y),
      let := m
      ∃ (x : Y) (φ : ℕ → ℕ), StrictMono φ ∧ CompleteSpace Y ∧ ProperSpace Y ∧
        @PointedGHConverges (fun n => Z (φ n))
          (fun n => (mZ (φ n)).rescale (ρ (φ n))⁻¹ (inv_pos.mpr (hρ (φ n)))) Y m
          (fun n => p (φ n)) x ∧
        dimH (univ : Set Y) ≤ 3 ∧ fourPointComparison 0 (univ : Set Y) ∧
        (2 < dimH (univ : Set Y) →
          ∃ r e v : ℝ, 0 < r ∧ r < 1 / 4 ∧ 0 < e ∧ 0 < v ∧
          letI : ∀ n, MetricSpace (Z (φ n)) := fun n =>
            (mZ (φ n)).rescale (ρ (φ n))⁻¹ (inv_pos.mpr (hρ (φ n)))
          ∀ᶠ n in atTop, ∃ y : Z (φ n), ∃ c d : Fin 3 → Z (φ n),
            dist y (p (φ n)) < 1 / 2 ∧ Function.Injective (Sum.elim c d) ∧
            y ∉ range c ∪ range d ∧
            {w : EuclideanSpace ℝ (Fin 3) | ∀ j, |w j - dist y (c j)| ≤ e / 4} ⊆
              distanceCoordinates 2 c ''
                riemannianBallOf (scaleMetric ((ρ (φ n))⁻¹ ^ 2)
                  (pow_pos (inv_pos.mpr (hρ (φ n))) 2) (g (φ n))) y (r / 2) ∧
            LipschitzWith (NNReal.sqrt 3) (distanceCoordinates 2 c) ∧
            ENNReal.ofReal v ≤ ballVolume (scaleMetric ((ρ (φ n))⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ (φ n))) 2) (g (φ n))) (p (φ n)) 2) := by
  obtain ⟨Y, m, x, φ, hφ, hcomplete, hproper, hconv, hdimY, hcompY, _⟩ :=
    exists_rescaled_pointed_limit_of_sectional_buffer (mX := mZ) g hmetric p hρ hL hsec
  let := m
  refine ⟨Y, m, x, φ, hφ, hcomplete, hproper, ?_, ?_, hcompY, ?_⟩
  · exact hconv
  · simpa only [hdim, Nat.cast_ofNat] using hdimY
  · intro hdimlo
    exact exists_rescaled_cubes_and_volume_on_original_sequence
      (mZ := fun n => mZ (φ n)) hdim (fun n => g (φ n)) (fun n => hmetric (φ n))
      (fun n => p (φ n)) (fun n => hρ (φ n)) (hL.comp hφ.tendsto_atTop)
      (fun n => hsec (φ n)) hconv hdimlo

end DifferentialGeometry.Geometry.Collapse

end

end
