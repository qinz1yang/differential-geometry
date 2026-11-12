module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Comparison.Volume.HalfEuclideanScale
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

section VaryingPointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (X : PointedRiemannianSeq.{u, uE, uH} (I := I))

local instance halfScaleSourceTopology (i : ℕ) : TopologicalSpace (X.obj i).M :=
  (X.obj i).topology
local instance halfScaleSourceCharted (i : ℕ) : ChartedSpace H (X.obj i).M :=
  (X.obj i).charted
local instance halfScaleSourceSmooth (i : ℕ) : IsManifold I ∞ (X.obj i).M :=
  (X.obj i).smooth
local instance halfScaleSourceT2 (i : ℕ) : T2Space (X.obj i).M := (X.obj i).t2
local instance halfScaleSourceSigma (i : ℕ) : SigmaCompactSpace (X.obj i).M :=
  (X.obj i).sigmaCompact
private local instance halfScaleSourceTangentT2 (i : ℕ) : T2Space (TangentBundle I (X.obj i).M) :=
  (X.obj i).t2TangentBundle
private local instance halfScaleSourceMeasurable (i : ℕ) : MeasurableSpace (X.obj i).M :=
  borel (X.obj i).M
private local instance halfScaleSourceBorel (i : ℕ) : BorelSpace (X.obj i).M := ⟨rfl⟩

theorem exists_halfEuclideanScales_tendsto_zero
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.obj i).M)
    (hunit : ∀ i : ℕ,
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint 1) <
          DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) / 2)
    (hcollapse : Tendsto (fun i : ℕ =>
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint 1))
      atTop (𝓝 0)) :
    ∃ delta : ℕ → ℝ,
      (∀ i : ℕ, 0 < delta i ∧ delta i < 1 ∧
        riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
          (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint (delta i)) =
            (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) / 2) *
              ENNReal.ofReal ((delta i) ^ Module.finrank ℝ E)) ∧
      Tendsto delta atTop (𝓝 0) := by
  classical
  have hscales : ∀ i : ℕ, ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint delta) =
          (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) / 2) *
            ENNReal.ofReal (delta ^ Module.finrank ℝ E) := by
    intro i
    let _ : ConnectedSpace (X.obj i).M := hconnected i
    have hg : RiemannianMetricComplete (I := I) (X.obj i).metric :=
      ⟨hcomplete.complete i⟩
    exact DifferentialGeometry.Geometry.Riemannian.VolumeComparison.exists_ball_volume_eq_half_euclidean (I := I) (X.obj i).metric hg
      (X.obj i).basepoint (hunit i)
  choose delta hpositive hsmall hequal using hscales
  refine ⟨delta, fun i => ⟨hpositive i, hsmall i, hequal i⟩, ?_⟩
  let n := Module.finrank ℝ E
  let a : ℝ≥0∞ := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n / 2
  have ha : 0 < a :=
    ENNReal.div_pos (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne' (by norm_num)
  have hbound : ∀ i : ℕ, a * ENNReal.ofReal ((delta i) ^ n) ≤
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint 1) := by
    intro i
    exact (hequal i).symm.le.trans
      (measure_mono (riemannianBallOf_mono (I := I) (X.obj i).metric
        (X.obj i).basepoint (hsmall i).le))
  apply Metric.tendsto_nhds.2
  intro epsilon hepsilon
  have hthreshold : 0 < a * ENNReal.ofReal (epsilon ^ n) :=
    ENNReal.mul_pos ha.ne' (ENNReal.ofReal_pos.mpr (pow_pos hepsilon n)).ne'
  filter_upwards [hcollapse.eventually (Iio_mem_nhds hthreshold)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpositive i).le]
  by_contra hn
  have hle : epsilon ≤ delta i := le_of_not_gt hn
  have hpower : ENNReal.ofReal (epsilon ^ n) ≤ ENNReal.ofReal ((delta i) ^ n) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hepsilon.le hle n)
  exact hi.not_ge ((mul_le_mul_right hpower a).trans (hbound i))

end VaryingPointed

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
