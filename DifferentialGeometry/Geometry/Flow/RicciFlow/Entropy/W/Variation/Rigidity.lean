module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.Monotonicity
public import DifferentialGeometry.Analysis.Integration.Measure.PositiveWeight

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow.Entropy

noncomputable section

open _root_.Bundle Filter MeasureTheory DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

open DifferentialGeometry.Analysis.Integration.Measure.Family
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {M : Type u}

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

local instance instMeasurableSpaceRigidity : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem wEntropyFirstVariation_eq_neg_two_mul_tau_integral_square
    [I.Boundaryless] [CompactSpace M]
    {D Dr : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (u : Real -> M -> Real)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x) u)
    (hpos : ∀ r : Real, r ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ x : M, 0 < u r x)
    {s : Real} (hs : s ∈ Dr.regular) (hspos : 0 < s)
    (hTs : T - s ∈ D.regular) :
    let n := Module.finrank Real E
    let G := reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T
    let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
    let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
    let q : Real -> M -> Real := fun r x =>
      (G.metric r).inner x
        (gradientFun (I := I) (G.metric r) (f r) x)
        (gradientFun (I := I) (G.metric r) (f r) x)
    let hf : ContMDiff I 𝓘(Real, Real) ∞ (f s) := by
      simpa only [f] using
        potential_slice (I := I) Dr G
          (fun r x =>
            (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x)
          u n hu hs hspos (hpos s ⟨hs, hspos⟩)
    let Sq : M -> Real := fun x =>
      normSq0S (I := I) (G.metric s) x 2
        (metricRicciAt (I := I) (M := M) (G.metric s) x +
          hessianSec (I := I)
            (metricCov (I := I) (M := M) (G.metric s))
            (metricCov_smooth (I := I) (M := M) (G.metric s))
            (f s) hf x -
          (1 / (2 * s)) • metricTensor0S (I := I) (G.metric s) x)
    wEntropyFirstVariation
      (volumeMeasureFamily (I := I) (M := M) G)
      n (fun r : Real => r) R q f s =
      -2 * s *
        ∫ x, perelmanDensity n s (f s) x * Sq x
          ∂(volumeMeasureFamily (I := I) (M := M) G s) := by
  classical
  dsimp only
  exact wEntropyFirstVariation_eq_of_hasFirstVariationAt
    (w_rev_square (I := I) S hS T u hu hpos hs hspos hTs)

theorem wEntropyFirstVariation_eq_zero_iff_soliton_equation
    [I.Boundaryless] [CompactSpace M]
    {D Dr : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (u : Real -> M -> Real)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x) u)
    (hpos : ∀ r : Real, r ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ x : M, 0 < u r x)
    {s : Real} (hs : s ∈ Dr.regular) (hspos : 0 < s)
    (hTs : T - s ∈ D.regular) :
    let n := Module.finrank Real E
    let G := reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T
    let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
    let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
    let q : Real -> M -> Real := fun r x =>
      (G.metric r).inner x
        (gradientFun (I := I) (G.metric r) (f r) x)
        (gradientFun (I := I) (G.metric r) (f r) x)
    let hf : ContMDiff I 𝓘(Real, Real) ∞ (f s) := by
      simpa only [f] using
        potential_slice (I := I) Dr G
          (fun r x =>
            (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x)
          u n hu hs hspos (hpos s ⟨hs, hspos⟩)
    wEntropyFirstVariation
      (volumeMeasureFamily (I := I) (M := M) G)
      n (fun r : Real => r) R q f s = 0 ↔
      ∀ x : M,
        metricRicciAt (I := I) (M := M) (G.metric s) x +
          hessianSec (I := I)
            (metricCov (I := I) (M := M) (G.metric s))
            (metricCov_smooth (I := I) (M := M) (G.metric s))
            (f s) hf x =
          (1 / (2 * s)) • metricTensor0S (I := I) (G.metric s) x := by
  classical
  dsimp only
  let n := Module.finrank Real E
  let G := reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T
  let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
  let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
  let q : Real -> M -> Real := fun r x =>
    (G.metric r).inner x
      (gradientFun (I := I) (G.metric r) (f r) x)
      (gradientFun (I := I) (G.metric r) (f r) x)
  let g := G.metric s
  let hf : ContMDiff I 𝓘(Real, Real) ∞ (f s) := by
    simpa only [f] using
      potential_slice (I := I) Dr G
        (fun r x =>
          (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x)
        u n hu hs hspos (hpos s ⟨hs, hspos⟩)
  let μ := volumeMeasureFamily (I := I) (M := M) G s
  let ρ : M -> Real := perelmanDensity n s (f s)
  let A : (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 x := fun x =>
    metricRicciAt (I := I) (M := M) g x +
      hessianSec (I := I)
        (metricCov (I := I) (M := M) g)
        (metricCov_smooth (I := I) (M := M) g)
        (f s) hf x -
      (1 / (2 * s)) • metricTensor0S (I := I) g x
  let Sq : M -> Real := fun x => normSq0S (I := I) g x 2 (A x)
  have hident :
      wEntropyFirstVariation
        (volumeMeasureFamily (I := I) (M := M) G)
        n (fun r : Real => r) R q f s =
        -2 * s * ∫ x, ρ x * Sq x ∂μ := by
    simpa only [n, G, f, R, q, g, μ, ρ, A, Sq] using
      wEntropyFirstVariation_eq_neg_two_mul_tau_integral_square
        (I := I) S hS T u hu hpos hs hspos hTs
  have hρpos : ∀ x : M, 0 < ρ x := by
    intro x
    have hd : ρ = u s := by
      simpa only [ρ, f] using
        density_potential n (u s) hspos (hpos s ⟨hs, hspos⟩)
    rw [hd]
    exact hpos s ⟨hs, hspos⟩ x
  have hρc : Continuous ρ := by
    have hd : ρ = u s := by
      simpa only [ρ, f] using
        density_potential n (u s) hspos (hpos s ⟨hs, hspos⟩)
    rw [hd]
    exact (hu.sliceSmooth s (Dr.regular_subset hs)).continuous
  have hSqc : Continuous Sq := by
    let Ric := metricRicci (I := I) (M := M) g
    let Hess := hessianSec (I := I) (metricCov (I := I) (M := M) g)
      (metricCov_smooth (I := I) (M := M) g) (f s) hf
    let K : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      Ric + Hess - (1 / (2 * s)) • MetricCompatibility.Tensor.metricTensorField (I := I) g
    have hK := contMDiff_normSq_twoTensor (I := I) g K
    refine hK.continuous.congr (fun x => ?_)
    have hmetric : MetricCompatibility.Tensor.metricTensorField (I := I) g x =
        metricTensor0S (I := I) g x := by
      ext v
      rw [MetricCompatibility.Tensor.metricTensorField_apply, metricTensor0S_apply]
    change
      normSq0S (I := I) g x 2
          (Ric x + Hess x - (1 / (2 * s)) • MetricCompatibility.Tensor.metricTensorField (I := I) g x) =
        normSq0S (I := I) g x 2 (A x)
    rw [hmetric]
    simp only [A, Ric, Hess, metricRicci_apply]
  have hSq0 : ∀ x : M, 0 ≤ Sq x := fun x =>
    normSq0S_nonneg (I := I) g x 2 _
  have hcontprod : Continuous (fun x : M => ρ x * Sq x) := hρc.mul hSqc
  let : IsFiniteMeasureOnCompacts μ := by
    change IsFiniteMeasureOnCompacts
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
    exact Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hint : Integrable (fun x : M => ρ x * Sq x) μ :=
    hcontprod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · intro hzero
    rw [hident] at hzero
    have hI : (∫ x, ρ x * Sq x ∂μ) = 0 := by
      have hne : (-2 : Real) * s ≠ 0 := mul_ne_zero (by norm_num) hspos.ne'
      exact (mul_eq_zero.mp hzero).resolve_left hne
    let : μ.IsOpenPosMeasure :=
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
    have hall :=
      DifferentialGeometry.Analysis.Integration.Measure.eq_zero_of_integral_mul_pos_weight_eq_zero
        (μ := μ) (ρ := ρ) (Sq := Sq) hρc hρpos hSqc hSq0 hint hI
    intro x
    have hallx : Sq x = 0 := hall x
    change normSq0S (I := I) g x 2 (A x) = 0 at hallx
    have hAx : A x = 0 := (normSq0S_eq_zero_iff (I := I) g x 2 (A x)).mp hallx
    change metricRicciAt (I := I) (M := M) g x +
        hessianSec (I := I) (metricCov (I := I) (M := M) g)
          (metricCov_smooth (I := I) (M := M) g) (f s) hf x -
        (1 / (2 * s)) • metricTensor0S (I := I) g x = 0 at hAx
    exact sub_eq_zero.mp hAx
  · intro hsol
    have hSqzero : ∀ x : M, Sq x = 0 := by
      intro x
      change normSq0S (I := I) g x 2 (A x) = 0
      refine (normSq0S_eq_zero_iff (I := I) g x 2 (A x)).mpr ?_
      have hg : g = (reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s :=
        rfl
      have hsol' : metricRicciAt (I := I) (M := M) g x +
          hessianSec (I := I) (metricCov (I := I) (M := M) g)
            (metricCov_smooth (I := I) (M := M) g) (f s) hf x =
          (1 / (2 * s)) • metricTensor0S (I := I) g x := by
        simpa only [hg] using hsol x
      exact sub_eq_zero.mpr hsol'
    have hI0 : (∫ x, ρ x * Sq x ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      exact mul_eq_zero_of_right (ρ x) (hSqzero x)
    rw [hident, hI0]
    ring

end

end DifferentialGeometry.RicciFlow.Entropy
