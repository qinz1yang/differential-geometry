module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunctionAtScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Analysis.Calculus.Cutoff.AnnularCutoffComp
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ModelCoreTransfer
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunction
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.BufferedRadialFunctionAtScale
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialAnnularBand
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [hM : CompleteSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [SigmaCompactSpace M] hM in
theorem radial_original_clauses_of_rescaled {p : M} {R : ℝ} (hR : 0 < R) {F : M → ℝ} {ε : ℝ}
    (hO : letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      ∃ O : Set M, IsOpen O ∧ {x : M | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O)
    (hdiff : letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      ∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F {x | 3 / 40 ≤ R⁻¹ * dist x p ∧ R⁻¹ * dist x p ≤ 11} ∧
      ∀ x y, |(F x - R⁻¹ * dist p x) - (F y - R⁻¹ * dist p y)| ≤ ε * (R⁻¹ * dist x y) := by
  obtain ⟨O, -, hCO, hFO⟩ := hO
  refine ⟨hFO.mono hCO, fun x y => ?_⟩
  have h := hdiff x y
  simp only [Metric.infDist_singleton] at h
  rw [dist_comm p x, dist_comm p y]
  exact h

theorem exists_coneError_bufferedRadialFunction {ε δ' : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hδ' : 0 < δ') :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < δ' ∧
      ∀ (M : Type*) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) →
      ∀ (p : M) (R : ℝ) (hR : 0 < R) (C : Type*) [MetricSpace C] (o : C),
      @KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) _ p o δ → RadialConeData o →
      (∀ y ∈ Metric.ball p (400 * R),
        SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * R⁻¹ ^ 2))) →
      ∀ e : ℝ, 0 < e → e < 1 / 40 →
      ∃ η : M → ℝ,
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η {x | 3 / 40 ≤ R⁻¹ * dist x p ∧ R⁻¹ * dist x p ≤ 11} ∧
        (∀ x y, |(η x - R⁻¹ * dist p x) - (η y - R⁻¹ * dist p y)| ≤ ε * (R⁻¹ * dist x y)) ∧
        ∀ x, |η x - R⁻¹ * dist x p| < e := by
  obtain ⟨δ, hδ0, hδδ', hδr⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_pos_lt_radialSmoothingConeError
      (θ := ε / 4) (by positivity) hδ'
  have hδ1 : δ < 1 := by
    have hle : DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.radialSmoothingConeError
        (ε / 4) ≤ 1 / 600 := min_le_left _ _
    linarith
  refine ⟨δ, hδ0, hδ1, hδδ', ?_⟩
  intro M m _ _ _ _ g hmetric p R hR C _ o φ Hc hsec e he he1
  obtain ⟨F, -, hFO, hclose, -, hdiff, -⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_buffered_radial_cutoff_of_kleinerLottApprox_at_scale
      g hmetric hR φ Hc hsec hε hε1 hδr he he1
  obtain ⟨hsmooth, hlip⟩ := radial_original_clauses_of_rescaled (I := I) hR hFO hdiff
  refine ⟨F, hsmooth, hlip, fun x => ?_⟩
  have h := hclose x
  simp only [Metric.infDist_singleton] at h
  exact h

end DifferentialGeometry.Geometry.Collapse
