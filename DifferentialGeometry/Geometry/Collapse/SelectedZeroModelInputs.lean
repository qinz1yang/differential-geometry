module

public import DifferentialGeometry.Geometry.Collapse.RiemannianConeAtInfinity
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
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem model_clauses_of_sectional_nonneg {N : Type*} [MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [SigmaCompactSpace N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
    (gN : SmoothRiemannianMetric I N) (hgN : IsMetricNorm (I := I) gN)
    (hsec : ∀ x, SectionalBoundedBelowAt gN x 0) :
    ProperSpace N ∧ fourPointComparison 0 (univ : Set N) ∧
      ∀ x y : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧
        f ⟨1, by norm_num⟩ = y ∧ ∀ s t, dist (f s) (f t) = dist x y * dist s t := by
  have hmetric : ∀ a b : N, riemannianEDistOf (I := I) gN a b = ENNReal.ofReal (dist a b) := by
    intro a b
    rw [riemannianEDistOf_eq_riemannianEDist gN hgN, ← IsRiemannianManifold.out (I := I)]
    exact edist_dist a b
  exact ⟨properSpace_of_riemannianEDistOf_eq gN hmetric,
    fourPointComparison_zero_univ_of_sectional_nonneg gN hmetric hsec,
    segments_of_riemannianEDistOf_eq gN hmetric⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem eventually_original_buffer_of_sequential_curvature
    {M : ℕ → Type*} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
    [∀ α, IsManifold I ∞ (M α)]
    (g : ∀ α, SmoothRiemannianMetric I (M α)) (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x)
    (hcurv : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ z : ∀ j, M (a j),
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧ ∀ j,
        ∀ y ∈ @Metric.ball (M (a (k j)))
            ((mM (a (k j))).rescale (ρ (a (k j)) (z (k j)))⁻¹
              (inv_pos.mpr (hρ _ _))).toPseudoMetricSpace (z (k j)) (Hb j),
          SectionalBoundedBelowAt (scaleMetric ((ρ (a (k j)) (z (k j)))⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k j)))) y (-((Hb j)⁻¹ ^ 2)))
    (V : ℝ) :
    ∃ α₁ : ℕ, ∀ α, α₁ < α → ∀ p : M α, ∀ s : ℝ, 0 < s → s ≤ V →
      ∀ y ∈ Metric.ball p (400 * (s * ρ α p)),
        SectionalBoundedBelowAt (g α) y (-((1 / 60) ^ 2 * (s * ρ α p)⁻¹ ^ 2)) := by
  by_contra hcon
  push Not at hcon
  have hfreq : ∃ᶠ α in atTop, ∃ p : M α, ∃ s : ℝ, 0 < s ∧ s ≤ V ∧
      ∃ y ∈ Metric.ball p (400 * (s * ρ α p)),
        ¬ SectionalBoundedBelowAt (g α) y (-((1 / 60) ^ 2 * (s * ρ α p)⁻¹ ^ 2)) := by
    rw [Filter.frequently_atTop']
    intro α₁
    obtain ⟨α, hα, hbad⟩ := hcon α₁
    exact ⟨α, hα, hbad⟩
  obtain ⟨a, ha, hbad⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose z s hs hsV y hy hny using hbad
  obtain ⟨k, -, Hb, hHb, hsec⟩ := hcurv a ha.tendsto_atTop z
  obtain ⟨j, hj⟩ := (hHb.eventually_ge_atTop (max (400 * V) (60 * V))).exists
  set c : ℝ := ρ (a (k j)) (z (k j)) with hc
  have hcpos : 0 < c := hρ _ _
  have hsj := hs (k j)
  have hsVj := hsV (k j)
  have h400 : 400 * V ≤ Hb j := (le_max_left _ _).trans hj
  have h60 : 60 * V ≤ Hb j := (le_max_right _ _).trans hj
  have hyb : y (k j) ∈ @Metric.ball (M (a (k j)))
      ((mM (a (k j))).rescale c⁻¹ (inv_pos.mpr hcpos)).toPseudoMetricSpace (z (k j)) (Hb j) := by
    have hyk := hy (k j)
    rw [Metric.mem_ball] at hyk
    change c⁻¹ * dist (y (k j)) (z (k j)) < Hb j
    have : dist (y (k j)) (z (k j)) < 400 * V * c := by nlinarith
    calc c⁻¹ * dist (y (k j)) (z (k j)) < c⁻¹ * (400 * V * c) :=
          mul_lt_mul_of_pos_left this (inv_pos.mpr hcpos)
      _ = 400 * V := by field_simp
      _ ≤ Hb j := h400
  have hb := hsec j (y (k j)) hyb
  rw [sectionalBoundedBelowAt_scaleMetric_iff] at hb
  apply hny (k j)
  refine hb.mono ?_
  have hHpos : 0 < Hb j := by nlinarith
  have hinv : (Hb j)⁻¹ ≤ (60 * s (k j))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hsq : (Hb j)⁻¹ ^ 2 ≤ (60 * s (k j))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hHpos.le) hinv 2
  have hid : (1 / 60) ^ 2 * (s (k j) * c)⁻¹ ^ 2 = (60 * s (k j))⁻¹ ^ 2 * c⁻¹ ^ 2 := by
    rw [mul_inv, mul_inv]; ring
  rw [hid]
  have hc2 : 0 ≤ c⁻¹ ^ 2 := by positivity
  nlinarith

end DifferentialGeometry.Geometry.Collapse
