module

public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeAtInfinity
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.PointedLimit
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
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

public section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
  [∀ α, IsManifold I ∞ (M α)] [∀ α, T2Space (TangentBundle I (M α))]
  [∀ α, SigmaCompactSpace (M α)] [∀ α, CompleteSpace (M α)]

theorem sequentialModelProperty_of_sectional_buffer (g : ∀ α, SmoothRiemannianMetric I (M α))
    (hmetric : ∀ α a b, riemannianEDistOf (g α) a b = ENNReal.ofReal (dist a b))
    (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hsec : ∀ α (p : M α), ∀ y ∈ riemannianBallOf (g α) p (L α * ρ α p),
      SectionalBoundedBelowAt (g α) y (-((L α * ρ α p) ^ 2)⁻¹))
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) (z : ∀ j, M (a j)) :
    ∃ (Y : Type) (m : MetricSpace Y),
      letI := m
      ∃ (q : Y) (k : ℕ → ℕ), StrictMono k ∧ CompleteSpace Y ∧ ProperSpace Y ∧
        @PointedGHConverges (fun j => M (a (k j)))
          (fun j => (mM (a (k j))).rescale (ρ (a (k j)) (z (k j)))⁻¹ (inv_pos.mpr (hρ _ _)))
          Y m (fun j => z (k j)) q ∧
        dimH (univ : Set Y) ≤ Module.finrank ℝ E ∧ fourPointComparison 0 (univ : Set Y) ∧
        ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  obtain ⟨Y, m, q, k, hk, hc, hp, hconv, hdim, h4, hseg, -⟩ :=
    exists_rescaled_pointed_limit_of_sectional_buffer (X := fun j => M (a j))
      (fun j => g (a j)) (fun j => hmetric (a j)) z (ρ := fun j => ρ (a j) (z j))
      (L := fun j => L (a j)) (fun j => hρ (a j) (z j)) (hL.comp ha)
      (fun j => hsec (a j) (z j))
  exact ⟨Y, m, q, k, hk, hc, hp, hconv, hdim, h4, hseg⟩

theorem exists_good_annulus_cone_scale (g : ∀ α, SmoothRiemannianMetric I (M α))
    (hmetric : ∀ α a b, riemannianEDistOf (g α) a b = ENNReal.ofReal (dist a b))
    (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hsec : ∀ α (p : M α), ∀ y ∈ riemannianBallOf (g α) p (L α * ρ α p),
      SectionalBoundedBelowAt (g α) y (-((L α * ρ α p) ^ 2)⁻¹))
    {δ T : ℝ} (hδ : 0 < δ) (hδone : δ < 1) (hT : 0 < T) :
    ∃ V : ℝ, T ≤ V ∧ ∃ α₀ : ℕ, ∀ α : ℕ, α₀ < α → ∀ p : M α,
      ∃ s : ℝ, ∃ hs : 0 < s, T ≤ s ∧ s ≤ V ∧
        ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (@DifferentialGeometry.Geometry.Metric.RadialConeData C mC o) ∧
        (∀ x y, riemannianEDistOf (scaleMetric ((s * ρ α p)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (mul_pos hs (hρ α p))) 2) (g α)) x y =
          ENNReal.ofReal (@dist (M α) ((mM α).rescale (s * ρ α p)⁻¹
            (inv_pos.mpr (mul_pos hs (hρ α p)))).toDist x y)) ∧
        Nonempty (@KleinerLottApproximation.KleinerLottApprox (M α) C ((mM α).rescale (s * ρ α p)⁻¹
          (inv_pos.mpr (mul_pos hs (hρ α p)))) mC p o δ) := by
  let ι : Type 1 := {b : Σ Y : Type, MetricSpace Y × Y //
    @ProperSpace b.1 b.2.1.toPseudoMetricSpace ∧
    @fourPointComparison b.1 b.2.1 0 (univ : Set b.1) ∧
    ∀ x y : b.1, ∃ f : Icc (0 : ℝ) 1 → b.1, Continuous[_, b.2.1.toUniformSpace.toTopologicalSpace] f ∧
      f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, @dist b.1 b.2.1.toDist (f s) (f t) = @dist b.1 b.2.1.toDist x y * dist s t}
  have hcone (b : ι) := @exists_cone_at_infinity_of_fourPointComparison_zero b.1.1 b.1.2.1 b.2.1
    b.2.2.1 b.2.2.2 b.1.2.2
  choose C mC o hH _ hK using hcone
  obtain ⟨V, hTV, α₀, h⟩ := exists_riemannian_bounded_cone_scale g hmetric ρ hρ
    (N := fun b : ι => b.1.1) (mN := fun b => b.1.2.1) (C := C) (mC := mC)
    (fun b => b.1.2.2) o
    (fun a ha z => by
      obtain ⟨Y, m, q, k, hk, -, hp, hconv, -, h4, hseg⟩ :=
        sequentialModelProperty_of_sectional_buffer g hmetric ρ hρ hL hsec a ha z
      exact ⟨⟨⟨Y, m, q⟩, hp, h4, hseg⟩, k, hk, hconv⟩)
    hK hδ hδone hT
  refine ⟨V, hTV, α₀, fun α hα p => ?_⟩
  obtain ⟨s, hs, hTs, hsV, b, hid, hk⟩ := h α hα p
  exact ⟨s, hs, hTs, hsV, C b, mC b, o b, hH b, hid, hk⟩

end DifferentialGeometry.Geometry.Collapse
