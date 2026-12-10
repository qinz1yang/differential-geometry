module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroSelection
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.MetricSegment
public import DifferentialGeometry.Geometry.Collapse.MetricCompletenessBounds
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.MetricModelTail
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Metric.Approximation.NoTwoSplittingEndpoint
public import DifferentialGeometry.Geometry.Metric.Approximation.PhysicalStrongEdgeDensity
public import DifferentialGeometry.Geometry.Metric.Approximation.StrongEdgeSelection
public import DifferentialGeometry.Geometry.Metric.Approximation.PlaneReferenceChart
public import DifferentialGeometry.Geometry.Metric.Approximation.PrescribedLowDimensionalModel
public import Mathlib.Order.CompletePartialOrder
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

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u v w w'

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_slim_splitting_of_bounded_factor_riemannian
    {M : Type u} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [CompleteSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b))
    {c : ℝ} (hc : 0 < c) {X : Type v} {Y : Type w} [MetricSpace X] [MetricSpace Y]
    {p : M} {x₀ : X} {y₀ : Y} {b η Δ : ℝ}
    (hY : Bornology.IsBounded (univ : Set Y)) (hD : diam (univ : Set Y) ≤ 500 * Δ)
    (hΔ : 1 ≤ Δ) (hη : 900 * Δ < η⁻¹) (G : KleinerLottApproximation.KleinerLottApprox x₀ y₀ η) :
    letI := m.rescale c hc
    ∀ f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), x₀)) b,
    ∃ F : KleinerLottApproximation.KleinerLottApprox p
      (WithLp.toLp 2 ((0 : ℝ), (⟨x₀, mem_ball_self (by linarith)⟩ : ball x₀ (600 * Δ)))) b,
      (∀ z, (F.toFun z).fst = (f.toFun z).fst) ∧
      (∀ z ∈ ball p b⁻¹, ((F.toFun z).snd : X) = (f.toFun z).snd) ∧
      Bornology.IsBounded (univ : Set (ball x₀ (600 * Δ))) ∧
      diam (univ : Set (ball x₀ (600 * Δ))) < 1000 * Δ := by
  have hseg := rescale_segments m hc (Comparison.HopfRinow.segments_of_riemannianEDistOf_eq g hmetric)
  let := m.rescale c hc
  intro f
  exact exists_factor_approximation_of_bounded_target f G
    (fun x y => by
      obtain ⟨γ, _, h0, h1, hd⟩ := hseg x y
      exact ⟨γ, h0, h1, hd⟩) hY hD hΔ hη

theorem exists_nearby_endpoint_of_mem_scaledSplittingStratum_one
    {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ x, 0 < ρ x} {β : ℕ → ℝ} {p : M}
    (hp : p ∈ SplittingRankStrata.scaledSplittingStratum.{u, w} ρ hρ β 1)
    {Y : Type v} [MetricSpace Y] [CompleteSpace Y] {q : Y} {e Δ : ℝ}
    (F : @KleinerLottApproximation.KleinerLottApprox M _ (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 ((0 : ℝ), q)) e)
    (hβ₂ : 0 < β 2) (hβ₂small : β 2 < 1 / 100) (hΔ : 100 / β 2 < Δ) (he : e < β 2 / 100)
    (hsegments : ∀ a b : Y, ∃ γ : Icc (0 : ℝ) 1 → Y, Continuous γ ∧
      γ ⟨0, by norm_num⟩ = a ∧ γ ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (γ s) (γ t) = dist a b * dist s t)
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) (hdim : dimH (univ : Set Y) ≤ 1)
    (hlarge : ∃ a b : Y, 500 * Δ < dist a b) :
    (∃ C : ℝ, 500 * Δ < C ∧ ∃ f : Y ≃ᵢ Icc (0 : ℝ) C, (f q).val < Δ / 2) ∨
      (∃ f : Y ≃ᵢ Ici (0 : ℝ), (f q).val < Δ / 2) := by
  have hno := (splitting_one_and_no_two_of_mem_scaledSplittingStratum_one hp).2
  let := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))
  exact exists_nearby_endpoint_of_no_two_splitting F hβ₂ hβ₂small hΔ he hno hsegments hcomp hdim
    hlarge

theorem exists_strong_edge_density_riemannian
    {Δ β₂ s : ℝ} (hβ₂ : 0 < β₂) (hβ₂small : β₂ < 1 / 100) (hΔ : 100 / β₂ < Δ)
    (hs : 0 < s) (hssmall : s < 1 / 100) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ βE : ℝ, 0 < βE → βE < 1 / 100 → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b)) →
      ∀ (Λ : NNReal) (ρ : M → ℝ) (hρpos : ∀ x, 0 < ρ x), LipschitzWith Λ ρ →
        (Λ : ℝ) < 1 / (1000000 * Δ) →
      ∀ β : ℕ → ℝ, β 2 = β₂ → β 1 < b₀ →
      ∀ p ∈ SplittingRankStrata.scaledSplittingStratum.{u, w} ρ hρpos β 1,
      (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
        ∀ (A : Type w) [MetricSpace A] (a : A), Bornology.IsBounded (univ : Set A) →
          diam (univ : Set A) < 1000 * Δ →
          ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
      ∀ (C : Type v) [MetricSpace C] [CompleteSpace C] (c : C) (σ : ℝ),
      (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) →
      dimH (univ : Set C) ≤ 2 → Comparison.fourPointComparison 0 (univ : Set C) → σ ≤ a₀ →
      (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
        Nonempty (KleinerLottApproximation.KleinerLottApprox p c σ)) →
      (∃ a : M, (@isEdgePoint.{u, w} M
          (m.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ βE s) ∧ dist a p < Δ * ρ a) ∧
        ∀ (b' s' : ℝ) (q : M), b' < 1 / 100000000 → s' < 1 / 100000000 →
          (@isEdgePoint.{u, w'} M (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q Δ b' s') →
          dist q p < 10 * Δ * ρ p →
          ∃ a : M, (@isEdgePoint.{u, w} M
            (m.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ βE s) ∧ dist q a < ρ a := by
  obtain ⟨a₀, ha₀, hpar⟩ := exists_strong_edge_density_parameters.{u, v, w, w'}
    hβ₂ hβ₂small hΔ hs hssmall
  refine ⟨a₀, ha₀, fun βE hβE hβE' => ?_⟩
  obtain ⟨b₀, hb₀, hdata⟩ := hpar βE hβE hβE'
  refine ⟨b₀, hb₀, ?_⟩
  intro M m _ _ _ _ g hmetric Λ ρ hρpos hρ hscale β hβ2 hβ1 p hp hnonslim C _ _ c σ hCseg hdim
    hcomp hσ hmodel
  obtain ⟨hone, hno⟩ := splitting_one_and_no_two_of_mem_scaledSplittingStratum_one hp
  have hseg := rescale_segments m (inv_pos.mpr (hρpos p)) (Comparison.HopfRinow.segments_of_riemannianEDistOf_eq g hmetric)
  let := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
  obtain ⟨Z, mZ, z, ⟨F⟩⟩ := hasEuclideanSplitting_one_iff.mp hone
  obtain ⟨f⟩ := hmodel
  have hnoplane : ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) β₂) := by
    rintro ⟨P⟩
    exact hno (hβ2 ▸ hasEuclideanSplitting_two_of_plane_approximation.{u, w} P)
  exact hdata M m p Λ ρ hρpos hρ hscale C c
    (Metric.arbitrarily_short_curves_of_metric_segments hCseg) hdim hcomp Z z σ (β 1) hσ hβ1
    f F (fun x y => by
      obtain ⟨γ, _, h0, h1, hd⟩ := hseg x y
      exact ⟨γ, h0, h1, hd⟩) hnoplane hnonslim

theorem exists_finite_strong_edge_cover_riemannian
    {Δ β₂ s : ℝ} (hβ₂ : 0 < β₂) (hβ₂small : β₂ < 1 / 100) (hΔ : 100 / β₂ < Δ)
    (hs : 0 < s) (hssmall : s < 1 / 100) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ βE : ℝ, 0 < βE → βE < 1 / 100 → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompactSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b)) →
      ∀ (Λ : NNReal) (ρ : M → ℝ) (hρpos : ∀ x, 0 < ρ x), LipschitzWith Λ ρ →
        (Λ : ℝ) < 1 / (1000000 * Δ) →
      ∀ β : ℕ → ℝ, β 2 = β₂ → β 1 < b₀ →
      ∀ b' s' : ℝ, b' < 1 / 100000000 → s' < 1 / 100000000 →
      ∃ J : Set M, J.Finite ∧
        (∀ i ∈ J, @isEdgePoint.{u, w} M (m.rescale (ρ i)⁻¹ (inv_pos.mpr (hρpos i))) i Δ βE s) ∧
        J.PairwiseDisjoint (fun i => ball i (Δ * ρ i / 3)) ∧
        (∀ a : M, @isEdgePoint.{u, w} M (m.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ βE s →
          ∃ i ∈ J, dist a i < Δ * ρ i) ∧
        ∀ p ∈ SplittingRankStrata.scaledSplittingStratum.{u, w} ρ hρpos β 1,
        (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
          ∀ (A : Type w) [MetricSpace A] (a : A), Bornology.IsBounded (univ : Set A) →
            diam (univ : Set A) < 1000 * Δ →
            ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
        (∃ (C : Type v) (mC : MetricSpace C) (c : C) (σ : ℝ), letI := mC;
          CompleteSpace C ∧
          (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
            f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
            ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
          dimH (univ : Set C) ≤ 2 ∧ Comparison.fourPointComparison 0 (univ : Set C) ∧ σ ≤ a₀ ∧
          Nonempty (@KleinerLottApproximation.KleinerLottApprox M C (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) mC p c σ)) →
        (∃ i ∈ J, dist p i < 2 * Δ * ρ i) ∧
          ∀ q : M, (@isEdgePoint.{u, w'} M (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q Δ b' s') →
            dist q p < 10 * Δ * ρ p → ∃ i ∈ J, dist q i < 2 * Δ * ρ i := by
  obtain ⟨a₀, ha₀, hpar⟩ := exists_strong_edge_density_riemannian.{u, v, w, w'} (I := I)
    hβ₂ hβ₂small hΔ hs hssmall
  refine ⟨a₀, ha₀, fun βE hβE hβE' => ?_⟩
  obtain ⟨b₀, hb₀, hdata⟩ := hpar βE hβE hβE'
  refine ⟨b₀, hb₀, ?_⟩
  intro M m _ _ _ _ g hmetric Λ ρ hρpos hρ hscale β hβ2 hβ1 b' s' hb' hs'
  have hΔone : 1 ≤ Δ := by
    have hh : 100 < 100 / β₂ := (lt_div_iff₀ hβ₂).mpr (by linarith)
    linarith
  have hΔpos : 0 < Δ := by linarith
  have hsmall : (Λ : ℝ) * Δ ≤ 1 / 100 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1000000 * Δ)).mp hscale
    nlinarith
  let E : Set M := {a | @isEdgePoint.{u, w} M (m.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ βE s}
  let N : Set M := {p | p ∈ SplittingRankStrata.scaledSplittingStratum.{u, w} ρ hρpos β 1 ∧
    (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
      ∀ (A : Type w) [MetricSpace A] (a : A), Bornology.IsBounded (univ : Set A) →
        diam (univ : Set A) < 1000 * Δ →
        ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) ∧
    (∃ (C : Type v) (mC : MetricSpace C) (c : C) (σ : ℝ), letI := mC;
      CompleteSpace C ∧
      (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
      dimH (univ : Set C) ≤ 2 ∧ Comparison.fourPointComparison 0 (univ : Set C) ∧ σ ≤ a₀ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox M C (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) mC p c σ))}
  let W : Set M := {q | @isEdgePoint.{u, w'} M (m.rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q))) q Δ b' s' ∧
    ∃ p ∈ N, dist q p < 10 * Δ * ρ p}
  obtain ⟨J, hJE, hfin, hdisj, hcov, hcovE⟩ :=
    exists_finite_strong_edge_selection (E := E) (N := N) (W := W) hρ hρpos hΔone hsmall
      (fun p hp => by
        obtain ⟨hstr, hnonslim, C, mC, c, σ, hcC, hCseg, hdim, hcomp, hσ, hmodel⟩ := hp
        obtain ⟨a, ha, hd⟩ := (hdata M g hmetric Λ ρ hρpos hρ hscale β hβ2 hβ1 p hstr hnonslim
          C c σ hCseg hdim hcomp hσ hmodel).1
        exact ⟨a, ha, by rwa [dist_comm]⟩)
      (fun q hq => by
        obtain ⟨hwq, p, ⟨hstr, hnonslim, C, mC, c, σ, hcC, hCseg, hdim, hcomp, hσ, hmodel⟩, hqp⟩ := hq
        exact (hdata M g hmetric Λ ρ hρpos hρ hscale β hβ2 hβ1 p hstr hnonslim
          C c σ hCseg hdim hcomp hσ hmodel).2 b' s' q hb' hs' hwq hqp)
  refine ⟨J, hfin, fun i hi => hJE hi, hdisj, fun a ha => hcovE a ha, ?_⟩
  intro p hstr hnonslim hmodel
  have hp : p ∈ N := ⟨hstr, hnonslim, hmodel⟩
  exact ⟨hcov p (Or.inl hp), fun q hq hqp => hcov q (Or.inr ⟨hq, p, hp, hqp⟩)⟩

section ClosedManifold

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]

theorem closedManifold_slim_splitting_of_bounded_factor (g : SmoothRiemannianMetric I M)
    {ρ : M → ℝ} (hρ : ∀ x, 0 < ρ x) {X : Type v} {Y : Type w} [MetricSpace X] [MetricSpace Y]
    {p : M} {x₀ : X} {y₀ : Y} {b η Δ : ℝ}
    (hY : Bornology.IsBounded (univ : Set Y)) (hD : diam (univ : Set Y) ≤ 500 * Δ)
    (hΔ : 1 ≤ Δ) (hη : 900 * Δ < η⁻¹) (G : KleinerLottApproximation.KleinerLottApprox x₀ y₀ η) :
    letI := (inducedMetricSpace g).rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))
    KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), x₀)) b →
    ∃ (A : Type v) (_ : MetricSpace A) (a : A), Bornology.IsBounded (univ : Set A) ∧
      diam (univ : Set A) < 1000 * Δ ∧
      Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) b) := by
  let m := inducedMetricSpace g
  have : CompleteSpace M := by let := inducedMetricSpace g; exact complete_of_compact
  intro f
  obtain ⟨F, _, _, hbd, hdiam⟩ := exists_slim_splitting_of_bounded_factor_riemannian (M := M) g
    (inducedMetricSpace_hmetric g) (inv_pos.mpr (hρ p)) hY hD hΔ hη G f
  exact ⟨_, inferInstance, _, hbd, hdiam, ⟨F⟩⟩

theorem closedManifold_strong_edge_density {Δ β₂ s : ℝ} (hβ₂ : 0 < β₂) (hβ₂small : β₂ < 1 / 100)
    (hΔ : 100 / β₂ < Δ) (hs : 0 < s) (hssmall : s < 1 / 100) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ βE : ℝ, 0 < βE → βE < 1 / 100 → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ g : SmoothRiemannianMetric I M,
      letI m := inducedMetricSpace g
      ∀ (Λ : NNReal) (ρ : M → ℝ) (hρpos : ∀ x, 0 < ρ x), LipschitzWith Λ ρ →
        (Λ : ℝ) < 1 / (1000000 * Δ) →
      ∀ β : ℕ → ℝ, β 2 = β₂ → β 1 < b₀ →
      ∀ p ∈ SplittingRankStrata.scaledSplittingStratum.{u, w} ρ hρpos β 1,
      (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
        ∀ (A : Type w) [MetricSpace A] (a : A), Bornology.IsBounded (univ : Set A) →
          diam (univ : Set A) < 1000 * Δ →
          ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
      ∀ (C : Type v) [MetricSpace C] [CompleteSpace C] (c : C) (σ : ℝ),
      (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) →
      dimH (univ : Set C) ≤ 2 → Comparison.fourPointComparison 0 (univ : Set C) → σ ≤ a₀ →
      (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
        Nonempty (KleinerLottApproximation.KleinerLottApprox p c σ)) →
      ∃ a : M, (@isEdgePoint.{u, w} M
          (m.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ βE s) ∧ dist a p < Δ * ρ a := by
  obtain ⟨a₀, ha₀, hpar⟩ := exists_strong_edge_density_riemannian.{u, v, w, 0} (I := I)
    hβ₂ hβ₂small hΔ hs hssmall
  refine ⟨a₀, ha₀, fun βE hβE hβE' => ?_⟩
  obtain ⟨b₀, hb₀, hdata⟩ := hpar βE hβE hβE'
  refine ⟨b₀, hb₀, fun g => ?_⟩
  let m := inducedMetricSpace g
  have : CompleteSpace M := by let := inducedMetricSpace g; exact complete_of_compact
  intro Λ ρ hρpos hρ hscale β hβ2 hβ1 p hp hnonslim C _ _ c σ hseg hdim hcomp hσ hmodel
  exact (hdata M g (inducedMetricSpace_hmetric g) Λ ρ hρpos hρ hscale β hβ2 hβ1 p hp hnonslim
    C c σ hseg hdim hcomp hσ hmodel).1

end ClosedManifold

end Main

section Tail

open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_prescribed_one_dimensional_model_tail (hdim : Module.finrank ℝ E = 3)
    {e Λ₀ : ℝ} (he : 0 < e) (heone : e < 1) (hΛ₀ : 0 < Λ₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < e / 10 ∧ ∃ w₀ : ℝ, 0 < w₀ ∧
      ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          Curvature.CurvatureRadius.curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∀ (p : X i) (ρ : ℝ) (hρ : 0 < ρ), Comparison.Volume.firstVolumeScale (g i) p w / 2 ≤ ρ →
          ρ ≤ 2 * Comparison.Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ₀⁻¹) ^ 3)) →
          ∀ (Z : Type w) [MetricSpace Z] (z : Z) (β : ℝ), β ≤ a₀ →
          letI := (mX i).rescale ρ⁻¹ (inv_pos.mpr hρ)
          ∀ F : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), z)) β,
          ∃ (W : Type) (mW : MetricSpace W), letI := mW
            ∃ q : W, ProperSpace W ∧ CompleteSpace W ∧
              Comparison.fourPointComparison 0 (univ : Set W) ∧ dimH (univ : Set W) ≤ 1 ∧
              (∀ a b : W, ∃ γ : Icc (0 : ℝ) 1 → W, Continuous γ ∧
                γ ⟨0, by norm_num⟩ = a ∧ γ ⟨1, by norm_num⟩ = b ∧
                ∀ s t, dist (γ s) (γ t) = dist a b * dist s t) ∧
              ∃ G : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) e,
                ∀ x : X i, (G.toFun x).fst = (F.toFun x).fst := by
  obtain ⟨a₀, ha₀, ha₀e, hker⟩ := exists_prescribed_one_dimensional_model_parameter.{u, 0, w} he heone
  have ha₀one : a₀ < 1 := ha₀e.trans (by linarith)
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := I) hdim ha₀ ha₀one hΛ₀
  refine ⟨a₀, ha₀, ha₀e, w₀, hw₀, ?_⟩
  intro w hw hww hwc X mX _ _ _ g hmetric α hα hstand
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand] with i hi
  intro p ρ hρ hlow hup Z _ z β hβ F
  obtain ⟨Y, mY, y, hcY, _, hdimY, hcompY, hsegY, ⟨f⟩⟩ := hi p ρ hρ hlow hup
  let := (mX i).rescale ρ⁻¹ (inv_pos.mpr hρ)
  exact hker (X i) p Y y (Metric.arbitrarily_short_curves_of_metric_segments hsegY) hdimY hcompY
    Z z a₀ β le_rfl hβ f F

theorem exists_strong_edge_cover_tail (hdim : Module.finrank ℝ E = 3)
    {Δ β₂ s Λ₀ : ℝ} (hβ₂ : 0 < β₂) (hβ₂small : β₂ < 1 / 100) (hΔ : 100 / β₂ < Δ)
    (hs : 0 < s) (hssmall : s < 1 / 100) (hΛ₀ : 0 < Λ₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ b₀ : ℝ → ℝ, (∀ βE : ℝ, 0 < βE → βE < 1 / 100 → 0 < b₀ βE) ∧
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          Curvature.CurvatureRadius.curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∀ βE : ℝ, 0 < βE → βE < 1 / 100 →
        ∀ (Λ : NNReal) (ρ : X i → ℝ) (hρpos : ∀ x, 0 < ρ x), LipschitzWith Λ ρ →
          (Λ : ℝ) < 1 / (1000000 * Δ) →
        (∀ x, Comparison.Volume.firstVolumeScale (g i) x w / 2 ≤ ρ x ∧
          ρ x ≤ 2 * Comparison.Volume.firstVolumeScale (g i) x (w / (2 * (1 + 2 * Λ₀⁻¹) ^ 3))) →
        ∀ β : ℕ → ℝ, β 2 = β₂ → β 1 < b₀ βE →
        ∀ b' s' : ℝ, b' < 1 / 100000000 → s' < 1 / 100000000 →
        ∃ J : Set (X i), J.Finite ∧
          (∀ j ∈ J, @isEdgePoint.{u, w} (X i) ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j)))
            j Δ βE s) ∧
          J.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
          (∀ a : X i, @isEdgePoint.{u, w} (X i) ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a)))
            a Δ βE s → ∃ j ∈ J, dist a j < Δ * ρ j) ∧
          ∀ p ∈ SplittingRankStrata.scaledSplittingStratum.{u, w} ρ hρpos β 1,
          (letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
            ∀ (A : Type w) [MetricSpace A] (a : A), Bornology.IsBounded (univ : Set A) →
              diam (univ : Set A) < 1000 * Δ →
              ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
          (∃ j ∈ J, dist p j < 2 * Δ * ρ j) ∧
            ∀ q : X i, (@isEdgePoint.{u, w'} (X i) ((mX i).rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q)))
              q Δ b' s') → dist q p < 10 * Δ * ρ p → ∃ j ∈ J, dist q j < 2 * Δ * ρ j := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨a₀, ha₀, hpar⟩ := exists_finite_strong_edge_cover_riemannian.{u, 0, w, w'} (I := I)
    hβ₂ hβ₂small hΔ hs hssmall
  choose! b₀ hb₀ hdata using hpar
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := I) hdim (σ := min a₀ (1 / 2))
    (lt_min ha₀ (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num)) hΛ₀
  refine ⟨a₀, ha₀, b₀, hb₀, w₀, hw₀, ?_⟩
  intro w hw hww hwc X mX _ _ _ g hmetric α hα hstand
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand] with i hi
  intro βE hβE hβE' Λ ρ hρpos hρ hscale hbounds β hβ2 hβ1 b' s' hb' hs'
  obtain ⟨J, hfin, hJ, hdisj, hcovE, hcov⟩ := hdata βE hβE hβE' (X i) (g i) (hmetric i) Λ ρ hρpos
    hρ hscale β hβ2 hβ1 b' s' hb' hs'
  refine ⟨J, hfin, hJ, hdisj, hcovE, fun p hp hnonslim => hcov p hp hnonslim ?_⟩
  obtain ⟨Y, mY, y, hcY, _, hdimY, hcompY, hsegY, hf⟩ :=
    hi p (ρ p) (hρpos p) (hbounds p).1 (hbounds p).2
  exact ⟨Y, mY, y, min a₀ (1 / 2), hcY, hsegY, hdimY, hcompY, min_le_left _ _, hf⟩

end Tail

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

theorem plane_identity_chart_kleinerLott :
    letI := (inferInstance : MetricSpace (ULift.{0} (WithLp 2 (ℝ × ℝ)))).rescale (1 : ℝ)⁻¹
      (by norm_num)
    ∃ Φ : KleinerLottApproximation.KleinerLottApprox (ULift.up.{0} (WithLp.toLp 2 ((0 : ℝ), (10000000 : ℝ))))
        (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) (1 / 200),
      ∀ y, Φ.toFun y = @planeComparisonMap (ULift.{0} (WithLp 2 (ℝ × ℝ))) instMetricSpaceULift ULift.down
        (ULift.up.{0} 0) (ULift.up.{0} (WithLp.toLp 2 ((0 : ℝ), (10000000 : ℝ)))) 100000000 1 y := by
  have hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * 100000000 →
      z.snd ∈ Icc 0 (100 * 100000000) →
      ∃ x ∈ ball (ULift.up.{0} (0 : WithLp 2 (ℝ × ℝ))) (200 * 100000000),
        dist (ULift.down x) z ≤ 0 * 100000000 := by
    intro z hz1 hz2
    refine ⟨ULift.up z, ?_, by simp⟩
    rw [mem_ball, ULift.dist_eq, dist_zero_right]
    have h := WithLp.prod_norm_sq_eq_of_L2 z
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have h1 : |z.fst| ^ 2 ≤ (100 * 100000000) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz1 2
    have h2 : |z.snd| ^ 2 ≤ (100 * 100000000) ^ 2 := by
      rw [abs_of_nonneg hz2.1]
      exact pow_le_pow_left₀ hz2.1 hz2.2 2
    nlinarith [norm_nonneg z]
  have hx : ULift.up.{0} (WithLp.toLp 2 ((0 : ℝ), (10000000 : ℝ))) ∈
      ball (ULift.up.{0} (0 : WithLp 2 (ℝ × ℝ))) (15 * 100000000) := by
    rw [mem_ball, ULift.dist_eq, dist_zero_right]
    have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : ℝ), (10000000 : ℝ)))
    have h0 : ‖WithLp.toLp 2 ((0 : ℝ), (10000000 : ℝ))‖ ^ 2 = 10000000 ^ 2 := by
      rw [h]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), (10000000 : ℝ)))]
  exact exists_planeComparison_kleinerLott (Q := ULift.down.{0}) (p := ULift.up.{0} 0) (τ := 0)
    (Δ := 100000000) (β₂ := 1 / 200) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    (fun x _ y _ => by simp [ULift.dist_eq]) hcover hx (by simp; norm_num) (by simp; norm_num)
    (by norm_num) (by norm_num)

end DifferentialGeometry.Geometry.Collapse
