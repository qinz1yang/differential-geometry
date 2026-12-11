module

public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.MetricModelTail
public import DifferentialGeometry.Geometry.Metric.Approximation.LowDimensionalRankApplications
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
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
open DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

universe u v

def threeSplittingExclusionThreshold : ℝ :=
  Classical.choose (DifferentialGeometry.Geometry.Metric.Approximation.exists_uniform_three_splitting_exclusion.{u, 0, v})

theorem threeSplittingExclusionThreshold_pos : 0 < threeSplittingExclusionThreshold.{u, v} :=
  (Classical.choose_spec (DifferentialGeometry.Geometry.Metric.Approximation.exists_uniform_three_splitting_exclusion.{u, 0, v})).1

theorem threeSplittingExclusionThreshold_lt : threeSplittingExclusionThreshold.{u, v} < 1 / 10 :=
  (Classical.choose_spec (DifferentialGeometry.Geometry.Metric.Approximation.exists_uniform_three_splitting_exclusion.{u, 0, v})).2.1

theorem threeSplittingExclusionThreshold_excludes
    {Z : Type u} [MetricSpace Z] {z : Z} {Y : Type} [MetricSpace Y] [CompleteSpace Y]
    (q : Y)
    (hseg : ∀ x y : Y, ∃ γ : Icc (0 : ℝ) 1 → Y, Continuous γ ∧
      γ ⟨0, by norm_num⟩ = x ∧ γ ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (γ s) (γ t) = dist x y * dist s t)
    (hdim : dimH (univ : Set Y) ≤ 2) (hcomp : fourPointComparison 0 (univ : Set Y))
    {σ β : ℝ} (hσ : σ ≤ threeSplittingExclusionThreshold.{u, v})
    (hβ : β ≤ threeSplittingExclusionThreshold.{u, v}) (f : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox z q σ) :
    ¬ HasEuclideanSplitting.{u, v} z 3 β :=
  (Classical.choose_spec (DifferentialGeometry.Geometry.Metric.Approximation.exists_uniform_three_splitting_exclusion.{u, 0, v})).2.2
    Z z Y q hseg hdim hcomp σ β hσ hβ f

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_local_rank_exclusion_of_attained_volume (hdim : Module.finrank ℝ E = 3) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) →
      ∀ (p : M) (ρ w r : ℝ) (hρ : 0 < ρ), 0 < w → w < w₀ → 0 < r → r ≤ 2 * ρ →
      DifferentialGeometry.Geometry.Measure.ballVolume g p r = ENNReal.ofReal (w * r ^ 3) →
      (∀ y ∈ riemannianBallOf g p (L₀ * ρ),
        SectionalBoundedBelowAt g y (-((L₀ * ρ) ^ 2)⁻¹)) →
      (∀ ε : ℝ, ε ≤ threeSplittingExclusionThreshold.{u, v} →
        ¬ @HasEuclideanSplitting.{u, v} M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)) p 3 ε) ∧
      ∀ β : ℕ → ℝ, β 3 ≤ threeSplittingExclusionThreshold.{u, v} →
        @splittingRank.{u, v} M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)) p β 3 ≤ 2 := by
  have hη := threeSplittingExclusionThreshold_pos.{u, v}
  have hηsmall := threeSplittingExclusionThreshold_lt.{u, v}
  obtain ⟨w₀, hw₀, hw₀small, L₀, hL₀, hmodel⟩ :=
    exists_uniform_metric_model (I := I) hdim (half_pos hη) (by linarith)
  refine ⟨w₀, hw₀, hw₀small, L₀, hL₀, ?_⟩
  intro M m cM iM sM kM g hmetric p ρ w r hρ hw hww hr hrρ hvol hsec
  obtain ⟨Y, mY, q, hc, hp, hdimY, hcomp, hseg, ⟨f⟩⟩ :=
    hmodel M g hmetric p ρ w r hρ hw hww hr hrρ hvol hsec
  let := mY
  let := hc
  let : MetricSpace M := m.rescale ρ⁻¹ (inv_pos.mpr hρ)
  have hno (ε : ℝ) (hε : ε ≤ threeSplittingExclusionThreshold.{u, v}) :
      ¬ HasEuclideanSplitting.{u, v} p 3 ε :=
    threeSplittingExclusionThreshold_excludes q hseg hdimY hcomp (by linarith) hε f
  exact ⟨hno, fun β hβ => DifferentialGeometry.Geometry.Metric.Approximation.splittingRank_le_two_of_no_three p β (hno (β 3) hβ)⟩

theorem exists_eventual_rank_exclusion (hdim : Module.finrank ℝ E = 3)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
      (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
      ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
      (∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
        Curvature.CurvatureRadius.curvatureRadius (g i) p) →
      ∀ᶠ i in atTop, ∀ (p : X i) (ρ : ℝ) (hρ : 0 < ρ),
        Volume.firstVolumeScale (g i) p w / 2 ≤ ρ →
        ρ ≤ 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
        (∀ ε : ℝ, ε ≤ threeSplittingExclusionThreshold.{u, v} →
          ¬ @HasEuclideanSplitting.{u, v} (X i)
            ((mX i).rescale ρ⁻¹ (inv_pos.mpr hρ)) p 3 ε) ∧
        ∀ β : ℕ → ℝ, β 3 ≤ threeSplittingExclusionThreshold.{u, v} →
          @splittingRank.{u, v} (X i) ((mX i).rescale ρ⁻¹ (inv_pos.mpr hρ)) p β 3 ≤ 2 := by
  have hη := threeSplittingExclusionThreshold_pos.{u, v}
  have hηsmall := threeSplittingExclusionThreshold_lt.{u, v}
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := I) hdim
    (half_pos hη) (by linarith) hΛ
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw hww hwc X mX cX iX kX g hmetric α hα hstand
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand] with i hi p ρ hρ hlow hup
  obtain ⟨Y, mY, q, hc, hp, hdimY, hcomp, hseg, ⟨f⟩⟩ := hi p ρ hρ hlow hup
  let := mY
  let := hc
  let : MetricSpace (X i) := (mX i).rescale ρ⁻¹ (inv_pos.mpr hρ)
  have hno (ε : ℝ) (hε : ε ≤ threeSplittingExclusionThreshold.{u, v}) :
      ¬ HasEuclideanSplitting.{u, v} p 3 ε :=
    threeSplittingExclusionThreshold_excludes q hseg hdimY hcomp (by linarith) hε f
  exact ⟨hno, fun β hβ => DifferentialGeometry.Geometry.Metric.Approximation.splittingRank_le_two_of_no_three p β (hno (β 3) hβ)⟩

end DifferentialGeometry.Geometry.Collapse

section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
open DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_local_rank_exclusion_at_firstVolumeScale (hdim : Module.finrank ℝ E = 3) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) →
      ∀ (p : M) (ρ w : ℝ) (hρ : 0 < ρ), 0 < w → w < w₀ →
      0 < Volume.firstVolumeScale g p w → Volume.firstVolumeScale g p w ≤ 2 * ρ →
      DifferentialGeometry.Geometry.Measure.ballVolume g p (Volume.firstVolumeScale g p w) =
        ENNReal.ofReal (w * Volume.firstVolumeScale g p w ^ 3) →
      (∀ y ∈ riemannianBallOf g p (L₀ * ρ),
        SectionalBoundedBelowAt g y (-((L₀ * ρ) ^ 2)⁻¹)) →
      (∀ ε : ℝ, ε ≤ threeSplittingExclusionThreshold.{u, v} →
        ¬ @HasEuclideanSplitting.{u, v} M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)) p 3 ε) ∧
      ∀ β : ℕ → ℝ, β 3 ≤ threeSplittingExclusionThreshold.{u, v} →
        @splittingRank.{u, v} M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)) p β 3 ≤ 2 := by
  obtain ⟨w₀, hw₀, hw₀small, L₀, hL₀, hlocal⟩ :=
    exists_local_rank_exclusion_of_attained_volume.{u, v} (I := I) hdim
  refine ⟨w₀, hw₀, hw₀small, L₀, hL₀, ?_⟩
  intro M m cM iM sM kM g hmetric p ρ w hρ hw hww hr hrρ hvol hsec
  exact hlocal M g hmetric p ρ w (Volume.firstVolumeScale g p w) hρ hw hww hr hrρ hvol hsec

end DifferentialGeometry.Geometry.Collapse

end

section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
open DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_closed_firstVolumeScale_rank_exclusion (hdim : Module.finrank ℝ E = 3) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [CompactSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) →
      ∀ (p : M) (ρ w : ℝ) (hρ : 0 < ρ), 0 < w → w < w₀ →
      Volume.firstVolumeScale g p w ≤ 2 * ρ →
      (∀ y ∈ riemannianBallOf g p (L₀ * ρ),
        SectionalBoundedBelowAt g y (-((L₀ * ρ) ^ 2)⁻¹)) →
      (∀ ε : ℝ, ε ≤ threeSplittingExclusionThreshold.{u, v} →
        ¬ @HasEuclideanSplitting.{u, v} M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)) p 3 ε) ∧
      ∀ β : ℕ → ℝ, β 3 ≤ threeSplittingExclusionThreshold.{u, v} →
        @splittingRank.{u, v} M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)) p β 3 ≤ 2 := by
  obtain ⟨w₀, hw₀, hw₀small, L₀, hL₀, hlocal⟩ :=
    exists_local_rank_exclusion_at_firstVolumeScale.{u, v} (I := I) hdim
  refine ⟨w₀, hw₀, hw₀small, L₀, hL₀, ?_⟩
  intro M m cM iM kM g hmetric p ρ w hρ hw hww hrρ hsec
  have hwc := hww.trans hw₀small
  exact hlocal M g hmetric p ρ w hρ hw hww
    (Volume.firstVolumeScale_spec g hdim p hw hwc).1 hrρ
    (Volume.ballVolume_firstVolumeScale g hdim p hw hwc) hsec

end DifferentialGeometry.Geometry.Collapse

end

section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
open DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_eventual_scaled_strata_without_three (hdim : Module.finrank ℝ E = 3)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
      (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
      ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
      (∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
        Curvature.CurvatureRadius.curvatureRadius (g i) p) →
      ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → ∀ (ρ : X i → ℝ) (hρ : ∀ p, 0 < ρ p),
        (∀ p, Volume.firstVolumeScale (g i) p w / 2 ≤ ρ p) →
        (∀ p, ρ p ≤ 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
        ∀ β : ℕ → ℝ, β 3 ≤ threeSplittingExclusionThreshold.{u, v} →
        (∀ p, @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} (X i) (mX i) ρ hρ β p ≤ 2) ∧
        @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{u, v} (X i) (mX i) ρ hρ β ⟨3, by decide⟩ = ∅ := by
  obtain ⟨w₀, hw₀, htail⟩ := exists_eventual_rank_exclusion.{u, v} (I := I) hdim hΛ
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw hww hwc X mX cX iX kX g hmetric α hα hstand
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (htail w hw hww hwc X g hmetric α hα hstand)
  refine ⟨i₀, ?_⟩
  intro i hi ρ hρ hlow hup β hβ
  have hbound (p : X i) : @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} (X i) (mX i) ρ hρ β p ≤ 2 :=
    (hi₀ i hi p (ρ p) (hρ p) (hlow p) (hup p)).2 β hβ
  refine ⟨hbound, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  change @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} (X i) (mX i) ρ hρ β p = 3 at hp
  have hpbound := hbound p
  omega

end DifferentialGeometry.Geometry.Collapse

end
