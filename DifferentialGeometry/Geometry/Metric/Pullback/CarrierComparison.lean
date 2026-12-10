module

public import DifferentialGeometry.Geometry.Metric.Pullback.CarrierRechartConvergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.SmoothComparisonMaps
public import DifferentialGeometry.Topology.FiberBundle.Separation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing

section ComparisonData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X] [ChartedSpace (ModelProd EB F) X]
  [IsManifold (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) ∞ X]
  {N : Type*} [MetricSpace N] [ProperSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

theorem CarrierRechart.exists_comparison_data (Λ : (EB × F) ≃L[ℝ] E) {s : ℕ∞}
    (e : X ≃ₘ^s⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), 𝓘(ℝ, E)⟯ N) {m : ℕ} {n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (hmn : (m : ℕ∞ω) ≤ n) (hms : (m : ℕ∞ω) + 1 ≤ s)
    {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E (Y i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (Y i)] (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (Y i))
    {k : ℕ∞ω} (hmk : (m : ℕ∞ω) + 1 ≤ k)
    (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N (Y i) k) (q : N)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt 𝓘(ℝ, E) x).target →
      MapCPConvergenceOn L m
        (fun i => pullbackMetricCoefficients (g i)
          ((j i : N → Y i) ∘ (extChartAt 𝓘(ℝ, E) x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε) :
    ∃ jc : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (Metric.CarrierRechart e.toHomeomorph Λ) (Y i)
        ((m + 1 : ℕ) : ℕ∞ω),
      (∀ i (y : Metric.CarrierRechart e.toHomeomorph Λ), jc i y = j i y.point) ∧
      (∀ i (y : Metric.CarrierRechart e.toHomeomorph Λ), y ∈ (jc i).source ↔ y.point ∈ (j i).source) ∧
      (∀ C : Set (Metric.CarrierRechart e.toHomeomorph Λ), IsCompact C →
        ∀ᶠ i in atTop, C ⊆ (jc i).source) ∧
      (∀ (y : Metric.CarrierRechart e.toHomeomorph Λ) (L : Set E), IsCompact L →
        L ⊆ (extChartAt 𝓘(ℝ, E) y).target →
        MapCPConvergenceOn L m
          (fun i => pullbackMetricCoefficients (g i)
            ((jc i : Metric.CarrierRechart e.toHomeomorph Λ → Y i) ∘ (extChartAt 𝓘(ℝ, E) y).symm))
          (chartCoeff (Metric.CarrierRechart.metric Λ e G hmn hms) y)) ∧
      (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x ∈ ball (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) R,
        ∀ y ∈ ball (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) R,
          |dist (jc i x) (jc i y) - dist x y| < ε) := by
  have hm1 : (((m + 1 : ℕ) : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 := by push_cast; rfl
  have h1 : ((m + 1 : ℕ) : ℕ∞ω) ≤ (s : ℕ∞ω) := by rw [hm1]; exact hms
  have h2 : ((m + 1 : ℕ) : ℕ∞ω) ≤ k := by rw [hm1]; exact hmk
  let jc : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (Metric.CarrierRechart e.toHomeomorph Λ) (Y i)
      ((m + 1 : ℕ) : ℕ∞ω) := fun i =>
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE
      (Metric.CarrierRechart.identity Λ e).toPartialDiffeomorph h1).trans
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (j i) h2)
  have hsrc : ∀ i (y : Metric.CarrierRechart e.toHomeomorph Λ),
      y ∈ (jc i).source ↔ y.point ∈ (j i).source := fun i y =>
    ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  refine ⟨jc, fun i y => rfl, hsrc, fun C hC => ?_, fun y L hL hLt => ?_, fun R ε hε => ?_⟩
  · filter_upwards [hexh _ (hC.image (Metric.CarrierRechart.identity Λ e).continuous)] with i hi y hy
    exact (hsrc i y).mpr (hi (mem_image_of_mem _ hy))
  · exact Metric.CarrierRechart.mapCPConvergenceOn_chartCoeff Λ e G hmn hms g hmk j hexh hconv y hL hLt
  · filter_upwards [hdist R ε hε] with i hi x hx y hy
    exact hi x.point hx y.point hy

end ComparisonData

section SmoothComparisonMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X] [ChartedSpace (ModelProd EB F) X]
  [IsManifold (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) ∞ X]
  {N : Type*} [MetricSpace N] [ProperSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E (Y i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (Y i)] [∀ i, SigmaCompactSpace (Y i)] [∀ i, CompleteSpace (Y i)]

theorem CarrierRechart.exists_smooth_comparison_maps (Λ : (EB × F) ≃L[ℝ] E) {s : ℕ∞}
    (e : X ≃ₘ^s⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), 𝓘(ℝ, E)⟯ N) {m n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (hmn : m ≤ n) (hms : m + 1 ≤ s) (hm : 1 ≤ m)
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (Y i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {k : ℕ∞ω} (hk : ((2 : ℕ) : ℕ∞ω) ≤ k)
    (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N (Y i) k) (q : N)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt 𝓘(ℝ, E) x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i)
          ((j i : N → Y i) ∘ (extChartAt 𝓘(ℝ, E) x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε) :
    ∃ jt : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (Metric.CarrierRechart e.toHomeomorph Λ) (Y i) ∞,
      (∀ i, (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) ∈ (jt i).source ∧ jt i ⟨q⟩ = j i q) ∧
      (∀ C : Set (Metric.CarrierRechart e.toHomeomorph Λ), IsCompact C →
        ∀ᶠ i in atTop, C ⊆ (jt i).source) ∧
      (∀ (y : Metric.CarrierRechart e.toHomeomorph Λ) (L : Set E), IsCompact L →
        L ⊆ (extChartAt 𝓘(ℝ, E) y).target →
        MapCPConvergenceOn L 1
          (fun i => pullbackMetricCoefficients (g i)
            ((jt i : Metric.CarrierRechart e.toHomeomorph Λ → Y i) ∘ (extChartAt 𝓘(ℝ, E) y).symm))
          (chartCoeff (Metric.CarrierRechart.metric Λ e G hmn hms) y)) ∧
      (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x ∈ ball (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) R,
        ∀ y ∈ ball (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) R,
          |dist (jt i x) (jt i y) - dist x y| < ε) ∧
      (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
        ball (jt i ⟨q⟩) a ⊆ (jt i : Metric.CarrierRechart e.toHomeomorph Λ → Y i) ''
          ball (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) b) := by
  classical
  have h1n : ((1 : ℕ) : ℕ∞ω) ≤ n := by
    rw [Nat.cast_one]
    exact hm.trans hmn
  have h1s : ((1 : ℕ) : ℕ∞ω) + 1 ≤ (s : ℕ∞ω) := by
    rw [Nat.cast_one]
    exact (add_le_add hm le_rfl).trans hms
  have h1k : ((1 : ℕ) : ℕ∞ω) + 1 ≤ k := by
    refine le_trans (le_of_eq ?_) hk
    norm_num
  obtain ⟨jc, hjc, hsrc, hcexh, hcconv, hcdist⟩ :=
    Metric.CarrierRechart.exists_comparison_data Λ e (m := 1) G h1n h1s g h1k j q hexh hconv hdist
  have hfb : ∀ i, ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (Metric.CarrierRechart e.toHomeomorph Λ)
      (Y i) ∞, (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) ∈ Φ.source ∧ Φ ⟨q⟩ = j i q :=
    fun i => DifferentialGeometry.Manifold.PartialDiffeomorph.exists_source_apply_eq_of_linearEquiv
      (ContinuousLinearEquiv.refl ℝ E) _ _
  choose fb hfbsrc hfbval using hfb
  have h2 : ((1 + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨j', hj'⟩ : ∃ j' : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Metric.CarrierRechart e.toHomeomorph Λ) (Y i) ((1 + 1 : ℕ) : ℕ∞ω),
      ∀ i, (q ∈ (j i).source → j' i = jc i) ∧
        (q ∉ (j i).source → j' i = DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (fb i) h2) :=
    ⟨fun i => if q ∈ (j i).source then jc i
      else DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (fb i) h2,
      fun i => ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩
  have hev : ∀ᶠ i in atTop, j' i = jc i := by
    filter_upwards [hexh {q} isCompact_singleton] with i hi
    exact (hj' i).1 (hi rfl)
  have hpt : ∀ i, (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) ∈ (j' i).source ∧
      j' i ⟨q⟩ = j i q := by
    intro i
    by_cases hq : q ∈ (j i).source
    · rw [(hj' i).1 hq]
      exact ⟨(hsrc i _).mpr hq, hjc i _⟩
    · rw [(hj' i).2 hq]
      exact ⟨hfbsrc i, hfbval i⟩
  have hexh' : ∀ C : Set (Metric.CarrierRechart e.toHomeomorph Λ), IsCompact C →
      ∀ᶠ i in atTop, C ⊆ (j' i).source := fun C hC => by
    filter_upwards [hev, hcexh C hC] with i hi hiC
    rw [hi]
    exact hiC
  have hconv' : ∀ (y : Metric.CarrierRechart e.toHomeomorph Λ) (L : Set E), IsCompact L →
      L ⊆ (extChartAt 𝓘(ℝ, E) y).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i)
          ((j' i : Metric.CarrierRechart e.toHomeomorph Λ → Y i) ∘ (extChartAt 𝓘(ℝ, E) y).symm))
        (chartCoeff (Metric.CarrierRechart.metric Λ e G h1n h1s) y) := by
    intro y L hL hLt ε hε
    obtain ⟨k0, hk0⟩ := hcconv y L hL hLt ε hε
    obtain ⟨k1, hk1⟩ := eventually_atTop.mp hev
    refine ⟨max k0 k1, fun i hi r hr x hx => ?_⟩
    simp only [hk1 i (le_of_max_le_right hi)]
    exact hk0 i (le_of_max_le_left hi) r hr x hx
  have hdist' : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x ∈ ball (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) R,
      ∀ y ∈ ball (⟨q⟩ : Metric.CarrierRechart e.toHomeomorph Λ) R,
        |dist (j' i x) (j' i y) - dist x y| < ε := by
    intro R ε hε
    filter_upwards [hev, hcdist R ε hε] with i hi hiR
    rw [hi]
    exact hiR
  obtain ⟨jt, hjtpt, -, -, hjtexh, hjtconv, hjtdist, hjtcov⟩ :=
    exists_smooth_comparison_maps_of_finite_limit (K := 2) (by norm_num) g hmetric
      (fun i => j i q) (Metric.CarrierRechart.metric Λ e G h1n h1s) ⟨q⟩ j' hpt hexh' hconv' hdist'
  refine ⟨jt, hjtpt, hjtexh, fun y L hL hLt => hjtconv y L hL hLt, hjtdist,
    fun a b ha hab => ?_⟩
  filter_upwards [hjtcov a b ha hab] with i hi
  rw [(hjtpt i).2]
  exact hi

end SmoothComparisonMaps

end DifferentialGeometry.Geometry.Metric
