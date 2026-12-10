module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.RankPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

section

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]

theorem exists_curvatureOperatorImageAt_finrank_eq_on_ancient_of_complete
    [SimplyConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hreg : Iio T ⊆ D.regular)
    (hcomplete : ∀ t < T, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ u v, u < v → v < T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C)
    : ∃ q ∈ ({0, 1, 3} : Set ℕ), ∀ t < T, ∀ x : M,
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        ⟨metricRm04At (S.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩) = q := by
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hR : ∀ t < T, ∀ x,
      (⟨metricRm04At (S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro t ht x
    exact curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun r hr => D.regular_subset (hreg (hr.trans_lt ht)))
      (fun r hr => hreg (hr.trans ht))
      (fun r hr => hcomplete r (hr.trans_lt ht)) hdim x
  have hinterval (a b : ℝ) (hb : b < T) :
      ∃ q ∈ ({0, 1, 3} : Set ℕ), ∀ t ∈ Ioo a b, ∀ x : M,
        Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
          ⟨metricRm04At (S.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩) = q := by
    apply exists_curvatureOperatorImageAt_finrank_eq_on_interval_of_complete
      S hS (fun t ht => hreg (ht.2.trans hb))
      (fun t ht => hR t (ht.2.trans hb)) (fun t ht => hcomplete t (ht.2.trans hb))
      (fun u v _ huv hvb => hbound u v huv (hvb.trans hb))
  let s : ℝ := T - 1
  have hs : s < T := by dsimp [s]; linarith
  let x₀ : M := Classical.choice inferInstance
  obtain ⟨b₀, hsb₀, hb₀⟩ := exists_between hs
  obtain ⟨q, hq, hbase⟩ := hinterval (s - 1) b₀ hb₀
  have hsbase : s ∈ Ioo (s - 1) b₀ := ⟨by linarith, hsb₀⟩
  refine ⟨q, hq, ?_⟩
  intro t ht x
  obtain ⟨b, hmaxb, hb⟩ := exists_between (max_lt hs ht)
  let a : ℝ := min s t - 1
  have has : a < s := by dsimp [a]; linarith [min_le_left s t]
  have hat : a < t := by dsimp [a]; linarith [min_le_right s t]
  have hsb : s < b := (le_max_left s t).trans_lt hmaxb
  have htb : t < b := (le_max_right s t).trans_lt hmaxb
  obtain ⟨r, _, hr⟩ := hinterval a b hb
  exact (hr t ⟨hat, htb⟩ x).trans ((hr s ⟨has, hsb⟩ x₀).symm.trans (hbase s hsbase x₀))

theorem exists_positive_surface_global_product_of_curvatureOperator_rank_one_of_complete_ancient
    [SimplyConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hreg : Iio T ⊆ D.regular)
    (hcomplete : ∀ t < T, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ u v, u < v → v < T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C)
    {s : ℝ} (hs : s < T) (x₀ : M)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.metric s) x₀
      ⟨metricRm04At (S.metric s) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric s) x₀⟩) = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N),
      ∃ _ : IsManifold
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N,
        ∃ _ : T2Space N,
          ∃ _ : SigmaCompactSpace N,
            ∃ (h : ℝ → SmoothRiemannianMetric
                𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
              (F : Diffeomorph
                ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
                  𝓘(ℝ, ℝ)) I (N × ℝ) M ∞),
              ConnectedSpace N ∧ SimplyConnectedSpace N ∧
              (∀ t ∈ Iio T, RiemannianMetricComplete
                (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (h t)) ∧
              (∀ t ∈ Iio T, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) F =
                (h t).prod (euclideanMetric (E := ℝ))) ∧
              (∀ t ∈ Iio T, ∀ (y : N)
                  (u v : TangentSpace
                    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) y),
                HasDerivWithinAt (fun a => (h a).inner y u v)
                  (-2 * ricciTensor (h t) y u v) (Iio T) t) ∧
              (∀ {a b t : ℝ} (ht : t ∈ Ioo a b), Ioo a b ⊆ Iio T →
                IsSolutionOn ({ metric := h } :
                  DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
                    (M := N)) (Analysis.TimeInterval.RealTimeInterval.openInterval a b t ht)) ∧
              IsSolutionOn ({ metric := h } :
                DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
                  (M := N)) (Analysis.TimeInterval.RealTimeInterval.ancient T) ∧
              (∀ t ∈ Iio T, ∀ y : N, 0 < metricScalarAt (h t) y) ∧
              ∀ t ∈ Iio T, ∀ (y : N)
                  (u v : TangentSpace
                    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) y),
                LinearIndependent ℝ ![u, v] →
                  0 < Riemann.SectionalCurvature.sectionalCurvature (h t) y u v := by
  obtain ⟨q, -, hq⟩ :=
    exists_curvatureOperatorImageAt_finrank_eq_on_ancient_of_complete
      S hS hreg hcomplete hbound
  have hqone : q = 1 := (hq s hs x₀).symm.trans hrank
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hR : ∀ t ∈ Iio T, ∀ x,
      (⟨metricRm04At (S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro t ht x
    change t < T at ht
    exact curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun r hr => D.regular_subset (hreg (hr.trans_lt ht)))
      (fun r hr => hreg (hr.trans ht))
      (fun r hr => hcomplete r (hr.trans_lt ht)) hdim x
  obtain ⟨N, htop, hcs, hman, ht2, hσ, h, F, hconn, hsimply, hcomp, hprod,
      hderiv, hsolution, hscalar, hsectional⟩ :=
    exists_positive_surface_global_product_of_curvatureOperatorImage_rank_eq_one
      S hS isOpen_Iio hreg (J := Iio T) Set.ordConnected_Iio (Subset.refl _) hs
      (hcomplete s hs) hR (fun t ht x => (hq t ht x).trans hqone)
  have hancient : IsSolutionOn ({ metric := h } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
        (M := N)) (Analysis.TimeInterval.RealTimeInterval.ancient T) := by
    apply isSolutionOn_ancient_of_open_interval_restrictions
    intro a b t ht hsub
    exact hsolution ht hsub
  exact ⟨N, htop, hcs, hman, ht2, hσ, h, F, hconn, hsimply,
    fun t ht => hcomp t ht (hcomplete t ht), hprod, hderiv, hsolution,
    hancient, hscalar, hsectional⟩

theorem exists_curvatureOperatorImageAt_finrank_eq_on_ancient_of_complete_existence_and_uniqueness
    [SimplyConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hreg : Iio T ⊆ D.regular)
    (hcomplete : ∀ t < T, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ u v, u < v → v < T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C)
    (hexists : ∀ s ∈ Iio T, ∀ (N : Type) [TopologicalSpace N]
        [ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
        [IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N]
        [T2Space N] [SigmaCompactSpace N],
      ∀ h₀ : SmoothRiemannianMetric 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N,
      RiemannianMetricComplete h₀ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y : N, normSq0S h₀ y 4 (metricRm04At h₀ y) ≤ C) →
      ∃ (d : ℝ) (hsd : s < d),
        ∃ Q : CompleteBoundedCurvatureSolutionOn
          (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (M := N)
          (D := Analysis.TimeInterval.RealTimeInterval.closedOpen s d hsd),
          Q.solution.metric s = h₀ ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico s d, ∀ y : N,
            normSq0S (Q.solution.metric t) y 4
              (metricRm04At (Q.solution.metric t) y) ≤ C)
    (hclosedUnique : ∀ u v, (huv : u < v) → v < T →
      ∀ S₁ S₂ : CompleteBoundedCurvatureSolutionOn (I := I) (M := M)
        (D := Analysis.TimeInterval.RealTimeInterval.closed u v huv.le),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S₁.solution.metric t) x 4
          (metricRm04At (S₁.solution.metric t) x) ≤ C) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S₂.solution.metric t) x 4
          (metricRm04At (S₂.solution.metric t) x) ≤ C) →
      S₁.solution.metric u = S₂.solution.metric u →
      ∀ t ∈ Icc u v, S₁.solution.metric t = S₂.solution.metric t)
    : ∃ q ∈ ({0, 1, 3} : Set ℕ), ∀ t < T, ∀ x : M,
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        ⟨metricRm04At (S.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩) = q := by
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hR : ∀ t < T, ∀ x,
      (⟨metricRm04At (S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro t ht x
    exact curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun r hr => D.regular_subset (hreg (hr.trans_lt ht)))
      (fun r hr => hreg (hr.trans ht))
      (fun r hr => hcomplete r (hr.trans_lt ht)) hdim x
  have hinterval (a b : ℝ) (hb : b < T) :
      ∃ q ∈ ({0, 1, 3} : Set ℕ), ∀ t ∈ Ioo a b, ∀ x : M,
        Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
          ⟨metricRm04At (S.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩) = q := by
    apply exists_curvatureOperatorImageAt_finrank_eq_on_interval_of_complete_existence_and_uniqueness
      S hS (fun t ht => hreg (ht.2.trans hb))
      (fun t ht => hR t (ht.2.trans hb)) (fun t ht => hcomplete t (ht.2.trans hb))
      (fun u v _ huv hvb => hbound u v huv (hvb.trans hb))
      (fun t ht => hexists t (ht.2.trans hb))
      (fun u v _ huv hvb => hclosedUnique u v huv (hvb.trans hb))
  let s : ℝ := T - 1
  have hs : s < T := by dsimp [s]; linarith
  let x₀ : M := Classical.choice inferInstance
  obtain ⟨b₀, hsb₀, hb₀⟩ := exists_between hs
  obtain ⟨q, hq, hbase⟩ := hinterval (s - 1) b₀ hb₀
  have hsbase : s ∈ Ioo (s - 1) b₀ := ⟨by linarith, hsb₀⟩
  refine ⟨q, hq, ?_⟩
  intro t ht x
  obtain ⟨b, hmaxb, hb⟩ := exists_between (max_lt hs ht)
  let a : ℝ := min s t - 1
  have has : a < s := by dsimp [a]; linarith [min_le_left s t]
  have hat : a < t := by dsimp [a]; linarith [min_le_right s t]
  have hsb : s < b := (le_max_left s t).trans_lt hmaxb
  have htb : t < b := (le_max_right s t).trans_lt hmaxb
  obtain ⟨r, _, hr⟩ := hinterval a b hb
  exact (hr t ⟨hat, htb⟩ x).trans ((hr s ⟨has, hsb⟩ x₀).symm.trans (hbase s hsbase x₀))

theorem exists_positive_surface_product_of_rank_one_of_complete_ancient_existence_and_uniqueness
    [SimplyConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hreg : Iio T ⊆ D.regular)
    (hcomplete : ∀ t < T, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ u v, u < v → v < T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C)
    (hexists : ∀ s ∈ Iio T, ∀ (N : Type) [TopologicalSpace N]
        [ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
        [IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N]
        [T2Space N] [SigmaCompactSpace N],
      ∀ h₀ : SmoothRiemannianMetric 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N,
      RiemannianMetricComplete h₀ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y : N, normSq0S h₀ y 4 (metricRm04At h₀ y) ≤ C) →
      ∃ (d : ℝ) (hsd : s < d),
        ∃ Q : CompleteBoundedCurvatureSolutionOn
          (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (M := N)
          (D := Analysis.TimeInterval.RealTimeInterval.closedOpen s d hsd),
          Q.solution.metric s = h₀ ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico s d, ∀ y : N,
            normSq0S (Q.solution.metric t) y 4
              (metricRm04At (Q.solution.metric t) y) ≤ C)
    (hclosedUnique : ∀ u v, (huv : u < v) → v < T →
      ∀ S₁ S₂ : CompleteBoundedCurvatureSolutionOn (I := I) (M := M)
        (D := Analysis.TimeInterval.RealTimeInterval.closed u v huv.le),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S₁.solution.metric t) x 4
          (metricRm04At (S₁.solution.metric t) x) ≤ C) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S₂.solution.metric t) x 4
          (metricRm04At (S₂.solution.metric t) x) ≤ C) →
      S₁.solution.metric u = S₂.solution.metric u →
      ∀ t ∈ Icc u v, S₁.solution.metric t = S₂.solution.metric t)
    {s : ℝ} (hs : s < T) (x₀ : M)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.metric s) x₀
      ⟨metricRm04At (S.metric s) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric s) x₀⟩) = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N),
      ∃ _ : IsManifold
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N,
        ∃ _ : T2Space N,
          ∃ _ : SigmaCompactSpace N,
            ∃ (h : ℝ → SmoothRiemannianMetric
                𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
              (F : Diffeomorph
                ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
                  𝓘(ℝ, ℝ)) I (N × ℝ) M ∞),
              ConnectedSpace N ∧ SimplyConnectedSpace N ∧
              (∀ t ∈ Iio T, RiemannianMetricComplete
                (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (h t)) ∧
              (∀ t ∈ Iio T, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) F =
                (h t).prod (euclideanMetric (E := ℝ))) ∧
              (∀ t ∈ Iio T, ∀ (y : N)
                  (u v : TangentSpace
                    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) y),
                HasDerivWithinAt (fun a => (h a).inner y u v)
                  (-2 * ricciTensor (h t) y u v) (Iio T) t) ∧
              (∀ {a b t : ℝ} (ht : t ∈ Ioo a b), Ioo a b ⊆ Iio T →
                IsSolutionOn ({ metric := h } :
                  DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
                    (M := N)) (Analysis.TimeInterval.RealTimeInterval.openInterval a b t ht)) ∧
              IsSolutionOn ({ metric := h } :
                DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
                  (M := N)) (Analysis.TimeInterval.RealTimeInterval.ancient T) ∧
              (∀ t ∈ Iio T, ∀ y : N, 0 < metricScalarAt (h t) y) ∧
              ∀ t ∈ Iio T, ∀ (y : N)
                  (u v : TangentSpace
                    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) y),
                LinearIndependent ℝ ![u, v] →
                  0 < Riemann.SectionalCurvature.sectionalCurvature (h t) y u v := by
  obtain ⟨q, -, hq⟩ :=
    exists_curvatureOperatorImageAt_finrank_eq_on_ancient_of_complete_existence_and_uniqueness
      S hS hreg hcomplete hbound hexists hclosedUnique
  have hqone : q = 1 := (hq s hs x₀).symm.trans hrank
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hR : ∀ t ∈ Iio T, ∀ x,
      (⟨metricRm04At (S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro t ht x
    change t < T at ht
    exact curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun r hr => D.regular_subset (hreg (hr.trans_lt ht)))
      (fun r hr => hreg (hr.trans ht))
      (fun r hr => hcomplete r (hr.trans_lt ht)) hdim x
  obtain ⟨N, htop, hcs, hman, ht2, hσ, h, F, hconn, hsimply, hcomp, hprod,
      hderiv, hsolution, hscalar, hsectional⟩ :=
    exists_positive_surface_global_product_of_curvatureOperatorImage_rank_eq_one
      S hS isOpen_Iio hreg (J := Iio T) Set.ordConnected_Iio (Subset.refl _) hs
      (hcomplete s hs) hR (fun t ht x => (hq t ht x).trans hqone)
  have hancient : IsSolutionOn ({ metric := h } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
        (M := N)) (Analysis.TimeInterval.RealTimeInterval.ancient T) := by
    apply isSolutionOn_ancient_of_open_interval_restrictions
    intro a b t ht hsub
    exact hsolution ht hsub
  exact ⟨N, htop, hcs, hman, ht2, hσ, h, F, hconn, hsimply,
    fun t ht => hcomp t ht (hcomplete t ht), hprod, hderiv, hsolution,
    hancient, hscalar, hsectional⟩

end

section Compact

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

theorem exists_curvatureOperatorImageAt_finrank_eq_on_ancient_of_compact
    [ConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hreg : Iio T ⊆ D.regular)
    : ∃ q ∈ ({0, 1, 3} : Set ℕ), ∀ t < T, ∀ x : M,
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        ⟨metricRm04At (S.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩) = q := by
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hR : ∀ t < T, ∀ x,
      (⟨metricRm04At (S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro t ht x
    exact curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun r hr => D.regular_subset (hreg (hr.trans_lt ht)))
      (fun r hr => hreg (hr.trans ht))
      (fun r _ => RiemannianMetricComplete.of_compact (S.metric r)) hdim x
  have hinterval (a b : ℝ) (hb : b < T) :
      ∃ q ∈ ({0, 1, 3} : Set ℕ), ∀ t ∈ Ioo a b, ∀ x : M,
        Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
          ⟨metricRm04At (S.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩) = q := by
    exact exists_curvatureOperatorImageAt_finrank_eq_on_interval_of_compact
      S hS (fun t ht => hreg (ht.2.trans hb))
      (fun t ht => hR t (ht.2.trans hb))
  let s : ℝ := T - 1
  have hs : s < T := by dsimp [s]; linarith
  let x₀ : M := Classical.choice inferInstance
  obtain ⟨b₀, hsb₀, hb₀⟩ := exists_between hs
  obtain ⟨q, hq, hbase⟩ := hinterval (s - 1) b₀ hb₀
  have hsbase : s ∈ Ioo (s - 1) b₀ := ⟨by linarith, hsb₀⟩
  refine ⟨q, hq, ?_⟩
  intro t ht x
  obtain ⟨b, hmaxb, hb⟩ := exists_between (max_lt hs ht)
  let a : ℝ := min s t - 1
  have has : a < s := by dsimp [a]; linarith [min_le_left s t]
  have hat : a < t := by dsimp [a]; linarith [min_le_right s t]
  have hsb : s < b := (le_max_left s t).trans_lt hmaxb
  have htb : t < b := (le_max_right s t).trans_lt hmaxb
  obtain ⟨r, _, hr⟩ := hinterval a b hb
  exact (hr t ⟨hat, htb⟩ x).trans ((hr s ⟨has, hsb⟩ x₀).symm.trans (hbase s hsbase x₀))

end Compact

end DifferentialGeometry.RicciFlow
