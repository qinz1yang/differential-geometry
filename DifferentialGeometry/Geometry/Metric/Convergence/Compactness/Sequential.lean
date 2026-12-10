module

public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllOrders

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.Compactness



open scoped _root_.Manifold ContDiff _root_.Topology

open Filter

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

theorem exists_subseq_tendsto_of_uniform_local_bounds
    [WeaklyLocallyCompactSpace M]
    (hne : Nonempty M)
    {Θ : Real} (hΘ : 0 ≤ Θ)
    (g : ℕ → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (hgLip : ∀ K : Set M, IsCompact K → ∀ p : ℕ,
      ∃ L : Real, 0 ≤ L ∧
        ∀ n : ℕ, ∀ s ∈ Set.Icc 0 Θ, ∀ t ∈ Set.Icc 0 Θ,
          ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
            metricDerivNorm (I := I) a (g n s) (g n t) gRef x ≤ L * |s - t|)
    (hbdd : ∀ rho : ℕ → ℕ, StrictMono rho →
      ∀ t ∈ Set.Icc 0 Θ, ∀ q : ℕ, ∀ K : Set M, IsCompact K →
        ∃ C : Real, ∀ n : ℕ, ∀ z ∈ K,
          Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (g (rho n) t) gRef z ≤ C)
    (hlow : ∀ rho : ℕ → ℕ, StrictMono rho →
      ∀ t ∈ Set.Icc 0 Θ, ∀ x : M,
        ∃ c : Real, 0 < c ∧ ∀ᶠ n in atTop,
          ∀ v : TangentSpace I x,
            c * gRef.inner x v v ≤ (g (rho n) t).inner x v v) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ gInf : Real → SmoothRiemannianMetric I M,
        ∀ K : Set M, IsCompact K → ∀ p : ℕ,
          ∀ eps : Real, 0 < eps → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            ∀ t ∈ Set.Icc 0 Θ,
              metricDerivNormSupOn (I := I) K p (g (phi n) t) (gInf t) gRef < eps := by
  classical
  have hneIcc : Nonempty (Set.Icc 0 Θ) := ⟨⟨0, le_rfl, hΘ⟩⟩
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Icc 0 Θ)
  obtain ⟨u, hu_range⟩ := (@Set.countable_iff_exists_subset_range (Set.Icc 0 Θ) hneIcc s).mp hs_count
  have hu : DenseRange u := hs_dense.mono hu_range
  let e : ℕ → Real := fun n => (u n : Real)
  have he : ∀ n : ℕ, e n ∈ Set.Icc 0 Θ := fun n => (u n).2
  have hdense : ∀ t ∈ Set.Icc 0 Θ, ∀ δ : Real, 0 < δ →
      ∃ n : ℕ, |t - e n| < δ := by
    intro t ht δ hδ
    obtain ⟨n, hn⟩ := hu.exists_dist_lt (⟨t, ht⟩ : Set.Icc 0 Θ) hδ
    refine ⟨n, ?_⟩
    simpa [e, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hn
  exact Window.exists_metric_subsequence_tendsto_uniformly_on_compacts_and_time_of_eventual_pointwise_lower
    (I := I) hne 0 Θ gRef g e he hdense hgLip hbdd hlow



end DifferentialGeometry.Geometry.Metric.Convergence.Compactness

end
