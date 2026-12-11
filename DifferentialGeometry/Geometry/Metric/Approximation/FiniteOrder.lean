module

public import DifferentialGeometry.Geometry.Metric.Convergence.FiniteOrderNorm
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph

open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [T2Space N] [IsManifold I ∞ N]

def metricCkErrorOn (Φ : PartialDiffeomorph I I M N ∞)
    (K : Set M) (p : ℕ) (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) : ℝ≥0∞ :=
  let U : TopologicalSpace.Opens M := ⟨Φ.source, Φ.open_source⟩
  Convergence.metricCkENormOn (Subtype.val ⁻¹' K) p
    (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ U Set.Subset.rfl h)
    (g.restrictOpen U) (g.restrictOpen U)

def isMetricApproximationOn (Φ : PartialDiffeomorph I I M N ∞)
    (K : Set M) (p : ℕ) (ε : ℝ) (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) : Prop :=
  K ⊆ Φ.source ∧ metricCkErrorOn Φ K p g h < ENNReal.ofReal ε

def metricDerivErrorOn (Φ : PartialDiffeomorph I I M N ∞)
    (K : Set M) (p : ℕ) (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) : ℝ≥0∞ :=
  let U : TopologicalSpace.Opens M := ⟨Φ.source, Φ.open_source⟩
  ⨆ x ∈ Subtype.val ⁻¹' K,
    ENNReal.ofReal (Convergence.metricDerivNorm (I := I) p
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ U Set.Subset.rfl h)
      (g.restrictOpen U) (g.restrictOpen U) x)

theorem metricCkErrorOn_le_sum_of_metricDerivErrorOn_le
    (Φ : PartialDiffeomorph I I M N ∞) {K : Set M} {k : ℕ} {ε : ℕ → ℝ}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (herr : ∀ a ≤ k, metricDerivErrorOn Φ K a g h ≤ ENNReal.ofReal (ε a)) :
    metricCkErrorOn Φ K k g h ≤
      ∑ a ∈ Finset.range (k + 1), ENNReal.ofReal (((a.factorial : ℝ))⁻¹ * ε a) := by
  dsimp only [metricCkErrorOn, Convergence.metricCkENormOn, metricDerivErrorOn]
  apply Finset.sum_le_sum
  intro a ha
  have h1 : ((a.factorial : ℝ≥0∞))⁻¹ * ENNReal.ofReal (ε a) =
      ENNReal.ofReal (((a.factorial : ℝ))⁻¹ * ε a) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  rw [← h1]
  gcongr
  exact herr a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))

theorem isMetricApproximationOn_of_metricCkErrorOn_le
    (Φ : PartialDiffeomorph I I M N ∞) {K : Set M} (hK : K ⊆ Φ.source)
    {k : ℕ} {ε : ℕ → ℝ} {ξ : ℝ}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (hε0 : ∀ a ≤ k, 0 ≤ ε a)
    (hsum : ∑ a ∈ Finset.range (k + 1), ((a.factorial : ℝ))⁻¹ * ε a < ξ)
    (herr : ∀ a ≤ k, metricDerivErrorOn Φ K a g h ≤ ENNReal.ofReal (ε a)) :
    isMetricApproximationOn Φ K k ξ g h := by
  refine ⟨hK, (metricCkErrorOn_le_sum_of_metricDerivErrorOn_le Φ herr).trans_lt ?_⟩
  have hnn : ∀ a ∈ Finset.range (k + 1), 0 ≤ ((a.factorial : ℝ))⁻¹ * ε a := fun a ha =>
    mul_nonneg (by positivity) (hε0 a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
  have hξ : 0 < ξ := lt_of_le_of_lt (Finset.sum_nonneg hnn) hsum
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  exact (ENNReal.ofReal_lt_ofReal_iff hξ).2 hsum

theorem metricDerivNorm_le_factorial_mul_of_isMetricApproximationOn
    {Φ : PartialDiffeomorph I I M N ∞} {K : Set M} {k : ℕ} {ξ : ℝ}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (hΦ : isMetricApproximationOn Φ K k ξ g h)
    (a : ℕ) (ha : a ≤ k) {x : M} (hx : x ∈ K) :
    let U : TopologicalSpace.Opens M := ⟨Φ.source, Φ.open_source⟩
    Convergence.metricDerivNorm (I := I) a
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ U Set.Subset.rfl h)
      (g.restrictOpen U) (g.restrictOpen U) ⟨x, hΦ.1 hx⟩ ≤
      (a.factorial : ℝ) * ξ := by
  have hξ : 0 < ξ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hΦ.2)
  have hterm : ((a.factorial : ℝ≥0∞))⁻¹ *
      ENNReal.ofReal (Convergence.metricDerivNorm (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl h)
        (g.restrictOpen ⟨Φ.source, Φ.open_source⟩)
        (g.restrictOpen ⟨Φ.source, Φ.open_source⟩) ⟨x, hΦ.1 hx⟩) <
      ENNReal.ofReal ξ := by
    refine lt_of_le_of_lt ?_ hΦ.2
    unfold metricCkErrorOn Convergence.metricCkENormOn
    refine le_trans ?_ (Finset.single_le_sum (f := fun b : ℕ =>
      ((b.factorial : ℝ≥0∞))⁻¹ *
        ⨆ y ∈ Subtype.val ⁻¹' K,
          ENNReal.ofReal (Convergence.metricDerivNorm (I := I) b
            (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl h)
            (g.restrictOpen ⟨Φ.source, Φ.open_source⟩)
            (g.restrictOpen ⟨Φ.source, Φ.open_source⟩) y))
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le ha)))
    gcongr
    exact le_iSup₂_of_le ⟨x, hΦ.1 hx⟩ hx le_rfl
  have hfac0 : (a.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have hfacT : (a.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2 : ENNReal.ofReal (Convergence.metricDerivNorm (I := I) a
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl h)
      (g.restrictOpen ⟨Φ.source, Φ.open_source⟩)
      (g.restrictOpen ⟨Φ.source, Φ.open_source⟩) ⟨x, hΦ.1 hx⟩) ≤
      (a.factorial : ℝ≥0∞) * ENNReal.ofReal ξ := by
    calc ENNReal.ofReal (Convergence.metricDerivNorm (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl h)
        (g.restrictOpen ⟨Φ.source, Φ.open_source⟩)
        (g.restrictOpen ⟨Φ.source, Φ.open_source⟩) ⟨x, hΦ.1 hx⟩)
        = (a.factorial : ℝ≥0∞) * (((a.factorial : ℝ≥0∞))⁻¹ *
            ENNReal.ofReal (Convergence.metricDerivNorm (I := I) a
              (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl h)
              (g.restrictOpen ⟨Φ.source, Φ.open_source⟩)
              (g.restrictOpen ⟨Φ.source, Φ.open_source⟩) ⟨x, hΦ.1 hx⟩)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hfac0 hfacT, one_mul]
      _ ≤ (a.factorial : ℝ≥0∞) * ENNReal.ofReal ξ := mul_le_mul_right hterm.le _
  have h3 : (a.factorial : ℝ≥0∞) * ENNReal.ofReal ξ =
      ENNReal.ofReal ((a.factorial : ℝ) * ξ) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2


theorem metricCkErrorOn_mono_set (Φ : PartialDiffeomorph I I M N ∞)
    {K L : Set M} (hKL : K ⊆ L) (p : ℕ)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N) :
    metricCkErrorOn Φ K p g h ≤ metricCkErrorOn Φ L p g h :=
  Convergence.metricCkENormOn_mono_set
    (Set.preimage_mono hKL) p _ _ _

theorem metricCkErrorOn_mono_order (Φ : PartialDiffeomorph I I M N ∞)
    (K : Set M) {p q : ℕ} (hpq : p ≤ q)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N) :
    metricCkErrorOn Φ K p g h ≤ metricCkErrorOn Φ K q g h :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hpq 1)) (fun _ _ _ => zero_le))

theorem isMetricApproximationOn.epsilon_pos
    {Φ : PartialDiffeomorph I I M N ∞} {K : Set M} {p : ℕ} {ε : ℝ}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (hΦ : isMetricApproximationOn Φ K p ε g h) : 0 < ε :=
  ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hΦ.2)

theorem isMetricApproximationOn.mono
    {Φ : PartialDiffeomorph I I M N ∞} {K L : Set M} {p q : ℕ} {ε δ : ℝ}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (hΦ : isMetricApproximationOn Φ L q ε g h)
    (hKL : K ⊆ L) (hpq : p ≤ q) (hεδ : ε ≤ δ) :
    isMetricApproximationOn Φ K p δ g h := by
  refine ⟨hKL.trans hΦ.1, ?_⟩
  exact ((metricCkErrorOn_mono_set Φ hKL p g h).trans
    (metricCkErrorOn_mono_order Φ L hpq g h)).trans_lt
      (hΦ.2.trans_le (ENNReal.ofReal_le_ofReal hεδ))

theorem isMetricApproximationOn.metricDerivNorm_zero_lt
    {Φ : PartialDiffeomorph I I M N ∞} {K : Set M} {p : ℕ} {ε : ℝ}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (hΦ : isMetricApproximationOn Φ K p ε g h) {x : M} (hx : x ∈ K) :
    let U : TopologicalSpace.Opens M := ⟨Φ.source, Φ.open_source⟩
    Convergence.metricDerivNorm (I := I) 0
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ U Set.Subset.rfl h)
      (g.restrictOpen U) (g.restrictOpen U) ⟨x, hΦ.1 hx⟩ < ε := by
  exact Convergence.metricDerivNorm_zero_lt_of_metricCkENormOn_lt
    _ p _ _ _ hΦ.2 hx

end DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph
