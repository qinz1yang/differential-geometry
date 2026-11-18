module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Analysis.Calculus.Convergence.EventuallyForall
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] in
theorem quadClose_of_metricDerivNorm_zero (h k kInf : SmoothRiemannianMetric I M)
    {lam : ℝ} (hlam : 0 < lam) (hlowInf : ∀ x (v : TangentSpace I x),
      lam * h.inner x v v ≤ kInf.inner x v v) (x : M) (v : TangentSpace I x) :
    |k.inner x v v - kInf.inner x v v| ≤
      (Module.finrank ℝ E : ℝ) * metricDerivNorm (I := I) 0 k kInf h x / lam *
        kInf.inner x v v := by
  have h1 := metricQuadFormDiff_le_metricDerivNorm (I := I) k kInf h x v
  have hfr : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := rfl
  rw [hfr] at h1
  have hm : 0 ≤ (Module.finrank ℝ E : ℝ) * metricDerivNorm (I := I) 0 k kInf h x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hh : h.inner x v v ≤ kInf.inner x v v / lam := by
    rw [le_div_iff₀ hlam, mul_comm]; exact hlowInf x v
  calc |k.inner x v v - kInf.inner x v v|
      ≤ (Module.finrank ℝ E : ℝ) * metricDerivNorm (I := I) 0 k kInf h x * h.inner x v v := h1
    _ ≤ (Module.finrank ℝ E : ℝ) * metricDerivNorm (I := I) 0 k kInf h x *
        (kInf.inner x v v / lam) := mul_le_mul_of_nonneg_left hh hm
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem eventually_derivNorm_lt_of_iSup (k : ℕ → SmoothRiemannianMetric I M)
    (kInf h : SmoothRiemannianMetric I M) (q : ℕ)
    (hconv : Tendsto (fun j => ⨆ x, metricDerivNorm q (k j) kInf h x) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, metricDerivNorm q (k j) kInf h x < ε := by
  intro ε hε
  obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.1 hconv ε hε
  refine ⟨j₀, fun j hj x => ?_⟩
  have hb : BddAbove (Set.range fun x => metricDerivNorm q (k j) kInf h x) :=
    (isCompact_range (metricDerivNorm_cont (I := I) q (k j) kInf h)).bddAbove
  have h1 := le_ciSup hb x
  have h2 := hj₀ j hj
  rw [Real.dist_eq, sub_zero] at h2
  exact h1.trans_lt ((le_abs_self _).trans_lt h2)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem limit_metric_data (h : SmoothRiemannianMetric I M) (k : ℕ → SmoothRiemannianMetric I M)
    (kInf : SmoothRiemannianMetric I M) {lam B : ℝ} (hlam : 0 < lam)
    (hlow : ∀ j x (v : TangentSpace I x), lam * h.inner x v v ≤ (k j).inner x v v)
    (hbdd : ∀ j x, ∀ q ≤ 2, metricCovDerivNorm q (k j) h x ≤ B)
    (hconv : ∀ q ≤ 2, Tendsto (fun j => ⨆ x, metricDerivNorm q (k j) kInf h x) atTop (𝓝 0)) :
    (∀ x (v : TangentSpace I x), lam * h.inner x v v ≤ kInf.inner x v v) ∧
    (∀ x, ∀ q ≤ 2, metricCovDerivNorm q kInf h x ≤ B + 1) ∧
    (∀ δ : ℝ, 0 < δ → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x (v : TangentSpace I x),
      |(k j).inner x v v - kInf.inner x v v| ≤ δ * kInf.inner x v v) ∧
    (∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x,
      |metricScalarAt (k j) x - metricScalarAt kInf x| ≤ ε) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  have hpt := fun q (hq : q ≤ 2) => eventually_derivNorm_lt_of_iSup (I := I) k kInf h q (hconv q hq)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hhnn : ∀ x (v : TangentSpace I x), 0 ≤ h.inner x v v := by
    intro x v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (h.pos x v hv).le
  have hlowInf : ∀ x (v : TangentSpace I x), lam * h.inner x v v ≤ kInf.inner x v v := by
    intro x v
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨j₀, hj₀⟩ := hpt 0 (by norm_num) (ε / ((n + 1) * (h.inner x v v + 1)))
      (by have := hhnn x v; positivity)
    have h1 := metricQuadFormDiff_le_metricDerivNorm (I := I) (k j₀) kInf h x v
    have hfr : (Module.finrank ℝ (TangentSpace I x) : ℝ) = n := rfl
    rw [hfr] at h1
    have h2 := hj₀ j₀ le_rfl x
    have hv := hhnn x v
    have h3 : n * metricDerivNorm (I := I) 0 (k j₀) kInf h x * h.inner x v v < ε := by
      have hm0 : 0 ≤ metricDerivNorm (I := I) 0 (k j₀) kInf h x := Real.sqrt_nonneg _
      calc n * metricDerivNorm (I := I) 0 (k j₀) kInf h x * h.inner x v v
          ≤ (n + 1) * metricDerivNorm (I := I) 0 (k j₀) kInf h x * (h.inner x v v + 1) := by
            nlinarith only [hm0, hv, hn0]
        _ < (n + 1) * (ε / ((n + 1) * (h.inner x v v + 1))) * (h.inner x v v + 1) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 (by positivity)) (by positivity)
        _ = ε := by field_simp
    have h4 := (abs_le.1 h1).2
    have h5 := hlow j₀ x v
    linarith only [h5, h4, h3]
  have hbddInf : ∀ x, ∀ q ≤ 2, metricCovDerivNorm q kInf h x ≤ B + 1 := by
    intro x q hq
    obtain ⟨j₀, hj₀⟩ := hpt q hq 1 one_pos
    have h1 := covNorm_le_add (I := I) q kInf (k j₀) h x
    rw [metricDerivNorm_symm] at h1
    linarith [hbdd j₀ x q hq, hj₀ j₀ le_rfl x]
  refine ⟨hlowInf, hbddInf, fun δ hδ => ?_, fun ε hε => ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hpt 0 (by norm_num) (δ * lam / (n + 1)) (by positivity)
    refine ⟨j₀, fun j hj x v => ?_⟩
    have h1 := quadClose_of_metricDerivNorm_zero (I := I) h (k j) kInf hlam hlowInf x v
    have h2 := hj₀ j hj x
    have hk0 : 0 ≤ kInf.inner x v v := (mul_nonneg hlam.le (hhnn x v)).trans (hlowInf x v)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hk0)
    rw [div_le_iff₀ hlam]
    have hm0 : 0 ≤ metricDerivNorm (I := I) 0 (k j) kInf h x := Real.sqrt_nonneg _
    calc n * metricDerivNorm (I := I) 0 (k j) kInf h x
        ≤ (n + 1) * metricDerivNorm (I := I) 0 (k j) kInf h x := by nlinarith only [hn0, hm0]
      _ ≤ (n + 1) * (δ * lam / (n + 1)) := mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ = δ * lam := by field_simp
  · obtain ⟨C, hC0, hC⟩ := exists_abs_metricScalarAt_sub_le (I := I) h isCompact_univ lam
      (B + 1) hlam
    have hex : ∀ q ∈ Finset.range 3, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x,
        metricDerivNorm q (k j) kInf h x < ε / (3 * C) := fun q hq =>
      hpt q (by simp at hq; omega) _ (by positivity)
    choose j₀ hj₀ using hex
    refine ⟨(Finset.range 3).attach.sup fun q => j₀ q.1 q.2, fun j hj x => ?_⟩
    have h1 := hC (k j) kInf (fun y _ ξ => hlow j y ξ) (fun y _ ξ => hlowInf y ξ)
      (fun y _ a ha => (hbdd j y a ha).trans (by linarith)) (fun y _ a ha => hbddInf y a ha)
      x (Set.mem_univ x)
    have h2 : ∑ q ∈ Finset.range 3, metricDerivNorm q (k j) kInf h x ≤
        ∑ _q ∈ Finset.range 3, ε / (3 * C) := by
      refine Finset.sum_le_sum fun q hq => (hj₀ q hq j ?_ x).le
      exact le_trans (Finset.le_sup (f := fun q : {q // q ∈ Finset.range 3} => j₀ q.1 q.2)
        (Finset.mem_attach _ ⟨q, hq⟩)) hj
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    calc |metricScalarAt (k j) x - metricScalarAt kInf x|
        ≤ C * ∑ q ∈ Finset.range 3, metricDerivNorm q (k j) kInf h x := h1
      _ ≤ C * ((3 : ℕ) * (ε / (3 * C))) := mul_le_mul_of_nonneg_left h2 hC0.le
      _ = ε := by field_simp; ring

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.CheegerGromovCompactness

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem tendsto_metricScalarAt_of_metricDerivNormSupOn
    {g : ℕ → SmoothRiemannianMetric I M} {g₀ R : SmoothRiemannianMetric I M}
    (hconv : ∀ K : Set M, IsCompact K → ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      metricDerivNormSupOn K 2 (g n) g₀ R < e)
    {x : ℕ → M} {x₀ : M} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => metricScalarAt (g n) (x n)) atTop (𝓝 (metricScalarAt g₀ x₀)) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
  have hcp : MetricCPConvergenceOn K 2 g g₀ R := fun e he =>
    eventually_atTop.mp (hconv K hK e he)
  exact (hcp.tendstoUniformlyOn_metricScalarAt hK).tendsto_comp
    (metricScalar_smooth g₀).continuous.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hx, hx.eventually_mem hKx⟩)

end Scalar

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Geometry.Metric

section Accuracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem eventually_forall_metricDerivNorm_lt_of_tendsto
    {g h : ℕ → ℝ → SmoothRiemannianMetric I M} {R : SmoothRiemannianMetric I M}
    {A : ℕ → Set ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n, ∀ τ ∈ A n, ∀ i ≤ N n, ∀ v : M,
      metricDerivNorm i (g n τ) (h n τ) R v < ε n) :
    ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ τ ∈ A n, ∀ i ≤ p, ∀ v : M,
      metricDerivNorm i (g n τ) (h n τ) R v < e := by
  intro p e he
  filter_upwards [eventually_forall_lt_of_tendsto_atTop_of_tendsto_zero
    (α := ℝ × M) (P := fun n a => a.1 ∈ A n)
    (f := fun n a i => metricDerivNorm i (g n a.1) (h n a.1) R a.2)
    hN hε (fun n a ha i hi => hclose n a.1 ha i hi a.2) p e he] with n hn τ hτ i hi v
  exact hn (τ, v) hτ i hi

end Accuracy

end DifferentialGeometry.Geometry.Metric
