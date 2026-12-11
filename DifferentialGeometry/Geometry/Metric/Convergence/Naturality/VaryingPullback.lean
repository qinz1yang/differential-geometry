module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold.Background

namespace DifferentialGeometry.Geometry.Metric.Convergence.Naturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  [IsManifold I 1 X] [IsManifold I 2 X]
  [VectorBundle ℝ E (TangentSpace I : X → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [I.Boundaryless] [VectorBundle ℝ E (TangentSpace I : X → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I] in
theorem eventually_metricDerivNormSupOn_pullbackCross_of_uniform_jets
    {K' : Set N} (p : ℕ)
    (gSeq : ℕ → SmoothRiemannianMetric ThreeModel N) (gInf : SmoothRiemannianMetric ThreeModel N)
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j ≤ p, ∀ y ∈ K',
      metricDerivNorm j (gSeq n) gInf gInf y < δ)
    (V : ℕ → TopologicalSpace.Opens N)
    (Φ : ∀ n, X ≃ₘ⟮I, ThreeModel⟯ V n)
    (T : Set X) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ interior K')
    (gSource : ℕ → SmoothRiemannianMetric I X)
    (hgSource : ∀ n, gSource n = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      ((gSeq n).restrictOpen (V n)) (Φ n))
    (gRef : SmoothRiemannianMetric I X)
    {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B)
    {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) {Qmax : ℝ}
    (hQmax : ∀ᶠ n in atTop, Q n ≤ Qmax)
    (hequiv : ∀ᶠ n in atTop, ∀ x ∈ U n, ∀ v : TangentSpace I x,
      C⁻¹ * (gSource n).inner x v v ≤ gRef.inner x v v ∧
        gRef.inner x v v ≤ C * (gSource n).inner x v v)
    (hjets : ∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (normSq0S gRef x (2 + j)
        (iterCov (gSource n) 2 (Connection.MetricCompatibility.Tensor.metricTensorField gRef) j x)) ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q n) (hQ n)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gInf.restrictOpen (V n)) (Φ n))) gRef < ε := by
  intro ε hε
  have hQmax0 : 0 ≤ Qmax := by
    obtain ⟨n, hn⟩ := hQmax.exists
    exact (hQ n).le.trans hn
  obtain ⟨D, hD, hcompare⟩ :=
    Convergence.CovariantDerivative.Norm.exists_uniform_metric_deriv_norm_reference_bound (I := I) (M := X) p hC hB
  let α : ℝ := ε / (2 * ((Qmax + 1) * (D + 1) * ((p : ℝ) + 1)))
  have hα : 0 < α := by dsimp [α]; positivity
  have hsmall : Qmax * (D * (((p : ℝ) + 1) * α)) ≤ ε / 2 := by
    calc
      Qmax * (D * (((p : ℝ) + 1) * α)) =
          (Qmax * D) * (((p : ℝ) + 1) * α) := by ring
      _ ≤ ((Qmax + 1) * (D + 1)) * (((p : ℝ) + 1) * α) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = ε / 2 := by dsimp [α]; field_simp
  have hsource : ∀ᶠ n in atTop, ∀ y ∈ interior K', ∀ j ≤ p,
      metricDerivNorm j (gSeq n) gInf (gSeq n) y < α := by
    obtain ⟨δ, hδ, hδ1, hδdim, hδbound⟩ :=
      Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p (half_pos hα)
    filter_upwards [hconv δ hδ] with n hn
    intro y hy j hj
    have hpoint : metricDerivNorm j (gSeq n) gInf gInf y < δ :=
      hn j hj y (interior_subset hy)
    have hbound := Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le (I := ThreeModel)
      (u := interior K') isOpen_interior gInf (gSeq n) gInf p hδ.le hδ1.le
      hδdim (by simpa only [α] using hδbound)
      (by intro z _ k _; rw [DerivativeNorm.metricDerivNorm_self]; exact hδ.le)
      (by intro z hz k hk; exact (hn k hk z (interior_subset hz)).le)
      y hy j hj
    rw [metricDerivNorm_symm] at hbound
    exact hbound.trans_lt (by linarith)
  have herr : ∀ᶠ n in atTop, ∀ j ≤ p, ∀ y ∈ interior K',
      metricDerivNorm j (gSeq n) gInf (gSeq n) y < α := by
    filter_upwards [hsource] with n hn
    intro j hj y hy
    exact hn y hy j hj
  filter_upwards [hequiv, hjets, himage, hQmax, herr] with n he hjetn hi hq hn
  let gTerm := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gInf.restrictOpen (V n)) (Φ n)
  have hnorm : ∀ j ≤ p, ∀ x ∈ T,
      metricDerivNorm j (gSource n) gTerm (gSource n) x < α := by
    intro j hj x hx
    let : SigmaCompactSpace (V n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen ThreeModel (V n).isOpen)
    rw [hgSource n, metricDerivNorm_pullbackCross, DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    exact hn j hj (Φ n x).1 (hi x hx)
  apply lt_of_le_of_lt
    (Convergence.Time.metricDerivNormSupOn_le_of_forall T p _ _ gRef (ε / 2) (half_pos hε).le ?_)
    (by linarith)
  intro j hj x hx
  rw [metricDerivNorm_scaleMetric_both_left]
  have hsum : (∑ k ∈ Finset.range (p + 1),
      metricDerivNorm k (gSource n) gTerm (gSource n) x) ≤ ((p : ℝ) + 1) * α := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (p + 1), α := Finset.sum_le_sum fun k hk =>
        (hnorm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) x hx).le
      _ = _ := by simp
  have hbound := hcompare (U n) (hU n) (gSource n) gRef he
    (fun y hy k hk1 hkp => hjetn y hy k hk1 hkp) (gSource n) gTerm j hj x (hTU n hx)
  calc
    Q n * metricDerivNorm j (gSource n) gTerm gRef x ≤
        Q n * (D * (((p : ℝ) + 1) * α)) :=
      mul_le_mul_of_nonneg_left
        (hbound.trans (mul_le_mul_of_nonneg_left hsum hD)) (hQ n).le
    _ ≤ Qmax * (D * (((p : ℝ) + 1) * α)) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ ε / 2 := hsmall

omit [I.Boundaryless] [VectorBundle ℝ E (TangentSpace I : X → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I] in
theorem eventually_metricDerivNorm_pullbackCross_of_uniform_jets
    {K' : Set N} (p : ℕ)
    (gSeq : ℕ → SmoothRiemannianMetric ThreeModel N) (gInf : SmoothRiemannianMetric ThreeModel N)
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j ≤ p, ∀ y ∈ K',
      metricDerivNorm j (gSeq n) gInf gInf y < δ)
    (V : ℕ → TopologicalSpace.Opens N)
    (Φ : ∀ n, X ≃ₘ⟮I, ThreeModel⟯ V n)
    (T : Set X) (hT : IsCompact T) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ interior K')
    (gSource : ℕ → SmoothRiemannianMetric I X)
    (hgSource : ∀ n, gSource n = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      ((gSeq n).restrictOpen (V n)) (Φ n))
    (gRef : SmoothRiemannianMetric I X)
    {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B)
    {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) {Qmax : ℝ}
    (hQmax : ∀ᶠ n in atTop, Q n ≤ Qmax)
    (hequiv : ∀ᶠ n in atTop, ∀ x ∈ U n, ∀ v : TangentSpace I x,
      C⁻¹ * (gSource n).inner x v v ≤ gRef.inner x v v ∧
        gRef.inner x v v ≤ C * (gSource n).inner x v v)
    (hjets : ∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (normSq0S gRef x (2 + j)
        (iterCov (gSource n) 2 (Connection.MetricCompatibility.Tensor.metricTensorField gRef) j x)) ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j ≤ p, ∀ x ∈ T,
      metricDerivNorm j
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q n) (hQ n)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gInf.restrictOpen (V n)) (Φ n))) gRef x < ε := by
  intro ε hε
  have h := eventually_metricDerivNormSupOn_pullbackCross_of_uniform_jets
    p gSeq gInf hconv V Φ T U hU hTU himage
    gSource hgSource gRef hC hB hQ hQmax hequiv hjets ε hε
  filter_upwards [h] with n hn j hj x hx
  exact (derivNorm_le_sup hT hj _ _ _ hx).trans_lt hn


omit [SigmaCompactSpace N] in
theorem eventually_metricDerivNorm_self_of_tendsto
    {g : ℝ → SmoothRiemannianMetric ThreeModel N} {gInf : SmoothRiemannianMetric ThreeModel N}
    {s : ℝ} (p : ℕ)
    (hconv : ∀ K : Set N, IsCompact K → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in 𝓝[<] s, ∀ j ≤ p, ∀ x ∈ K,
        metricDerivNorm j (g t) gInf gInf x < δ)
    {K : Set N} (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] s, ∀ j ≤ p, ∀ x ∈ K,
      metricDerivNorm j (g t) gInf (g t) x < ε := by
  intro ε hε
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨δ, hδ, hδ1, hδdim, hδbound⟩ :=
    Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p (half_pos hε)
  filter_upwards [hconv K' hK' δ hδ] with t ht
  intro j hj x hx
  have hbound := Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le (I := ThreeModel)
    (u := interior K') isOpen_interior gInf (g t) gInf p hδ.le hδ1.le
    hδdim hδbound
    (by intro z _ k _; rw [DerivativeNorm.metricDerivNorm_self]; exact hδ.le)
    (by intro z hz k hk; exact (ht k hk z (interior_subset hz)).le)
    x (hKK' hx) j hj
  rw [metricDerivNorm_symm] at hbound
  exact hbound.trans_lt (by linarith)

end DifferentialGeometry.Geometry.Metric.Convergence.Naturality
