module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.ChartGramRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
public import DifferentialGeometry.Geometry.Metric.DirectLimit.Curvature
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Curvature

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric

open Filter Set TopologicalSpace
open Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
  [∀ j, IsManifold I ∞ (M j)]

section ScalarCompatibility

variable {M0 : Type*} [TopologicalSpace M0] [ChartedSpace H M0]
  [T2Space M0] [IsManifold I ∞ M0] [SigmaCompactSpace M0]

theorem _root_.DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn.tendstoUniformlyOn_metricScalarAt
    {gSeq : ℕ → SmoothRiemannianMetric I M0} {gInf gRef : SmoothRiemannianMetric I M0}
    {K : Set M0} (hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2 gSeq gInf gRef) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => metricScalarAt (I := I) (gSeq n) x)
      (fun x => metricScalarAt (I := I) gInf x) atTop K := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hzero : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 0 gSeq gInf gRef := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hconv (ε / 2) (by positivity)
    refine ⟨n₀, fun n hn => ?_⟩
    apply lt_of_le_of_lt (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall K 0 (gSeq n) gInf gRef
      (ε / 2) (by positivity) ?_) (by linarith)
    intro a ha x hx
    exact (derivNorm_le_sup hK (by omega : a ≤ 2) (gSeq n) gInf gRef hx).trans
      (hn₀ n hn).le
  obtain ⟨c, hc, hcBound⟩ := metric_lower_on hK gInf gRef
  have hquad := hzero.eventually_quadratic_bounds hK (show 0 < (1 / 2 : ℝ) by norm_num)
  have hlower : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v : TangentSpace I x,
      (c / 2) * gRef.inner x v v ≤ (gSeq n).inner x v v := by
    filter_upwards [hquad] with n hn
    intro x hx v
    have hb := hcBound x hx v
    have hq := (hn x hx v).1
    nlinarith
  obtain ⟨B₀, hB₀⟩ := metricCovDerivNorm_bddOn hK 0 gInf gRef
  obtain ⟨B₁, hB₁⟩ := metricCovDerivNorm_bddOn hK 1 gInf gRef
  obtain ⟨B₂, hB₂⟩ := metricCovDerivNorm_bddOn hK 2 gInf gRef
  let B := max 0 (max B₀ (max B₁ B₂)) + 1
  have hBbase : max B₀ (max B₁ B₂) ≤ B - 1 := by
    dsimp only [B]
    rw [add_sub_cancel_right]
    exact le_max_right _ _
  have hBlim : ∀ x ∈ K, ∀ a : ℕ, a ≤ 2 → Bounds.metricCovDerivNorm a gInf gRef x ≤ B - 1 := by
    intro x hx a ha
    have h0 : B₀ ≤ B - 1 := (le_max_left B₀ (max B₁ B₂)).trans hBbase
    have h1 : B₁ ≤ B - 1 :=
      (le_max_left B₁ B₂).trans ((le_max_right B₀ (max B₁ B₂)).trans hBbase)
    have h2 : B₂ ≤ B - 1 :=
      (le_max_right B₁ B₂).trans ((le_max_right B₀ (max B₁ B₂)).trans hBbase)
    interval_cases a
    · exact (hB₀ x hx).trans h0
    · exact (hB₁ x hx).trans h1
    · exact (hB₂ x hx).trans h2
  obtain ⟨n₀, hn₀⟩ := hconv 1 zero_lt_one
  have hBseq : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a : ℕ, a ≤ 2 →
      Bounds.metricCovDerivNorm a (gSeq n) gRef x ≤ B := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    intro x hx a ha
    have hb := covNorm_le_add a (gSeq n) gInf gRef x
    have hd := (derivNorm_le_sup hK ha (gSeq n) gInf gRef hx).trans_lt (hn₀ n hn)
    linarith [hBlim x hx a ha]
  obtain ⟨C, hC, hbound⟩ := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.exists_abs_metricScalarAt_sub_le gRef hK (c / 2) B (by positivity)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / (3 * C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n₁, hn₁⟩ := hconv δ hδ
  filter_upwards [hlower, hBseq, eventually_ge_atTop n₁] with n hnlow hnB hn
  intro x hx
  have hsmall : ∑ q ∈ Finset.range 3, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeq n) gInf gRef x ≤ 3 * δ := by
    calc
      _ ≤ ∑ _q ∈ Finset.range 3, δ := Finset.sum_le_sum fun q hq =>
        ((derivNorm_le_sup hK (by have := Finset.mem_range.mp hq; omega : q ≤ 2) (gSeq n) gInf gRef hx).trans_lt
          (hn₁ n hn)).le
      _ = _ := by simp
  have hresult := hbound (gSeq n) gInf hnlow (fun y hy v => by
      have hnn := metric_inner_self_nonneg gRef y v
      have hb := hcBound y hy v
      nlinarith) hnB (fun y hy a ha => (hBlim y hy a ha).trans (by linarith)) x hx
  have hδC : C * (3 * δ) < ε := by
    have hid : δ * (3 * C + 1) = ε := by dsimp [δ]; field_simp
    nlinarith
  rw [Real.dist_eq, abs_sub_comm]
  exact hresult.trans_lt ((mul_le_mul_of_nonneg_left hsmall hC.le).trans_lt hδC)

theorem _root_.DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn.tendsto_metricScalarAt_sub_of_eventually_mem
    {gSeq : ℕ → SmoothRiemannianMetric I M0} {gInf gRef : SmoothRiemannianMetric I M0}
    {K : Set M0} (hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2 gSeq gInf gRef) (hK : IsCompact K)
    {x : ℕ → M0} (hx : ∀ᶠ n in atTop, x n ∈ K) :
    Tendsto (fun n => metricScalarAt (I := I) (gSeq n) (x n) - metricScalarAt (I := I) gInf (x n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp (hconv.tendstoUniformlyOn_metricScalarAt hK) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hx)
  refine ⟨N, fun n hn => ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using (hN n hn).1 (x n) (hN n hn).2

end ScalarCompatibility

theorem tendstoUniformlyOn_metricScalarAt_of_chain_pullback_convergence
    (U : ∀ j, Opens (M j)) [∀ j, Nonempty (U j)] [∀ j, SigmaCompactSpace (U j)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) ∞)
    (hUstep : ∀ j, (U j : Set (M j)) ⊆ (Ψ j).source)
    (hmap : ∀ j, (Ψ j : M j → M (j + 1)) '' (U j : Set (M j)) ⊆
      (U (j + 1) : Set (M (j + 1))))
    (hU : ∀ j l, (U j : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp Ψ j l).source)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf gRef : ∀ j, SmoothRiemannianMetric I (U j))
    (hg : (SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).MetricCocycle gInf)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : ∀ j, ∀ K : Set (U j), IsCompact K → DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2
      (fun k => BallSystem.chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) (gInf j) (gRef j)) :
    let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
    let Φ : ∀ k, PartialDiffeomorph I I S.toSeqSystem.Lim (M (φ k)) ∞ :=
      fun k => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
    ∀ K : Set S.toSeqSystem.Lim, IsCompact K →
      TendstoUniformlyOn (fun k z => metricScalarAt (I := I) (g (φ k)) (Φ k z))
        (fun z => metricScalarAt (I := I) (S.limitMetric gInf hg) z) atTop K := by
  let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
  let Φ : ∀ m, PartialDiffeomorph I I S.toSeqSystem.Lim (M m) ∞ :=
    fun m => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo m) rfl
  dsimp only
  intro K hK
  obtain ⟨j, Kj, hKj, rfl⟩ := S.toSeqSystem.exists_compact_stage_representation hK
  have hstage := (hconv j Kj hKj).tendstoUniformlyOn_metricScalarAt hKj
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hstage ε hε, eventually_ge_atTop j] with k hk hkj
  rintro z ⟨a, ha, rfl⟩
  have hj : j ≤ φ k := hkj.trans (hφ.id_le k)
  have hscalar : metricScalarAt (I := I)
      (BallSystem.chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) a =
        metricScalarAt (I := I) (g (φ k)) (Φ (φ k) (S.toSeqSystem.incl j a)) := by
    have hgeneral (l : ℕ) : metricScalarAt (I := I)
        (BallSystem.chainPullbackSeq Ψ g (U j) (hU j) l) a =
          metricScalarAt (I := I) (g (j + l)) (Φ (j + l) (S.toSeqSystem.incl j a)) := by
      rw [BallSystem.chainPullbackSeq, DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.metricScalarAt_pullbackMetricOn]
      have hpoint : Φ (j + l) (S.toSeqSystem.incl j a) = DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp Ψ j l (a : M j) :=
        SmoothSeqSystem.ofPartialDiffeomorphs_invIncl_incl U Ψ hUstep hmap j l a
      rw [hpoint]
    generalize φ k = m at hj ⊢
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [Nat.add_sub_cancel_left] using hgeneral l
  change dist (metricScalarAt (I := I) (S.limitMetric gInf hg) (S.toSeqSystem.incl j a))
    (metricScalarAt (I := I) (g (φ k)) (Φ (φ k) (S.toSeqSystem.incl j a))) < ε
  rw [S.metricScalarAt_limitMetric_incl gInf hg j a, ← hscalar]
  exact hk a ha

theorem tendsto_metricScalarAt_inverse_sub_of_chain_pullback_convergence
    (U : ∀ j, Opens (M j)) [∀ j, Nonempty (U j)] [∀ j, SigmaCompactSpace (U j)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) ∞)
    (hUstep : ∀ j, (U j : Set (M j)) ⊆ (Ψ j).source)
    (hmap : ∀ j, (Ψ j : M j → M (j + 1)) '' (U j : Set (M j)) ⊆
      (U (j + 1) : Set (M (j + 1))))
    (hU : ∀ j l, (U j : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp Ψ j l).source)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf gRef : ∀ j, SmoothRiemannianMetric I (U j))
    (hg : (SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).MetricCocycle gInf)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : ∀ j, ∀ K : Set (U j), IsCompact K → DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2
      (fun k => BallSystem.chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) (gInf j) (gRef j))
    (y : ∀ k, M (φ k)) :
    let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
    let Φ : ∀ k, PartialDiffeomorph I I S.toSeqSystem.Lim (M (φ k)) ∞ :=
      fun k => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
    (∃ K : Set S.toSeqSystem.Lim, IsCompact K ∧ ∀ᶠ k in atTop,
      (Φ k).symm (y k) ∈ K ∧ Φ k ((Φ k).symm (y k)) = y k) →
    Tendsto (fun k => metricScalarAt (I := I) (g (φ k)) (y k) -
      metricScalarAt (I := I) (S.limitMetric gInf hg) ((Φ k).symm (y k))) atTop (𝓝 0) := by
  let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
  let Φ : ∀ k, PartialDiffeomorph I I S.toSeqSystem.Lim (M (φ k)) ∞ :=
    fun k => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
  dsimp only
  rintro ⟨K, hK, htrap⟩
  have hu := tendstoUniformlyOn_metricScalarAt_of_chain_pullback_convergence
    U Ψ hUstep hmap hU g gInf gRef hg φ hφ hconv K hK
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hu ε hε).and htrap)
  refine ⟨N, fun k hk => ?_⟩
  have hb := (hN k hk).1 ((Φ k).symm (y k)) (hN k hk).2.1
  have hforward : Φ k ((Φ k).symm (y k)) = y k := (hN k hk).2.2
  change dist (metricScalarAt (I := I) (S.limitMetric gInf hg) ((Φ k).symm (y k)))
    (metricScalarAt (I := I) (g (φ k)) (Φ k ((Φ k).symm (y k)))) < ε at hb
  rw [hforward] at hb
  simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using hb

theorem tendstoUniformlyOn_metricScalarAt_of_uniform_bounds
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M] [SigmaCompactSpace M]
    (R : SmoothRiemannianMetric I M)
    {gSeq : ℕ → ℝ → SmoothRiemannianMetric I M}
    {gInf : ℝ → SmoothRiemannianMetric I M}
    {β ψ : ℝ} {K : Set M} (hK : IsCompact K)
    (lam B : ℝ) (hlam : 0 < lam)
    (hlowSeq : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc β ψ →
      ∀ x ∈ K, ∀ v : TangentSpace I x,
        lam * R.inner x v v ≤ (gSeq k t).inner x v v)
    (hlowInf : ∀ (t : ℝ), t ∈ Set.Icc β ψ →
      ∀ x ∈ K, ∀ v : TangentSpace I x,
        lam * R.inner x v v ≤ (gInf t).inner x v v)
    (hbddSeq : ∀ᶠ k in Filter.atTop, ∀ t : ℝ, t ∈ Set.Icc β ψ →
      ∀ x ∈ K, ∀ a : ℕ, a ≤ 2 →
        Bounds.metricCovDerivNorm (I := I) a (gSeq k t) R x ≤ B)
    (hbddInf : ∀ t : ℝ, t ∈ Set.Icc β ψ →
      ∀ x ∈ K, ∀ a : ℕ, a ≤ 2 →
        Bounds.metricCovDerivNorm (I := I) a (gInf t) R x ≤ B)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ t : ℝ, t ∈ Set.Icc β ψ →
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K 2 (gSeq k t) (gInf t) R < ε) :
    TendstoUniformlyOn
      (fun k (q : ℝ × M) => metricScalarAt (I := I) (gSeq k q.1) q.2)
      (fun q : ℝ × M => metricScalarAt (I := I) (gInf q.1) q.2)
      Filter.atTop (Set.Icc β ψ ×ˢ K) := by
  classical
  obtain ⟨C, hC, hbound⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.Curvature.exists_abs_metricScalarAt_sub_le (I := I) R hK lam B hlam
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := ε / (3 * C + 1)
  have hden : 0 < 3 * C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hconv δ hδ, hbddSeq] with k hk hB
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hsum :
      (∑ a ∈ Finset.range 3, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeq k t) (gInf t) R x) ≤
        3 * δ := by
    calc
      (∑ a ∈ Finset.range 3, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeq k t) (gInf t) R x)
          ≤ ∑ _a ∈ Finset.range 3, δ :=
            Finset.sum_le_sum fun a ha =>
              ((derivNorm_le_sup (I := I) hK
                (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
                (gSeq k t) (gInf t) R hx).trans_lt (hk t ht)).le
      _ = 3 * δ := by norm_num
  have hlocal := hbound (gSeq k t) (gInf t)
    (fun y hy v => hlowSeq k t ht y hy v)
    (fun y hy v => hlowInf t ht y hy v)
    (fun y hy a ha => hB t ht y hy a ha)
    (fun y hy a ha => hbddInf t ht y hy a ha) x hx
  have hδEq : δ * (3 * C + 1) = ε := by
    dsimp only [δ]
    exact div_mul_cancel₀ ε (ne_of_gt hden)
  have hδC : C * (3 * δ) < ε := by
    have hδ0 : 0 < δ := hδ
    nlinarith [hδ0, hC, hδEq]
  have hmetric :
      |metricScalarAt (I := I) (gSeq k t) x - metricScalarAt (I := I) (gInf t) x| < ε :=
    hlocal.trans_lt ((mul_le_mul_of_nonneg_left hsum hC.le).trans_lt hδC)
  change dist (metricScalarAt (I := I) (gInf t) x)
    (metricScalarAt (I := I) (gSeq k t) x) < ε
  simpa only [Real.dist_eq, abs_sub_comm] using hmetric

section MetricTensorContinuity

variable [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem metricTensorContLim
    [LocallyCompactSpace M]
    (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
    (gInf : ℝ → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (β ψ : ℝ)
    (hconv : ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∀ t ∈ Set.Icc β ψ, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0 (gSeq k t) (gInf t) gRef x < ε)
    (hkcont : ∀ (k : ℕ) (x₀ : M) (i j : Fin (Module.finrank Real E)), ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gSeq k p.1) x₀ p.2 i j)
      (Set.Icc β ψ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet
      (I := I) (M := M) 2 (Set.Icc β ψ)
      (fun t x => Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (gInf t) x) := by
  apply DifferentialGeometry.Geometry.Metric.Family.metricTensorCont_of_chartGram (I := I) (K := Set.Icc β ψ) gInf
  intro x₀ i j
  have hlim := DifferentialGeometry.Geometry.Metric.Convergence.Compactness.chartGramLim_contOn (I := I) gSeq gInf gRef β ψ hconv x₀ i j
    (fun k => hkcont k x₀ i j)
  have hincl : ContinuousOn
      (fun q : {t : ℝ // t ∈ Set.Icc β ψ} × M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ Set.Icc β ψ} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  have h := hlim.comp hincl (fun q hq => ⟨q.1.2, hq⟩)
  exact h

end MetricTensorContinuity

section LocalFlowLimitBaseScalar

universe u

open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)

attribute [local instance] CheegerGromov.Pointed.PointedRiemannianManifold.topology CheegerGromov.Pointed.PointedRiemannianManifold.charted
  CheegerGromov.Pointed.PointedRiemannianManifold.smooth CheegerGromov.Pointed.PointedRiemannianManifold.t2
  CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen ThreeModel U.isOpen)

theorem metricScalarAt_basepoint_eq_of_local_flow_limit_on_window
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} ThreeModel}
    {P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} ThreeModel}
    {f : ℕ → ℕ} (hf : StrictMono f) (F : CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X P f)
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric ThreeModel (W k n)}
    {V : ℕ → Opens P.M} {N : ℕ → ℕ}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph ThreeModel ThreeModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {c : ℕ → ℝ} (hc0 : 0 ≤ c 0) {G : ℝ → SmoothRiemannianMetric ThreeModel P.M}
    (hG0 : G 0 = P.metric) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hW0 : ∀ᶠ n in atTop, ∀ z : W 0 n,
      metricScalarAt (h 0 n 0) z = metricScalarAt (X.obj n).metric z)
    {a : ℝ} (hbase : ∀ n, metricScalarAt (X.obj n).metric (X.obj n).basepoint = a) :
    metricScalarAt P.metric P.basepoint = a := by
  have hmem : P.basepoint ∈ (V 0 : Set P.M) := by
    rw [hV 0]
    change riemannianEDistOf P.metric P.basepoint P.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  let x₀ : V 0 := ⟨P.basepoint, hmem⟩
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N 0)))
  have hN0 : ∀ i, N 0 ≤ ψ (i + i0) := fun i => hi0 (i + i0) (Nat.le_add_left _ _)
  let g : ℕ → SmoothRiemannianMetric ThreeModel (V 0) := fun i =>
    localPullMetric (h 0 (f (ψ (i + i0))) 0) (φ 0 (ψ (i + i0)) (hN0 i))
      (hφ 0 (ψ (i + i0)) (hN0 i))
  have hconv' : ∀ K : Set (V 0), IsCompact K → ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K 2 (g i) ((G 0).restrictOpen (V 0))
        (P.metric.restrictOpen (V 0)) < e := by
    intro K hK e he
    obtain ⟨j₀, hj₀⟩ := hconv 0 K hK 2 e he
    filter_upwards [eventually_ge_atTop j₀] with i hi
    obtain ⟨hi', hbound⟩ := hj₀ (i + i0) (by omega)
    exact hbound 0 ⟨neg_nonpos.mpr hc0, le_rfl⟩
  let _ : LocallyCompactSpace (V 0) := Manifold.locallyCompact_of_finiteDimensional ThreeModel
  obtain ⟨Klim, hKlim, hKlimx⟩ := exists_compact_mem_nhds x₀
  have hcp : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn Klim 2 g ((G 0).restrictOpen (V 0))
      (P.metric.restrictOpen (V 0)) := fun e he =>
    eventually_atTop.mp (hconv' Klim hKlim e he)
  have hlim := (hcp.tendstoUniformlyOn_metricScalarAt hKlim).tendsto_comp
    (metricScalar_smooth ((G 0).restrictOpen (V 0))).continuous.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, tendsto_const_nhds.eventually_mem hKlimx⟩)
  have hG0' : metricScalarAt ((G 0).restrictOpen (V 0)) x₀ =
      metricScalarAt P.metric P.basepoint := by
    rw [RicciRestriction.metricScalarAt_restrictOpen, hG0]
  rw [hG0'] at hlim
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, metricScalarAt (g i) x₀ = a := by
    filter_upwards [(hfψ.comp (tendsto_add_atTop_nat i0)).eventually hW0] with i hW
    have hW' : ∀ z : W 0 (f (ψ (i + i0))), metricScalarAt (h 0 (f (ψ (i + i0))) 0) z =
        metricScalarAt (X.obj (f (ψ (i + i0)))).metric z := hW
    have hb : F.map (ψ (i + i0)) (x₀ : P.M) = (X.obj (f (ψ (i + i0)))).basepoint :=
      F.basepoint_map (ψ (i + i0))
    change metricScalarAt (localPullMetric (h 0 (f (ψ (i + i0))) 0) (φ 0 (ψ (i + i0)) (hN0 i))
      (hφ 0 (ψ (i + i0)) (hN0 i))) x₀ = a
    rw [metricScalarAt_localPull, hW', hφF, hb]
    exact hbase _
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

theorem metricScalarAt_basepoint_eq_of_local_flow_limit
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} ThreeModel}
    {P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} ThreeModel}
    {f : ℕ → ℕ} (hf : StrictMono f) (F : CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X P f)
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric ThreeModel (W k n)}
    {V : ℕ → Opens P.M} {N : ℕ → ℕ}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph ThreeModel ThreeModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric ThreeModel P.M} (hG0 : G 0 = P.metric)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
        ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hW0 : ∀ k, ∀ᶠ n in atTop, ∀ z : W k n,
      metricScalarAt (h k n 0) z = metricScalarAt (X.obj n).metric z)
    {c : ℝ} (hbase : ∀ n, metricScalarAt (X.obj n).metric (X.obj n).basepoint = c) :
    metricScalarAt P.metric P.basepoint = c :=
  metricScalarAt_basepoint_eq_of_local_flow_limit_on_window hf F hV hφF
    (c := fun k => ((k + 1 : ℕ) : ℝ)) (by norm_num) hG0 hψ hconv (hW0 0) hbase

end LocalFlowLimitBaseScalar


section BallScalarLimit

universe u

open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)

attribute [local instance] CheegerGromov.Pointed.PointedRiemannianManifold.topology CheegerGromov.Pointed.PointedRiemannianManifold.charted
  CheegerGromov.Pointed.PointedRiemannianManifold.smooth CheegerGromov.Pointed.PointedRiemannianManifold.t2
  CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_scalar_le_on_ball_of_limit_scalar_le
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} ThreeModel}
    {P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} ThreeModel} {f : ℕ → ℕ}
    (F : CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X P f) (Cd : CheegerGromov.Pointed.Convergence.MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : CheegerGromov.Pointed.MetricComplete P) {C' : ℝ} (hC' : ∀ w : P.M, metricScalarAt P.metric w ≤ C')
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (X.obj (f i)).metric (X.obj (f i)).basepoint A,
      metricScalarAt (X.obj (f i)).metric x ≤ C' + 1 := by
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := by
    intro i
    rw [hcan i]
    rfl
  have hcompl : RiemannianMetricComplete P.metric := ⟨CheegerGromov.Pointed.MetricComplete.complete P hPc⟩
  have hKc : IsCompact (riemannianClosedBallOf P.metric P.basepoint (2 * A)) :=
    hcompl.closedEBall_isCompact P.basepoint (2 * A)
  have hballI := F.eventually_ball_subset_image_closed_ball Cd href hPc P.basepoint (A := A)
    (R := 2 * A) (L := 3 / 2) (by norm_num) (by linarith)
  obtain ⟨k0, hk0⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_uniform_on_compact_of_canonical_domains Cd hcan _ hKc 1
      one_pos
  filter_upwards [hballI, eventually_ge_atTop k0] with i hi hik
  intro x hx
  have hx' : x ∈ riemannianBallOf (X.obj (f i)).metric (F.map i P.basepoint) A := by
    convert hx using 2
    exact F.basepoint_map i
  obtain ⟨w, hw, hwx⟩ := hi.2 hx'
  have hsc := (hk0 i hik).2 w hw
  rw [hwx] at hsc
  linarith [(abs_lt.mp hsc).2, hC' w]

end BallScalarLimit

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric
