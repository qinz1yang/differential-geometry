module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpFamilyChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.EventualBounds

public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

open Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {phi : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_bumpMetricConvergence_of_eventual_compact_bounds
    (Phi : Foundations.PointedCGHMaps (I := I) X P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
    {a b : ℝ} (hab : a ≤ b)
    (hind : ∀ i, ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        ∀ q ≤ p, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc i s)
            (gSeqExt Phi R bf hsrc i t) R x ≤ L * |s - t|)
    (hlip : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        ∀ q ≤ p, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc i s)
            (gSeqExt Phi R bf hsrc i t) R x ≤ L * |s - t|)
    (hcov : ∀ t ∈ Icc a b, ∀ q : ℕ, ∀ K : Set P.M, IsCompact K →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeqExt Phi R bf hsrc i t) R x ≤ C)
    (hlower : ∀ t ∈ Icc a b, ∃ c : ℝ, 0 < c ∧
      ∀ i, ∀ x : P.M, ∀ v : TangentSpace I x,
        c * R.inner x v v ≤ (gSeqExt Phi R bf hsrc i t).inner x v v) :
    ∃ tau : ℕ → ℕ, StrictMono tau ∧ ∃ g : ℝ → SmoothRiemannianMetric I P.M,
      BumpMetricConvergence Phi R bf hsrc tau g a b := by
  obtain ⟨tau, htau, g, hg⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.Window.exists_metric_subsequence_tendsto_uniformly_on_time_interval_of_eventual_bounds
      hab R (gSeqExt Phi R bf hsrc) hind hlip hcov hlower
  refine ⟨tau, htau, g, hg, ?_⟩
  intro K hK p epsilon hepsilon
  obtain ⟨N, hN⟩ := hg K hK p epsilon hepsilon
  exact ⟨N, fun k hk t ht q hq x hx =>
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK hq (gSeqExt Phi R bf hsrc (tau k) t) (g t) R hx).trans_lt
      (hN k hk t ht)⟩

theorem exists_halfLineMetricConvergenceData_of_eventual_compact_bounds
    (Phi : Foundations.PointedCGHMaps (I := I) X P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
    (hind : ∀ n i : ℕ, ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
        ∀ q ≤ p, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc i s)
            (gSeqExt Phi R bf hsrc i t) R x ≤ L * |s - t|)
    (hlip : ∀ n : ℕ, ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
        ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
          ∀ q ≤ p, ∀ x ∈ K,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc i s)
              (gSeqExt Phi R bf hsrc i t) R x ≤ L * |s - t|)
    (hcov : ∀ n : ℕ, ∀ t ∈ Icc (-(n : ℝ)) 0, ∀ q : ℕ,
      ∀ K : Set P.M, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeqExt Phi R bf hsrc i t) R x ≤ C)
    (hlower : ∀ n : ℕ, ∀ t ∈ Icc (-(n : ℝ)) 0, ∃ c : ℝ, 0 < c ∧
      ∀ i, ∀ x : P.M, ∀ v : TangentSpace I x,
        c * R.inner x v v ≤ (gSeqExt Phi R bf hsrc i t).inner x v v) :
    Nonempty (HalfLineMetricConvergenceData Phi R bf hsrc) := by
  apply nonempty_halfLineMetricConvergenceData (Φ := Phi)
  intro n rho hrho
  obtain ⟨tau, htau, g, hg⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.Window.exists_metric_subsequence_tendsto_uniformly_on_time_interval_of_eventual_bounds
      (neg_nonpos.mpr (Nat.cast_nonneg n) : -(n : ℝ) ≤ 0) R (fun i => gSeqExt Phi R bf hsrc (rho i))
      (fun i => hind n (rho i))
      (fun K hK p => by
        obtain ⟨L, hL, hb⟩ := hlip n K hK p
        exact ⟨L, hL, hrho.tendsto_atTop.eventually hb⟩)
      (fun t ht q K hK => by
        obtain ⟨C, hb⟩ := hcov n t ht q K hK
        exact ⟨C, hrho.tendsto_atTop.eventually hb⟩)
      (fun t ht => by
        obtain ⟨c, hc, hb⟩ := hlower n t ht
        exact ⟨c, hc, fun i => hb (rho i)⟩)
  refine ⟨tau, htau, g, hg, ?_⟩
  intro K hK p epsilon hepsilon
  obtain ⟨N, hN⟩ := hg K hK p epsilon hepsilon
  exact ⟨N, fun k hk t ht q hq x hx =>
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK hq (gSeqExt Phi R bf hsrc (rho (tau k)) t) (g t) R hx).trans_lt
      (hN k hk t ht)⟩

theorem exists_halfLineMetricConvergenceData_of_window_cutoff_bounds
    (Phi : Foundations.PointedCGHMaps (I := I) X P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
    (bfWin : ∀ _n : ℕ, ∀ rho : ℕ → ℕ, ∀ hrho : StrictMono rho,
      BumpFamily (Phi.compSubseq rho hrho))
    (hind : ∀ n : ℕ, ∀ rho : ℕ → ℕ, ∀ hrho : StrictMono rho,
      let G := gSeqExt (Phi.compSubseq rho hrho) R (bfWin n rho hrho)
        (SourceIsSigmaCompact.compSubseq Phi hsrc rho hrho)
      ∀ i, ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
        ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
          ∀ q ≤ p, ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) R x ≤ L * |s - t|)
    (hlip : ∀ n : ℕ, ∀ rho : ℕ → ℕ, ∀ hrho : StrictMono rho,
      let G := gSeqExt (Phi.compSubseq rho hrho) R (bfWin n rho hrho)
        (SourceIsSigmaCompact.compSubseq Phi hsrc rho hrho)
      ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
        ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
          ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
            ∀ q ≤ p, ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) R x ≤ L * |s - t|)
    (hcov : ∀ n : ℕ, ∀ rho : ℕ → ℕ, ∀ hrho : StrictMono rho,
      let G := gSeqExt (Phi.compSubseq rho hrho) R (bfWin n rho hrho)
        (SourceIsSigmaCompact.compSubseq Phi hsrc rho hrho)
      ∀ t ∈ Icc (-(n : ℝ)) 0, ∀ q : ℕ, ∀ K : Set P.M, IsCompact K →
        ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (G i t) R x ≤ C)
    (hlower : ∀ n : ℕ, ∀ rho : ℕ → ℕ, ∀ hrho : StrictMono rho,
      let G := gSeqExt (Phi.compSubseq rho hrho) R (bfWin n rho hrho)
        (SourceIsSigmaCompact.compSubseq Phi hsrc rho hrho)
      ∀ t ∈ Icc (-(n : ℝ)) 0, ∃ c : ℝ, 0 < c ∧
        ∀ i, ∀ x : P.M, ∀ v : TangentSpace I x, c * R.inner x v v ≤ (G i t).inner x v v) :
    Nonempty (HalfLineMetricConvergenceData Phi R bf hsrc) := by
  apply nonempty_halfLineMetricConvergenceData (Φ := Phi)
  intro n rho hrho
  obtain ⟨tau, htau, g, hg⟩ := exists_bumpMetricConvergence_of_eventual_compact_bounds
    (Phi.compSubseq rho hrho) R (bfWin n rho hrho)
    (SourceIsSigmaCompact.compSubseq Phi hsrc rho hrho)
    (neg_nonpos.mpr (Nat.cast_nonneg n))
    (hind n rho hrho) (hlip n rho hrho) (hcov n rho hrho) (hlower n rho hrho)
  exact ⟨tau, htau, g, BumpMetricConvergence.of_compSubseq (Φ := Phi) rho hrho
    (BumpMetricConvergence.change_bump_family
      (BumpFamily.compSubseq Phi bf rho hrho) htau hg)⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

end

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

open Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {phi : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_halfLineMetricConvergenceData_of_eventual_pointwise_lower
    (Phi : Foundations.PointedCGHMaps (I := I) X P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
    (hind : ∀ n i : ℕ, ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
        ∀ q ≤ p, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc i s)
            (gSeqExt Phi R bf hsrc i t) R x ≤ L * |s - t|)
    (hlip : ∀ n : ℕ, ∀ K : Set P.M, IsCompact K → ∀ p : ℕ,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
        ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
          ∀ q ≤ p, ∀ x ∈ K,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc i s)
              (gSeqExt Phi R bf hsrc i t) R x ≤ L * |s - t|)
    (hcov : ∀ n : ℕ, ∀ t ∈ Icc (-(n : ℝ)) 0, ∀ q : ℕ,
      ∀ K : Set P.M, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeqExt Phi R bf hsrc i t) R x ≤ C)
    (hlower : ∀ n : ℕ, ∀ t ∈ Icc (-(n : ℝ)) 0, ∀ x : P.M, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, ∀ v : TangentSpace I x,
        c * R.inner x v v ≤ (gSeqExt Phi R bf hsrc i t).inner x v v) :
    Nonempty (HalfLineMetricConvergenceData Phi R bf hsrc) := by
  apply nonempty_halfLineMetricConvergenceData (Φ := Phi)
  intro n rho hrho
  obtain ⟨tau, htau, g, hg⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.Window.exists_metric_subsequence_tendsto_uniformly_on_time_interval_of_eventual_pointwise_lower
      (neg_nonpos.mpr (Nat.cast_nonneg n) : -(n : ℝ) ≤ 0) R
      (fun i => gSeqExt Phi R bf hsrc (rho i))
      (fun i => hind n (rho i))
      (fun K hK p => by
        obtain ⟨L, hL, hb⟩ := hlip n K hK p
        exact ⟨L, hL, hrho.tendsto_atTop.eventually hb⟩)
      (fun t ht q K hK => by
        obtain ⟨C, hb⟩ := hcov n t ht q K hK
        exact ⟨C, hrho.tendsto_atTop.eventually hb⟩)
      (fun t ht x => by
        obtain ⟨c, hc, hb⟩ := hlower n t ht x
        exact ⟨c, hc, hrho.tendsto_atTop.eventually hb⟩)
  refine ⟨tau, htau, g, hg, ?_⟩
  intro K hK p epsilon hepsilon
  obtain ⟨N, hN⟩ := hg K hK p epsilon hepsilon
  exact ⟨N, fun k hk t ht q hq x hx =>
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK hq (gSeqExt Phi R bf hsrc (rho (tau k)) t) (g t) R hx).trans_lt
      (hN k hk t ht)⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

end
