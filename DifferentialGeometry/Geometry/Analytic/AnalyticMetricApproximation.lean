module

public import DifferentialGeometry.Analysis.Analytic.AnalyticTensorApproximation
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Geometry.Analytic.AnalyticExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Analysis.Analytic

namespace DifferentialGeometry.Geometry.Analytic

section Symmetrize

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

def symmCLM : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (V →L[ℝ] V →L[ℝ] ℝ) +
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

variable {V}

theorem symmCLM_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    symmCLM V B v w = (B v w + B w v) / 2 := by
  have hB : symmCLM V B = (1 / 2 : ℝ) • (B + ContinuousLinearMap.flip B) := rfl
  rw [hB]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

theorem symmCLM_symm (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    symmCLM V B v w = symmCLM V B w v := by
  rw [symmCLM_apply, symmCLM_apply, add_comm]

theorem symmCLM_self (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    symmCLM V B v v = B v v := by
  rw [symmCLM_apply]
  ring

end Symmetrize

section Data

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]

def AnalyticExtensionData.symmetrize {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {P : Set M}
    (D : AnalyticExtensionData G P V) : AnalyticExtensionData G P V where
  atlas := D.atlas
  isAnalyticCompatibleAtlas := D.isAnalyticCompatibleAtlas
  embed := D.embed
  isAnalyticFunOn_embed := D.isAnalyticFunOn_embed
  ext := fun x => symmCLM V (D.ext x)
  contDiff_ext := (symmCLM V).contDiff.comp D.contDiff_ext
  metricCoeff_eq := by
    intro e he y hy ξ η
    have h1 := D.metricCoeff_eq e he y hy ξ η
    have h2 := D.metricCoeff_eq e he y hy η ξ
    have hsymm : metricCoeff G e η ξ y = metricCoeff G e ξ η y := by
      unfold metricCoeff
      exact G.symm _ _ _
    simp only [pullbackCoeff] at h1 h2 ⊢
    rw [symmCLM_apply]
    rw [hsymm] at h2
    linarith

theorem AnalyticExtensionData.symmetrize_ext {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {P : Set M} (D : AnalyticExtensionData G P V) (x : V) :
    D.symmetrize.ext x = symmCLM V (D.ext x) := rfl

end Data

section Bridge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mapCInfConvergenceOnCompacts_of_tendstoUniformlyOn {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Hn : ℕ → W → V →L[ℝ] V →L[ℝ] ℝ}
    {H : W → V →L[ℝ] V →L[ℝ] ℝ} {K : Set W} (hHn : ∀ n, ContDiff ℝ ∞ (Hn n))
    (hH : ContDiff ℝ ∞ H)
    (h : ∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (Hn n))
      (iteratedFDeriv ℝ k H) atTop K) :
    CheegerGromovCompactness.MapCInfConvergenceOnCompacts (interior K) Hn H := by
  intro C hC hCK p ε hε
  have hCK' : C ⊆ K := hCK.trans interior_subset
  have hev : ∀ r ∈ Finset.range (p + 1), ∀ᶠ n in atTop, ∀ x ∈ C,
      dist (iteratedFDeriv ℝ r H x) (iteratedFDeriv ℝ r (Hn n) x) < ε :=
    fun r _ => (Metric.tendstoUniformlyOn_iff.1 ((h r).mono hCK')) ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 ((Filter.eventually_all_finset _).2 hev)
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have := hk0 k hk r (Finset.mem_range.2 (Nat.lt_succ_of_le hr)) x hx
  unfold CheegerGromovCompactness.mapDerivNorm
  rw [show (fun y => Hn k y - H y) = Hn k - H from rfl,
    iteratedFDeriv_sub_apply ((hHn k).contDiffAt.of_le (by exact_mod_cast le_top))
      (hH.contDiffAt.of_le (by exact_mod_cast le_top)), ← dist_eq_norm, dist_comm]
  exact this.le

end Bridge

section Approx

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem exists_analytic_ext_approx {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {P : Set M}
    (D : AnalyticExtensionData G P V) {K : Set V} (hK : IsCompact K) :
    ∃ Hn : ℕ → V → V →L[ℝ] V →L[ℝ] ℝ, (∀ n, AnalyticOnNhd ℝ (Hn n) univ) ∧
      (∀ n, ∀ x ∈ P, AnalyticAt ℝ (Hn n) (D.embed x)) ∧ (∀ n, ContDiff ℝ ∞ (Hn n)) ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (Hn n))
        (iteratedFDeriv ℝ k D.symmetrize.ext) atTop K) ∧
      (∀ n x (v w : V), Hn n x v w = Hn n x w v) ∧
      ((∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < D.ext x v v) →
        ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < Hn n x v v) := by
  have hg : ContDiff ℝ ∞ D.symmetrize.ext := D.symmetrize.contDiff_ext
  obtain ⟨Hn, hA, hC, hS, hP⟩ := Analysis.DifferentialGeometry.Analysis.Analytic.exists_analytic_approx_bilinear isOpen_univ hK
    (subset_univ K) hg.contDiffOn
  refine ⟨Hn, hA, fun n x _ => hA n _ (mem_univ _), fun n => ?_, hC,
    hS (fun x _ v w => symmCLM_symm (D.ext x) v w), fun hpos => hP fun x hx v hv => ?_⟩
  · exact contDiffOn_univ.1 ((hA n).contDiffOn uniqueDiffOn_univ)
  · rw [D.symmetrize_ext, symmCLM_self]
    exact hpos x hx v hv

theorem isAnalyticMetricOn_of_approx {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {P : Set M}
    (D : AnalyticExtensionData G P V) (hP : IsOpen P) {K : Set V} (hK : IsCompact K) :
    ∃ Hn : ℕ → V → V →L[ℝ] V →L[ℝ] ℝ, ∀ n, ∀ G' : SmoothRiemannianMetric 𝓘(ℝ, E) M,
      (∀ e ∈ D.atlas, ∀ y ∈ e '' (P ∩ e.source), ∀ ξ η : E,
        metricCoeff G' e ξ η y = pullbackCoeff D.embed (Hn n) e ξ η y) →
      IsAnalyticMetricOn D.atlas P G' := by
  obtain ⟨Hn, -, hHn, -⟩ := exists_analytic_ext_approx D hK
  exact ⟨Hn, fun n G' hG' => D.isAnalyticMetricOn_of_coeff_eq hP (hHn n) hG'⟩

end Approx

end DifferentialGeometry.Geometry.Analytic
