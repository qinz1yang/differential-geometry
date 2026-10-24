import Mathlib
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.CheegerGromovCompactness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem terminalMetric_half_error_bound {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    0 < ε / (2 * (L + 1)) ∧ L * (ε / (2 * (L + 1))) < ε / 2 := by
  have hδ : 0 < ε / (2 * (L + 1)) := div_pos hε (by positivity)
  refine ⟨hδ, ?_⟩
  have he : 2 * (L + 1) * (ε / (2 * (L + 1))) = ε := by field_simp
  nlinarith only [he, hδ]

private theorem terminalMetric_time_distance {t u s δ : ℝ}
    (htlow : s - δ < t) (ht : t < s) (hulow : s - δ < u) (hu : u < s) :
    |t - u| < δ := by
  apply abs_lt.mpr
  constructor <;> linarith only [htlow, ht, hulow, hu]

private theorem terminalMetric_triangle_error {d u v b c ε : ℝ}
    (htriangle : d ≤ u + v) (htime : u ≤ b) (hprod : b ≤ c)
    (hsmall : c < ε / 2) (hclose : v < ε / 2) : d < ε := by
  apply lt_of_le_of_lt htriangle
  calc
    u + v < ε / 2 + ε / 2 :=
      add_lt_add (lt_of_le_of_lt (le_trans htime hprod) hsmall) hclose
    _ = ε := add_halves ε

omit [SigmaCompactSpace M] in
private theorem metric_sequence_inner_cauchy
    (g : ℝ → SmoothRiemannianMetric ThreeModel M) (gRef : SmoothRiemannianMetric ThreeModel M)
    {a s : ℝ} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (hlip : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ c ∈ Ico a s, ∃ L : ℝ,
      ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ x ∈ K,
        metricDerivNorm q (g t) (g u) gRef x ≤ L * |t - u|) :
    ∀ x : M, ∀ v w : TangentSpace ThreeModel x,
      CauchySeq (fun k => (g (τ k)).inner x v w) := by
  intro x v w
  obtain ⟨c, hc, L, hL⟩ := hlip 0 {x} isCompact_singleton
  have hτc : ∀ᶠ n in atTop, τ n ∈ Ico c s := hτ.eventually (Ico_mem_nhdsLT hc.2)
  let L' : ℝ := |L|
  have hL' : 0 ≤ L' := abs_nonneg L
  let C : ℝ := Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w)
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hτs : Tendsto (fun n : ℕ => τ n - s) atTop (𝓝 0) := by
    have hτlim : Tendsto τ atTop (𝓝 s) := (tendsto_nhdsWithin_iff.mp hτ).1
    simpa only [sub_self] using hτlim.sub_const s
  have habs : Tendsto (fun n : ℕ => |τ n - s|) atTop (𝓝 0) := by
    simpa using hτs.abs
  have hzero : Tendsto (fun n : ℕ => L' * |τ n - s| * C) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ => L' * |τ n - s| * C) atTop (𝓝 (L' * 0 * C)) :=
      ((tendsto_const_nhds.mul habs).mul tendsto_const_nhds)
    simpa only [mul_zero, zero_mul] using hprod
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero (ε / 2) (by linarith)
  obtain ⟨Nc, hNc⟩ := eventually_atTop.mp hτc
  refine ⟨max N Nc, fun m hm n hn => ?_⟩
  have hmN : N ≤ m := (le_max_left _ _).trans hm
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hmc : τ m ∈ Ico c s := hNc m ((le_max_right _ _).trans hm)
  have hnc : τ n ∈ Ico c s := hNc n ((le_max_right _ _).trans hn)
  have hm' : L' * |τ m - s| * C < ε / 2 := by
    have := hN m hmN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hn' : L' * |τ n - s| * C < ε / 2 := by
    have := hN n hnN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hderiv := hL (τ m) hmc (τ n) hnc x (mem_singleton x)
  have hbase := metricDifference_abs_le (g (τ m)) (g (τ n)) gRef x v w
  calc
    dist ((g (τ m)).inner x v w) ((g (τ n)).inner x v w) =
        |(g (τ m)).inner x v w - (g (τ n)).inner x v w| := Real.dist_eq _ _
    _ ≤ metricDerivNorm 0 (g (τ m)) (g (τ n)) gRef x *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := hbase
    _ ≤ (L' * |τ m - τ n|) *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
      have hLle : metricDerivNorm 0 (g (τ m)) (g (τ n)) gRef x ≤ L' * |τ m - τ n| := by
        refine hderiv.trans ?_
        exact mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLle (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    _ = L' * |τ m - τ n| * C := by ring
    _ ≤ L' * (|τ m - s| + |τ n - s|) * C := by
      have hdu : |τ m - τ n| ≤ |τ m - s| + |τ n - s| := by
        calc
          |τ m - τ n| = |(τ m - s) - (τ n - s)| := by ring_nf
          _ ≤ |τ m - s| + |τ n - s| := by
            simpa [abs_sub_comm s (τ n)] using abs_sub_le (τ m - s) 0 (τ n - s)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdu hL') hC
    _ = L' * |τ m - s| * C + L' * |τ n - s| * C := by ring
    _ < ε := by linarith

theorem exists_metric_limit_of_locally_bounded_of_time_lipschitz
    (g : ℝ → SmoothRiemannianMetric ThreeModel M) (gRef : SmoothRiemannianMetric ThreeModel M)
    {a s : ℝ} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : ℝ,
      ∀ n : ℕ, ∀ x ∈ K, metricCovDerivNorm q (g (τ n)) gRef x ≤ C)
    (hlow : ∀ x : M, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, ∀ v : TangentSpace ThreeModel x,
        c * gRef.inner x v v ≤ (g (τ n)).inner x v v)
    (hlip : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ c ∈ Ico a s, ∃ L : ℝ,
      ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ x ∈ K,
        metricDerivNorm q (g t) (g u) gRef x ≤ L * |t - u|) :
    ∃ gs : SmoothRiemannianMetric ThreeModel M,
      ∀ K : Set M, IsCompact K → ∀ q : ℕ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in 𝓝[<] s, ∀ x ∈ K,
          metricDerivNorm q (g t) gs gRef x < ε := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hEmpty =>
    let _ := hEmpty
    refine ⟨gRef, ?_⟩
    intro K hK q ε hε
    exact Eventually.of_forall (fun t x hx => isEmptyElim x)
  | inr hne =>
    let gSeq : ℕ → SmoothRiemannianMetric ThreeModel M := fun n => g (τ n)
    obtain ⟨φ, hφ, gInf, hInf⟩ :=
      metricPreconv_gInf_of_eventual_pointwise_lower hne gRef gSeq hbdd hlow
    have hcauchy : ∀ x : M, ∀ v w : TangentSpace ThreeModel x,
        CauchySeq (fun k => (gSeq k).inner x v w) := by
      intro x v w
      exact metric_sequence_inner_cauchy g gRef hτ hlip x v w
    refine ⟨gInf, ?_⟩
    intro K hK q ε hε
    obtain ⟨ψ, hψ, gK, hKinner, hKjets⟩ :=
      exists_metric_subsequence_tendsto_on_compact_of_eventual_pointwise_lower
        hne K hK q gRef gSeq hbdd hlow
    have heq : gInf = gK := metricLimit_uniq gSeq gInf gK hcauchy φ hφ ψ hψ hInf hKinner
    subst gK
    obtain ⟨c, hc, L, hL⟩ := hlip q K hK
    let L' : ℝ := max L 0
    have hL' : 0 ≤ L' := le_max_right _ _
    let δ : ℝ := ε / (2 * (L' + 1))
    obtain ⟨hδ, hLδ⟩ := terminalMetric_half_error_bound hL' hε
    obtain ⟨n₀, hn₀⟩ := hKjets (ε / 2) (by positivity)
    have hτψ : Tendsto (fun n => τ (ψ n)) atTop (𝓝[<] s) := hτ.comp hψ.tendsto_atTop
    have hnear : ∀ᶠ n in atTop, τ (ψ n) ∈ Ioo (max c (s - δ)) s :=
      hτψ.eventually (Ioo_mem_nhdsLT (max_lt hc.2 (sub_lt_self s hδ)))
    obtain ⟨n, hn, hnt⟩ := ((eventually_ge_atTop n₀).and hnear).exists
    have hnTime : τ (ψ n) ∈ Ico c s :=
      ⟨((le_max_left _ _).trans_lt hnt.1).le, hnt.2⟩
    filter_upwards [Ioo_mem_nhdsLT (max_lt hc.2 (sub_lt_self s hδ))] with t ht
    intro x hx
    have htTime : t ∈ Ico c s := ⟨((le_max_left _ _).trans_lt ht.1).le, ht.2⟩
    have habs : |t - τ (ψ n)| < δ := terminalMetric_time_distance
      ((le_max_right _ _).trans_lt ht.1) ht.2
      ((le_max_right _ _).trans_lt hnt.1) hnt.2
    have htime := hL t htTime (τ (ψ n)) hnTime x hx
    have htime' : metricDerivNorm q (g t) (gSeq (ψ n)) gRef x ≤ L' * |t - τ (ψ n)| := by
      refine htime.trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hclose := hn₀ n hn q le_rfl x hx
    have htriangle := metricDerivNorm_triangle q (g t) (gSeq (ψ n)) gInf gRef x
    have hprod : L' * |t - τ (ψ n)| ≤ L' * δ :=
      mul_le_mul_of_nonneg_left habs.le hL'
    exact terminalMetric_triangle_error (d := metricDerivNorm q (g t) gInf gRef x)
      (u := metricDerivNorm q (g t) (gSeq (ψ n)) gRef x)
      (v := metricDerivNorm q (gSeq (ψ n)) gInf gRef x)
      (b := L' * |t - τ (ψ n)|) (c := L' * δ) htriangle htime' hprod hLδ hclose

end DifferentialGeometry.CheegerGromovCompactness
