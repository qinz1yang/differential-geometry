import Mathlib.Analysis.Normed.Module.FiniteDimension
import DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli
import DifferentialGeometry.Analysis.ODE.GeodesicLimits.DerivativeLimit
import DifferentialGeometry.Analysis.ODE.Compactness.ArzelaAscoli

set_option autoImplicit false

noncomputable section

open Filter Set Topology Metric
open scoped NNReal

namespace DifferentialGeometry.Analysis.ODE.GeodesicLimits

theorem tendstoUniformlyOn_prodMk {α β β' ι : Type*} [PseudoMetricSpace β]
    [PseudoMetricSpace β'] {p : Filter ι} {F : ι → α → β} {f : α → β} {G : ι → α → β'}
    {g : α → β'} {s : Set α} (hF : TendstoUniformlyOn F f p s) (hG : TendstoUniformlyOn G g p s) :
    TendstoUniformlyOn (fun i x => (F i x, G i x)) (fun x => (f x, g x)) p s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with i hi hi' x hx
  rw [Prod.dist_eq]
  exact max_lt (hi x hx) (hi' x hx)

theorem exists_C1_subseq_limit_of_christoffel_tendsto
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set F} (hK : IsCompact K) (Γ : ℕ → F → F →L[ℝ] F →L[ℝ] F)
    (ΓInf : F → F →L[ℝ] F →L[ℝ] F) (hΓInf : ContinuousOn ΓInf K)
    (hconv : TendstoUniformlyOn Γ ΓInf atTop K) {T L : ℝ}
    (γ γ' : ℕ → ℝ → F)
    (hmaps : ∀ i, ∀ t ∈ Icc 0 T, γ i t ∈ K)
    (hvel : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (γ i) (γ' i t) (Icc 0 T) t)
    (hacc : ∀ i, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (γ' i) (-(Γ i (γ i t) (γ' i t) (γ' i t))) (Icc 0 T) t)
    (hbound : ∀ i, ∀ t ∈ Icc 0 T, ‖γ' i t‖ ≤ L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c c' : ℝ → F,
      TendstoUniformlyOn (fun i => γ (φ i)) c atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun i => γ' (φ i)) c' atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, c t ∈ K ∧ HasDerivWithinAt c (c' t) (Icc 0 T) t ∧
        HasDerivWithinAt c' (-(ΓInf (c t) (c' t) (c' t))) (Icc 0 T) t := by
  let f : ℕ → F → F →L[ℝ] F →L[ℝ] F := fun i x => -(Γ i x)
  let fInf : F → F →L[ℝ] F →L[ℝ] F := fun x => -(ΓInf x)
  have hfInf : ContinuousOn fInf K := hΓInf.neg
  have hconvf : TendstoUniformlyOn f fInf atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    filter_upwards [hconv ε hε] with i hi x hx
    have hdist : dist (fInf x) (f i x) = dist (ΓInf x) (Γ i x) := by
      change dist (-(ΓInf x)) (-(Γ i x)) = dist (ΓInf x) (Γ i x)
      rw [dist_eq_norm, dist_eq_norm]
      have h : -ΓInf x - -Γ i x = -(ΓInf x - Γ i x) := by abel
      rw [h, norm_neg]
    rw [hdist]
    exact hi x hx
  have haccf : ∀ i, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (γ' i) (f i (γ i t) (γ' i t) (γ' i t)) (Icc 0 T) t := by
    intro i t ht
    have h := hacc i t ht
    simpa only [f, neg_apply] using h
  obtain ⟨φ, hφ, c, c', h1, h2, h3⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_subseq_tendstoUniformlyOn_of_acceleration
      hK hfInf hconvf hmaps hvel haccf hbound
  refine ⟨φ, hφ, c, c', h1, h2, fun t ht => ⟨(h3 t ht).1, (h3 t ht).2.1, ?_⟩⟩
  have h := (h3 t ht).2.2
  simpa only [fInf, neg_apply] using h

end DifferentialGeometry.Analysis.ODE.GeodesicLimits
