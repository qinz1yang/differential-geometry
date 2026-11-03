module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem exists_strictMono_eq_of_mem_finite {ι : Type*} {S : Set ι} (hS : S.Finite)
    {w : ℕ → ι} (hw : ∀ n, w n ∈ S) : ∃ i ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, w (φ n) = i := by
  have hfreq : ∃ i ∈ S, ∃ᶠ n in atTop, w n = i := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ n in atTop, ∀ i ∈ S, w n ≠ i := (eventually_all_finite hS).mpr hcon
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (w n) (hw n) rfl
  obtain ⟨i, hi, hf⟩ := hfreq
  obtain ⟨φ, hφ, hφi⟩ := extraction_of_frequently_atTop hf
  exact ⟨i, hi, φ, hφ, hφi⟩

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}

theorem witness_subsequence
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    {qs : ℕ → X} {q : X} (hq : Tendsto qs atTop (𝓝 q)) {w : ℕ → X}
    (hw : ∀ n, w n ∈ L.edge.centres) :
    ∃ i ∈ L.edge.centres, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, w (φ n) = i) ∧
      Tendsto (qs ∘ φ) atTop (𝓝 q) := by
  obtain ⟨i, hi, φ, hφ, hφi⟩ := exists_strictMono_eq_of_mem_finite L.edge.finite_centres hw
  exact ⟨i, hi, φ, hφ, hφi, hq.comp hφ.tendsto_atTop⟩

end DifferentialGeometry.Geometry.Collapse
