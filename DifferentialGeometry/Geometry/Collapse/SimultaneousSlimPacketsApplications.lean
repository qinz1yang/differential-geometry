import DifferentialGeometry.Geometry.Collapse.SimultaneousSlimPackets

/-!
# Consumer: slim cutoffs equal one on their covering balls (LPA06's slim cutoff field)

From `eventually_simultaneous_local_cover_with_slim_and_edge_packets`: on ONE tail and scale, the
finite slim family `Js` covers every slim one-stratum point (`B(p, Δρ(p)) ⊆ B(j, 2Δρ(j))`), and at
every slim centre the LC85 cutoff is a smooth compactly supported function with values in
`[0, 1]`, equal to one on the covering ball `B(j, 2Δρ(j))` and supported in `B(j, 2·10⁶Δρ(j))`
(A:30606–30625).
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open GC.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

universe uE uH u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- **Consumer: slim cutoffs on the covering balls.** See the module docstring. -/
theorem eventually_slim_cutoffs_on_covering_balls
    (hdim : Module.finrank ℝ E = 3) {σs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ T V : ℝ, 0 < T → 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
      ∀ (K : ℕ) (A : ℝ → ℝ → ℝ), (∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p, ∃ Js : Set (X i), Js.Finite ∧
        (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
            (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
              Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
              Nonempty (@KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
          ∃ j ∈ Js, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))) ∧
        ∀ j ∈ Js, ∃ ψ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
          (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball j (2 * (Δ * ρ j)), ψ x = 1) ∧
          tsupport ψ ⊆ ball j (2000000 * (Δ * ρ j)) := by
  obtain ⟨a₂, h₁⟩ :=
    eventually_simultaneous_local_cover_with_slim_and_edge_packets.{uE, uH, u}
      (E := E) (H := H) (I := I) hdim hσs hσs1
  refine ⟨a₂, h₁.1, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, h₂⟩ := h₁.2 γ hγ hγ1
  refine ⟨β₀, h₂.1, h₂.2.1, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  obtain ⟨σ₀, h₃⟩ := h₂.2.2 βc γc hβc hβγ hγc hγc1
  obtain ⟨Δ₀, h₄⟩ := h₃.2
  refine ⟨σ₀, h₃.1, Δ₀, h₄.1, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  obtain ⟨τ₀, h₅⟩ := h₄.2 β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  obtain ⟨bc₀, h₆⟩ := h₅.2
  refine ⟨τ₀, h₅.1, bc₀, h₆.1, fun σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e => ?_⟩
  obtain ⟨a₀, b₁, h₇⟩ := h₆.2 σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  refine ⟨a₀, b₁, h₇.1, h₇.2.1, fun b hb hbs hbc hbb₁ hsource => ?_⟩
  obtain ⟨b₀, h₉⟩ := h₇.2.2 b hb hbs hbc hbb₁ hsource
  refine ⟨b₀, h₉.1, fun β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone => ?_⟩
  obtain ⟨εz, h₁₀⟩ := h₉.2 β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone
  obtain ⟨δ', h₁₁⟩ := h₁₀
  obtain ⟨Λ', h₁₂⟩ := h₁₁
  refine ⟨εz, δ', Λ', h₁₂.1, h₁₂.2.1, h₁₂.2.2.1, fun σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend => ?_⟩
  obtain ⟨w₀, h₁₃⟩ := h₁₂.2.2.2 σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  refine ⟨w₀, h₁₃.1, fun w hw hww hwc T V hT hTΛ hTV X mX _ _ _ g hmetric α hα hstand K A hA hder =>
    ?_⟩
  filter_upwards [h₁₃.2 w hw hww hwc T V hT hTΛ hTV X g hmetric α hα hstand K A hA hder] with i hi
  obtain ⟨ρ, hρpos, hdata⟩ := hi
  obtain ⟨Js, hJdata⟩ := hdata.2.2.2.2
  refine ⟨ρ, hρpos, Js, hJdata.1, hJdata.2.2.2.1, fun j hj => ?_⟩
  obtain ⟨Z, mZ, z, -, αs, hc⟩ := hJdata.2.2.2.2.2.1 j hj
  obtain ⟨c, hchart⟩ := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ψ, hψ, hψc, hψI, _, _, _⟩ := c
  exact ⟨ψ, hψ, hψc, hψI, fun x hx => (hchart.1 hx).2, hchart.2.2.2⟩

end DifferentialGeometry.Geometry.Collapse
