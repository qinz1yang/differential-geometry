import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterValidityIdx
import DifferentialGeometry.Geometry.Collapse.BoundaryPacketsOutBFRSeqIdx
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples

/-!
# The index-shifted packet-out statements at BBR03's counterexample sequence (lane BDRY-IDX4)

Consumers (non-vacuity) of `lc88_boundaryPacketsOut_VAL_IDX4` and
`lc88_boundary_packets_BFR_out_BQ_IDX4`: the accepted forms take sequences at `δ_n` for ALL `n`, an
EMPTY hypothesis (`isEmpty_boundarySequence_ratio_IDX`); the restated forms take sequences at
`δ_{n+1}`, the TYPE produced by BBR03's framework
`exists_boundary_counterexample_sequence_of_no_threshold` (`StaticCounterexamples.lean`,
B:10624–10625). Both are applied there without an adapter.

* `lc88_boundaryPacketsOut_bbr03_IDX4` (T3's `BoundaryPacketsOut`);
* `lc88_boundary_packets_BFR_out_bbr03_IDX4` (T3B-R's `BoundaryPacketsOutBFR_BQ`, index `n + 1`).
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian GC.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry GC.Endpoint DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

/-- **T3's `BoundaryPacketsOut` at BBR03's counterexample sequence (non-vacuity of
`lc88_boundaryPacketsOut_VAL_IDX4`).** Under T3's prefix, for every `0 < δ₀ ≤ δStar` and every
certificate `Good` without a nonempty-boundary threshold, a connected counterexample sequence at
the ratios `δ_{n+1}` (collapsed, derivative-controlled, no member satisfying `Good`) whose late
members carry T3's per-member conclusion `BoundaryPacketsOut … (δ_{n+1}) (B n) …`. -/
theorem lc88_boundaryPacketsOut_bbr03_IDX4
    {σs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧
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
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{0, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{0, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∀ εB : ℝ, 0 < εB → εB ≤ 1 / 1000 → εB ≤ β 1 ^ 2 / 1000 →
      ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T : ℝ, 0 < T → 20 * Λ' ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 →
      ∀ Lmax : ℝ, 0 < Lmax →
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (Good : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
          NearlyCuspidalBoundary W g K w → Prop),
        (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
          ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
            (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
            boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        BoundaryPacketsOut (W n) (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))
            (B n) εB Λ w β Δ σs σc
          μ b s b' s' ε γc βc Lmax τ γ δ εr e T V := by
  rcases lc88_boundaryPacketsOut_VAL_IDX4 hσs hσs1 K hK A hA with ⟨δS, hδSRest⟩
  rcases hδSRest.2 with ⟨a₂, hR⟩
  exact ⟨δS, hδSRest.1, a₂, hR.1, fun γ hγ hγ1 => by
    rcases hR.2 γ hγ hγ1 with ⟨β₀, hR⟩
    exact ⟨β₀, hR.1, hR.2.1, fun βc γc hβc hβγ hγc hγc1 => by
      rcases hR.2.2 βc γc hβc hβγ hγc hγc1 with ⟨σ₀, hσ₀Rest⟩
      rcases hσ₀Rest.2 with ⟨Δ₀, hR⟩
      exact ⟨σ₀, hσ₀Rest.1, Δ₀, hR.1, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => by
        rcases hR.2 β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ with ⟨τ₀, hτ₀Rest⟩
        rcases hτ₀Rest.2 with ⟨bc₀, hR⟩
        exact ⟨τ₀, hτ₀Rest.1, bc₀, hR.1,
          fun σc ε μ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s b' s' i1 i2 i3 i4 i5 i6 i7 i8 => by
          rcases hR.2 σc ε μ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s b' s' i1 i2 i3 i4
            i5 i6 i7 i8 with ⟨a₀, b₁, hR⟩
          exact ⟨a₀, b₁, hR.1, hR.2.1, fun σ j1 j2 j3 j4 Λ hΛ k1 k2 k3 k4 k5 => by
            rcases hR.2.2 σ j1 j2 j3 j4 Λ hΛ k1 k2 k3 k4 k5 with ⟨w₀, hR⟩
            exact ⟨w₀, hR.1, fun w hw hww hwc b hb l1 l2 l3 l4 => by
              rcases hR.2 w hw hww hwc b hb l1 l2 l3 l4 with ⟨b₀, hR⟩
              exact ⟨b₀, hR.1, fun β hβ2 hβ1 hβ1b hβ11 hβ3 ζ hζ1 hζ2 εB hεB hεB1 hεBβ => by
                rcases hR.2 β hβ2 hβ1 hβ1b hβ11 hβ3 ζ hζ1 hζ2 εB hεB hεB1 hεBβ with
                  ⟨εr, δ', Λ', hR⟩
                exact ⟨εr, δ', Λ', hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1,
                  fun T hT hTΛ e he he1 Lmax hLmax δ₀ hδ₀ hδ₀S Good hno => by
                  -- BBR03's counterexample sequence (universe `0`) at the ratios `δ_{n+1}` for THIS `δ₀`
                  rcases exists_boundary_counterexample_sequence_of_no_threshold.{0} K A hδ₀
                    Good hno with ⟨W, hW, g, B, hseq⟩
                  exact ⟨W, hW, g, B, fun n => (hseq n).1, fun n => (hseq n).2.1,
                    fun n => (hseq n).2.2,
                    hR.2.2.2.2 T hT hTΛ e he he1 Lmax hLmax δ₀ hδ₀ hδ₀S W g B
                      (fun n => (hseq n).1) (fun n => (hseq n).2.1)⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **T3B-R's `BoundaryPacketsOutBFR_BQ` at BBR03's counterexample sequence (non-vacuity of
`lc88_boundary_packets_BFR_out_BQ_IDX4`).** Under T3B-R's prefix, for every `0 < δ₀ ≤ δStar` and
every certificate `Good` without a nonempty-boundary threshold, a connected counterexample sequence
at the ratios `δ_{n+1}` (collapsed, derivative-controlled, no member satisfying `Good`) with one
`V ≥ T`, one `δ < δ'` and, for every `Lmax` and every cusp request `βd εN`, the per-member
conclusion `BoundaryPacketsOutBFR_BQ … (δ_{n+1}) (B n) ((n + 1 : ℕ) : ℝ) …` on a tail — the
member clause of lane FC39-BQ's `PartialBoundaryFamilyOnSeqV2_BQ`. -/
theorem lc88_boundary_packets_BFR_out_bbr03_IDX4
    (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 → ε ≤ 1 / 10 ^ 8 → μ ≤ 1 / 10 ^ 8 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{0, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) → 100 * Δ * Λ ≤ 1 / 10 ^ 8 →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 → ∃ bd₀ : ℝ, 0 < bd₀ ∧
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → b < bd₀ →
      ∀ σs vs : ℝ, 0 < σs → σs ≤ 1 / 100 → 0 < vs → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{0, 0} →
      ∀ ζ cap : ℝ, β 1 < ζ → ζ < 1 → 0 < cap →
      ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ εr < cap ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T : ℝ, 0 < T → 20 * Λ' ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 →
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (Good : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
          NearlyCuspidalBoundary W g K w → Prop),
        (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
          ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
            (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
            boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ Lmax : ℝ, 0 < Lmax →
      ∀ βd εN : ℝ, 0 < βd → 0 < εN → ∀ᶠ n in atTop,
        BoundaryPacketsOutBFR_BQ (W n) (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
          ((n + 1 : ℕ) : ℝ) Λ w β Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λ'
          βd εN := by
  obtain ⟨δS, hδS, a₂, ha₂, hR⟩ := lc88_boundary_packets_BFR_out_BQ_IDX4 K hK A hA
  refine ⟨δS, hδS, a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hR⟩ := hR γ hγ hγ1
  refine ⟨β₀, hβ₀, hβ₀a, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hR⟩ := hR βc γc hβc hβγ hγc hγc1
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  obtain ⟨τ₀, hτ₀, bc₀, hbc₀, hR⟩ := hR β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, fun σc ε μ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 s b' s' i1 i2 i3
    i4 i5 i6 i7 i8 => ?_⟩
  obtain ⟨a₀, b₁, ha₀, hb₁, hR⟩ := hR σc ε μ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 s b' s' i1
    i2 i3 i4 i5 i6 i7 i8
  refine ⟨a₀, b₁, ha₀, hb₁, fun σ j1 j2 j3 j4 Λ hΛ k1 k2 k3 k4 k5 k6 => ?_⟩
  obtain ⟨w₀, hw₀, hR⟩ := hR σ j1 j2 j3 j4 Λ hΛ k1 k2 k3 k4 k5 k6
  refine ⟨w₀, hw₀, fun w hw hww hwc => ?_⟩
  obtain ⟨bd₀, hbd₀, hR⟩ := hR w hw hww hwc
  refine ⟨bd₀, hbd₀, fun b hb l1 l2 l3 l4 l5 σs vs m1 m2 m3 => ?_⟩
  obtain ⟨b₀, hb₀, hR⟩ := hR b hb l1 l2 l3 l4 l5 σs vs m1 m2 m3
  refine ⟨b₀, hb₀, fun β hβ2 hβ1 hβ1b hβ11 hβ3 ζ cap hζ1 hζ2 hcap => ?_⟩
  obtain ⟨εr, δ', Λ', hεr, hεr1, hεrcap, hδ', hΛ', hR⟩ :=
    hR β hβ2 hβ1 hβ1b hβ11 hβ3 ζ cap hζ1 hζ2 hcap
  refine ⟨εr, δ', Λ', hεr, hεr1, hεrcap, hδ', hΛ', fun T hT hTΛ e he he1 δ₀ hδ₀ hδ₀S Good
    hno => ?_⟩
  -- BBR03's counterexample sequence (universe `0`) at the ratios `δ_{n+1}` for THIS `δ₀`
  obtain ⟨W, hW, g, B, hseq⟩ :=
    exists_boundary_counterexample_sequence_of_no_threshold.{0} K A hδ₀ Good hno
  exact ⟨W, hW, g, B, fun n => (hseq n).1, fun n => (hseq n).2.1, fun n => (hseq n).2.2,
    hR T hT hTΛ e he he1 δ₀ hδ₀ hδ₀S W g B (fun n => (hseq n).1) (fun n => (hseq n).2.1)⟩

end DifferentialGeometry.Geometry.Collapse
