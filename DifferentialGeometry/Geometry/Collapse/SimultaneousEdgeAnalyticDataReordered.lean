import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeAnalyticData
import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeCoordinatesReordered

/-!
# LPA04's edge tail with LPA01's analytic data, blueprint parameter order

`eventually_edge_coordinates_with_analytic_data_reordered` is
`eventually_edge_coordinates_with_analytic_data` (`SimultaneousEdgeAnalyticData.lean`, F8-LPA3 G1)
on the re-chained `eventually_simultaneous_local_cover_with_edge_coordinates_reordered`: the
standing data `K, A` of (LPA.1) are fixed FIRST (A:30449), then the parameters in LPA04's order
(`σ, Λ, w` before `b, b₀, β`, A:30486–30507); `hder` stays a hypothesis on the sequence.
The proof re-chains the same lemmas; the tail is G1's.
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

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

universe uE uH u v

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- **LPA04's edge tail with LPA01's analytic data at every centre, blueprint order.** -/
theorem eventually_edge_coordinates_with_analytic_data_reordered (hdim : Module.finrank ℝ E = 3)
    (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) :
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
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T V : ℝ, 0 < T → 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
        (∀ p, firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        (∀ p : X i,
          0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
          w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
            (ballVolume (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p 1).toReal ∧
          (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p (α i / 4),
            SectionalBoundedBelowAt (normalizedCenterMetric (g i) (ρ p) (hρpos p)) y
              (-((α i / 4) ^ 2)⁻¹)) ∧
          ∀ R, 0 < R → 2 * R + 2 < α i → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p R,
              curvatureDerivativeNorm (normalizedCenterMetric (g i) (ρ p) (hρpos p)) k y ≤
                (2 : ℝ) ^ (K + 2) * A (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        ∃ Je : Set (X i), Je.Finite ∧
        (∀ j ∈ Je, @isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s) ∧
        (∀ a : X i, @isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s →
          ∃ j ∈ Je, dist a j < Δ * ρ j) ∧
        ∃ F : X i → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
          ∀ p ∈ Je, ∃ f : X i → ℝ, f p = 0 ∧
            (letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            ball p (3 * Δ) ⊆ edgeDiskDomain p Δ (fun x => f x.val)
                (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
              EqOn ((Subtype.val : ball p (100 * Δ) → X i).extend
                (fun x => edgeCoordinateProfile (f x.val / Δ) *
                  edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
                (ball p (3 * Δ))) := by
  rcases eventually_simultaneous_local_cover_with_edge_coordinates_reordered.{uE, uH, u, 0}
    (E := E) (H := H) (I := I) hdim with ⟨a₂, ha₂, h⟩
  refine ⟨a₂, ha₂, ?_⟩
  intro γ hγ hγ1
  specialize h γ hγ hγ1
  rcases h with ⟨β₀, hβ₀, hβ₀a, h⟩
  refine ⟨β₀, hβ₀, hβ₀a, ?_⟩
  intro βc γc hβc hβγ hγc hγc1
  specialize h βc γc hβc hβγ hγc hγc1
  rcases h with ⟨σ₀, hσ₀, Δ₀, hΔ₀, h⟩
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, ?_⟩
  intro β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  specialize h β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  rcases h with ⟨τ₀, hτ₀, bc₀, hbc₀, h⟩
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, ?_⟩
  intro σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  specialize h σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  rcases h with ⟨a₀, b₁, ha₀, hb₁, h⟩
  refine ⟨a₀, b₁, ha₀, hb₁, ?_⟩
  intro σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  specialize h σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  rcases h with ⟨w₀, hw₀, h⟩
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw hww hwc b hb hbs hbc hbb₁ hsource
  specialize h w hw hww hwc b hb hbs hbc hbb₁ hsource
  rcases h with ⟨b₀, hb₀, h⟩
  refine ⟨b₀, hb₀, ?_⟩
  intro β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone
  specialize h β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone
  rcases h with ⟨εz, δ', Λ', hεz, hδ', hΛ', h⟩
  refine ⟨εz, δ', Λ', hεz, hδ', hΛ', ?_⟩
  intro T V hT hTΛ hTV X mX cX manX compX g hmetric α hα hstand hder
  specialize h T V hT hTΛ hTV X g hmetric α hα hstand
  filter_upwards [h,
    eventually_simultaneous_analytic_data hdim g hmetric hα hstand K A hA hder hΛ hw hwc] with i hi
    han
  clear h
  rcases hi with ⟨ρ, hρpos, hρsm, hρlip, hρb, hrest⟩
  replace hrest := hrest.2.2.2.2.2.2
  rcases hrest with ⟨J, hJ⟩
  replace hJ := hJ.2.2.2.2.2
  rcases hJ with ⟨Js, Je, hJe⟩
  replace hJe := hJe.2.2.2.2.2
  have hJefin := hJe.1
  have hJeE := hJe.2.1
  have hJecovE := hJe.2.2.2.1
  have hcollar := hJe.2.2.2.2.2.2.1
  clear hJe
  rcases han with ⟨_, _, _, hdata⟩
  rcases hcollar with ⟨F, hF0, hFL, hF⟩
  refine ⟨ρ, hρpos, hρsm, hρlip, hρb, fun p => hdata p (ρ p) (hρpos p) (hρb p).2.le, Je, hJefin,
    hJeE, hJecovE, F, hF0, hFL, fun p hp => ?_⟩
  rcases hF p hp with ⟨-, Y, mY, q, Fp, Qn, -, hall⟩
  rcases hall with ⟨⟨f, O, -, hCO, hfs, hfp, hfL, hfv, hft⟩, hallf⟩
  let mR : MetricSpace (X i) := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
  exact ⟨f, hfp, (hallf f (hfs.mono (ball_subset_closedBall.trans hCO)) hfL
    (fun x hx => (hfv x hx).le) hft).1⟩

end DifferentialGeometry.Geometry.Collapse
