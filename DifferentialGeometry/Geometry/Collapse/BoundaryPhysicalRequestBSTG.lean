import DifferentialGeometry.Geometry.Collapse.BoundaryStagedRequestsBSTG
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def C14BdryStagedRequestsBSTG.withPhysical_BSTG (Rq : C14BdryStagedRequestsBSTG) (ϑ c₃ : ℝ)
    (hϑ : 0 < ϑ) (hc₃ : 0 ≤ c₃) : C14BdryStagedRequestsBSTG :=
  { Rq with
    rd := fun P V a e => min (Rq.rd P V a e)
      (cuspPhysicalScale_BCUSP1 (bdryβd_BSTG Rq P V) (1000000 * P.Δ) (bdryH_BSTG Rq P V) ϑ c₃)
    rd_pos := fun P V a e => lt_min (Rq.rd_pos P V a e)
      (cuspPhysicalScale_pos_BCUSP1 (bdryβd_pos_BSTG Rq P V) (by linarith [P.Δ_gt6])
        (one_pos.trans_le (one_le_bdryH_BSTG Rq P V)) hϑ hc₃) }

theorem bdryRd_withPhysical_le_BSTG (Rq : C14BdryStagedRequestsBSTG) {ϑ c₃ : ℝ} (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) (P : C14PreFinal) (V : ℝ) :
    bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V ≤
      cuspPhysicalScale_BCUSP1 (bdryβd_BSTG Rq P V) (1000000 * P.Δ) (bdryH_BSTG Rq P V) ϑ c₃ :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem bdryRd_withPhysical_bounds_BSTG (Rq : C14BdryStagedRequestsBSTG) {ϑ c₃ : ℝ} (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) (P : C14PreFinal) (V : ℝ) :
    bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 / (1000 * (1000000 * P.Δ)) ∧
      bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 / 10000 ∧
      100 * bdryH_BSTG Rq P V * bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 ∧
      bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V <
        ϑ ^ 2 / (4 * 10 ^ 8 * (12 * (1000000 * P.Δ) + 1000)) ∧
      bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 / 1000000 / (20 * (c₃ + 1)) ∧
      20 * c₃ * bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 / 1000000 ∧
      bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V <
        bdryβd_BSTG Rq P V ^ 3 / (2000 * (1 + bdryH_BSTG Rq P V)) := by
  have hβ := bdryβd_pos_BSTG Rq P V
  have hL : 0 < 1000000 * P.Δ := by linarith [P.Δ_gt6]
  have hH : 0 < bdryH_BSTG Rq P V := one_pos.trans_le (one_le_bdryH_BSTG Rq P V)
  have hs := cuspPhysicalScale_pos_BCUSP1 hβ hL hH hϑ hc₃
  have hle := bdryRd_withPhysical_le_BSTG Rq hϑ hc₃ P V
  have hr := bdryRd_pos_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := two_mul_cuspPhysicalScale_le_BCUSP1 (bdryβd_BSTG Rq P V)
    (1000000 * P.Δ) (bdryH_BSTG Rq P V) ϑ c₃
  have heps := cuspPhysicalScale_eps_BCUSP1 hβ hL hH hϑ hc₃
  refine ⟨by linarith, by linarith,
    bdryH_mul_bdryRd_lt_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V, by linarith, by linarith,
    ?_, by linarith⟩
  calc 20 * c₃ * bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V
      ≤ 20 * c₃ * cuspPhysicalScale_BCUSP1 (bdryβd_BSTG Rq P V) (1000000 * P.Δ)
          (bdryH_BSTG Rq P V) ϑ c₃ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ < 1 / 1000000 := heps

theorem exists_bdry_staged_physical_BSTG (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ (t : C14Tol) (ϑ₃ ϑ c₃ : ℝ), 0 < ϑ₃ → ∀ (hϑ : 0 < ϑ)
      (hc₃ : 0 ≤ c₃) (Rq : C14BdryStagedRequestsBSTG),
    ∃ P : C14PreFinal, P.toC14Tol = t ∧ Rq.toSTG.toC14.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < c14Lmax Rq.toSTG.toC14 P V ∧ bdryβd_BSTG Rq P V < P.β 1 ∧
        bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 / (1000 * (1000000 * P.Δ)) ∧
        bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 / 10000 ∧
        100 * bdryH_BSTG Rq P V * bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 ∧
        bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V <
          ϑ ^ 2 / (4 * 10 ^ 8 * (12 * (1000000 * P.Δ) + 1000)) ∧
        bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V < 1 / 1000000 / (20 * (c₃ + 1)) ∧
        bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V <
          bdryβd_BSTG Rq P V ^ 3 / (2000 * (1 + bdryH_BSTG Rq P V)) ∧
        ∀ᶠ n in atTop,
          BoundaryPacketsOutBFR_BQ (W n) (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (c14Lmax Rq.toSTG.toC14 P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V) ∧
          1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
            P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) *
              min (1 / 2) (bdryRd_BSTG (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃) P V / 4) ^ 2 := by
  obtain ⟨δStar, hδStar, h⟩ := exists_bdry_staged_assignment_BSTG K hK A hA
  refine ⟨δStar, hδStar, fun t ϑ₃ ϑ c₃ hϑ₃ hϑ hc₃ Rq => ?_⟩
  obtain ⟨P, hPt, hM, h3, hw, hvs, hP⟩ := h t ϑ₃ hϑ₃ (Rq.withPhysical_BSTG ϑ c₃ hϑ hc₃)
  refine ⟨P, hPt, hM, h3, hw, hvs, ?_⟩
  intro δ₀ hδ₀ hδ₀S W _ g B hcoll hder
  obtain ⟨V, hTV, δ, hδ, hδδ', hV⟩ := hP δ₀ hδ₀ hδ₀S W g B hcoll hder
  have hb := bdryRd_withPhysical_bounds_BSTG Rq hϑ hc₃ P V
  refine ⟨V, hTV, δ, hδ, hδδ', hV.1, hV.2.2.2.1, ?_⟩
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2,
    hV.2.2.2.2.2.2.2⟩

end DifferentialGeometry.Geometry.Collapse
