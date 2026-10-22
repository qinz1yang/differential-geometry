import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdgeBaseExactApplicationsEDP23
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdgeInteriorInhabitant
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdp03RowEDP23

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem edp03_itemB_row_C14Z_EDP23 {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (Ĉ : Gaf02ChainE PZ.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) : type_of% (Ĉ.edp03_itemB_row_EDP23 hΔ) :=
  Ĉ.edp03_itemB_row_EDP23 hΔ

theorem eventually_edp03_itemB_rowsSourceZ_EDP23 (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyRefinesV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, ∀ᶠ m in atTop,
        ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            type_of% (S.chain.toGaf02ChainE.edp03_itemB_row_EDP23 R.two_le_Δ_EDP23) := by
  have key := exists_closedChainEZRowsSource_RGC K hK A hA Wseq gseq hf hg
  obtain ⟨T, hTU, hv, h1, h2, hR⟩ := key
  refine ⟨T, hTU, hv, fun R => ?_⟩
  exact (hR R).imp fun εr h => h.imp fun δ h => h.imp fun Λz ht =>
    eventually_atTop.mpr ⟨R.later.tail, fun m hm => (ht m hm).imp fun M hM =>
      ⟨hM.1, fun x₀ => (hM.2 x₀).imp fun S hS =>
        ⟨hS, by exact S.chain.toGaf02ChainE.edp03_itemB_row_EDP23 R.two_le_Δ_EDP23⟩⟩⟩

section Dihedral

attribute [local instance] dihedralTinyMetricSpace_CHI

theorem exists_edp03_itemB_row_dihedralTiny_EDP23 (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainEJA
        (dihedralRowZ_CHI β₂ γc Lmax σs ζ h).toLocalChartPacketsC14D.toLocalChartPacketsC14
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralRowZ_CHI β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralRowZ_CHI β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralRowZ_CHI β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        type_of% (C.toGaf02ChainE.edp03_itemB_row_EDP23 (by norm_num : (2 : ℝ) ≤ 1200)) := by
  exact (exists_gaf02ChainEJA_rowsZ_dihedralTiny_CHI Kj).imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun C _ => ⟨rfl, rfl, rfl,
      C.toGaf02ChainE.edp03_itemB_row_EDP23 (by norm_num : (2 : ℝ) ≤ 1200)⟩

end Dihedral

section DihedralWhole

attribute [local instance] dihedralTinyMetricSpace_CHI

variable {β₂ γc Lmax σs ζ : ℝ}
  (PZ : LocalChartPacketsC14Z dihedralZeroSource dihedralTinyMetric_CHI dihedralTiny_hmetric_CHI
    dihedralTinyRho_CHI dihedralTinyRho_pos_CHI 0 (dihedralTinyRowBeta_CHI β₂) 1200 σs 0 0 0 0 0 0 0
    0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 1000) (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200)) 0 ζ 0
    dihedralTinyOrientation_CHI)

theorem edp03_row_dihedralTiny_EDP23 {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02ChainEJA PZ.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw
      (1 / 100000)) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) :
    type_of% (C.toGaf02ChainE.edp03_row_EDP23 (by norm_num : (2 : ℝ) ≤ 1200) C.c_lt_adj
      (by rw [mul_zero, zero_mul]; norm_num) le_rfl (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (0 : ℝ) * (1000 * 1200) ≤ 1) hγc hγc1
      (by norm_num : (0 : ℝ) ≤ 1 / 100000)) :=
  C.toGaf02ChainE.edp03_row_EDP23 (by norm_num : (2 : ℝ) ≤ 1200) C.c_lt_adj
    (by rw [mul_zero, zero_mul]; norm_num) le_rfl (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (0 : ℝ) * (1000 * 1200) ≤ 1) hγc hγc1
    (by norm_num : (0 : ℝ) ≤ 1 / 100000)

theorem exists_edp03_row_dihedralTiny_EDP23 (Kj : ℕ) (L' : ℝ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainEJA
        (dihedralRowZe_EFC β₂ γc Lmax σs ζ h).toLocalChartPacketsC14D.toLocalChartPacketsC14
        Kj Ξ Γ S eg c cw (1 / 100000)),
      0 < β₂ ∧ β₂ < 1 / 1000000 ∧ L' ≤ Lmax ∧ 0 < γc ∧ γc ≤ 1 / 100 ∧
      (dihedralRowZe_EFC β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧ C.x₀ = dihedralTinyBase_CHI :=
  exists_edge_interior_dihedralTiny_EFC Kj L'

end DihedralWhole

end DifferentialGeometry.Geometry.Collapse
