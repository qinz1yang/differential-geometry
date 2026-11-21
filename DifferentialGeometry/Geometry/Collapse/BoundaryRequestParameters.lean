module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCollarScaleTolerances
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollapseEstimates
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical

@[expose] public section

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

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

def LocalChartFamilyCollarScaleToleranceBounds.withBdryCaps (R : LocalChartFamilyCollarScaleToleranceBounds) (ϑ₃ : ℝ) (hϑ₃ : 0 < ϑ₃) :
    LocalChartFamilyCollarScaleToleranceBounds :=
  { R with
    w := fun p => min (R.w p) (boundaryVolumeCap / 2)
    w_pos := fun p => lt_min (R.w_pos p) (half_pos boundaryVolumeCap_pos)
    vs := fun p => min (R.vs p) (ϑ₃ / 8)
    vs_pos := fun p => lt_min (R.vs_pos p) (by positivity) }

theorem LocalChartFamilyCollarScaleToleranceBounds.meets_of_withBdryCaps {R : LocalChartFamilyCollarScaleToleranceBounds} {ϑ₃ : ℝ}
    {hϑ₃ : 0 < ϑ₃} {P : LocalChartFamilyParameters} (h : (R.withBdryCaps ϑ₃ hϑ₃).toStagedRequests.Meets P) :
    R.toStagedRequests.Meets P ∧ P.w ≤ boundaryVolumeCap / 2 ∧ P.vs ≤ ϑ₃ / 8 :=
  ⟨⟨h.γ_le, h.γc_le, h.βc_le, h.β₂_le, h.Δ_ge, h.σc_le, h.ε_le, h.μ_le, h.τ_le, h.s_le, h.b'_le,
    h.s'_le, h.Λ_le, h.w_le.trans (min_le_left _ _), h.b_le, h.σs_le,
    h.vs_le.trans (min_le_left _ _), h.ζ_le, h.β₁_le, h.cap_le, h.T_ge, h.e_le⟩,
    h.w_le.trans (min_le_right _ _), h.vs_le.trans (min_le_right _ _)⟩

structure BoundaryRequestParameters where
  toStagedRequestParameters : LocalChartFamilyCollarScaleToleranceBounds
  βd : LocalChartFamilyParameters → ℝ → ℝ
  εN : LocalChartFamilyParameters → ℝ → ℝ
  rd : LocalChartFamilyParameters → ℝ → ℝ → ℝ → ℝ
  H : LocalChartFamilyParameters → ℝ → ℝ → ℝ → ℝ
  βd_pos : ∀ P V, 0 < βd P V
  εN_pos : ∀ P V, 0 < εN P V
  rd_pos : ∀ P V a e, 0 < rd P V a e

protected def BoundaryRequestParameters.trivial : BoundaryRequestParameters where
  toStagedRequestParameters := LocalChartFamilyCollarScaleToleranceBounds.trivial
  βd _ _ := 1
  εN _ _ := 1
  rd _ _ _ _ := 1
  H _ _ _ _ := 0
  βd_pos _ _ := one_pos
  εN_pos _ _ := one_pos
  rd_pos _ _ _ _ := one_pos

def BoundaryRequestParameters.inf (R₁ R₂ : BoundaryRequestParameters) :
    BoundaryRequestParameters where
  toStagedRequestParameters := R₁.toStagedRequestParameters.inf R₂.toStagedRequestParameters
  βd P V := min (R₁.βd P V) (R₂.βd P V)
  εN P V := min (R₁.εN P V) (R₂.εN P V)
  rd P V a e := min (R₁.rd P V a e) (R₂.rd P V a e)
  H P V a e := max (R₁.H P V a e) (R₂.H P V a e)
  βd_pos P V := lt_min (R₁.βd_pos P V) (R₂.βd_pos P V)
  εN_pos P V := lt_min (R₁.εN_pos P V) (R₂.εN_pos P V)
  rd_pos P V a e := lt_min (R₁.rd_pos P V a e) (R₂.rd_pos P V a e)

def bdryβdOfRequests (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) : ℝ :=
  min (Rq.βd P V) (P.β 1 / 2)

def bdryεNOfRequests (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) : ℝ :=
  Rq.εN P V

def bdryH (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) : ℝ :=
  max 1 (Rq.H P V (bdryβdOfRequests Rq P V) (bdryεNOfRequests Rq P V))

def bdryRdOfRequests (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) : ℝ :=
  min (Rq.rd P V (bdryβdOfRequests Rq P V) (bdryεNOfRequests Rq P V)) (1 / (200 * bdryH Rq P V))

theorem bdryβdOfRequests_pos (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) :
    0 < bdryβdOfRequests Rq P V :=
  lt_min (Rq.βd_pos P V) (half_pos P.β₁_pos)

theorem bdryβdOfRequests_lt (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) :
    bdryβdOfRequests Rq P V < P.β 1 :=
  (min_le_right _ _).trans_lt (half_lt_self P.β₁_pos)

theorem bdryεN_pos (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) :
    0 < bdryεNOfRequests Rq P V :=
  Rq.εN_pos P V

theorem one_le_bdryH (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) :
    1 ≤ bdryH Rq P V :=
  le_max_left _ _

theorem bdryRdOfRequests_pos (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) :
    0 < bdryRdOfRequests Rq P V := by
  have hH : 0 < bdryH Rq P V := one_pos.trans_le (one_le_bdryH Rq P V)
  exact lt_min (Rq.rd_pos _ _ _ _) (div_pos one_pos (mul_pos (by norm_num) hH))

theorem bdryH_mul_bdryRd_lt (Rq : BoundaryRequestParameters) (P : LocalChartFamilyParameters) (V : ℝ) :
    100 * bdryH Rq P V * bdryRdOfRequests Rq P V < 1 := by
  have hH : 0 < bdryH Rq P V := one_pos.trans_le (one_le_bdryH Rq P V)
  have h1 : bdryRdOfRequests Rq P V ≤ 1 / (200 * bdryH Rq P V) := min_le_right _ _
  have h2 : 100 * bdryH Rq P V * (1 / (200 * bdryH Rq P V)) = 1 / 2 := by
    field_simp
    ring
  calc 100 * bdryH Rq P V * bdryRdOfRequests Rq P V
      ≤ 100 * bdryH Rq P V * (1 / (200 * bdryH Rq P V)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / 2 := h2
    _ < 1 := by norm_num

theorem eventually_bdry_ratio_sq_lt {δ₀ X : ℝ} (hδ₀ : 0 < δ₀) (hX : 0 < X) :
    ∀ᶠ n : ℕ in atTop, 1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 < X := by
  have hc : 0 < min 1 (X / 2000) := lt_min one_pos (div_pos hX (by norm_num))
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine (hnR.eventually_ge_atTop (1 / (16 * min 1 (X / 2000)))).mono fun n hn => ?_
  have hn' : 1 / (16 * min 1 (X / 2000)) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hle := boundaryCounterexampleRatio_le_of δ₀ hc (Nat.le_add_left 1 n)
    (one_le_sixteen_mul_of_ge hc hn')
  have h0 := (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n)).le
  have h1 : min 1 (X / 2000) ≤ 1 := min_le_left _ _
  have h2 : min 1 (X / 2000) ≤ X / 2000 := min_le_right _ _
  have h3 : boundaryCounterexampleRatio δ₀ (n + 1) * boundaryCounterexampleRatio δ₀ (n + 1) ≤
      min 1 (X / 2000) * 1 := mul_le_mul hle (hle.trans h1) h0 hc.le
  rw [pow_two]
  linarith

theorem bdry_premise_mono {δn w' r r' : ℝ} (hw' : 0 ≤ w') (hr : 0 ≤ r) (hrr : r ≤ r')
    (h : 1000 * δn ^ 2 < w' * min (1 / 2) (r / 4) ^ 2) :
    1000 * δn ^ 2 < w' * min (1 / 2) (r' / 4) ^ 2 := by
  have h0 : 0 ≤ min (1 / 2 : ℝ) (r / 4) := le_min (by norm_num) (by linarith)
  have hm : min (1 / 2 : ℝ) (r / 4) ≤ min (1 / 2) (r' / 4) := min_le_min le_rfl (by linarith)
  have hsq : min (1 / 2 : ℝ) (r / 4) ^ 2 ≤ min (1 / 2) (r' / 4) ^ 2 := pow_le_pow_left₀ h0 hm 2
  exact h.trans_le (mul_le_mul_of_nonneg_left hsq hw')

end DifferentialGeometry.Geometry.Collapse

section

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

def BoundaryRequestParameters.withPhysical (Rq : BoundaryRequestParameters) (ϑ c₃ : ℝ)
    (hϑ : 0 < ϑ) (hc₃ : 0 ≤ c₃) : BoundaryRequestParameters :=
  { Rq with
    rd := fun P V a e => min (Rq.rd P V a e)
      (cuspPhysicalScale (bdryβdOfRequests Rq P V) (1000000 * P.Δ) (bdryH Rq P V) ϑ c₃)
    rd_pos := fun P V a e => lt_min (Rq.rd_pos P V a e)
      (cuspPhysicalScale_pos (bdryβdOfRequests_pos Rq P V) (by linarith [P.Δ_gt6])
        (one_pos.trans_le (one_le_bdryH Rq P V)) hϑ hc₃) }

theorem bdryRd_withPhysical_le (Rq : BoundaryRequestParameters) {ϑ c₃ : ℝ} (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) (P : LocalChartFamilyParameters) (V : ℝ) :
    bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V ≤
      cuspPhysicalScale (bdryβdOfRequests Rq P V) (1000000 * P.Δ) (bdryH Rq P V) ϑ c₃ :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem bdryRd_withPhysical_bounds (Rq : BoundaryRequestParameters) {ϑ c₃ : ℝ} (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) (P : LocalChartFamilyParameters) (V : ℝ) :
    bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / (1000 * (1000000 * P.Δ)) ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 10000 ∧
      100 * bdryH Rq P V * bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
        ϑ ^ 2 / (4 * 10 ^ 8 * (12 * (1000000 * P.Δ) + 1000)) ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 1000000 / (20 * (c₃ + 1)) ∧
      20 * c₃ * bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 1000000 ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
        bdryβdOfRequests Rq P V ^ 3 / (2000 * (1 + bdryH Rq P V)) := by
  have hβ := bdryβdOfRequests_pos Rq P V
  have hL : 0 < 1000000 * P.Δ := by linarith [P.Δ_gt6]
  have hH : 0 < bdryH Rq P V := one_pos.trans_le (one_le_bdryH Rq P V)
  have hs := cuspPhysicalScale_pos hβ hL hH hϑ hc₃
  have hle := bdryRd_withPhysical_le Rq hϑ hc₃ P V
  have hr := bdryRdOfRequests_pos (Rq.withPhysical ϑ c₃ hϑ hc₃) P V
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := two_mul_cuspPhysicalScale_le (bdryβdOfRequests Rq P V)
    (1000000 * P.Δ) (bdryH Rq P V) ϑ c₃
  have heps := cuspPhysicalScale_eps hβ hL hH hϑ hc₃
  refine ⟨by linarith, by linarith,
    bdryH_mul_bdryRd_lt (Rq.withPhysical ϑ c₃ hϑ hc₃) P V, by linarith, by linarith,
    ?_, by linarith⟩
  calc 20 * c₃ * bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V
      ≤ 20 * c₃ * cuspPhysicalScale (bdryβdOfRequests Rq P V) (1000000 * P.Δ)
          (bdryH Rq P V) ϑ c₃ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ < 1 / 1000000 := heps

end DifferentialGeometry.Geometry.Collapse

end
