import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14StagedSTG
import DifferentialGeometry.Geometry.Collapse.BoundaryPacketsOutBFRSeqIdx
import DifferentialGeometry.Geometry.Collapse.BoundaryRegister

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

def C14StagedRequestsSTG.withBdryCaps_BSTG (R : C14StagedRequestsSTG) (ϑ₃ : ℝ) (hϑ₃ : 0 < ϑ₃) :
    C14StagedRequestsSTG :=
  { R with
    w := fun p => min (R.w p) (boundaryVolumeCap / 2)
    w_pos := fun p => lt_min (R.w_pos p) (half_pos boundaryVolumeCap_pos)
    vs := fun p => min (R.vs p) (ϑ₃ / 8)
    vs_pos := fun p => lt_min (R.vs_pos p) (by positivity) }

theorem C14StagedRequestsSTG.meets_of_withBdryCaps_BSTG {R : C14StagedRequestsSTG} {ϑ₃ : ℝ}
    {hϑ₃ : 0 < ϑ₃} {P : C14PreFinal} (h : (R.withBdryCaps_BSTG ϑ₃ hϑ₃).toC14.Meets P) :
    R.toC14.Meets P ∧ P.w ≤ boundaryVolumeCap / 2 ∧ P.vs ≤ ϑ₃ / 8 :=
  ⟨⟨h.γ_le, h.γc_le, h.βc_le, h.β₂_le, h.Δ_ge, h.σc_le, h.ε_le, h.μ_le, h.τ_le, h.s_le, h.b'_le,
    h.s'_le, h.Λ_le, h.w_le.trans (min_le_left _ _), h.b_le, h.σs_le,
    h.vs_le.trans (min_le_left _ _), h.ζ_le, h.β₁_le, h.cap_le, h.T_ge, h.e_le⟩,
    h.w_le.trans (min_le_right _ _), h.vs_le.trans (min_le_right _ _)⟩

structure C14BdryStagedRequestsBSTG where
  toSTG : C14StagedRequestsSTG
  βd : C14PreFinal → ℝ → ℝ
  εN : C14PreFinal → ℝ → ℝ
  rd : C14PreFinal → ℝ → ℝ → ℝ → ℝ
  H : C14PreFinal → ℝ → ℝ → ℝ → ℝ
  βd_pos : ∀ P V, 0 < βd P V
  εN_pos : ∀ P V, 0 < εN P V
  rd_pos : ∀ P V a e, 0 < rd P V a e

def C14BdryStagedRequestsBSTG.trivial : C14BdryStagedRequestsBSTG where
  toSTG := C14StagedRequestsSTG.trivial
  βd _ _ := 1
  εN _ _ := 1
  rd _ _ _ _ := 1
  H _ _ _ _ := 0
  βd_pos _ _ := one_pos
  εN_pos _ _ := one_pos
  rd_pos _ _ _ _ := one_pos

def C14BdryStagedRequestsBSTG.inf (R₁ R₂ : C14BdryStagedRequestsBSTG) :
    C14BdryStagedRequestsBSTG where
  toSTG := R₁.toSTG.inf R₂.toSTG
  βd P V := min (R₁.βd P V) (R₂.βd P V)
  εN P V := min (R₁.εN P V) (R₂.εN P V)
  rd P V a e := min (R₁.rd P V a e) (R₂.rd P V a e)
  H P V a e := max (R₁.H P V a e) (R₂.H P V a e)
  βd_pos P V := lt_min (R₁.βd_pos P V) (R₂.βd_pos P V)
  εN_pos P V := lt_min (R₁.εN_pos P V) (R₂.εN_pos P V)
  rd_pos P V a e := lt_min (R₁.rd_pos P V a e) (R₂.rd_pos P V a e)

def bdryβd_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) : ℝ :=
  min (Rq.βd P V) (P.β 1 / 2)

def bdryεN_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) : ℝ :=
  Rq.εN P V

def bdryH_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) : ℝ :=
  max 1 (Rq.H P V (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V))

def bdryRd_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) : ℝ :=
  min (Rq.rd P V (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V)) (1 / (200 * bdryH_BSTG Rq P V))

theorem bdryβd_pos_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) :
    0 < bdryβd_BSTG Rq P V :=
  lt_min (Rq.βd_pos P V) (half_pos P.β₁_pos)

theorem bdryβd_lt_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) :
    bdryβd_BSTG Rq P V < P.β 1 :=
  (min_le_right _ _).trans_lt (half_lt_self P.β₁_pos)

theorem bdryεN_pos_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) :
    0 < bdryεN_BSTG Rq P V :=
  Rq.εN_pos P V

theorem one_le_bdryH_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) :
    1 ≤ bdryH_BSTG Rq P V :=
  le_max_left _ _

theorem bdryRd_pos_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) :
    0 < bdryRd_BSTG Rq P V := by
  have hH : 0 < bdryH_BSTG Rq P V := one_pos.trans_le (one_le_bdryH_BSTG Rq P V)
  exact lt_min (Rq.rd_pos _ _ _ _) (div_pos one_pos (mul_pos (by norm_num) hH))

theorem bdryH_mul_bdryRd_lt_BSTG (Rq : C14BdryStagedRequestsBSTG) (P : C14PreFinal) (V : ℝ) :
    100 * bdryH_BSTG Rq P V * bdryRd_BSTG Rq P V < 1 := by
  have hH : 0 < bdryH_BSTG Rq P V := one_pos.trans_le (one_le_bdryH_BSTG Rq P V)
  have h1 : bdryRd_BSTG Rq P V ≤ 1 / (200 * bdryH_BSTG Rq P V) := min_le_right _ _
  have h2 : 100 * bdryH_BSTG Rq P V * (1 / (200 * bdryH_BSTG Rq P V)) = 1 / 2 := by
    field_simp
    ring
  calc 100 * bdryH_BSTG Rq P V * bdryRd_BSTG Rq P V
      ≤ 100 * bdryH_BSTG Rq P V * (1 / (200 * bdryH_BSTG Rq P V)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / 2 := h2
    _ < 1 := by norm_num

theorem eventually_bdry_ratio_sq_lt_BSTG {δ₀ X : ℝ} (hδ₀ : 0 < δ₀) (hX : 0 < X) :
    ∀ᶠ n : ℕ in atTop, 1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 < X := by
  have hc : 0 < min 1 (X / 2000) := lt_min one_pos (div_pos hX (by norm_num))
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine (hnR.eventually_ge_atTop (1 / (16 * min 1 (X / 2000)))).mono fun n hn => ?_
  have hn' : 1 / (16 * min 1 (X / 2000)) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hle := boundaryCounterexampleRatio_le_of_BDRY5 δ₀ hc (Nat.le_add_left 1 n)
    (one_le_sixteen_mul_of_ge_BDRY5 hc hn')
  have h0 := (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n)).le
  have h1 : min 1 (X / 2000) ≤ 1 := min_le_left _ _
  have h2 : min 1 (X / 2000) ≤ X / 2000 := min_le_right _ _
  have h3 : boundaryCounterexampleRatio δ₀ (n + 1) * boundaryCounterexampleRatio δ₀ (n + 1) ≤
      min 1 (X / 2000) * 1 := mul_le_mul hle (hle.trans h1) h0 hc.le
  rw [pow_two]
  linarith

theorem bdry_premise_mono_BSTG {δn w' r r' : ℝ} (hw' : 0 ≤ w') (hr : 0 ≤ r) (hrr : r ≤ r')
    (h : 1000 * δn ^ 2 < w' * min (1 / 2) (r / 4) ^ 2) :
    1000 * δn ^ 2 < w' * min (1 / 2) (r' / 4) ^ 2 := by
  have h0 : 0 ≤ min (1 / 2 : ℝ) (r / 4) := le_min (by norm_num) (by linarith)
  have hm : min (1 / 2 : ℝ) (r / 4) ≤ min (1 / 2) (r' / 4) := min_le_min le_rfl (by linarith)
  have hsq : min (1 / 2 : ℝ) (r / 4) ^ 2 ≤ min (1 / 2) (r' / 4) ^ 2 := pow_le_pow_left₀ h0 hm 2
  exact h.trans_le (mul_le_mul_of_nonneg_left hsq hw')

private def BdrySeqTail_BSTG (K : ℕ) (A : ℝ → ℝ) (δStar : ℝ) (Rq : C14BdryStagedRequestsBSTG)
    (P : C14PreFinal) : Prop :=
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < c14Lmax Rq.toSTG.toC14 P V ∧ Rq.toSTG.Lmax P V ≤ c14Lmax Rq.toSTG.toC14 P V ∧
        bdryβd_BSTG Rq P V ≤ Rq.βd P V ∧ bdryβd_BSTG Rq P V < P.β 1 ∧
        Rq.H P V (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V) ≤ bdryH_BSTG Rq P V ∧
        bdryRd_BSTG Rq P V ≤ Rq.rd P V (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V) ∧
        100 * bdryH_BSTG Rq P V * bdryRd_BSTG Rq P V < 1 ∧
        ∀ᶠ n in atTop,
          BoundaryPacketsOutBFR_BQ (W n) (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (c14Lmax Rq.toSTG.toC14 P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V) ∧
          1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
            P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) * min (1 / 2) (bdryRd_BSTG Rq P V / 4) ^ 2

theorem exists_bdry_staged_assignment_BSTG (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ (t : C14Tol) (ϑ₃ : ℝ), 0 < ϑ₃ → ∀ Rq : C14BdryStagedRequestsBSTG,
    ∃ P : C14PreFinal, P.toC14Tol = t ∧ Rq.toSTG.toC14.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < c14Lmax Rq.toSTG.toC14 P V ∧ Rq.toSTG.Lmax P V ≤ c14Lmax Rq.toSTG.toC14 P V ∧
        bdryβd_BSTG Rq P V ≤ Rq.βd P V ∧ bdryβd_BSTG Rq P V < P.β 1 ∧
        Rq.H P V (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V) ≤ bdryH_BSTG Rq P V ∧
        bdryRd_BSTG Rq P V ≤ Rq.rd P V (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V) ∧
        100 * bdryH_BSTG Rq P V * bdryRd_BSTG Rq P V < 1 ∧
        ∀ᶠ n in atTop,
          BoundaryPacketsOutBFR_BQ (W n) (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (c14Lmax Rq.toSTG.toC14 P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (bdryβd_BSTG Rq P V) (bdryεN_BSTG Rq P V) ∧
          1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
            P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) * min (1 / 2) (bdryRd_BSTG Rq P V / 4) ^ 2 := by
  obtain ⟨δStar, hδStar, a₂, ha₂, h0⟩ := lc88_boundary_packets_BFR_out_BQ_IDX4 K hK A hA
  refine ⟨δStar, hδStar, fun t ϑ₃ hϑ₃ Rq => ?_⟩
  change ∃ P : C14PreFinal, P.toC14Tol = t ∧ Rq.toSTG.toC14.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧ BdrySeqTail_BSTG K A δStar Rq P
  let S : C14StagedRequestsSTG := Rq.toSTG.withBdryCaps_BSTG ϑ₃ hϑ₃
  obtain ⟨p1, rfl, rfl, h1γ, h⟩ :=
    c14_stage_circ_FAM2b t ha₂ (S.γ_pos t) h0
  obtain ⟨p2, rfl, h2βc, h2γc, h⟩ := c14_stage_collar_STG p1
    (fun g => min (S.βc g.toC14PreCirc)
      (c14β₂Value_STG S g / 3))
    (fun g => lt_min (S.βc_pos _)
      (div_pos (c14β₂Value_pos_STG _ g) zero_lt_three))
    (S.γc_pos p1) h
  have h2 : p2.βc ≤ min p2.β₀ (min (S.β₂ p2.toGc_STG)
      (min (1 / 10000000) (p2.γT / 20))) / 3 :=
    h2βc.trans (min_le_right _ _)
  obtain ⟨p3, rfl, h3β₂, h3v, h⟩ :=
    c14_stage_excl_STG p2 (S.β₂_pos p2.toGc_STG) h
  have h3βc : 3 * p3.βc ≤ p3.β₂ := by
    rw [h3v]
    linarith only [h2]
  obtain ⟨p4, rfl, h4Δ, h⟩ :=
    c14_stage_scale_FAM2b p3 (S.Δ p3) h
  obtain ⟨p5, rfl, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s', h⟩ := c14_stage_edge_FAM2b p4
    (S.σc_pos p4) (S.ε_pos p4)
    (S.μ_pos p4) (S.τ_pos p4)
    (S.s_pos p4) (S.b'_pos p4)
    (S.s'_pos p4) h
  obtain ⟨p6, rfl, h6Λ, h⟩ :=
    c14_stage_lip_FAM2b p5 (S.Λ_pos p5) h
  obtain ⟨p7, rfl, h7w, h⟩ :=
    c14_stage_vol_FAM2b p6 (S.w_pos p6) h
  obtain ⟨p8, rfl, h8b, h⟩ :=
    c14_stage_split_FAM2b p7 (S.b_pos p7) h
  obtain ⟨p9, rfl, h9σs, h9vs, h⟩ := c14_stage_slim_FAM2b p8
    (S.σs_pos p8) (S.vs_pos p8)
    h
  obtain ⟨p10, rfl, h10ζ, h10β, h⟩ := c14_stage_beta_FAM2b p9
    (S.ζ_pos p9) (S.β₁_pos p9)
    h
  obtain ⟨p11, rfl, h11cap, h⟩ :=
    c14_stage_zero_FAM2b p10 (S.cap_pos p10) h
  obtain ⟨P, rfl, h12T, h12e, h⟩ := c14_stage_final_FAM2b p11
    (S.T p11) (S.e_pos p11) h
  have hM : (Rq.toSTG.withBdryCaps_BSTG ϑ₃ hϑ₃).toC14.Meets P :=
    ⟨h1γ, h2γc, h2βc.trans (min_le_left _ _), h3β₂, h4Δ, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s',
      h6Λ, h7w, h8b, h9σs, h9vs, h10ζ, h10β, h11cap, h12T, h12e⟩
  obtain ⟨hMR, hw2, hvs8⟩ := C14StagedRequestsSTG.meets_of_withBdryCaps_BSTG hM
  have hcap := boundaryVolumeCap_pos
  refine ⟨P, rfl, hMR, by rw [P.β_two]; exact h3βc,
    by linarith only [hw2, hcap], by linarith only [hvs8, hϑ₃], ?_⟩
  intro δ₀ hδ₀ hδ₀S W _ g B hcoll hder
  obtain ⟨V, hTV, δ, hδ, hδδ', hV⟩ := h δ₀ hδ₀ hδ₀S W g B hcoll hder
  have hw' : 0 < P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) :=
    div_pos P.w_pos
      (mul_pos two_pos (pow_pos (add_pos one_pos (mul_pos two_pos (inv_pos.mpr P.Λ_pos))) 3))
  have hr := bdryRd_pos_BSTG Rq P V
  have hX : 0 < P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) * min (1 / 2) (bdryRd_BSTG Rq P V / 4) ^ 2 :=
    mul_pos hw' (pow_pos (lt_min (half_pos one_pos) (div_pos hr (by norm_num))) 2)
  refine ⟨V, hTV, δ, hδ, hδδ', c14Lmax_gt Rq.toSTG.toC14 P V, c14Lmax_ge Rq.toSTG.toC14 P V,
    min_le_left _ _, bdryβd_lt_BSTG Rq P V, le_max_right _ _, min_le_left _ _,
    bdryH_mul_bdryRd_lt_BSTG Rq P V, ?_⟩
  exact (hV _ (c14Lmax_pos Rq.toSTG.toC14 P V) _ _ (bdryβd_pos_BSTG Rq P V)
    (bdryεN_pos_BSTG Rq P V)).and (eventually_bdry_ratio_sq_lt_BSTG hδ₀ hX)

end DifferentialGeometry.Geometry.Collapse
