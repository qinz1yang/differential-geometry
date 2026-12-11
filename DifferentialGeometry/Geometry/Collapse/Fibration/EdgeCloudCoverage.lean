module

public import DifferentialGeometry.Analysis.Calculus.GraphCoverageAdapters
public import DifferentialGeometry.Analysis.Calculus.Scaling
public import DifferentialGeometry.Analysis.Normed.Affine.AffineSubspace
public import DifferentialGeometry.Geometry.Metric.Approximation.GraphCoverage
public import DifferentialGeometry.Geometry.Collapse.Fibration.FullMarkerContributors
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Topology ENNReal Manifold
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)


section OwnCoordinate

variable {κ : Type*}

def blockAxisCoord (τ : κ) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp
    ((WithLp.fstL 2 ℝ ℝ² ℝ).comp (PiLp.proj 2 (fun _ : κ => WithLp 2 (ℝ² × ℝ)) τ))

theorem blockAxisCoord_apply (τ : κ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²)) :
    blockAxisCoord τ z = (z τ).fst 0 :=
  rfl

theorem norm_blockAxisCoord_le [Fintype κ] (τ : κ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²)) :
    ‖blockAxisCoord τ z‖ ≤ ‖z‖ := by
  rw [blockAxisCoord_apply]
  calc ‖(z τ).fst 0‖ ≤ ‖(z τ).fst‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖z τ‖ := WithLp.norm_fst_le (x := z τ)
    _ ≤ ‖z‖ := PiLp.norm_apply_le _ _

theorem blockAxisCoord_axis (τ : κ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²)) {a m : ℝ}
    (hz : z τ = WithLp.toLp 2 (planeAxis a, m)) : blockAxisCoord τ z = a := by
  rw [blockAxisCoord_apply, hz, planeAxis_apply]
  simp

end OwnCoordinate

section Coverage

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem localization (hΔ : 1 ≤ Δ) (j : L.edge.finite_centres.toFinset) {p q : X}
    (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hηp : |L.edge.coord j.1 p| ≤ 7 * Δ)
    (htp : cgpHeight L p ≤ 8 * Δ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1 / 100)
    (hpq : dist (cgpProjMap L Z (cgpEdgeProjectionTags L Z) q) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) ≤
      R * ρ j.1) :
    q ∈ ball j.1 (100 * Δ * ρ j.1) ∧
      |L.edge.coord j.1 q - L.edge.coord j.1 p| < Δ / 10 ∧ |L.edge.coord j.1 q| < 8 * Δ := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hrj := hρ j.1
  have hΔ0 : 0 < Δ := by linarith
  have hcutp : L.edge.cutoff j.1 p = 1 :=
    L.edge.cutoff_eq_one_of_le hΔ0 hj hp (by linarith) htp
  obtain ⟨e', he'def⟩ : ∃ e', e' = (R + 1 / 100) / 2 := ⟨_, rfl⟩
  have he'0 : 0 < e' := by rw [he'def]; linarith
  have he'R : R < e' := by rw [he'def]; linarith
  have he'1 : e' < 1 / 100 := by rw [he'def]; linarith
  have hblk := dist_block_le_projMap L Z (edge_marker_mem_cgpEdgeProjectionTags L Z j) q p
  have hblk' : dist (WithLp.toLp 2 ((ρ j.1 * L.edge.cutoff j.1 q) •
      planeAxis (L.edge.coord j.1 q), ρ j.1 * L.edge.cutoff j.1 q))
      (WithLp.toLp 2 ((ρ j.1 * 1) • planeAxis (L.edge.coord j.1 p), ρ j.1 * 1)) <
        ρ j.1 * e' := by
    rw [← hcutp]
    exact lt_of_le_of_lt (hblk.trans hpq)
      ((mul_lt_mul_of_pos_right he'R hrj).trans_eq (mul_comm _ _))
  rw [WithLp.prod_dist_smul hrj, one_smul] at hblk'
  have hd : dist (WithLp.toLp 2 (L.edge.cutoff j.1 q • planeAxis (L.edge.coord j.1 q),
      L.edge.cutoff j.1 q)) (WithLp.toLp 2 (planeAxis (L.edge.coord j.1 p), (1 : ℝ))) < e' :=
    lt_of_mul_lt_mul_left hblk' hrj.le
  have hA : ‖planeAxis (L.edge.coord j.1 p)‖ ≤ 7 * Δ := by
    rw [norm_planeAxis]; exact hηp
  obtain ⟨hζ, hv⟩ := DifferentialGeometry.Geometry.Metric.norm_coordinate_sub_lt_of_block_dist he'0 (by linarith) hA hd
  rw [← map_sub, norm_planeAxis] at hv
  have hloc := marker_localization_lt he'0.le he'1 hΔ le_rfl
  have hv' : |L.edge.coord j.1 q - L.edge.coord j.1 p| < Δ / 10 := hv.trans hloc
  have hcutq_ne : L.edge.cutoff j.1 q ≠ 0 := by
    intro h
    rw [h] at hζ
    linarith
  have hdom := cgpMarkerCutoff_ne_zero L hΔ0 (.inr (.inr j)) q hcutq_ne
  have hdom' : q ∈ ball j.1 (100 * Δ * ρ j.1) := hdom
  have hqη : |L.edge.coord j.1 q| < 8 * Δ := by
    have := abs_sub_abs_le_abs_sub (L.edge.coord j.1 q) (L.edge.coord j.1 p)
    linarith
  exact ⟨hdom', hv', hqη⟩

theorem blockAxisCoord_projMap (j : L.edge.finite_centres.toFinset) {q : X}
    (hq : L.edge.cutoff j.1 q = 1) :
    blockAxisCoord (cgpEdgeBlockTag L Z j) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) q) =
      ρ j.1 * L.edge.coord j.1 q := by
  apply blockAxisCoord_axis _ _ (m := ρ j.1 * 1)
  rw [cgpProjMap_apply_of_mem L Z (a := cgpEdgeBlockTag L Z j) (edge_marker_mem_cgpEdgeProjectionTags L Z j) q]
  change WithLp.toLp 2 ((ρ j.1 * L.edge.cutoff j.1 q) • planeAxis (L.edge.coord j.1 q),
    ρ j.1 * L.edge.cutoff j.1 q) = _
  rw [hq, mul_one, ← map_smul, smul_eq_mul]

theorem closed_test (hΔ : 1 ≤ Δ) (j : L.edge.finite_centres.toFinset)
    (Φ : ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) (hsm : ContDiff ℝ 2 Φ)
    (hown : ∀ a, Φ a (cgpEdgeBlockTag L Z j) = WithLp.toLp 2 (planeAxis a, 1)) {Cd eg : ℝ}
    (hCd : 0 ≤ Cd) (heg : 0 ≤ eg) (hD2 : ∀ a, ‖iteratedFDeriv ℝ 2 Φ a‖ ≤ Cd)
    (hEG : ∀ x ∈ ball j.1 (100 * Δ * ρ j.1), |L.edge.coord j.1 x| ≤ 8 * Δ →
      cgpHeight L x ≤ 8 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap L Z (cgpEdgeProjectionTags L Z) x - Φ (L.edge.coord j.1 x)‖ < eg)
    (hsec : ∀ u : ℝ, |u| < 17 / 2 * Δ → ∃ q : X, L.edge.coord j.1 q = u ∧
      cgpHeight L q < Δ / 100 ∧ dist q j.1 < 10 * Δ * ρ j.1)
    {p : X} (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hηp : |L.edge.coord j.1 p| ≤ 7 * Δ)
    (htp : cgpHeight L p ≤ 7 * Δ) {R r : ℝ} (hR : R < 1 / 100) (hr : 0 < r)
    (hrR : r ≤ R * ρ j.1) :
    hausdorffEDist (cgpProjMap L Z (cgpEdgeProjectionTags L Z) '' edgeCloudSet L 8 ∩
        closedBall (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) r)
      ((AffineSubspace.mk' (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p)
          (LinearMap.range (fderiv ℝ Φ (L.edge.coord j.1 p) :
            ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) :
          Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) ∩
        closedBall (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) r) ≤
      ENNReal.ofReal (3 * (2 * (ρ j.1 * eg) + Cd / ρ j.1 * r ^ 2 / 2)) := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hrj := hρ j.1
  have hΔ0 : 0 < Δ := by linarith
  have hR0 : 0 ≤ R := by
    by_contra h
    have : R * ρ j.1 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) hrj
    linarith
  have hcutp : L.edge.cutoff j.1 p = 1 :=
    L.edge.cutoff_eq_one_of_le hΔ0 hj hp (by linarith) (show cgpHeight L p ≤ 8 * Δ by linarith)
  have hp8 : p ∈ edgeCloudSet L 8 := ⟨j, hp, by linarith, by linarith⟩
  have hPx := blockAxisCoord_projMap L Z j hcutp
  have hPΦ : ∀ u : ℝ, blockAxisCoord (cgpEdgeBlockTag L Z j)
      ((fun u : ℝ => ρ j.1 • Φ ((ρ j.1)⁻¹ • u)) u) = u := fun u => by
    change blockAxisCoord (cgpEdgeBlockTag L Z j) (ρ j.1 • Φ ((ρ j.1)⁻¹ • u)) = u
    rw [map_smul, blockAxisCoord_axis _ _ (hown _), smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hrj.ne', one_mul]
  have hHD := DifferentialGeometry.Geometry.Metric.Approximation.hausdorffDist_coordinate_graph_coverage_le (cgpProjMap L Z (cgpEdgeProjectionTags L Z))
    (fun q => ρ j.1 * L.edge.coord j.1 q)
    {q : X | q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |L.edge.coord j.1 q| ≤ 8 * Δ ∧
      cgpHeight L q ≤ 8 * Δ}
    (fun u : ℝ => ρ j.1 • Φ ((ρ j.1)⁻¹ • u)) (blockAxisCoord (cgpEdgeBlockTag L Z j))
    (norm_blockAxisCoord_le _) hPΦ (cgpProjMap L Z (cgpEdgeProjectionTags L Z) '' edgeCloudSet L 8)
    (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) ⟨p, hp8, rfl⟩ hr (div_nonneg hCd hrj.le)
    (mul_nonneg hrj.le heg)
    (fun u _ => (contDiff_smul_comp_inv_smul hsm (ρ j.1)).contDiffAt)
    (fun u _ => by
      rw [norm_iteratedFDeriv_smul_comp_inv_smul hrj hsm u, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hD2 _) (inv_nonneg.mpr hrj.le))
    (fun y hy => by
      obtain ⟨⟨q, hq8, rfl⟩, hyr⟩ := hy
      obtain ⟨-, -, -, htq⟩ := hq8
      have hloc := localization L Z hΔ j hp hηp (by linarith) hR0 hR
        ((mem_closedBall.mp hyr).trans hrR)
      obtain ⟨hq100, -, hqη⟩ := hloc
      have hcutq : L.edge.cutoff j.1 q = 1 :=
        L.edge.cutoff_eq_one_of_le hΔ0 hj hq100 hqη.le htq
      exact ⟨q, ⟨hq100, hqη.le, htq⟩, rfl, blockAxisCoord_projMap L Z j hcutq⟩)
    (fun q hq => by
      obtain ⟨hq100, hqη, htq⟩ := hq
      have h := hEG q hq100 hqη htq
      change dist (cgpProjMap L Z (cgpEdgeProjectionTags L Z) q)
        (ρ j.1 • Φ ((ρ j.1)⁻¹ • (ρ j.1 * L.edge.coord j.1 q))) ≤ ρ j.1 * eg
      rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hrj.ne', one_mul, dist_eq_norm]
      have he : cgpProjMap L Z (cgpEdgeProjectionTags L Z) q - ρ j.1 • Φ (L.edge.coord j.1 q) =
          ρ j.1 • ((ρ j.1)⁻¹ • cgpProjMap L Z (cgpEdgeProjectionTags L Z) q - Φ (L.edge.coord j.1 q)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hrj.ne', one_smul]
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hrj]
      exact mul_le_mul_of_nonneg_left h.le hrj.le)
    (fun u hu => by
      rw [hPx, mem_closedBall, Real.dist_eq] at hu
      have hu' : |(ρ j.1)⁻¹ * u - L.edge.coord j.1 p| ≤ R := by
        have he : (ρ j.1)⁻¹ * u - L.edge.coord j.1 p =
            (ρ j.1)⁻¹ * (u - ρ j.1 * L.edge.coord j.1 p) := by
          field_simp
        rw [he, abs_mul, abs_inv, abs_of_pos hrj, inv_mul_le_iff₀ hrj]
        linarith
      have hu8 : |(ρ j.1)⁻¹ * u| < 17 / 2 * Δ := by
        have := abs_sub_abs_le_abs_sub ((ρ j.1)⁻¹ * u) (L.edge.coord j.1 p)
        linarith
      obtain ⟨q, hqu, htq, hdq⟩ := hsec _ hu8
      have hq100 : q ∈ ball j.1 (100 * Δ * ρ j.1) := by
        rw [mem_ball]
        have : 0 < Δ * ρ j.1 := mul_pos hΔ0 hrj
        linarith
      have hqη : |L.edge.coord j.1 q| ≤ 8 * Δ := by
        rw [hqu]
        have := abs_sub_abs_le_abs_sub ((ρ j.1)⁻¹ * u) (L.edge.coord j.1 p)
        linarith
      have htq8 : cgpHeight L q ≤ 8 * Δ := by linarith
      refine ⟨q, ⟨hq100, hqη, htq8⟩, ?_, ⟨q, ⟨j, hq100, hqη, htq8⟩, rfl⟩⟩
      rw [hqu, ← mul_assoc, mul_inv_cancel₀ hrj.ne', one_mul])
  rw [hPx, fderiv_smul_comp_inv_smul hrj.ne' (hsm.differentiable (by norm_num) _),
    AffineSubspace.image_add_range_eq_affineSubspace] at hHD
  refine hausdorffEDist_le_ofReal ?_ ?_ inter_subset_right inter_subset_right hHD
  · exact ⟨⟨p, hp8, rfl⟩, mem_closedBall_self hr.le⟩
  · exact ⟨AffineSubspace.self_mem_mk' _ _, mem_closedBall_self hr.le⟩

theorem coverage_point (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) {Γ Sg eg Cd : ℝ} (hΓ : 0 < Γ) (hS : 0 < Sg)
    (hSΓ : Sg < Γ / 200) (hCd : 0 < Cd) (hSC : Cd * Sg < Γ ^ 3 / 100) (heg : 0 ≤ eg)
    (hegΓ : eg < Γ * Sg / 100) (j : L.edge.finite_centres.toFinset)
    (Φ : ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) (hsm : ContDiff ℝ 2 Φ)
    (hown : ∀ a, Φ a (cgpEdgeBlockTag L Z j) = WithLp.toLp 2 (planeAxis a, 1))
    (hD2 : ∀ a, ‖iteratedFDeriv ℝ 2 Φ a‖ ≤ Cd)
    (hEG : ∀ x ∈ ball j.1 (100 * Δ * ρ j.1), |L.edge.coord j.1 x| ≤ 8 * Δ →
      cgpHeight L x ≤ 8 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap L Z (cgpEdgeProjectionTags L Z) x - Φ (L.edge.coord j.1 x)‖ < eg)
    (hsec : ∀ u : ℝ, |u| < 17 / 2 * Δ → ∃ q : X, L.edge.coord j.1 q = u ∧
      cgpHeight L q < Δ / 100 ∧ dist q j.1 < 10 * Δ * ρ j.1)
    {p : X} (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hηp : |L.edge.coord j.1 p| ≤ 7 * Δ)
    (htp : cgpHeight L p ≤ 7 * Δ) {p' : X}
    (hp' : cgpProjMap L Z (cgpEdgeProjectionTags L Z) p' = cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) :
    hausdorffEDist (cgpProjMap L Z (cgpEdgeProjectionTags L Z) '' edgeCloudSet L 8 ∩
        ball (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) (Sg * ρ p' / Γ))
      ((AffineSubspace.mk' (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p)
          (LinearMap.range (fderiv ℝ Φ (L.edge.coord j.1 p) :
            ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) :
          Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) ∩
        ball (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) (Sg * ρ p' / Γ)) ≤
      ENNReal.ofReal (Γ * (Sg * ρ p')) := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hrj := hρ j.1
  have hΔ0 : 0 < Δ := by linarith
  have hcutp : L.edge.cutoff j.1 p = 1 :=
    L.edge.cutoff_eq_one_of_le hΔ0 hj hp (by linarith) (show cgpHeight L p ≤ 8 * Δ by linarith)
  have hp8 : p ∈ edgeCloudSet L 8 := ⟨j, hp, by linarith, by linarith⟩
  have hmk : 0 < cgpMarker L Z (.inr (.inr j)) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) p') := by
    rw [hp', cgpMarker_projMap L Z (edge_marker_mem_cgpEdgeProjectionTags L Z j)]
    have hblk : cgpMarker L Z (.inr (.inr j)) (cgpGlobalMap L Z p) =
        ρ j.1 * L.edge.cutoff j.1 p := (cgpGlobalMap_edgeBlock L Z j p).2
    rw [hblk, hcutp, mul_one]
    exact hrj
  obtain ⟨hAS, -, -, -⟩ := edge_cloud_scale L Z hΔ hΛ hsmall
  obtain ⟨hρ1, hρ2⟩ := hAS j p' hmk
  obtain ⟨rh, hrh⟩ : ∃ rh, rh = Sg * ρ p' / ρ j.1 := ⟨_, rfl⟩
  have hrh1 : 3 * Sg / 4 ≤ rh := by
    rw [hrh, le_div_iff₀ hrj]
    nlinarith
  have hrh2 : rh ≤ 5 * Sg / 4 := by
    rw [hrh, div_le_iff₀ hrj]
    nlinarith
  have hRh := test_radius_lt_of_parameters hΓ hSΓ hrh2
  have hRmax : Sg * ρ p' / Γ = rh / Γ * ρ j.1 := by
    rw [hrh]
    field_simp
  have hrr : ρ j.1 * rh = Sg * ρ p' := by
    rw [hrh]
    field_simp
  have hbud := coverage_budget_lt_half (r := rh) hΓ hS hCd hSC hegΓ (by linarith) (by linarith)
  have hRpos : 0 < rh / Γ * ρ j.1 := by
    have : 0 < rh := by linarith
    positivity
  rw [hRmax]
  refine le_trans (hausdorffEDist_ball_le_of_closedBall (x := cgpProjMap L Z (cgpEdgeProjectionTags L Z) p)
    (E := ENNReal.ofReal (3 * (2 * (ρ j.1 * eg) + Cd / ρ j.1 * (rh / Γ * ρ j.1) ^ 2 / 2)))
    ?_ (AffineSubspace.self_mem_mk' _ _) fun r hr hrR => ?_) ?_
  · exact ⟨p, hp8, rfl⟩
  · refine (closed_test L Z hΔ j Φ hsm hown hCd.le heg hD2 hEG hsec hp hηp htp hRh hr
      hrR.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : r ^ 2 ≤ (rh / Γ * ρ j.1) ^ 2 := pow_le_pow_left₀ hr.le hrR.le 2
    have h3 : Cd / ρ j.1 * r ^ 2 ≤ Cd / ρ j.1 * (rh / Γ * ρ j.1) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg hCd.le hrj.le)
    linarith
  · apply ENNReal.ofReal_le_ofReal
    have he : 3 * (2 * (ρ j.1 * eg) + Cd / ρ j.1 * (rh / Γ * ρ j.1) ^ 2 / 2) =
        ρ j.1 * (3 * (2 * eg + Cd * (rh / Γ) ^ 2 / 2)) := by
      field_simp
    rw [he]
    have h1 := mul_lt_mul_of_pos_left hbud hrj
    have h2 : ρ j.1 * (Γ / 2 * rh) = Γ / 2 * (Sg * ρ p') := by rw [← hrr]; ring
    have h3 : 0 ≤ Sg * ρ p' := by
      have := hρ p'
      positivity
    nlinarith

end Coverage

end DifferentialGeometry.Geometry.Collapse
