module

public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalSections
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
public import DifferentialGeometry.Geometry.Collapse.Parameters
public import DifferentialGeometry.Topology.FixedPoint.NearIdentityHitsCenter
public import DifferentialGeometry.Topology.Maps.BijOn
public import DifferentialGeometry.Topology.Maps.Injective
public import DifferentialGeometry.Topology.ProperMap.CompactSupport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Function
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Collapse

section

open Set Metric Filter Function

section Patch

def markedPatch {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ) : Set H :=
  {w | w ∈ Z ∧ 9 / 10 * R < v w ∧ ‖u w‖ < 11 / 2 * ℓ * R}

def markedCondition {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ) : Set H :=
  {w | 9 / 10 * R < v w ∧ ‖u w‖ < 11 / 2 * ℓ * R}

end Patch

end

open DifferentialGeometry.Analysis

section Patch

theorem markedPatch_eq_inter {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ) :
    markedPatch Z u v R ℓ = Z ∩ markedCondition u v R ℓ := by
  ext w
  exact Iff.rfl

theorem isOpen_markedCondition {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ) :
    IsOpen (markedCondition u v R ℓ) :=
  (isOpen_lt continuous_const v.continuous).inter
    (isOpen_lt (continuous_norm.comp u.continuous) continuous_const)

theorem mapsTo_markedPatch {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) {R : ℝ} (ℓ : ℝ)
    (hR : 0 < R) : MapsTo (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)) := by
  intro w hw
  rw [mem_ball_zero_iff, smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR]
  linarith [hw.2.2]

end Patch

section Uniqueness

theorem sn_proximity {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → H} {C : Set E} (hC : Convex ℝ C) {Ω e δ R : ℝ} (hR : 0 < R)
    (hΦ : ∀ b ∈ C, DifferentiableAt ℝ Φ b) (hDΦ : ∀ b ∈ C, ‖fderiv ℝ Φ b‖ ≤ Ω)
    (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1) {w y x : H} {s a : E} (hs : s ∈ C) (ha : a ∈ C)
    (hy : ‖R⁻¹ • y - Φ s‖ ≤ e) (hx : ‖R⁻¹ • x - Φ a‖ ≤ e)
    (huy : u y = R • s) (huw : u w = R • a) (hwy : ‖w - y‖ ≤ δ * R) :
    ‖w - x‖ ≤ (2 * e + (1 + Ω) * δ) * R := by
  have hΩ0 : 0 ≤ Ω := (norm_nonneg _).trans (hDΦ a ha)
  have hsa : ‖s - a‖ ≤ δ := by
    have h1 : R • (s - a) = u (y - w) := by rw [map_sub, huy, huw, smul_sub]
    have h2 : R * ‖s - a‖ ≤ δ * R := by
      have := congrArg norm h1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at this
      rw [this]
      refine (u.le_opNorm _).trans ?_
      rw [norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hwy
    nlinarith
  have hΦsa : ‖Φ s - Φ a‖ ≤ Ω * δ :=
    (hC.norm_image_sub_le_of_norm_fderiv_le hΦ hDΦ ha hs).trans
      (mul_le_mul_of_nonneg_left hsa hΩ0)
  have hyx : ‖R⁻¹ • y - R⁻¹ • x‖ ≤ 2 * e + Ω * δ := by
    have hsplit : R⁻¹ • y - R⁻¹ • x = (R⁻¹ • y - Φ s) + (Φ s - Φ a) - (R⁻¹ • x - Φ a) := by abel
    rw [hsplit]
    have h1 := norm_sub_le ((R⁻¹ • y - Φ s) + (Φ s - Φ a)) (R⁻¹ • x - Φ a)
    have h2 := norm_add_le (R⁻¹ • y - Φ s) (Φ s - Φ a)
    linarith
  have hyx' : ‖y - x‖ ≤ (2 * e + Ω * δ) * R := by
    have h := hyx
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR] at h
    linarith
  calc ‖w - x‖ = ‖(w - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - y‖ + ‖y - x‖ := norm_add_le _ _
    _ ≤ δ * R + (2 * e + Ω * δ) * R := add_le_add hwy hyx'
    _ = (2 * e + (1 + Ω) * δ) * R := by ring

theorem sn_lt_quarter_radius {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → H} {C : Set E} (hC : Convex ℝ C) {Ω e ε S R rx : ℝ}
    (hR : 0 < R) (hΦ : ∀ b ∈ C, DifferentiableAt ℝ Φ b) (hDΦ : ∀ b ∈ C, ‖fderiv ℝ Φ b‖ ≤ Ω)
    (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1) {w y x : H} {s a : E} (hs : s ∈ C) (ha : a ∈ C)
    (hy : ‖R⁻¹ • y - Φ s‖ ≤ e) (hx : ‖R⁻¹ • x - Φ a‖ ≤ e)
    (huy : u y = R • s) (huw : u w = R • a) (hwy : ‖w - y‖ ≤ 25 / 12 * ε * S * R)
    (hΩ : 1 ≤ Ω) (hS : 0 < S) (he : e ≤ S / 1000) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (1000 * (Ω + 1))) (hrx : 9 / 20 * S * R ≤ rx) :
    ‖w - x‖ < S * R / 100 ∧ S * R / 100 < rx / 4 := by
  have h := sn_proximity hC hR hΦ hDΦ u hu hs ha hy hx huy huw
    (δ := 25 / 12 * ε * S) (by linarith)
  obtain ⟨h1, h2, -⟩ := one_sheet_proximity_budget hΩ hS hR he hε0 hε hrx
  refine ⟨lt_of_le_of_lt h ?_, h2⟩
  calc (2 * e + (1 + Ω) * (25 / 12 * ε * S)) * R = (2 * e + 25 / 12 * (1 + Ω) * ε * S) * R := by
        ring
    _ < S * R / 100 := h1

end Uniqueness

section Existence

private theorem exists_section_coordinate_eq {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} (f F' : M → H) (s : E → M)
    (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1) (ρ : M → ℝ) {R c r₀ : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (a : E)
    (hcont : ContinuousOn (fun b => f (s b)) (closedBall a r₀))
    (hsec : ∀ b ∈ closedBall a r₀, u (F' (s b)) = R • b)
    (herr : ∀ b ∈ closedBall a r₀, ‖f (s b) - F' (s b)‖ ≤ c * ρ (s b))
    (hρ : ∀ b ∈ closedBall a r₀, ρ (s b) ≤ 5 / 4 * R) (hsmall : 5 / 4 * c ≤ r₀) :
    ∃ b ∈ closedBall a r₀, u (f (s b)) = R • a := by
  have hr₀ : 0 ≤ r₀ := le_trans (by positivity) hsmall
  have hHc : ContinuousOn (fun b => R⁻¹ • u (f (s b))) (closedBall a r₀) :=
    continuousOn_const.smul (u.continuous.comp_continuousOn hcont)
  have hnear : ∀ b ∈ closedBall a r₀, ‖R⁻¹ • u (f (s b)) - b‖ ≤ r₀ := by
    intro b hb
    have hb' : b = R⁻¹ • u (F' (s b)) := by
      rw [hsec b hb, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    have h1 : ‖R⁻¹ • u (f (s b)) - b‖ = R⁻¹ * ‖u (f (s b) - F' (s b))‖ := by
      have h0 : R⁻¹ • u (f (s b)) - b = R⁻¹ • u (f (s b) - F' (s b)) := by
        rw [map_sub, smul_sub, ← hb']
      rw [h0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have h2 : ‖u (f (s b) - F' (s b))‖ ≤ c * (5 / 4 * R) :=
      (u.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
        ((herr b hb).trans (mul_le_mul_of_nonneg_left (hρ b hb) hc)))
    rw [h1, inv_mul_le_iff₀ hR]
    nlinarith
  obtain ⟨b, hb, hHb⟩ := DifferentialGeometry.Topology.FixedPoint.exists_eq_center_of_norm_sub_le
    (fun b => R⁻¹ • u (f (s b))) hr₀ hHc hnear
  refine ⟨b, hb, ?_⟩
  have h := congrArg (fun z => R • z) hHb
  simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using h

theorem marker_gt_of_err {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {M : Type*} (f F' : M → H) (v : H →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1)
    (ρ : M → ℝ) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) {p : M} (hvF : v (F' p) = R)
    (herr : ‖f p - F' p‖ ≤ c * ρ p) (hρ : ρ p ≤ 5 / 4 * R) (hsmall : 5 / 4 * c < 1 / 10) :
    9 / 10 * R < v (f p) := by
  have h1 : |v (f p) - v (F' p)| ≤ c * (5 / 4 * R) := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (v.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
      (herr.trans (mul_le_mul_of_nonneg_left hρ hc)))
  have h2 := neg_abs_le (v (f p) - v (F' p))
  rw [hvF] at h1 h2
  nlinarith

theorem markedPatch_exists {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} (Z : Set H) (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1)
    (v : H →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1) (f F' : M → H) (s : E → M) (ρ : M → ℝ) (B6 : Set M)
    {R ℓ c r₀ : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hsmall : 5 / 4 * c ≤ r₀)
    (hsmall' : 5 / 4 * c < 1 / 10) {a : E} (ha : a ∈ ball (0 : E) (11 / 2 * ℓ))
    (hcont : ContinuousOn (fun b => f (s b)) (closedBall a r₀))
    (hsec : ∀ b ∈ closedBall a r₀, u (F' (s b)) = R • b ∧ v (F' (s b)) = R)
    (herr : ∀ b ∈ closedBall a r₀, ‖f (s b) - F' (s b)‖ ≤ c * ρ (s b))
    (hρ : ∀ b ∈ closedBall a r₀, ρ (s b) ≤ 5 / 4 * R)
    (hplat : ∀ b ∈ closedBall a r₀, s b ∈ B6 ∧ f (s b) ∈ Z) :
    ∃ p ∈ B6, f p ∈ markedPatch Z u v R ℓ ∧ (R⁻¹ • u) (f p) = a := by
  obtain ⟨b, hb, hub⟩ := exists_section_coordinate_eq f F' s u hu ρ hR hc a hcont
    (fun b hb => (hsec b hb).1) herr hρ hsmall
  refine ⟨s b, (hplat b hb).1, ⟨(hplat b hb).2,
    marker_gt_of_err f F' v hv ρ hR hc (hsec b hb).2 (herr b hb) (hρ b hb) hsmall', ?_⟩, ?_⟩
  · rw [hub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    rw [mem_ball_zero_iff] at ha
    nlinarith
  · rw [smul_apply, hub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

end Existence

section Assembly

theorem marked_patch_chart {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} (Z : Set H) (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1)
    (v : H →L[ℝ] ℝ) {R ℓ : ℝ} (hR : 0 < R) (f : M → H) (B6 : Set M)
    (hgraph : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∃ (x : H) (ρ R₀ m s : ℝ) (L : Submodule ℝ H)
      (g : L → Lᗮ), (∀ v' ∈ L, m * ‖v'‖ ≤ ‖u v'‖) ∧ s < m ∧
      Module.finrank ℝ L = Module.finrank ℝ E ∧ ContDiffOn ℝ ∞ g (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ g t‖ ≤ s) ∧
      Z ∩ ball x ρ =
        {z | ∃ t ∈ ball (0 : L) R₀, z = x + orthogonalCoordinateSum L (t, g t)} ∩ ball x ρ ∧
      ∀ w ∈ markedPatch Z u v R ℓ, (R⁻¹ • u) w = a → w ∈ ball x ρ)
    (hex : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ),
      ∃ p ∈ B6, f p ∈ markedPatch Z u v R ℓ ∧ (R⁻¹ • u) (f p) = a) :
    BijOn (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)) ∧
    (∀ w ∈ markedPatch Z u v R ℓ, ∃ p ∈ B6, f p = w) ∧
    ∃ φ : E → H, ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * ℓ)) ∧
      InvOn φ (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)) ∧
      MapsTo φ (ball 0 (11 / 2 * ℓ)) (markedPatch Z u v R ℓ) ∧
      ∀ K ⊆ ball (0 : E) (11 / 2 * ℓ), IsCompact K →
        IsCompact (markedPatch Z u v R ℓ ∩ (R⁻¹ • u) ⁻¹' K) := by
  set V := markedPatch Z u v R ℓ with hV
  have hmapsV := mapsTo_markedPatch Z u v ℓ hR
  have hVZ : V ⊆ Z := fun w hw => hw.1
  have hinj : InjOn (R⁻¹ • u) V := by
    refine DifferentialGeometry.Topology.injOn_of_local_injOn V Z hVZ _ fun w hw => ?_
    obtain ⟨x, ρ, R₀, m, s, L, g, hm, hsm, -, hg, hDg, hZ, hball⟩ := hgraph _ (hmapsV hw)
    refine ⟨x, ρ, ?_, fun w' hw' h => hball w' hw' h⟩
    have hu' := injOn_zeroSet_inter_ball_of_graph Z L u hu hm hsm g
      (fun t ht => (hg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp)) hDg x hZ
    intro w₁ h₁ w₂ h₂ h12
    refine hu' h₁ h₂ ?_
    have h := congrArg (fun z => R • z) h12
    simpa only [smul_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      using h
  obtain ⟨hbij, hexh⟩ := DifferentialGeometry.Topology.bijOn_and_exhaustion V (R⁻¹ • u) _ f B6 hinj hmapsV hex
  have hloc : ∀ w ∈ Z ∩ markedCondition u v R ℓ, ∃ U : Set E, IsOpen U ∧ (R⁻¹ • u) w ∈ U ∧
      ∃ γ : E → H, ContDiffOn ℝ ∞ γ U ∧ (∀ b ∈ U, γ b ∈ Z ∧ (R⁻¹ • u) (γ b) = b) ∧
        γ ((R⁻¹ • u) w) = w := by
    intro w hw
    rw [← markedPatch_eq_inter] at hw
    obtain ⟨x, ρ, R₀, m, s, L, g, hm, hsm, hdim, hg, hDg, hZ, hball⟩ := hgraph _ (hmapsV hw)
    exact exists_local_section_of_graph Z L u hu hR hm hsm hdim g hg hDg x hZ
      ⟨hw.1, hball w hw rfl⟩
  rw [hV, markedPatch_eq_inter] at hbij
  obtain ⟨φ, hφ, hinvφ, hmapsφ⟩ := DifferentialGeometry.Analysis.exists_smooth_inverse_of_local_sections Z _
    (isOpen_markedCondition u v R ℓ) (R⁻¹ • u) _ isOpen_ball hbij hloc
  rw [← markedPatch_eq_inter] at hinvφ hmapsφ hbij
  refine ⟨hbij, hexh, φ, hφ, hinvφ, hmapsφ, fun K hKD hK => ?_⟩
  exact DifferentialGeometry.Topology.isCompact_inter_preimage V _ _ φ hφ.continuousOn hinvφ hmapsφ hKD hK

theorem existence_all {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} (Z : Set H) (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1)
    (v : H →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1) (f F' : M → H) (s : E → M) (ρ : M → ℝ) (B6 : Set M)
    {R ℓ c r₀ : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hsmall : 5 / 4 * c ≤ r₀)
    (hsmall' : 5 / 4 * c < 1 / 10)
    (hcont : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ContinuousOn (fun b => f (s b)) (closedBall a r₀))
    (hsec : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀,
      u (F' (s b)) = R • b ∧ v (F' (s b)) = R)
    (herr : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀,
      ‖f (s b) - F' (s b)‖ ≤ c * ρ (s b))
    (hρ : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀, ρ (s b) ≤ 5 / 4 * R)
    (hplat : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀, s b ∈ B6 ∧ f (s b) ∈ Z) :
    ∀ a ∈ ball (0 : E) (11 / 2 * ℓ),
      ∃ p ∈ B6, f p ∈ markedPatch Z u v R ℓ ∧ (R⁻¹ • u) (f p) = a := fun a ha =>
  markedPatch_exists Z u hu v hv f F' s ρ B6 hR hc hsmall hsmall' ha (hcont a ha) (hsec a ha)
    (herr a ha) (hρ a ha) (hplat a ha)

theorem one_sheet {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} (Z : Set H) (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1) (v : H →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1)
    {R ℓ Ω e ε S c r₀ : ℝ} (hR : 0 < R) (hΩ : 1 ≤ Ω) (hS : 0 < S) (he : e ≤ S / 1000)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (1000 * (Ω + 1)))
    (Φ : E → H) {C : Set E} (hC : Convex ℝ C) (hΦ : ∀ b ∈ C, DifferentiableAt ℝ Φ b)
    (hDΦ : ∀ b ∈ C, ‖fderiv ℝ Φ b‖ ≤ Ω) (x : E → H) (rx ρ : E → ℝ)
    (hxC : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), a ∈ C ∧ ‖R⁻¹ • x a - Φ a‖ ≤ e ∧
      9 / 20 * S * R ≤ rx a ∧ rx a / 4 ≤ ρ a)
    (hgraph : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∃ (R₀ m sl : ℝ) (L : Submodule ℝ H)
      (g : L → Lᗮ), (∀ v' ∈ L, m * ‖v'‖ ≤ ‖u v'‖) ∧ sl < m ∧
      Module.finrank ℝ L = Module.finrank ℝ E ∧ ContDiffOn ℝ ∞ g (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ g t‖ ≤ sl) ∧
      Z ∩ ball (x a) (ρ a) =
        {z | ∃ t ∈ ball (0 : L) R₀, z = x a + orthogonalCoordinateSum L (t, g t)} ∩
          ball (x a) (ρ a))
    (hMW : ∀ w ∈ markedPatch Z u v R ℓ, ∃ (y : H) (sw : E), sw ∈ C ∧
      ‖R⁻¹ • y - Φ sw‖ ≤ e ∧ u y = R • sw ∧ ‖w - y‖ ≤ 25 / 12 * ε * S * R)
    (f F' : M → H) (sec : E → M) (ρM : M → ℝ) (B6 : Set M) (hc : 0 ≤ c)
    (hsmall : 5 / 4 * c ≤ r₀) (hsmall' : 5 / 4 * c < 1 / 10)
    (hcont : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ),
      ContinuousOn (fun b => f (sec b)) (closedBall a r₀))
    (hsec : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀,
      u (F' (sec b)) = R • b ∧ v (F' (sec b)) = R)
    (herr : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀,
      ‖f (sec b) - F' (sec b)‖ ≤ c * ρM (sec b))
    (hρ : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀, ρM (sec b) ≤ 5 / 4 * R)
    (hplat : ∀ a ∈ ball (0 : E) (11 / 2 * ℓ), ∀ b ∈ closedBall a r₀,
      sec b ∈ B6 ∧ f (sec b) ∈ Z) :
    BijOn (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)) ∧
    (∀ w ∈ markedPatch Z u v R ℓ, ∃ p ∈ B6, f p = w) ∧
    ∃ φ : E → H, ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * ℓ)) ∧
      InvOn φ (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)) ∧
      MapsTo φ (ball 0 (11 / 2 * ℓ)) (markedPatch Z u v R ℓ) ∧
      ∀ K ⊆ ball (0 : E) (11 / 2 * ℓ), IsCompact K →
        IsCompact (markedPatch Z u v R ℓ ∩ (R⁻¹ • u) ⁻¹' K) := by
  have hex := existence_all Z u hu v hv f F' sec ρM B6 hR hc hsmall hsmall' hcont
    hsec herr hρ hplat
  refine marked_patch_chart Z u hu v hR f B6 (fun a ha => ?_) hex
  obtain ⟨haC, hxa, hrx, hrρ⟩ := hxC a ha
  obtain ⟨R₀, m, sl, L, g, hm, hsm, hdim, hg, hDg, hZ⟩ := hgraph a ha
  refine ⟨x a, ρ a, R₀, m, sl, L, g, hm, hsm, hdim, hg, hDg, hZ, fun w hw hwa => ?_⟩
  obtain ⟨y, sw, hsw, hy, huy, hwy⟩ := hMW w hw
  have huw : u w = R • a := by
    have h := congrArg (fun z => R • z) hwa
    simpa only [smul_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using h
  obtain ⟨h1, h2⟩ := sn_lt_quarter_radius hC hR hΦ hDΦ u hu hsw haC hy hxa huy huw hwy hΩ hS
    he hε0 hε hrx
  rw [mem_ball, dist_eq_norm]
  linarith

end Assembly

end DifferentialGeometry.Geometry.Collapse
