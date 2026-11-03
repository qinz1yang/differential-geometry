module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterEdgeStrip

@[expose] public section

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem kernel_forms {Δ τ b' s' s Λ b : ℝ} (hnum : edgeStripNumericBounds Δ τ b' s' s Λ b) :
    0 < b' ∧ 0 < s' ∧ b' < 1 / 10000 ∧ s' < 1 / 10000 ∧ Λ < 1 / (1000000 * Δ) ∧
      Λ < s' / (100000000 * Δ ^ 2) ∧ b' < 1 / (1000000 * Δ) ∧ s < b' / 100000 ∧
      s < s' / 100000 ∧ b < s / 100000 ∧ b < b' / 100000 ∧ 0 < s ∧ 0 < b ∧ 0 < Λ := by
  obtain ⟨⟨hb', hb'W, hs', hs'W⟩, ⟨hs, hsl⟩, ⟨hΛ, hΛl⟩, ⟨hb, hbl⟩⟩ := hnum
  unfold coarseBorderBound at hb'W hs'W
  simp only [lt_min_iff] at hb'W hs'W hΛl
  have hmin : min s (min b' s') = s := by
    apply min_eq_left
    have := lt_min hb' hs'
    nlinarith
  rw [hmin] at hbl
  have hsb' : s < b' / 100000 := by
    have := min_le_left b' s'
    nlinarith
  have hss' : s < s' / 100000 := by
    have := min_le_right b' s'
    nlinarith
  have h1 : (1 : ℝ) / (1000000 * Δ) = 1 / (10 ^ 6 * Δ) := by norm_num
  have h2 : s' / (100000000 * Δ ^ 2) = s' / (10 ^ 8 * Δ ^ 2) := by norm_num
  refine ⟨hb', hs', by norm_num at hb'W ⊢; linarith [hb'W.2],
    by norm_num at hs'W ⊢; linarith [hs'W.2],
    by rw [h1]; exact hΛl.1, by rw [h2]; exact hΛl.2, by rw [h1]; exact hb'W.1.2, hsb', hss',
    by linarith, by linarith, hs, hb, hΛ⟩

section Out

variable {X : Type} [mX : MetricSpace X] {Y : Type} [mY : MetricSpace Y]

def KleinerLottProductApprox {p : X} {q : Y} {C β σ : ℝ} (hC : 0 ≤ C)
    (F : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) β)
    (G : KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) σ) (a : X) (c : ℝ) (hc : 0 < c)
    (Δ β' σ' : ℝ) : Prop :=
  ∃ Fa : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale c hc)
      (MetricSpace.scaledProduct inferInstance mY c hc) a
      (WithLp.toLp 2 ((0 : ℝ), (F.toFun a).snd)) β',
    (∀ x, @KleinerLottApprox.toFun X (WithLp 2 (ℝ × Y)) (mX.rescale c hc)
        (MetricSpace.scaledProduct inferInstance mY c hc) a _ β' Fa x =
      WithLp.toLp 2 (c * ((F.toFun x).fst - (F.toFun a).fst), (F.toFun x).snd)) ∧
    ∃ (L : ℝ) (hL : 0 ≤ L), 200 * Δ < L ∧ L = max (c * C) (200 * Δ + σ' / 100) ∧
      ∃ Ga : @KleinerLottApprox Y (Icc (0 : ℝ) L) (mY.rescale c hc) _ (F.toFun a).snd
          ⟨0, le_rfl, hL⟩ σ',
        @KleinerLottApprox.toFun Y (Icc (0 : ℝ) L) (mY.rescale c hc) _ _ _ σ' Ga
            (F.toFun a).snd = ⟨0, le_rfl, hL⟩ ∧
          ∀ z, z ≠ (F.toFun a).snd →
            (@KleinerLottApprox.toFun Y (Icc (0 : ℝ) L) (mY.rescale c hc) _ _ _ σ' Ga z).val =
              c * (G.toFun z).val

theorem kleinerLottProductApprox_of_numeric {p a : X} {q : Y} {Δ τ C b s b' s' Λ : ℝ} {ρ : X → ℝ}
    (hnum : edgeStripNumericBounds Δ τ b' s' s Λ b) (hρ : LipschitzWith (Real.toNNReal Λ) ρ)
    (hρp : ρ p = 1) (hρa : 0 < ρ a) (hΔ : 1 ≤ Δ) (hC : 0 ≤ C)
    (F : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) b)
    (G : KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) s)
    (hlength : 200 * Δ ≤ C) (ha : dist a p ≤ 101 * Δ) (hqa : dist (F.toFun a).snd q < 2 * b) :
    KleinerLottProductApprox hC F G a (ρ a)⁻¹ (inv_pos.mpr hρa) Δ b' s' := by
  obtain ⟨hb', hs', hsb', hss', hscale, hend, hbΔ, hσβ, hσσ, hβσ, hββ, -, -, hΛ⟩ :=
    kernel_forms hnum
  have hΛc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ.le
  have hclose : |ρ a - 1| ≤ 101 * Δ * Λ := by
    have hh := abs_scale_ratio_sub_one_le hρ (p := p) (a := a) (by rw [hρp]; norm_num)
    rw [hρp, div_one, div_one, hΛc] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left ha hΛ.le])
  obtain ⟨-, -, hFerror, hFdomain, hcontraction, hGdomain, hGerror⟩ :=
    edge_recenter_rescale_budgets hΔ hΛ.le hρa F.error_pos G.error_pos
      hb' hs' hsb' hss' hscale hend hbΔ hσβ hσσ hβσ hββ hclose
      dist_nonneg ha dist_nonneg hqa
  have hG := G.exists_recenterRescaleInterval_strict hC (F.toFun a).snd (inv_pos.mpr hρa) hs'
    (by linarith) hlength hcontraction hGdomain hGerror
  obtain ⟨L, hL, hstrict, hLeq, Ga, hGa0, hGav⟩ := hG
  exact ⟨F.recenterRescaleRealProduct a (inv_pos.mpr hρa) hFerror (by linarith) hFdomain,
    fun x => rfl, L, hL, hstrict, hLeq, Ga, hGa0, hGav⟩

theorem kleinerLottProductApprox_rescale {p a : X} {q : Y} {Δ τ C b s b' s' Λ : ℝ} {ρ : X → ℝ}
    (hnum : edgeStripNumericBounds Δ τ b' s' s Λ b) (hρ : LipschitzWith (Real.toNNReal Λ) ρ)
    (hρpos : ∀ x, 0 < ρ x) (hΔ : 1 ≤ Δ) (hC : 0 ≤ C)
    (F : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
      p (WithLp.toLp 2 ((0 : ℝ), q)) b)
    (G : KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) s)
    (hlength : 200 * Δ ≤ C) (ha : dist a p ≤ 101 * Δ * ρ p)
    (hqa : dist (@KleinerLottApprox.toFun X (WithLp 2 (ℝ × Y))
      (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p _ b F a).snd q < 2 * b) :
    @KleinerLottProductApprox X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) Y mY p q C b s hC F G a
        (ρ a / ρ p)⁻¹ (inv_pos.mpr (div_pos (hρpos a) (hρpos p))) Δ b' s' ∧
      (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).rescale (ρ a / ρ p)⁻¹
          (inv_pos.mpr (div_pos (hρpos a) (hρpos p))) =
        mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a)) := by
  have hr := @lipschitzWith_normalized_scale X mX ρ (Real.toNNReal Λ) hρ p (hρpos p)
  have hra : @dist X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).toDist a p ≤ 101 * Δ := by
    rw [MetricSpace.rescale_dist, ← div_eq_inv_mul, div_le_iff₀ (hρpos p)]
    exact ha
  exact ⟨@kleinerLottProductApprox_of_numeric X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) Y mY p a q Δ τ C
    b s b' s' Λ (fun x => ρ x / ρ p) hnum hr (div_self (hρpos p).ne')
    (div_pos (hρpos a) (hρpos p)) hΔ hC F G hlength hra hqa,
    mX.rescale_inv_ratio (hρpos p) (hρpos a)⟩

end Out

theorem ClosedFamilyInstanceAtRegister.exists_edge_model_of_mem_edge_centres {K : ℕ} {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U.withEdgeStripBounds)
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) (j : M.X) (hj : j ∈ F.family.edge.centres) :
    ∃ (Y : Type) (mY : MetricSpace Y) (q : Y) (C : ℝ) (hC : 0 ≤ C),
      200 * R.later.excl.Δ < C ∧
      Nonempty (@KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
        (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j (WithLp.toLp 2 ((0 : ℝ), q))
        R.later.split.b) ∧
      Nonempty (@KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩ R.later.err.s) ∧
      ∀ (Fj : @KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
          (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j (WithLp.toLp 2 ((0 : ℝ), q))
          R.later.split.b)
        (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩ R.later.err.s)
        (a : M.X), dist a j ≤ 101 * R.later.excl.Δ * F.ρ j →
        dist (@KleinerLottApprox.toFun M.X (WithLp 2 (ℝ × Y))
          (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j _ R.later.split.b Fj a).snd q <
            2 * R.later.split.b →
        @KleinerLottProductApprox M.X (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) Y mY j q C
          R.later.split.b R.later.err.s hC Fj Gj a (F.ρ a / F.ρ j)⁻¹
          (inv_pos.mpr (div_pos (F.ρ_pos a) (F.ρ_pos j))) R.later.excl.Δ R.later.err.wk.b'
          R.later.err.wk.s' := by
  obtain ⟨Y, mY, q, C, hC, hCl, hF, hG⟩ := F.family.edge.strong j hj
  have hΔ : 1 ≤ R.later.excl.Δ := by
    have := R.later.Δ_gt
    have := le_max_left (10 ^ 6 : ℝ)
      (max (100 / R.later.excl.β₂) (T.ΔLow R.stage R.later.circle R.later.excl.β₃ R.later.excl.β₂))
    norm_num at *
    linarith
  exact ⟨Y, mY, q, C, hC, hCl, hF, hG, fun Fj Gj a ha hqa =>
    (@kleinerLottProductApprox_rescale M.X M.mX Y mY j a q _ _ _ _ _ _ _ _ F.ρ (R.numeric_of_below h)
      F.family.lipschitz_scale F.ρ_pos hΔ hC Fj Gj hCl.le ha hqa).1⟩

theorem ClosedFamilyInstanceDensity.exists_edge_model_of_mem_edge_centres {K : ℕ} {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U.withEdgeStripBounds)
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceDensity K R M δ εr Λz) (j : M.X) (hj : j ∈ F.family.edge.centres) :
    ∃ (Y : Type) (mY : MetricSpace Y) (q : Y) (C : ℝ) (hC : 0 ≤ C),
      200 * R.later.excl.Δ < C ∧
      Nonempty (@KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
        (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j (WithLp.toLp 2 ((0 : ℝ), q))
        R.later.split.b) ∧
      Nonempty (@KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩ R.later.err.s) ∧
      ∀ (Fj : @KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
          (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j (WithLp.toLp 2 ((0 : ℝ), q))
          R.later.split.b)
        (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩ R.later.err.s)
        (a : M.X), dist a j ≤ 101 * R.later.excl.Δ * F.ρ j →
        dist (@KleinerLottApprox.toFun M.X (WithLp 2 (ℝ × Y))
          (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j _ R.later.split.b Fj a).snd q <
            2 * R.later.split.b →
        @KleinerLottProductApprox M.X (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) Y mY j q C
          R.later.split.b R.later.err.s hC Fj Gj a (F.ρ a / F.ρ j)⁻¹
          (inv_pos.mpr (div_pos (F.ρ_pos a) (F.ρ_pos j))) R.later.excl.Δ R.later.err.wk.b'
          R.later.err.wk.s' :=
  F.toUnorientedInstance.exists_edge_model_of_mem_edge_centres h j hj

end DifferentialGeometry.Geometry.Collapse
