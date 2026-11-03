module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy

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

def coarseBorderBound (Δ τ : ℝ) : ℝ :=
  min (min (τ * Δ / 10 ^ 9) (1 / (10 ^ 6 * Δ))) (1 / 10 ^ 4)

theorem coarseBorderBound_pos {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) : 0 < coarseBorderBound Δ τ := by
  unfold coarseBorderBound
  exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)

def edgeStripNumericBounds (Δ τ b' s' s Λ b : ℝ) : Prop :=
  (0 < b' ∧ b' < coarseBorderBound Δ τ ∧ 0 < s' ∧ s' < coarseBorderBound Δ τ) ∧
    (0 < s ∧ s < 1 / 10 ^ 5 * min b' s') ∧
    (0 < Λ ∧ Λ < min (1 / (10 ^ 6 * Δ)) (s' / (10 ^ 8 * Δ ^ 2))) ∧
    (0 < b ∧ b < 1 / 10 ^ 5 * min s (min b' s'))

def ClosedStaticThresholds.withEdgeStripBounds {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ClosedStaticThresholds D :=
  { U with
    coarseBorderBound := fun st ci ex co bd => min (U.coarseBorderBound st ci ex co bd) (posOr (Collapse.coarseBorderBound ex.Δ bd.τ))
    coarseBorderBound_pos := fun st ci ex co bd => lt_min (U.coarseBorderBound_pos st ci ex co bd) (posOr_pos _)
    splitUp := fun st ci ex er sc => min (U.splitUp st ci ex er sc) (posOr (er.s / 10 ^ 5))
    splitUp_pos := fun st ci ex er sc => lt_min (U.splitUp_pos st ci ex er sc) (posOr_pos _) }

theorem ClosedStaticThresholds.with_edge_strip_bounds_below {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ClosedStrategyBelow U.withEdgeStripBounds U where
  threshold_le_threeSplittingExclusionThreshold := le_rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  β₂Up_le := fun _ _ _ => le_rfl
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => le_rfl
  coarseBorderScale_le := fun _ _ _ _ _ => min_le_left _ _
  endpointUp_le := fun _ _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => le_rfl
  splitUp_le := fun _ _ _ _ _ => min_le_left _ _
  β₁Up_le := fun _ _ _ _ _ _ => le_rfl
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl
  LmaxLow_ge := fun _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

theorem ClosedStaticRegister.numeric_of_below {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U.withEdgeStripBounds)
    (R : ClosedStaticRegister D T) :
    edgeStripNumericBounds R.later.excl.Δ R.later.err.bd.τ R.later.err.wk.b' R.later.err.wk.s'
      R.later.err.s R.later.scale.Λ R.later.split.b := by
  have hΔ := R.later.Δ_pos
  have hτ := R.later.τ_pos
  have hs := R.later.s_pos
  have hb' := R.later.b'_pos
  have hs' := R.later.s'_pos
  have hΛ := R.later.Λ_pos
  have hW : T.coarseBorderBound R.stage R.later.circle R.later.excl R.later.err.co R.later.err.bd ≤
      coarseBorderBound R.later.excl.Δ R.later.err.bd.τ := by
    refine (h.coarseBorderScale_le _ _ _ _ _).trans ?_
    change min _ (posOr (coarseBorderBound R.later.excl.Δ R.later.err.bd.τ)) ≤ _
    rw [posOr_eq (coarseBorderBound_pos hΔ hτ)]
    exact min_le_right _ _
  have hsl : R.later.err.s < 1 / 10 ^ 5 * min R.later.err.wk.b' R.later.err.wk.s' :=
    R.later.s_lt.trans_le (min_le_left _ _)
  have hsplit : T.splitUp R.stage R.later.circle R.later.excl R.later.err R.later.scale ≤
      R.later.err.s / 10 ^ 5 := by
    refine (h.splitUp_le _ _ _ _ _).trans ?_
    change min _ (posOr (R.later.err.s / 10 ^ 5)) ≤ _
    rw [posOr_eq (by positivity)]
    exact min_le_right _ _
  have hmin : min R.later.err.s (min R.later.err.wk.b' R.later.err.wk.s') = R.later.err.s := by
    apply min_eq_left
    have := lt_min hb' hs'
    nlinarith
  have h100 := R.later.hundred_mul_Δ_mul_scale_lt
  refine ⟨⟨hb', (R.later.b'_lt.trans_le (min_le_left _ _)).trans_le hW, hs',
    (R.later.s'_lt.trans_le (min_le_left _ _)).trans_le hW⟩, ⟨hs, hsl⟩,
    ⟨hΛ, lt_min ?_ R.later.scale_lt_s'⟩, ⟨R.later.b_pos, ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [hmin]
    have := (R.later.b_lt.trans_le (min_le_left _ _)).trans_le hsplit
    linarith

section Out

variable {X : Type} [mX : MetricSpace X] {Y : Type} [MetricSpace Y]

def edgeStripModel {p : X} {q : Y} {C b s : ℝ} (hC : 0 ≤ C) (ρ : X → ℝ) (hρpos : ∀ x, 0 < ρ x)
    (F : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
      p (WithLp.toLp 2 ((0 : ℝ), q)) b)
    (G : KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) s) (Δ τ b' s' : ℝ) : Prop :=
  let E : Set X := {x | @isEdgePoint.{0, 0} X
    (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x))) x Δ b' s'}
  letI := mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
  IsClosed (closure E) ∧ p ∈ closure E ∧ F.stripMap G p = 0 ∧
    (∀ x, 0 ≤ (F.stripMap G x).snd) ∧
    (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (F.stripMap G x) (F.stripMap G y) - dist x y| ≤ τ * Δ) ∧
    (∀ y : WithLp 2 (ℝ × ℝ), |y.fst| ≤ 100 * Δ → y.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (F.stripMap G x) y < τ * Δ) ∧
    (∀ a ∈ closure E ∩ ball p (190 * Δ), (F.stripMap G a).snd ≤ τ * Δ) ∧
    ∀ t : ℝ, |t| ≤ 100 * Δ → ∃ a ∈ E ∩ ball p (190 * Δ),
      dist (F.stripMap G a) (WithLp.toLp 2 (t, (0 : ℝ))) < τ * Δ

theorem edge_strip_model_of_numeric {p : X} {q : Y} {C : ℝ} {hC : 0 ≤ C}
    {Δ τ b' s' s Λ b : ℝ} (hnum : edgeStripNumericBounds Δ τ b' s' s Λ b) (hΔ : 1 ≤ Δ) (hτ : 0 < τ)
    (hτs : τ < 1 / 10 ^ 4) {ρ : X → ℝ} (hρ : LipschitzWith (Real.toNNReal Λ) ρ)
    (hρpos : ∀ x, 0 < ρ x)
    (F : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
      p (WithLp.toLp 2 ((0 : ℝ), q)) b)
    (G : KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) s) (hlength : 200 * Δ ≤ C) :
    edgeStripModel hC ρ hρpos F G Δ τ b' s' := by
  obtain ⟨⟨hb', hb'W, hs', hs'W⟩, ⟨hs, hsl⟩, ⟨hΛ, hΛl⟩, ⟨hb, hbl⟩⟩ := hnum
  have hΔ0 : 0 < Δ := by linarith
  have hΛc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ.le
  unfold coarseBorderBound at hb'W hs'W
  simp only [lt_min_iff] at hb'W hs'W hΛl
  have hmin : min s (min b' s') = s := by
    apply min_eq_left
    have := lt_min hb' hs'
    nlinarith
  rw [hmin] at hbl
  have hbs : b < s / 100000 := by linarith
  have hsb' : s < b' / 100000 := by
    have := min_le_left b' s'
    nlinarith
  have hss' : s < s' / 100000 := by
    have := min_le_right b' s'
    nlinarith
  have h1 : (1 : ℝ) / (1000000 * Δ) = 1 / (10 ^ 6 * Δ) := by norm_num
  have h2 : s' / (100000000 * Δ ^ 2) = s' / (10 ^ 8 * Δ ^ 2) := by norm_num
  have h3 : τ * Δ / 1000000000 = τ * Δ / 10 ^ 9 := by norm_num
  exact coarse_border_of_physical_lipschitz_scale (hC := hC) hρ hρpos F G hΔ hτ
    (by norm_num at hτs ⊢; linarith) (by rw [hΛc, h1]; exact hΛl.1) (by rw [hΛc, h2]; exact hΛl.2)
    (by rw [h1]; exact hb'W.1.2) (by rw [h1]; exact hs'W.1.2) (by rw [h3]; exact hb'W.1.1)
    (by rw [h3]; exact hs'W.1.1) hsb' hss' hbs hlength

end Out

theorem ClosedStaticRegister.of_below {D : ClosedEarlyData} {T U : ClosedStaticThresholds D}
    (h : ClosedStrategyBelow T U.withEdgeStripBounds) (R : ClosedStaticRegister D T) {X : Type}
    [mX : MetricSpace X] {Y : Type} [MetricSpace Y] {p : X} {q : Y} {C : ℝ} {hC : 0 ≤ C}
    {ρ : X → ℝ} (hρ : LipschitzWith (Real.toNNReal R.later.scale.Λ) ρ) (hρpos : ∀ x, 0 < ρ x)
    (F : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
      p (WithLp.toLp 2 ((0 : ℝ), q)) R.later.split.b)
    (G : KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) R.later.err.s)
    (hlength : 200 * R.later.excl.Δ ≤ C) :
    edgeStripModel hC ρ hρpos F G R.later.excl.Δ R.later.err.bd.τ R.later.err.wk.b'
      R.later.err.wk.s' :=
  edge_strip_model_of_numeric (R.numeric_of_below h)
    (by have := R.later.Δ_gt; have := le_max_left (10 ^ 6 : ℝ)
          (max (100 / R.later.excl.β₂) (T.ΔLow R.stage R.later.circle R.later.excl.β₃
            R.later.excl.β₂)); norm_num at *; linarith)
    R.later.τ_pos (R.later.τ_lt.trans_le (min_le_left _ _) |>.trans (by norm_num)) hρ hρpos F G
    hlength

theorem ClosedFamilyInstanceAtRegister.edge_strip_model {K : ℕ} {D : ClosedEarlyData}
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
        (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩ R.later.err.s),
        edgeStripModel hC F.ρ F.ρ_pos Fj Gj R.later.excl.Δ R.later.err.bd.τ R.later.err.wk.b'
          R.later.err.wk.s' := by
  obtain ⟨Y, mY, q, C, hC, hCl, hF, hG⟩ := F.family.edge.strong j hj
  exact ⟨Y, mY, q, C, hC, hCl, hF, hG, fun Fj Gj =>
    R.of_below h F.family.lipschitz_scale F.ρ_pos Fj Gj hCl.le⟩

theorem ClosedFamilyInstanceDensity.edge_strip_model {K : ℕ} {D : ClosedEarlyData}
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
        (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩ R.later.err.s),
        edgeStripModel hC F.ρ F.ρ_pos Fj Gj R.later.excl.Δ R.later.err.bd.τ R.later.err.wk.b'
          R.later.err.wk.s' :=
  F.toUnorientedInstance.edge_strip_model h j hj

end DifferentialGeometry.Geometry.Collapse
