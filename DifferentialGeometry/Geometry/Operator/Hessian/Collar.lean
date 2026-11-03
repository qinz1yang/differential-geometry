/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import Mathlib.Topology.Compactness.Compact
public import DifferentialGeometry.Geometry.Operator.Hessian.Positivity
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Geometry.Operator DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F G S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace S] [ChartedSpace G S] [CompactSpace S] {e : S → M}

theorem exists_uniform_hessian_lower_bound_on_closed_band
    (d : SmoothTwoSidedCollar J I e)
    (g : SmoothRiemannianMetric I d.neighborhood) {ρ : d.neighborhood → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (c : ℝ)
    (hboundary : ∀ s : S,
      let q := d.toDiffeomorph (s, ⟨0, neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩)
      ∀ v : TangentSpace I q, v ≠ 0 → c * g.inner q v v < hessFun g ρ q v v) :
    ∃ δ : ℝ, 0 < δ ∧ δ < d.radius ∧
      ∀ q : d.neighborhood, |(d.toDiffeomorph.symm q).2.val| ≤ δ →
        ∀ v : TangentSpace I q, v ≠ 0 → c * g.inner q v v < hessFun g ρ q v v := by
  let z : symmetricOpenInterval d.radius :=
    ⟨0, neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩
  let W : Set d.neighborhood := {q | ∀ v : TangentSpace I q, v ≠ 0 →
    c * g.inner q v v < hessFun g ρ q v v}
  have hW : IsOpen W := isOpen_hessFun_gt_mul_inner g hρ c
  let U : Set (S × symmetricOpenInterval d.radius) := d.toDiffeomorph ⁻¹' W
  have hU : IsOpen U := hW.preimage d.toDiffeomorph.continuous
  have hzero : (univ : Set S) ×ˢ ({z} : Set (symmetricOpenInterval d.radius)) ⊆ U := by
    rintro ⟨s, r⟩ ⟨_, hr⟩
    have hrz : r = z := hr
    subst r
    exact hboundary s
  obtain ⟨A, B, _, hB, hA, hzB, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hzero
  have hBreal : IsOpen (Subtype.val '' B : Set ℝ) :=
    (symmetricOpenInterval d.radius).isOpen.isOpenMap_subtype_val B hB
  have hzreal : (0 : ℝ) ∈ Subtype.val '' B :=
    ⟨z, hzB (mem_singleton z), rfl⟩
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hBreal 0 hzreal
  let δ := min (r / 2) (d.radius / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos d.radius_pos)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδd : δ < d.radius := (min_le_right _ _).trans_lt (half_lt_self d.radius_pos)
  refine ⟨δ, hδ, hδd, ?_⟩
  intro q hq
  have hcoord : (d.toDiffeomorph.symm q).2 ∈ B := by
    obtain ⟨b, hb, hbq⟩ := hrB (show (d.toDiffeomorph.symm q).2.val ∈
        Metric.ball (0 : ℝ) r from by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hq.trans_lt hδr)
    have heq : b = (d.toDiffeomorph.symm q).2 := Subtype.ext hbq
    exact heq ▸ hb
  have hmem : d.toDiffeomorph.symm q ∈ U :=
    hAB ⟨hA (mem_univ (d.toDiffeomorph.symm q).1), hcoord⟩
  change d.toDiffeomorph (d.toDiffeomorph.symm q) ∈ W at hmem
  rw [Diffeomorph.apply_symm_apply] at hmem
  exact hmem

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem isCompact_abs_collar_coordinate_le
    (d : SmoothTwoSidedCollar J I e) {δ : ℝ} (hδ : δ < d.radius) :
    IsCompact {q : d.neighborhood |
      |(d.toDiffeomorph.symm q).2.val| ≤ δ} := by
  let C : Set (S × symmetricOpenInterval d.radius) := {p | |p.2.val| ≤ δ}
  have hC : IsCompact C := by
    let f : S × Icc (-δ) δ → S × symmetricOpenInterval d.radius := fun p =>
      (p.1, ⟨p.2.val, by
        have hp := p.2.property
        have hp1 : -δ ≤ p.2.val := hp.1
        have hp2 : p.2.val ≤ δ := hp.2
        exact ⟨lt_of_lt_of_le (by linarith) hp1, lt_of_le_of_lt hp2 hδ⟩⟩)
    have hf : Continuous f := by
      exact continuous_fst.prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd)
          (fun p => by
            have hp := p.2.property
            have hp1 : -δ ≤ p.2.val := hp.1
            have hp2 : p.2.val ≤ δ := hp.2
            exact ⟨lt_of_lt_of_le (by linarith) hp1, lt_of_le_of_lt hp2 hδ⟩))
    have himage : f '' univ = C := by
      ext p
      constructor
      · rintro ⟨x, -, rfl⟩
        change |x.2.val| ≤ δ
        exact abs_le.mpr x.2.property
      · intro hp
        refine ⟨⟨p.1, ⟨p.2.val, abs_le.mp hp⟩⟩, mem_univ _, rfl⟩
    rw [← himage]
    exact isCompact_univ.image hf
  have himage : d.toDiffeomorph '' C =
      {q : d.neighborhood | |(d.toDiffeomorph.symm q).2.val| ≤ δ} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change |p.2.val| ≤ δ at hp
      simpa using hp
    · intro hq
      refine ⟨d.toDiffeomorph.symm q, ?_, ?_⟩
      · change |(d.toDiffeomorph.symm q).2.val| ≤ δ
        exact hq
      · exact d.toDiffeomorph.apply_symm_apply q
  rw [← himage]
  exact hC.image d.toDiffeomorph.continuous

theorem exists_uniform_hessian_margin_and_gradient_bound
    (d : SmoothTwoSidedCollar J I e)
    (g : SmoothRiemannianMetric I d.neighborhood) {ρ : d.neighborhood → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (c : ℝ)
    (hboundary : ∀ s : S,
      let q := d.toDiffeomorph (s, ⟨0, neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩)
      ∀ v : TangentSpace I q, v ≠ 0 → c * g.inner q v v < hessFun g ρ q v v) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ < d.radius ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      (let K : Set d.neighborhood :=
        {q | |(d.toDiffeomorph.symm q).2.val| ≤ δ}
       IsCompact K ∧
       ∀ q ∈ K, ∀ v : TangentSpace I q, v ≠ 0 →
         c * g.inner q v v < hessFun g ρ q v v ∧
         12 * ε * Real.sqrt (normGradSqFun g ρ q) * g.inner q v v ≤
           (1 / 8 : ℝ) * g.inner q v v) := by
  obtain ⟨δ, hδ, hδd, hband⟩ :=
    exists_uniform_hessian_lower_bound_on_closed_band d g hρ c hboundary
  let K : Set d.neighborhood := {q | |(d.toDiffeomorph.symm q).2.val| ≤ δ}
  have hK : IsCompact K := isCompact_abs_collar_coordinate_le d hδd
  have hcont : Continuous (fun q : d.neighborhood =>
      Real.sqrt (normGradSqFun g ρ q)) :=
    Real.continuous_sqrt.comp (normGradSqFun_continuous (I := I) g hρ)
  obtain ⟨b, hb⟩ := hK.bddAbove_image hcont.continuousOn
  let L : ℝ := max b 1
  have hL : 1 ≤ L := le_max_right _ _
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let ε : ℝ := 1 / (96 * L)
  have hden : 0 < (96 : ℝ) * L := mul_pos (by norm_num) hLpos
  have hεpos : 0 < ε := one_div_pos.mpr hden
  have hε : ε ≤ 1 / 2 := (div_le_iff₀ hden).mpr (by nlinarith)
  have hεL : 12 * ε * L = (1 / 8 : ℝ) := by
    dsimp only [ε]
    field_simp [ne_of_gt hLpos]
    norm_num
  refine ⟨δ, ε, hδ, hδd, hεpos, hε, hK, ?_⟩
  intro q hq v hv
  refine ⟨hband q hq v hv, ?_⟩
  have hgradL : Real.sqrt (normGradSqFun g ρ q) ≤ L :=
    (hb (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  have hbound : 12 * ε * Real.sqrt (normGradSqFun g ρ q) ≤ (1 / 8 : ℝ) := by
    rw [← hεL]
    exact mul_le_mul_of_nonneg_left hgradL (mul_nonneg (by norm_num) hεpos.le)
  exact mul_le_mul_of_nonneg_right hbound (metric_inner_self_nonneg g q v)

end DifferentialGeometry.Geometry.Operator
