/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDiskLocalChartsComparison
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfPlaneRectangle
public import DifferentialGeometry.Topology.PiecewiseLinear.StandardBoxBridgeDisk

@[expose] public section

section CrossHalfPlaneChartsBody

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsPLHomeomorphOn.exists_crossHalfPlane_disks
    {ψ : (ℝ × ℝ) × ℝ → E} {V : Set ((ℝ × ℝ) × ℝ)} {S Ω F Γ : Set E}
    (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω)) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hF : ∀ p ∈ V, ψ p ∈ F ↔ p ∈ crossPlanes)
    (hΓ : ∀ p ∈ V, ψ p ∈ Γ ↔ p.1 = 0) {y : E} (hy : y ∈ S ∩ Ω) (hyΓ : y ∈ Γ) :
    ∃ (W : Set E) (P : Fin 4 → Set E) (q : Fin 4 → (Fin 3 → ℝ) → E),
      IsOpen W ∧ y ∈ W ∧ W ⊆ Ω ∧
      (∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i)) ∧
      (∀ i, P i ⊆ S ∩ F) ∧
      (∀ x ∈ S ∩ W, ∀ i, x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i) ∧
      ∀ x ∈ S ∩ W, ∀ i, x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ := by
  obtain ⟨⟨w, z⟩, hpV, hpy⟩ := hψ.bijOn.surjOn hy
  have hw : w = 0 := (hΓ (w, z) hpV).mp (hpy.symm ▸ hyΓ)
  subst w
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : closedBall ((0 : ℝ × ℝ), z) r ⊆ V :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεV
  have hball : ball ((0 : ℝ × ℝ), z) r ⊆ V := ball_subset_closedBall.trans hclosed
  obtain ⟨Ω', hΩ', himg'⟩ := hψ.exists_image_eq_inter
    (O := ball ((0 : ℝ × ℝ), z) r) isOpen_ball
  have himg : ψ '' ball ((0 : ℝ × ℝ), z) r = S ∩ (Ω ∩ Ω') := by
    simpa only [inter_eq_right.mpr hball] using himg'
  have hyW : y ∈ Ω ∩ Ω' := by
    have hmem : y ∈ ψ '' ball ((0 : ℝ × ℝ), z) r :=
      ⟨((0 : ℝ × ℝ), z), mem_ball_self hr, hpy⟩
    rw [himg] at hmem
    exact hmem.2
  let B : Fin 4 → Set ((ℝ × ℝ) × ℝ) := crossHalfPlaneRectangle r z
  have hB : ∀ i, IsPLBall 2 (B i) := fun i => isPLBall_crossHalfPlaneRectangle i hr
  have hBV : ∀ i, B i ⊆ V := fun i =>
    (crossHalfPlaneRectangle_subset_closedBall i hr).trans hclosed
  choose q hq using (fun i => hB i)
  have hψB : ∀ i, IsPLHomeomorphOn ψ (B i) (ψ '' B i) :=
    fun i => hψ.restrict (hB i).isPolyhedron (hBV i)
  have hmem {A : Set ((ℝ × ℝ) × ℝ)} (hAV : A ⊆ V) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ V) :
      ψ p ∈ ψ '' A ↔ p ∈ A := by
    constructor
    · rintro ⟨u, hu, heq⟩
      exact hψ.bijOn.injOn (hAV hu) hp heq ▸ hu
    · intro hpA
      exact mem_image_of_mem _ hpA
  refine ⟨Ω ∩ Ω', fun i => ψ '' B i, fun i => ψ ∘ q i,
    hΩ.inter hΩ', hyW, inter_subset_left, fun i => (hq i).trans (hψB i), ?_, ?_, ?_⟩
  · rintro i x ⟨p, hp, rfl⟩
    exact ⟨(hψ.bijOn.mapsTo (hBV i hp)).1,
      (hF p (hBV i hp)).mpr (crossHalfPlane_subset_crossPlanes i
        (crossHalfPlaneRectangle_subset_crossHalfPlane i hr hp))⟩
  · intro x hx i
    obtain ⟨p, hp, rfl⟩ := himg.symm ▸ hx
    rw [hψ.bijOn.invOn_invFunOn.1 (hball hp), hmem (hBV i) (hball hp)]
    exact mem_crossHalfPlaneRectangle_iff_of_mem_ball i hr hp
  · intro x hx i
    obtain ⟨p, hp, rfl⟩ := himg.symm ▸ hx
    obtain ⟨K, hKfin, hKspace⟩ := (hB i).isPolyhedron.exists_simplicialComplex
    let _ : Finite K.faces := hKfin.to_subtype
    have hqb := (hq i).image_stdSimplexBoundary_eq_boundaryComplex K hKspace
    have hbV : q i '' stdSimplexBoundary 2 ⊆ V := by
      rw [hqb]
      exact (boundaryComplex_space_subset 2 K).trans (hKspace.subset.trans (hBV i))
    rw [image_comp, hmem hbV (hball hp), hqb,
      mem_boundaryComplex_crossHalfPlaneRectangle_iff_of_mem_ball i hr K hKspace hp]
    exact (hΓ p (hball hp)).symm

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossHalfPlaneChartsBody

section BridgeDiskLocalChartsCoordinatesBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Q" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "C₀" => (J ×ˢ J) ×ˢ I
local notation "A₀" => ({((0 : ℝ), (0 : ℝ))} ×ˢ I)
local notation "B₀" => (I ×ˢ {(0 : ℝ)}) ×ˢ I
local notation "O₀" => (Set.prod (Set.prod (Ioo (-1 / 4 : ℝ) (1 / 4)) (Ioo (-1 / 4 : ℝ) (1 / 4)))
  (Ioo (-1 / 4 : ℝ) (1 / 4)))

theorem IsPLHomeomorphOn.exists_open_chart_of_model
    {ι : Type*} {U : Set E} {V : Set Q} {f : E → Q} {x : E}
    (hf : IsPLHomeomorphOn f U V) (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U)
    (e : Q ≃ᵃ[ℝ] Q) {O : Set Q} (hO : IsOpen O) (h0 : (0 : Q) ∈ O)
    (hfx : f x = e 0) {S : ι → Set E} {T Z : ι → Set Q}
    (hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i)
    (hmodel : ∀ p ∈ O, ∀ i, e p ∈ T i ↔ p ∈ Z i) :
    ∃ (U' : Set E) (V' : Set Q) (g : E → Q), IsOpen U' ∧ IsOpen V' ∧ x ∈ U' ∧
      (0 : Q) ∈ V' ∧ IsPLHomeomorphOn g U' V' ∧ g x = 0 ∧
      ∀ z ∈ U', ∀ i, z ∈ S i ↔ g z ∈ Z i := by
  have he := isPLHomeomorphOn_univ_of_affineEquiv e
  have hei := isPLHomeomorphOn_univ_of_affineEquiv e.symm
  have heO : IsOpen (e '' O) := he.isOpen_image_of_isOpen isOpen_univ hO (subset_univ _)
  let U' := U ∩ f ⁻¹' (e '' O)
  have hU' : IsOpen U' := hf.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hU heO
  have hx' : x ∈ U' := ⟨hx, ⟨0, h0, hfx.symm⟩⟩
  have himage : IsOpen (f '' U') := hf.isOpen_image_of_isOpen hV hU' inter_subset_left
  have hV' : IsOpen (e.symm '' (f '' U')) :=
    hei.isOpen_image_of_isOpen isOpen_univ himage (subset_univ _)
  have hg := (hf.restrict_isOpen hU' inter_subset_left himage).trans
    (hei.restrict_isOpen himage (subset_univ _) hV')
  have hgx : (e.symm ∘ f) x = 0 := by simp only [Function.comp_apply, hfx, e.symm_apply_apply]
  refine ⟨U', e.symm '' (f '' U'), e.symm ∘ f, hU', hV', hx',
    hgx ▸ hg.bijOn.mapsTo hx', hg, hgx, ?_⟩
  intro z hz i
  have hzO : e.symm (f z) ∈ O := by
    obtain ⟨p, hp, heq⟩ := hz.2
    rw [← heq, e.symm_apply_apply]
    exact hp
  have hmem : z ∈ S i ↔ f z ∈ T i := by
    constructor
    · intro hzS
      exact ((hmap i).subset ⟨z, ⟨hz.1, hzS⟩, rfl⟩).2
    · intro hzT
      obtain ⟨w, hw, heq⟩ := (hmap i).symm.subset ⟨hf.bijOn.mapsTo hz.1, hzT⟩
      exact hf.bijOn.injOn hw.1 hz.1 heq ▸ hw.2
  exact hmem.trans (by
    simpa only [e.apply_symm_apply, Function.comp_apply] using hmodel (e.symm (f z)) hzO i)

theorem IsBridgeDisk.exists_left_endpoint_chart
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (U : Set E) (V : Set Q) (f : E → Q), IsOpen U ∧ IsOpen V ∧ a ∈ U ∧
      (0 : Q) ∈ V ∧ IsPLHomeomorphOn f U V ∧ f a = 0 ∧
      ∀ z ∈ U,
        (z ∈ C ↔ 0 ≤ (f z).1.2) ∧ (z ∈ frontier C ↔ (f z).1.2 = 0) ∧
        (z ∈ B ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ 0 ≤ (f z).2) ∧
        (z ∈ B ∩ frontier C ↔ (f z).1.1 = 0 ∧ (f z).1.2 = 0 ∧ 0 ≤ (f z).2) ∧
        (z ∈ A ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ (f z).2 = 0) := by
  obtain ⟨U, V, f, hU, hV, haU, h0V, hf, hfa, hfC, hfF, hfB, hfβ, hfA⟩ :=
    h.exists_local_equivalence_at_endpoints isBridgeDisk_standardBox_axis hdim
      (by simp [Module.finrank_prod]) hC isPLBall_standardBox (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hO, h0O, _, _, he0, hemodel⟩ := standardBoxBridgeLeftChart_on_openBox
  let S : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let T : Fin 5 → Set Q := ![C₀, frontier C₀, B₀, B₀ ∩ frontier C₀, A₀]
  let Z : Fin 5 → Set Q := ![{p | 0 ≤ p.1.2}, {p | p.1.2 = 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2}, {p | p.1.1 = 0 ∧ p.1.2 = 0 ∧ 0 ≤ p.2},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0}]
  have hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hmodel : ∀ p ∈ O₀, ∀ i, standardBoxBridgeLeftChart p ∈ T i ↔ p ∈ Z i := by
    intro p hp i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hemodel p hp
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  obtain ⟨U', V', g, hU', hV', haU', h0V', hg, hga, hflags⟩ :=
    hf.exists_open_chart_of_model hU hV haU standardBoxBridgeLeftChart hO h0O
      (hfa.trans he0.symm) hmap hmodel
  exact ⟨U', V', g, hU', hV', haU', h0V', hg, hga, fun z hz =>
    ⟨hflags z hz 0, hflags z hz 1, hflags z hz 2, hflags z hz 3, hflags z hz 4⟩⟩

theorem IsBridgeDisk.exists_right_endpoint_chart
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (U : Set E) (V : Set Q) (f : E → Q), IsOpen U ∧ IsOpen V ∧ b ∈ U ∧
      (0 : Q) ∈ V ∧ IsPLHomeomorphOn f U V ∧ f b = 0 ∧
      ∀ z ∈ U,
        (z ∈ C ↔ 0 ≤ (f z).1.2) ∧ (z ∈ frontier C ↔ (f z).1.2 = 0) ∧
        (z ∈ B ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ (f z).2 ≤ 0) ∧
        (z ∈ B ∩ frontier C ↔ (f z).1.1 = 0 ∧ (f z).1.2 = 0 ∧ (f z).2 ≤ 0) ∧
        (z ∈ A ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ (f z).2 = 0) := by
  obtain ⟨U, V, f, hU, hV, hbU, h1V, hf, hfb, hfC, hfF, hfB, hfβ, hfA⟩ :=
    h.exists_local_equivalence_at_endpoints isBridgeDisk_standardBox_axis hdim
      (by simp [Module.finrank_prod]) hC isPLBall_standardBox (Or.inr rfl) (Or.inr rfl)
  obtain ⟨hO, h0O, _, _, he0, hemodel⟩ := standardBoxBridgeRightChart_on_openBox
  let S : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let T : Fin 5 → Set Q := ![C₀, frontier C₀, B₀, B₀ ∩ frontier C₀, A₀]
  let Z : Fin 5 → Set Q := ![{p | 0 ≤ p.1.2}, {p | p.1.2 = 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ 0}, {p | p.1.1 = 0 ∧ p.1.2 = 0 ∧ p.2 ≤ 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0}]
  have hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hmodel : ∀ p ∈ O₀, ∀ i, standardBoxBridgeRightChart p ∈ T i ↔ p ∈ Z i := by
    intro p hp i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hemodel p hp
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  obtain ⟨U', V', g, hU', hV', hbU', h0V', hg, hgb, hflags⟩ :=
    hf.exists_open_chart_of_model hU hV hbU standardBoxBridgeRightChart hO h0O
      (hfb.trans he0.symm) hmap hmodel
  exact ⟨U', V', g, hU', hV', hbU', h0V', hg, hgb, fun z hz =>
    ⟨hflags z hz 0, hflags z hz 1, hflags z hz 2, hflags z hz 3, hflags z hz 4⟩⟩

theorem IsBridgeDisk.exists_frontier_chart
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C)
    (hxβ : x ∈ B ∩ frontier C) (hxends : x ∉ ({a, b} : Set E)) :
    ∃ (U : Set E) (V : Set Q) (f : E → Q), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
      (0 : Q) ∈ V ∧ IsPLHomeomorphOn f U V ∧ f x = 0 ∧
      ∀ z ∈ U,
        (z ∈ C ↔ 0 ≤ (f z).1.2) ∧ (z ∈ frontier C ↔ (f z).1.2 = 0) ∧
        (z ∈ B ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2) ∧
        (z ∈ B ∩ frontier C ↔ (f z).1.1 = 0 ∧ (f z).1.2 = 0) ∧ z ∉ A := by
  have hmβ : (((1 / 2 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ B₀ ∩ frontier C₀ := by
    have hm := standardBoxBridgeMiddleChart_on_openBox
    have hz := (hm.2.2.2.2.2 0 hm.2.1).2.2.2.1.mpr (by simp)
    simpa only [hm.2.2.2.2.1] using hz
  have hmends : (((1 / 2 : ℝ), (0 : ℝ)), (0 : ℝ)) ∉
      ({(((0 : ℝ), (0 : ℝ)), (0 : ℝ)), (((0 : ℝ), (0 : ℝ)), (1 : ℝ))} : Set Q) := by
    norm_num
  obtain ⟨U, V, f, hU, hV, hxU, hmV, hf, hfx, hfC, hfF, hfB, hfβ, hfA⟩ :=
    h.exists_local_equivalence_at_frontier isBridgeDisk_standardBox_axis hdim
      (by simp [Module.finrank_prod]) hC isPLBall_standardBox hxβ hmβ hxends hmends
  obtain ⟨hO, h0O, _, _, he0, hemodel⟩ := standardBoxBridgeMiddleChart_on_openBox
  let S : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let T : Fin 5 → Set Q := ![C₀, frontier C₀, B₀, B₀ ∩ frontier C₀, A₀]
  let Z : Fin 5 → Set Q := ![{p | 0 ≤ p.1.2}, {p | p.1.2 = 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2}, {p | p.1.1 = 0 ∧ p.1.2 = 0}, ∅]
  have hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hmodel : ∀ p ∈ O₀, ∀ i, standardBoxBridgeMiddleChart p ∈ T i ↔ p ∈ Z i := by
    intro p hp i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hemodel p hp
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact iff_false_intro h5
  obtain ⟨U', V', g, hU', hV', hxU', h0V', hg, hgx, hflags⟩ :=
    hf.exists_open_chart_of_model hU hV hxU standardBoxBridgeMiddleChart hO h0O
      (hfx.trans he0.symm) hmap hmodel
  refine ⟨U', V', g, hU', hV', hxU', h0V', hg, hgx, fun z hz =>
    ⟨hflags z hz 0, hflags z hz 1, hflags z hz 2, hflags z hz 3, ?_⟩⟩
  exact fun hA => (hflags z hz 4).mp hA

end DifferentialGeometry.Topology.PiecewiseLinear

end BridgeDiskLocalChartsCoordinatesBody
