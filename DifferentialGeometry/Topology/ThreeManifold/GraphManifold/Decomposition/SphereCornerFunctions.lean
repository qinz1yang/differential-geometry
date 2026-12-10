module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Geometry.Coordinates.StereographicHeight
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Regression

@[expose] public section

section SphereCornersFn

set_option autoImplicit false

noncomputable section

open Set Function
open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def circHeight (t : ℝ) : ℝ :=
  (t ^ 2 - 4) / (t ^ 2 + 4)

def circSlack : Bool → Bool → ℝ → ℝ
  | false, false, t => t ^ 2 - 1
  | false, true, t => 16 / t ^ 2 - 1
  | true, false, t => circHeight t + 3 / 5
  | true, true, t => 3 / 5 - circHeight t

def circSlackDeriv : Bool → Bool → ℝ → ℝ
  | false, false, t => 2 * t
  | false, true, t => -(32 / t ^ 3)
  | true, false, t => 16 * t / (t ^ 2 + 4) ^ 2
  | true, true, t => -(16 * t / (t ^ 2 + 4) ^ 2)

def circEndVal : Bool → ℝ
  | false => 1
  | true => 4

def circQ (q : ℝ) : ℝ :=
  stereographicHeightInv 2 q

def circCornerInv : Bool → Bool → ℝ → ℝ
  | false, false, s => √(1 + 1 / 16 * s)
  | false, true, s => 4 / √(1 + 1 / 16 * s)
  | true, false, s => circQ (1 / 16 * s - 3 / 5)
  | true, true, s => circQ (3 / 5 - 1 / 16 * s)

theorem circHeight_add {t : ℝ} : circHeight t + 3 / 5 = 8 * (t ^ 2 - 1) / (5 * (t ^ 2 + 4)) := by
  have h : t ^ 2 + 4 ≠ 0 := by positivity
  rw [circHeight]
  field_simp
  ring

theorem circHeight_sub {t : ℝ} : 3 / 5 - circHeight t = 2 * (16 - t ^ 2) / (5 * (t ^ 2 + 4)) := by
  have h : t ^ 2 + 4 ≠ 0 := by positivity
  rw [circHeight]
  field_simp
  ring

private theorem hasDerivAt_circHeight (t : ℝ) :
    HasDerivAt circHeight (16 * t / (t ^ 2 + 4) ^ 2) t := by
  have h : t ^ 2 + 4 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 4
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 4
  refine (h1.div h2 h).congr_deriv ?_
  field_simp
  ring

private theorem contDiff_circHeight : ContDiff ℝ ∞ circHeight := by
  unfold circHeight
  exact ((contDiff_id.pow 2).sub contDiff_const).div ((contDiff_id.pow 2).add contDiff_const)
    fun t => by positivity

private theorem circQ_sq {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    circQ q ^ 2 = 4 * ((1 + q) / (1 - q)) := by
  rw [circQ]
  have h := stereographicHeightInv_sq 2 q hq
  norm_num at h
  exact h

theorem circQ_pos {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) : 0 < circQ q := by
  simpa [circQ] using stereographicHeightInv_pos 2 q (by norm_num) hq

theorem circHeight_circQ {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) : circHeight (circQ q) = q := by
  have h1 : 1 - q ≠ 0 := by linarith [hq.2]
  rw [circHeight, circQ_sq hq]
  have h2 : 4 * ((1 + q) / (1 - q)) + 4 = 8 / (1 - q) := by
    field_simp
    ring
  rw [h2]
  field_simp
  ring

private theorem circQ_circHeight {t : ℝ} (ht : 0 < t) : circQ (circHeight t) = t := by
  have h : t ^ 2 + 4 ≠ 0 := by positivity
  have hz : (1 + circHeight t) / (1 - circHeight t) = (t / 2) ^ 2 := by
    rw [circHeight]
    field_simp
    ring
  rw [circQ, stereographicHeightInv_apply, hz, Real.sqrt_sq (by positivity)]
  ring

theorem circQ_mem_wide {q : ℝ} (h1 : -15 / 17 < q) (h2 : q < 15 / 17) :
    circQ q ∈ Ioo (1 / 2 : ℝ) 8 := by
  have hq1 : 0 < 1 - q := by linarith
  have hz1 : 1 / 16 < (1 + q) / (1 - q) := by
    rw [lt_div_iff₀ hq1]
    linarith
  have hz2 : (1 + q) / (1 - q) < 16 := by
    rw [div_lt_iff₀ hq1]
    linarith
  have hs1 : 1 / 4 < √((1 + q) / (1 - q)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hs2 : √((1 + q) / (1 - q)) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  rw [circQ, stereographicHeightInv_apply]
  constructor <;> linarith

theorem contDiffAt_circQ {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) : ContDiffAt ℝ ∞ circQ q := by
  change ContDiffAt ℝ ∞ (stereographicHeightInv 2) q
  exact contDiffAt_stereographicHeightInv 2 q hq

theorem hasDerivAt_circSlack (a σ : Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (circSlack a σ) (circSlackDeriv a σ t) t := by
  have ht2 : t ^ 2 ≠ 0 := by positivity
  cases a <;> cases σ
  · change HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t
    exact ((hasDerivAt_pow 2 t).sub_const 1).congr_deriv (by norm_num)
  · refine ((hasDerivAt_const t (16 : ℝ)).div (hasDerivAt_pow 2 t) ht2).sub_const 1
      |>.congr_deriv ?_
    simp only [circSlackDeriv]
    field_simp
    ring
  · exact (hasDerivAt_circHeight t).add_const _
  · exact ((hasDerivAt_circHeight t).const_sub _).congr_deriv rfl

theorem circSlackDeriv_ne_zero (a σ : Bool) {t : ℝ} (ht : 0 < t) : circSlackDeriv a σ t ≠ 0 := by
  cases a <;> cases σ <;> simp only [circSlackDeriv] <;>
    first
    | positivity
    | exact neg_ne_zero.2 (by positivity)

theorem contDiffAt_circSlack (a σ : Bool) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (circSlack a σ) t := by
  have ht2 : t ^ 2 ≠ 0 := by positivity
  cases a <;> cases σ
  · exact ((contDiff_id.pow 2).sub contDiff_const).contDiffAt
  · have hp : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ 2) t := (contDiff_id.pow 2).contDiffAt
    exact (contDiffAt_const.div hp ht2).sub contDiffAt_const
  · exact (contDiff_circHeight.add contDiff_const).contDiffAt
  · exact (contDiff_const.sub contDiff_circHeight).contDiffAt

theorem circSlack_eq_zero_iff (a : Bool) {σ : Bool} {t : ℝ} (ht : 0 < t) :
    circSlack a σ t = 0 ↔ t = circEndVal σ := by
  cases a <;> cases σ <;> simp only [circSlack, circEndVal]
  · constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num
  · rw [sub_eq_zero, div_eq_one_iff_eq (by positivity)]
    constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num
  · rw [circHeight_add, div_eq_zero_iff]
    have h : 5 * (t ^ 2 + 4) ≠ 0 := by positivity
    simp only [h, or_false]
    constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num
  · rw [circHeight_sub, div_eq_zero_iff]
    have h : 5 * (t ^ 2 + 4) ≠ 0 := by positivity
    simp only [h, or_false]
    constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num

theorem circSlack_false_nonneg_iff (a : Bool) {t : ℝ} (ht : 0 < t) :
    0 ≤ circSlack a false t ↔ 1 ≤ t := by
  cases a <;> simp only [circSlack]
  · constructor <;> intro h <;> nlinarith
  · rw [circHeight_add, le_div_iff₀ (by positivity), zero_mul]
    constructor <;> intro h <;> nlinarith

theorem circSlack_true_nonneg_iff (a : Bool) {t : ℝ} (ht : 0 < t) :
    0 ≤ circSlack a true t ↔ t ≤ 4 := by
  cases a <;> simp only [circSlack]
  · rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]
    constructor <;> intro h <;> nlinarith
  · rw [circHeight_sub, le_div_iff₀ (by positivity), zero_mul]
    constructor <;> intro h <;> nlinarith

theorem circSlack_other_gt (a σ : Bool) {t : ℝ} (ht : 0 < t) (h : |circSlack a σ t| < 1 / 8) :
    1 < circSlack a (!σ) t := by
  have hl := (abs_lt.1 h).1
  have hu := (abs_lt.1 h).2
  have ht2 : 0 < t ^ 2 := by positivity
  cases a <;> cases σ <;> simp only [circSlack, Bool.not_false, Bool.not_true] at hl hu ⊢
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht2]
    nlinarith
  · have h16 : 16 / t ^ 2 < 9 / 8 := by linarith
    rw [div_lt_iff₀ ht2] at h16
    nlinarith
  · linarith
  · linarith

private theorem one_add_pos_of_abs {s : ℝ} (hs : |s| < 2) : 0 < 1 + 1 / 16 * s := by
  have := (abs_lt.1 hs).1
  linarith

theorem circCornerInv_pos (a σ : Bool) {s : ℝ} (hs : |s| < 2) : 0 < circCornerInv a σ s := by
  have hu := one_add_pos_of_abs hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  have hsq := Real.sqrt_pos.2 hu
  cases a <;> cases σ <;> simp only [circCornerInv]
  · exact hsq
  · positivity
  · exact circQ_pos ⟨by linarith, by linarith⟩
  · exact circQ_pos ⟨by linarith, by linarith⟩

theorem circSlack_circCornerInv (a σ : Bool) {s : ℝ} (hs : |s| < 2) :
    circSlack a σ (circCornerInv a σ s) = 1 / 16 * s := by
  have hu := one_add_pos_of_abs hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  cases a <;> cases σ <;> simp only [circSlack, circCornerInv]
  · rw [Real.sq_sqrt hu.le]
    ring
  · have hsq := Real.sqrt_pos.2 hu
    rw [div_pow, Real.sq_sqrt hu.le]
    field_simp
    ring
  · rw [circHeight_circQ ⟨by linarith, by linarith⟩]
    ring
  · rw [circHeight_circQ ⟨by linarith, by linarith⟩]
    ring

theorem circCornerInv_circSlack (a σ : Bool) {t : ℝ} (ht : 0 < t) :
    circCornerInv a σ (16 * circSlack a σ t) = t := by
  cases a <;> cases σ <;> simp only [circSlack, circCornerInv]
  · rw [show 1 + 1 / 16 * (16 * (t ^ 2 - 1)) = t ^ 2 by ring, Real.sqrt_sq ht.le]
  · have h4 : 1 + 1 / 16 * (16 * (16 / t ^ 2 - 1)) = (4 / t) ^ 2 := by
      field_simp
      ring
    rw [h4, Real.sqrt_sq (by positivity)]
    field_simp
  · rw [show 1 / 16 * (16 * (circHeight t + 3 / 5)) - 3 / 5 = circHeight t by ring,
      circQ_circHeight ht]
  · rw [show 3 / 5 - 1 / 16 * (16 * (3 / 5 - circHeight t)) = circHeight t by ring,
      circQ_circHeight ht]

theorem circCornerInv_mem_wide (a σ : Bool) {s : ℝ} (hs : |s| < 2) :
    circCornerInv a σ s ∈ Ioo (1 / 2 : ℝ) 8 := by
  have hu := one_add_pos_of_abs hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  have hs1 : 1 / 2 < √(1 + 1 / 16 * s) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hs2 : √(1 + 1 / 16 * s) < 8 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsq := Real.sqrt_pos.2 hu
  cases a <;> cases σ <;> simp only [circCornerInv]
  · exact ⟨hs1, hs2⟩
  · constructor
    · rw [lt_div_iff₀ hsq]
      linarith
    · rw [div_lt_iff₀ hsq]
      linarith
  · exact circQ_mem_wide (by linarith) (by linarith)
  · exact circQ_mem_wide (by linarith) (by linarith)

theorem circCornerInv_zero (a σ : Bool) : circCornerInv a σ 0 = circEndVal σ := by
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  have h := circSlack_circCornerInv a σ h0
  rw [mul_zero] at h
  exact (circSlack_eq_zero_iff a (circCornerInv_pos a σ h0)).1 h

theorem contDiffAt_circCornerInv (a σ : Bool) {s : ℝ} (hs : |s| < 2) :
    ContDiffAt ℝ ∞ (circCornerInv a σ) s := by
  have hu := one_add_pos_of_abs hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  have hlin : ContDiffAt ℝ ∞ (fun s : ℝ => 1 + 1 / 16 * s) s :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hsq : ContDiffAt ℝ ∞ (fun s : ℝ => √(1 + 1 / 16 * s)) s := hlin.sqrt hu.ne'
  cases a <;> cases σ
  · exact hsq
  · exact contDiffAt_const.div hsq (Real.sqrt_pos.2 hu).ne'
  · exact (contDiffAt_circQ ⟨by linarith, by linarith⟩).comp s
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
  · exact (contDiffAt_circQ ⟨by linarith, by linarith⟩).comp s
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end SphereCornersFn

section SwappedAxesObstruction

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem isEmpty_corner_compatibility_swap_axes {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : CornerCompatibility Pr H circ K) (h : Fin H.handleCount) :
    IsEmpty (CornerCompatibility Pr H (swapAxesRegion circ) K.swap) := by
  refine ⟨fun L' => ?_⟩
  have hbox : ((1 : ℝ), (0 : ℝ)) ∈ rimBox 2 := by
    refine ⟨?_, ?_⟩ <;> norm_num [abs_lt]
  have hp : ((1 : Circle), ((1 : ℝ), (0 : ℝ))) ∈ (K.rimChart h false).source :=
    (K.rim_source h false).2 hbox
  have hp' : ((1 : Circle), ((0 : ℝ), (1 : ℝ))) ∈ (K.swap.rimChart h false).source :=
    (K.swap.rim_source h false).2 (swap_mem_rimBox_iff.1 hbox)
  obtain ⟨hx, h1⟩ := L.height_eq h false _ hp
  obtain ⟨hx', h2⟩ := L'.height_eq h false _ hp'
  have hscale := circ.cornerScale_pos (K.handleCorner h false)
  change Pr.rows.edge.height ⟨K.rimChart h false ((1 : Circle), ((1 : ℝ), (0 : ℝ))), hx'⟩ -
      Pr.rows.edge.level = circ.cornerScale (K.handleCorner h false) * 0 at h2
  rw [h1] at h2
  simp only [mul_one, mul_zero] at h2
  exact hscale.ne' h2

theorem swapped_axes_corner_compatibility_empty {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} (K : RimChartLayer W H circ)
    (L : CornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool)
    (V₀ : Set W.Carrier) (θ : Circle)
    (hv : ∀ {p}, p ∈ (K.rimChart h b).source → (K.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) :
    (DryCircleLink Pr.rows.edge Pr.rows.circle circ →
        DryCircleLink Pr.rows.edge Pr.rows.circle (swapAxesRegion circ)) ∧
      Nonempty (RimChartLayer W H (swapAxesRegion circ)) ∧
      (¬ ∀ {p}, p ∈ (K.swap.rimChart h b).source → (K.swap.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) ∧
      IsEmpty (CornerCompatibility Pr H (swapAxesRegion circ) K.swap) :=
  ⟨DryCircleLink.swapAxes, ⟨K.swap⟩, not_rimVertex_swap K h b V₀ θ hv,
    isEmpty_corner_compatibility_swap_axes L h⟩

theorem CornerCompatibility.dryCircleLink {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    {Pr : PreparedGraphManifoldRows W E} {H : EdgeLayer W} {circ : CircleRegion W}
    {K : RimChartLayer W H circ} (L : CornerCompatibility Pr H circ K) :
    DryCircleLink Pr.rows.edge Pr.rows.circle circ := by
  refine ⟨L.circleLink.region_eq, L.circleLink.ι, L.circleLink.ι_isOpenEmbedding,
    L.circleLink.proj_eq, fun k => ?_, fun c hc => ?_⟩
  · refine ⟨(L.endOfCorner k).1, (L.endOfCorner k).2, ?_⟩
    rw [L.corner_center k]
    exact Pr.rows.junctions.rim_fibre _ (Pr.rows.edge.frontier_cbase_subset (L.endOfCorner k).2)
  · let e : Pr.rows.edge.EdgeEnd := ⟨c, hc⟩
    refine ⟨L.endOfCorner.symm e, ?_⟩
    have he : (L.endOfCorner (L.endOfCorner.symm e)).1 = c := by
      rw [Equiv.apply_symm_apply]
    rw [L.corner_center, he]
    exact Pr.rows.junctions.rim_fibre c (Pr.rows.edge.frontier_cbase_subset hc)

theorem CornerCompatibility.dryCircleLink_swap {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    {Pr : PreparedGraphManifoldRows W E} {H : EdgeLayer W} {circ : CircleRegion W}
    {K : RimChartLayer W H circ} (L : CornerCompatibility Pr H circ K) :
    DryCircleLink Pr.rows.edge Pr.rows.circle (swapAxesRegion circ) :=
  L.dryCircleLink.swapAxes

theorem swapped_axes_corner_compatibility_empty_and_dryCircleLink {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} (K : RimChartLayer W H circ)
    (L : CornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool)
    (V₀ : Set W.Carrier) (θ : Circle)
    (hv : ∀ {p}, p ∈ (K.rimChart h b).source → (K.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) :
    DryCircleLink Pr.rows.edge Pr.rows.circle circ ∧
      DryCircleLink Pr.rows.edge Pr.rows.circle (swapAxesRegion circ) ∧
      Nonempty (RimChartLayer W H (swapAxesRegion circ)) ∧
      (¬ ∀ {p}, p ∈ (K.swap.rimChart h b).source → (K.swap.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) ∧
      IsEmpty (CornerCompatibility Pr H (swapAxesRegion circ) K.swap) := by
  obtain ⟨h1, h2, h3, h4⟩ := swapped_axes_corner_compatibility_empty K L h b V₀ θ hv
  exact ⟨L.dryCircleLink, h1 L.dryCircleLink, h2, h3, h4⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end SwappedAxesObstruction
