module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Topology.Manifold.OneManifold.CompactOneManifoldChoice

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace DifferentialGeometry.Topology

def unitCircle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

theorem isCompact_unitCircle : IsCompact unitCircle := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp => ?_
    have h : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

theorem image_halfCircle (b : Bool) :
    (fun t : ℝ => (boolSign b * √(1 - t ^ 2), t)) '' Ioo (-1) 1 =
      unitCircle ∩ {p | 0 < boolSign b * p.1} := by
  have hs := boolSign_sq b
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    refine ⟨?_, ?_⟩
    · change (boolSign b * √(1 - t ^ 2)) ^ 2 + t ^ 2 = 1
      rw [mul_pow, Real.sq_sqrt h1.le, sq, hs]
      ring
    · change 0 < boolSign b * (boolSign b * √(1 - t ^ 2))
      rw [← mul_assoc, hs, one_mul]
      exact Real.sqrt_pos.mpr h1
  · rintro ⟨hp, hpos⟩
    have hc : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    have hp1 : 0 < p.1 ^ 2 := by
      have : p.1 ≠ 0 := fun h => by simp [h] at hpos
      positivity
    refine ⟨p.2, ⟨by nlinarith, by nlinarith⟩, Prod.ext ?_ rfl⟩
    change boolSign b * √(1 - p.2 ^ 2) = p.1
    rw [show 1 - p.2 ^ 2 = p.1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hpos' : 0 < boolSign b * p.1 := hpos
    cases b
    · have : p.1 < 0 := by simpa [boolSign] using hpos'
      simp [boolSign, abs_of_neg this]
    · have : 0 < p.1 := by simpa [boolSign] using hpos'
      simp [boolSign, abs_of_pos this]

theorem image_halfCircle_swap (b : Bool) :
    (fun t : ℝ => (t, boolSign b * √(1 - t ^ 2))) '' Ioo (-1) 1 =
      unitCircle ∩ {p | 0 < boolSign b * p.2} := by
  have h := congrArg (Prod.swap '' ·) (image_halfCircle b)
  simp only [image_image, Prod.swap_prod_mk] at h
  rw [h]
  ext p
  constructor
  · rintro ⟨q, ⟨hq, hqpos⟩, rfl⟩
    refine ⟨?_, hqpos⟩
    change q.2 ^ 2 + q.1 ^ 2 = 1
    have : q.1 ^ 2 + q.2 ^ 2 = 1 := hq
    linarith
  · rintro ⟨hp, hpos⟩
    refine ⟨p.swap, ⟨?_, hpos⟩, Prod.swap_swap p⟩
    change p.2 ^ 2 + p.1 ^ 2 = 1
    have : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    linarith

theorem contDiffOn_sqrt_one_sub_sq : ContDiffOn ℝ ∞ (fun t : ℝ => √(1 - t ^ 2)) (Ioo (-1) 1) :=
  fun t ht => (Real.contDiffAt_sqrt (by
    intro h
    simp only [id] at h
    nlinarith [ht.1, ht.2])).comp t
    (contDiffAt_const.sub (contDiffAt_id.pow 2)) |>.contDiffWithinAt

def unitCircleAtlas : GraphAtlas1 (Bool × Bool) unitCircle where
  coord j := if j.1 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  param j := if j.1 then fun t => (t, boolSign j.2 * √(1 - t ^ 2))
    else fun t => (boolSign j.2 * √(1 - t ^ 2), t)
  dom _ := Ioo (-1) 1
  isOpen_dom _ := isOpen_Ioo
  param_smooth j := by
    rcases j with ⟨a, b⟩
    cases a
    · exact (contDiffOn_const.mul contDiffOn_sqrt_one_sub_sq).prodMk contDiffOn_id
    · exact contDiffOn_id.prodMk (contDiffOn_const.mul contDiffOn_sqrt_one_sub_sq)
  coord_param j t _ := by
    rcases j with ⟨a, b⟩
    cases a <;> rfl
  piece_relOpen j := by
    rcases j with ⟨a, b⟩
    cases a
    · refine ⟨{p | 0 < boolSign b * p.1},
        isOpen_lt continuous_const (continuous_const.mul continuous_fst), ?_⟩
      rw [inter_comm]
      exact (image_halfCircle b).symm
    · refine ⟨{p | 0 < boolSign b * p.2},
        isOpen_lt continuous_const (continuous_const.mul continuous_snd), ?_⟩
      rw [inter_comm]
      exact (image_halfCircle_swap b).symm
  cover := by
    ext p
    constructor
    · intro hp
      have hc : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
      rw [mem_iUnion]
      rcases lt_trichotomy p.1 0 with h1 | h1 | h1
      · refine ⟨(false, false), ?_⟩
        change p ∈ (fun t : ℝ => (boolSign false * √(1 - t ^ 2), t)) '' Ioo (-1) 1
        rw [image_halfCircle]
        exact ⟨hp, by simp [boolSign, h1]⟩
      · rcases lt_or_gt_of_ne (show p.2 ≠ 0 by
            intro h2
            rw [h1, h2] at hc
            norm_num at hc) with h2 | h2
        · refine ⟨(true, false), ?_⟩
          change p ∈ (fun t : ℝ => (t, boolSign false * √(1 - t ^ 2))) '' Ioo (-1) 1
          rw [image_halfCircle_swap]
          exact ⟨hp, by simp [boolSign, h2]⟩
        · refine ⟨(true, true), ?_⟩
          change p ∈ (fun t : ℝ => (t, boolSign true * √(1 - t ^ 2))) '' Ioo (-1) 1
          rw [image_halfCircle_swap]
          exact ⟨hp, by simp [boolSign, h2]⟩
      · refine ⟨(false, true), ?_⟩
        change p ∈ (fun t : ℝ => (boolSign true * √(1 - t ^ 2), t)) '' Ioo (-1) 1
        rw [image_halfCircle]
        exact ⟨hp, by simp [boolSign, h1]⟩
    · intro hp
      obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      rcases j with ⟨a, b⟩
      cases a
      · have h : p ∈ (fun t : ℝ => (boolSign b * √(1 - t ^ 2), t)) '' Ioo (-1) 1 := hj
        rw [image_halfCircle] at h
        exact h.1
      · have h : p ∈ (fun t : ℝ => (t, boolSign b * √(1 - t ^ 2))) '' Ioo (-1) 1 := hj
        rw [image_halfCircle_swap] at h
        exact h.1

theorem exists_compactOneDomain_circle :
    ∃ D : SmoothCompactOneDomain unitCircle, D.carrier = unitCircle ∧ D.m = 0 ∧
      0 < D.l := by
  obtain ⟨D, hD, -⟩ := unitCircleAtlas.exists_compact_oneManifold_choice_disjoint_finite
    (Q := unitCircle) (F := ∅) isCompact_unitCircle subset_rfl finite_empty
  have hsub : unitCircle ⊆ D.carrier := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hD hx
    exact (interior_subset hy : y ∈ Subtype.val ⁻¹' D.carrier)
  have hcar : D.carrier = unitCircle := Subset.antisymm D.subset_base hsub
  have hfr : D.carrier \ Subtype.val '' interior (Subtype.val ⁻¹' D.carrier : Set unitCircle) =
      ∅ := by
    rw [hcar]
    exact sdiff_eq_empty.mpr (fun x hx => by
      have := hD hx
      rwa [hcar] at this)
  have hm : D.m = 0 := by
    by_contra hm
    obtain ⟨k⟩ : Nonempty (Fin D.m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have h0 : D.arc k 0 ∈ ⋃ k, ({D.arc k 0, D.arc k 1} : Set (ℝ × ℝ)) :=
      mem_iUnion.mpr ⟨k, Or.inl rfl⟩
    rw [← D.relFrontier_eq, hfr] at h0
    exact h0
  refine ⟨D, hcar, hm, Nat.pos_of_ne_zero fun hl => ?_⟩
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ D.carrier := by
    rw [hcar]
    change (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1
    norm_num
  rw [D.carrier_eq] at h1
  rcases h1 with h1 | h1
  · obtain ⟨k, -⟩ := mem_iUnion.mp h1
    exact (hm ▸ k).elim0
  · obtain ⟨j, -⟩ := mem_iUnion.mp h1
    exact (hl ▸ j).elim0

end DifferentialGeometry.Topology
