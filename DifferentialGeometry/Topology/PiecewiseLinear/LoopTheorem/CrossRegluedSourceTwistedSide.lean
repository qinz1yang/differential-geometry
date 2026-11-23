/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDouble
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCrossing
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremLocalModels
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryHalfSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceProduct
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceTwistedChart
public import Mathlib.Analysis.Convolution
import all DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceProduct

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def orthantChart : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun p := ((p.1.1 - p.2, p.1.2 - p.2), min p.1.1 (min p.1.2 p.2))
  invFun p :=
    let m := min p.1.1 (min p.1.2 0)
    ((p.1.1 + p.2 - m, p.1.2 + p.2 - m), p.2 - m)
  left_inv p := by
    have hm : min (p.1.1 - p.2) (min (p.1.2 - p.2) 0) =
        min p.1.1 (min p.1.2 p.2) - p.2 := by
      rw [← sub_self p.2, min_sub_sub_right, min_sub_sub_right]
    dsimp
    rw [hm]
    ext <;> ring
  right_inv p := by
    dsimp
    have hm : min (p.1.1 + p.2 - min p.1.1 (min p.1.2 0))
        (min (p.1.2 + p.2 - min p.1.1 (min p.1.2 0))
          (p.2 - min p.1.1 (min p.1.2 0))) = p.2 := by
      calc
        _ = min (p.1.1 + p.2) (min (p.1.2 + p.2) (0 + p.2)) -
            min p.1.1 (min p.1.2 0) := by
          rw [zero_add, min_sub_sub_right, min_sub_sub_right]
        _ = min p.1.1 (min p.1.2 0) + p.2 - min p.1.1 (min p.1.2 0) := by
          rw [min_add_add_right, min_add_add_right]
        _ = _ := by ring
    rw [hm]
    ext <;> ring
  continuous_toFun :=
    ((continuous_fst.fst.sub continuous_snd).prodMk
      (continuous_fst.snd.sub continuous_snd)).prodMk
        (continuous_fst.fst.min (continuous_fst.snd.min continuous_snd))
  continuous_invFun := by dsimp; fun_prop

private theorem isPiecewiseAffineOn_orthantChart :
    IsPiecewiseAffineOn orthantChart univ := by
  have hx : IsPiecewiseAffineOn (fun p : (ℝ × ℝ) × ℝ => p.1.1) univ :=
    isPiecewiseAffineOn_of_affine
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap isOpen_univ
  have hy : IsPiecewiseAffineOn (fun p : (ℝ × ℝ) × ℝ => p.1.2) univ :=
    isPiecewiseAffineOn_of_affine
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap isOpen_univ
  have hz : IsPiecewiseAffineOn (fun p : (ℝ × ℝ) × ℝ => p.2) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap isOpen_univ
  have hn := hz.affine_comp (-AffineMap.id ℝ ℝ)
  change IsPiecewiseAffineOn (fun p : (ℝ × ℝ) × ℝ => -p.2) univ at hn
  change IsPiecewiseAffineOn
    (fun p : (ℝ × ℝ) × ℝ => ((p.1.1 - p.2, p.1.2 - p.2), min p.1.1 (min p.1.2 p.2))) _
  simpa only [sub_eq_add_neg] using
    ((hx.add hn).prod_mk (hy.add hn)).prod_mk (hx.min (hy.min hz))

private noncomputable def intervalCoordinate (a b : ℝ) (upper : Bool) : ℝ ≃ₜ ℝ where
  toFun x := if upper then b - x else x - a
  invFun x := if upper then b - x else x + a
  left_inv x := by cases upper <;> simp
  right_inv x := by cases upper <;> simp
  continuous_toFun := by cases upper <;> dsimp <;> fun_prop
  continuous_invFun := by cases upper <;> dsimp <;> fun_prop

private theorem isPiecewiseAffineOn_intervalCoordinate (a b : ℝ) (upper : Bool) :
    IsPiecewiseAffineOn (intervalCoordinate a b upper) univ := by
  have hc (r : ℝ) : IsPiecewiseAffineOn (fun _ : ℝ => r) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ ℝ r) isOpen_univ
  have hi : IsPiecewiseAffineOn (fun x : ℝ => x) univ :=
    isPiecewiseAffineOn_id isOpen_univ
  cases upper
  · simpa [intervalCoordinate, sub_eq_add_neg] using hi.add (hc (-a))
  · simpa [intervalCoordinate, sub_eq_add_neg] using
      (hc b).add (hi.affine_comp (-AffineMap.id ℝ ℝ))

private theorem intervalCoordinate_mem {a b x : ℝ} (upper : Bool) :
    x ∈ Icc a b ↔ 0 ≤ intervalCoordinate a b upper x ∧
      intervalCoordinate a b upper x ≤ b - a := by
  cases upper <;> dsimp [intervalCoordinate] <;> constructor <;>
    rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem intervalCoordinate_interior {a b x : ℝ} (upper : Bool) :
    x ∈ Ioo a b ↔ 0 < intervalCoordinate a b upper x ∧
      intervalCoordinate a b upper x < b - a := by
  cases upper <;> dsimp [intervalCoordinate] <;> constructor <;>
    rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem exists_intervalCoordinate_lt {a b x : ℝ} (hab : a < b) :
    ∃ upper : Bool, intervalCoordinate a b upper x < b - a := by
  by_cases hx : x < b
  · exact ⟨false, by change x - a < b - a; linarith⟩
  · exact ⟨true, by change b - x < b - a; linarith⟩

private noncomputable def boxCoordinate (a b c d e f : ℝ) (sx sy sz : Bool) :
    ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
  ((intervalCoordinate a b sx).prodCongr (intervalCoordinate c d sy)).prodCongr
    (intervalCoordinate e f sz)

private theorem boxCoordinate_apply (a b c d e f : ℝ) (sx sy sz : Bool)
    (p : (ℝ × ℝ) × ℝ) :
    boxCoordinate a b c d e f sx sy sz p =
      ((intervalCoordinate a b sx p.1.1, intervalCoordinate c d sy p.1.2),
        intervalCoordinate e f sz p.2) := rfl

private theorem isPiecewiseAffineOn_boxCoordinate (a b c d e f : ℝ) (sx sy sz : Bool) :
    IsPiecewiseAffineOn (boxCoordinate a b c d e f sx sy sz) univ := by
  have h := ((isPiecewiseAffineOn_intervalCoordinate a b sx).prodMap
    (isPiecewiseAffineOn_intervalCoordinate c d sy)).prodMap
      (isPiecewiseAffineOn_intervalCoordinate e f sz)
  simpa [boxCoordinate, Homeomorph.prodCongr] using h

private theorem boxCoordinate_mem {a b c d e f : ℝ} {sx sy sz : Bool}
    {p : (ℝ × ℝ) × ℝ} :
    p ∈ ((Icc a b ×ˢ Icc c d) ×ˢ Icc e f) ↔
      (0 ≤ (boxCoordinate a b c d e f sx sy sz p).1.1 ∧
        (boxCoordinate a b c d e f sx sy sz p).1.1 ≤ b - a) ∧
      (0 ≤ (boxCoordinate a b c d e f sx sy sz p).1.2 ∧
        (boxCoordinate a b c d e f sx sy sz p).1.2 ≤ d - c) ∧
      (0 ≤ (boxCoordinate a b c d e f sx sy sz p).2 ∧
        (boxCoordinate a b c d e f sx sy sz p).2 ≤ f - e) := by
  change (p.1.1 ∈ Icc a b ∧ p.1.2 ∈ Icc c d) ∧ p.2 ∈ Icc e f ↔ _
  rw [boxCoordinate_apply]
  rw [intervalCoordinate_mem sx, intervalCoordinate_mem sy, intervalCoordinate_mem sz]
  tauto

private theorem boxCoordinate_interior {a b c d e f : ℝ} {sx sy sz : Bool}
    {p : (ℝ × ℝ) × ℝ} :
    p ∈ interior ((Icc a b ×ˢ Icc c d) ×ˢ Icc e f) ↔
      (0 < (boxCoordinate a b c d e f sx sy sz p).1.1 ∧
        (boxCoordinate a b c d e f sx sy sz p).1.1 < b - a) ∧
      (0 < (boxCoordinate a b c d e f sx sy sz p).1.2 ∧
        (boxCoordinate a b c d e f sx sy sz p).1.2 < d - c) ∧
      (0 < (boxCoordinate a b c d e f sx sy sz p).2 ∧
        (boxCoordinate a b c d e f sx sy sz p).2 < f - e) := by
  rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_Icc]
  change (p.1.1 ∈ Ioo a b ∧ p.1.2 ∈ Ioo c d) ∧ p.2 ∈ Ioo e f ↔ _
  rw [boxCoordinate_apply]
  rw [intervalCoordinate_interior sx, intervalCoordinate_interior sy,
    intervalCoordinate_interior sz]
  tauto

theorem isPLHalfSpacePairAt_box {a b c d e f : ℝ} (hab : a < b) (hcd : c < d) (hef : e < f)
    (z : EuclideanSpace ℝ (Fin 3)) :
    IsPLHalfSpacePairAt (spliceEmbedding '' ((Icc a b ×ˢ Icc c d) ×ˢ Icc e f))
      (frontier (spliceEmbedding '' ((Icc a b ×ˢ Icc c d) ×ˢ Icc e f))) z := by
  let box : Set ((ℝ × ℝ) × ℝ) := (Icc a b ×ˢ Icc c d) ×ˢ Icc e f
  let side : Set (EuclideanSpace ℝ (Fin 3)) := spliceEmbedding '' box
  let p := spliceEmbedding.symm z
  obtain ⟨sx, hx⟩ := exists_intervalCoordinate_lt (a := a) (b := b) (x := p.1.1) hab
  obtain ⟨sy, hy⟩ := exists_intervalCoordinate_lt (a := c) (b := d) (x := p.1.2) hcd
  obtain ⟨sz, hz⟩ := exists_intervalCoordinate_lt (a := e) (b := f) (x := p.2) hef
  let A := boxCoordinate a b c d e f sx sy sz
  let F := spliceEmbedding.toHomeomorph.symm.trans A
  let chart := (F.trans orthantChart).trans spliceEmbedding.toHomeomorph
  let O : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | (F y).1.1 < b - a ∧ (F y).1.2 < d - c ∧ (F y).2 < f - e}
  have hO : IsOpen O :=
    (isOpen_lt F.continuous.fst.fst continuous_const).inter
      ((isOpen_lt F.continuous.fst.snd continuous_const).inter
        (isOpen_lt F.continuous.snd continuous_const))
  have hzO : z ∈ O := by
    exact ⟨by simpa [F, A, p, boxCoordinate_apply] using hx,
      by simpa [F, A, p, boxCoordinate_apply] using hy,
      by simpa [F, A, p, boxCoordinate_apply] using hz⟩
  have hplace : IsPiecewiseAffineOn (⇑spliceEmbedding.symm) univ :=
    isPiecewiseAffineOn_of_affine spliceEmbedding.symm.toLinearMap.toAffineMap isOpen_univ
  have hF : IsPiecewiseAffineOn F univ := by
    have h := (isPiecewiseAffineOn_boxCoordinate a b c d e f sx sy sz).comp hplace
    rw [preimage_univ, inter_univ] at h
    exact h.congr fun _ _ => rfl
  have hchart : IsPiecewiseAffineOn chart univ := by
    have h := isPiecewiseAffineOn_orthantChart.comp hF
    rw [preimage_univ, inter_univ] at h
    exact h.affine_comp spliceEmbedding.toLinearMap.toAffineMap
  let ℓ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp spliceEmbedding.symm.toLinearMap
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := congrArg (fun l => l (spliceEmbedding ((0, 0), 1))) h
    norm_num [ℓ] at h'
  have hchart_eval (y : EuclideanSpace ℝ (Fin 3)) :
      ℓ (chart y) = min (F y).1.1 (min (F y).1.2 (F y).2) := by
    change (spliceEmbedding.symm (spliceEmbedding (orthantChart (F y)))).2 = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hmem (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ O) :
      y ∈ side ↔ 0 ≤ ℓ (chart y) := by
    have hplace : y ∈ side ↔ spliceEmbedding.symm y ∈ box := by
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hu
      · intro hy
        exact ⟨spliceEmbedding.symm y, hy, spliceEmbedding.apply_symm_apply y⟩
    rw [hplace]
    change spliceEmbedding.symm y ∈ ((Icc a b ×ˢ Icc c d) ×ˢ Icc e f) ↔
      0 ≤ ℓ (chart y)
    rw [boxCoordinate_mem (sx := sx) (sy := sy) (sz := sz), hchart_eval]
    simp only [le_min_iff]
    exact ⟨fun h => ⟨h.1.1, h.2.1.1, h.2.2.1⟩,
      fun h => ⟨⟨h.1, hy.1.le⟩, ⟨h.2.1, hy.2.1.le⟩, ⟨h.2.2, hy.2.2.le⟩⟩⟩
  have hint (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ O) :
      y ∈ interior side ↔ 0 < ℓ (chart y) := by
    have hplace : y ∈ interior side ↔ spliceEmbedding.symm y ∈ interior box := by
      have hi : interior side = spliceEmbedding '' interior box :=
        (spliceEmbedding.toHomeomorph.image_interior box).symm
      rw [hi]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hu
      · intro hy
        exact ⟨spliceEmbedding.symm y, hy, spliceEmbedding.apply_symm_apply y⟩
    rw [hplace]
    change spliceEmbedding.symm y ∈ interior ((Icc a b ×ˢ Icc c d) ×ˢ Icc e f) ↔
      0 < ℓ (chart y)
    rw [boxCoordinate_interior (sx := sx) (sy := sy) (sz := sz), hchart_eval]
    simp only [lt_min_iff]
    exact ⟨fun h => ⟨h.1.1, h.2.1.1, h.2.2.1⟩,
      fun h => ⟨⟨h.1, hy.1⟩, ⟨h.2.1, hy.2.1⟩, ⟨h.2.2, hy.2.2⟩⟩⟩
  have hatlas : chart.toOpenPartialHomeomorph ∈
      (plGroupoid 3).maximalAtlas (EuclideanSpace ℝ (Fin 3)) :=
    (plGroupoid 3).mem_maximalAtlas_of_mem_groupoid
      (mem_plGroupoid_of_isPiecewiseAffineOn hchart)
  have hcompact : IsCompact side := by
    dsimp [side, box]
    exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
      spliceEmbedding.continuous
  refine ⟨chart.toOpenPartialHomeomorph.restr O, ℓ,
    restr_mem_maximalAtlas (G := plGroupoid 3) hatlas hO, hℓ,
    ⟨mem_univ _, hO.interior_eq.symm ▸ hzO⟩,
    fun y hy => hmem y (interior_subset hy.2), ?_⟩
  intro y hy
  change y ∈ frontier side ↔ ℓ (chart y) = 0
  rw [hcompact.isClosed.frontier_eq, Set.mem_sdiff,
    hmem y (interior_subset hy.2), hint y (interior_subset hy.2), not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLHalfSpacePairAt_crossingProductSide (z : EuclideanSpace ℝ (Fin 3)) :
    IsPLHalfSpacePairAt crossingProductSide (frontier crossingProductSide) z := by
  simpa [crossingProductSide, crossingProductBox] using
    isPLHalfSpacePairAt_box (a := -3) (b := 2) (c := -3) (d := 5) (e := 0) (f := 1)
      (by norm_num) (by norm_num) (by norm_num) z

theorem isPLBoundarySide_crossingProductCell :
    IsPLBoundarySide crossingProductCell crossingProductSide (frontier crossingProductSide) := by
  refine ⟨image_subset_iff.mpr crossingProductCell_mapsTo_side,
    isCompact_crossingProductSide.isClosed, isClosed_frontier, ?_,
    fun z _ => isPLHalfSpacePairAt_crossingProductSide z⟩
  rintro y ⟨x, ⟨hx, hnot⟩, rfl⟩
  have hside := crossingProductCell_mapsTo_side hx
  by_contra hint
  apply hnot
  rw [← crossingProductCell_preimage_frontier_side]
  exact ⟨hx, ⟨subset_closure hside, hint⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def sideCoordinate (a : ℝ) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun p := ((p.1.1 - a, 16 / 3 * p.1.2 + 1), p.2)
  invFun p := ((p.1.1 + a, 3 / 16 * (p.1.2 - 1)), p.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def sideAffine (a : ℝ) : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ((ℝ × ℝ) × ℝ) :=
  let x := ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let y := ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let z := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  ((x - AffineMap.const ℝ _ a).prod
    ((16 / 3 : ℝ) • y + AffineMap.const ℝ _ 1)).prod z

private noncomputable def placedSideCoordinate (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (spliceEmbedding.toHomeomorph.symm.trans (sideCoordinate a)).trans spliceEmbedding.toHomeomorph

private theorem placedSideCoordinate_mem_groupoid (a : ℝ) :
    (placedSideCoordinate a).toOpenPartialHomeomorph ∈ plGroupoid 3 := by
  let A := spliceEmbedding.toLinearMap.toAffineMap.comp
    ((sideAffine a).comp spliceEmbedding.symm.toLinearMap.toAffineMap)
  apply mem_plGroupoid_of_isPiecewiseAffineOn
  exact (isPiecewiseAffineOn_of_affine A isOpen_univ).congr fun _ _ => rfl

private theorem trans_mem_atlas {e : OpenPartialHomeomorph halfTurnQuotient
    (EuclideanSpace ℝ (Fin 3))} {k : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ (plGroupoid 3).maximalAtlas halfTurnQuotient) (hk : k ∈ plGroupoid 3) :
    e.trans k ∈ (plGroupoid 3).maximalAtlas halfTurnQuotient := by
  intro e' he'
  obtain ⟨h₁, h₂⟩ := he e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc]
    exact (plGroupoid 3).trans ((plGroupoid 3).symm hk) h₁
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (plGroupoid 3).trans h₂ hk

private theorem sideCoordinate_mem {a : ℝ} {p : (ℝ × ℝ) × ℝ}
    (hp : p.1.1 ∈ Ioo (a - 1 / 4) (a + 1 / 4)) :
    p ∈ twistedSideLift ↔ sideCoordinate a p ∈ crossingProductBox := by
  change ((p.1.1 ∈ univ ∧ -3 / 4 ≤ p.1.2 ∧ p.1.2 ≤ 3 / 4) ∧
    0 ≤ p.2 ∧ p.2 ≤ 1) ↔
      (((-3 ≤ p.1.1 - a ∧ p.1.1 - a ≤ 2) ∧
        -3 ≤ 16 / 3 * p.1.2 + 1 ∧ 16 / 3 * p.1.2 + 1 ≤ 5) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
  constructor
  · rintro ⟨⟨_, hy₁, hy₂⟩, ht⟩
    have hn : (1 / 4 : ℝ) ≤ 3 ∧ (1 / 4 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 16 / 3 ∧
        (0 : ℝ) ≤ 3 / 16 ∧ (16 / 3 : ℝ) * (-3 / 4) + 1 = -3 ∧
        (16 / 3 : ℝ) * (3 / 4) + 1 = 5 ∧ (3 / 16 : ℝ) * (-3 - 1) = -3 / 4 ∧
        (3 / 16 : ℝ) * (5 - 1) = 3 / 4 := by
      norm_num
    have h1 : (-3 : ℝ) ≤ p.1.1 - a :=
      le_sub_iff_add_le.mpr ((add_comm (-3) a).symm ▸
        (le_trans (sub_le_sub_left hn.1 a) hp.1.le))
    have h2 : p.1.1 - a ≤ 2 :=
      sub_le_iff_le_add.mpr ((add_comm 2 a).symm ▸
        (le_trans hp.2.le (add_le_add_right hn.2.1 a)))
    have h3 : (-3 : ℝ) ≤ 16 / 3 * p.1.2 + 1 :=
      hn.2.2.2.2.1 ▸ (add_le_add_left (mul_le_mul_of_nonneg_left hy₁ hn.2.2.1) 1)
    have h4 : 16 / 3 * p.1.2 + 1 ≤ 5 :=
      hn.2.2.2.2.2.1 ▸ (add_le_add_left (mul_le_mul_of_nonneg_left hy₂ hn.2.2.1) 1)
    exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, ht⟩
  · rintro ⟨⟨_, hy₁, hy₂⟩, ht⟩
    have hn : (0 : ℝ) ≤ 3 / 16 ∧ (3 / 16 : ℝ) * (-3 - 1) = -3 / 4 ∧
        (3 / 16 : ℝ) * (5 - 1) = 3 / 4 := by
      norm_num
    have hscale : (3 / 16 : ℝ) * (16 / 3 * p.1.2) = p.1.2 := by ring
    have h5 : (-3 / 4 : ℝ) ≤ p.1.2 :=
      hn.2.1 ▸ (hscale ▸ mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hy₁) hn.1)
    have h6 : p.1.2 ≤ 3 / 4 :=
      hn.2.2 ▸ (hscale ▸ mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hy₂) hn.1)
    exact ⟨⟨mem_univ _, h5, h6⟩, ht⟩

private theorem sideCoordinate_interior {a : ℝ} {p : (ℝ × ℝ) × ℝ}
    (hp : p.1.1 ∈ Ioo (a - 1 / 4) (a + 1 / 4)) :
    p ∈ interior twistedSideLift ↔ sideCoordinate a p ∈ interior crossingProductBox := by
  simp only [twistedSideLift, crossingProductBox, interior_prod_eq, interior_univ, interior_Icc]
  change ((p.1.1 ∈ univ ∧ -3 / 4 < p.1.2 ∧ p.1.2 < 3 / 4) ∧
    0 < p.2 ∧ p.2 < 1) ↔
      (((-3 < p.1.1 - a ∧ p.1.1 - a < 2) ∧
        -3 < 16 / 3 * p.1.2 + 1 ∧ 16 / 3 * p.1.2 + 1 < 5) ∧ 0 < p.2 ∧ p.2 < 1)
  constructor
  · rintro ⟨⟨_, hy₁, hy₂⟩, ht⟩
    have hn : (1 / 4 : ℝ) < 3 ∧ (1 / 4 : ℝ) < 2 ∧ (0 : ℝ) < 16 / 3 ∧
        (0 : ℝ) < 3 / 16 ∧ (16 / 3 : ℝ) * (-3 / 4) + 1 = -3 ∧
        (16 / 3 : ℝ) * (3 / 4) + 1 = 5 ∧ (3 / 16 : ℝ) * (-3 - 1) = -3 / 4 ∧
        (3 / 16 : ℝ) * (5 - 1) = 3 / 4 := by
      norm_num
    have h1 : (-3 : ℝ) < p.1.1 - a :=
      lt_sub_iff_add_lt.mpr ((add_comm (-3) a).symm ▸
        (lt_trans (sub_lt_sub_left hn.1 a) hp.1))
    have h2 : p.1.1 - a < 2 :=
      sub_lt_iff_lt_add.mpr ((add_comm 2 a).symm ▸
        (lt_trans hp.2 (add_lt_add_right hn.2.1 a)))
    have h3 : (-3 : ℝ) < 16 / 3 * p.1.2 + 1 :=
      hn.2.2.2.2.1 ▸ (add_lt_add_left (mul_lt_mul_of_pos_left hy₁ hn.2.2.1) 1)
    have h4 : 16 / 3 * p.1.2 + 1 < 5 :=
      hn.2.2.2.2.2.1 ▸ (add_lt_add_left (mul_lt_mul_of_pos_left hy₂ hn.2.2.1) 1)
    exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, ht⟩
  · rintro ⟨⟨_, hy₁, hy₂⟩, ht⟩
    have hn : (0 : ℝ) < 3 / 16 ∧ (3 / 16 : ℝ) * (-3 - 1) = -3 / 4 ∧
        (3 / 16 : ℝ) * (5 - 1) = 3 / 4 := by
      norm_num
    have hscale : (3 / 16 : ℝ) * (16 / 3 * p.1.2) = p.1.2 := by ring
    have h5 : (-3 / 4 : ℝ) < p.1.2 :=
      hn.2.1 ▸ (hscale ▸ mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr hy₁) hn.1)
    have h6 : p.1.2 < 3 / 4 :=
      hn.2.2 ▸ (hscale ▸ mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr hy₂) hn.1)
    exact ⟨⟨mem_univ _, h5, h6⟩, ht⟩

private theorem side_chart_pair (a : ℝ) {q : halfTurnQuotient}
    (hq : q ∈ (halfTurnSlabChart a).source) :
    (q ∈ twistedStripSide ↔
      placedSideCoordinate a (halfTurnSlabChart a q) ∈ crossingProductSide) ∧
    (q ∈ frontier twistedStripSide ↔
      placedSideCoordinate a (halfTurnSlabChart a q) ∈ frontier crossingProductSide) := by
  let p := spliceEmbedding.symm (halfTurnSlabChart a q)
  have hp : p.1.1 ∈ Ioo (a - 1 / 4) (a + 1 / 4) := (halfTurnSlabChart a).map_source hq
  have hqeq : halfTurnProjection p = q := (halfTurnSlabChart a).left_inv hq
  have hside : q ∈ twistedStripSide ↔ p ∈ twistedSideLift := by
    rw [← hqeq]
    change p ∈ halfTurnProjection ⁻¹' twistedStripSide ↔ _
    rw [halfTurnProjection_preimage_twistedStripSide]
  have hfront : q ∈ frontier twistedStripSide ↔ p ∈ frontier twistedSideLift := by
    rw [← hqeq]
    change p ∈ halfTurnProjection ⁻¹' frontier twistedStripSide ↔ _
    rw [halfTurnProjection_preimage_frontier_twistedStripSide]
  constructor
  · rw [hside]
    change p ∈ twistedSideLift ↔ spliceEmbedding (sideCoordinate a p) ∈
      spliceEmbedding '' crossingProductBox
    rw [spliceEmbedding.injective.mem_set_image]
    exact sideCoordinate_mem hp
  · rw [hfront]
    have hf : frontier crossingProductSide = spliceEmbedding '' frontier crossingProductBox :=
      (spliceEmbedding.toHomeomorph.image_frontier _).symm
    rw [hf]
    change p ∈ frontier twistedSideLift ↔ spliceEmbedding (sideCoordinate a p) ∈
      spliceEmbedding '' frontier crossingProductBox
    rw [spliceEmbedding.injective.mem_set_image,
      isClosed_twistedSideLift.frontier_eq,
      isHPolytope_crossingProductBox.isPolyhedron.isClosed.frontier_eq,
      mem_sdiff, mem_sdiff, sideCoordinate_mem hp, sideCoordinate_interior hp]

theorem isPLHalfSpacePairAt_twistedStripSide (z : halfTurnQuotient) :
    IsPLHalfSpacePairAt twistedStripSide (frontier twistedStripSide) z := by
  obtain ⟨p, rfl⟩ := surjective_halfTurnProjection z
  let a := p.1.1
  let e₀ := halfTurnSlabChart a
  let k := e₀.trans (placedSideCoordinate a).toOpenPartialHomeomorph
  have hk := trans_mem_atlas (halfTurnSlabChart_mem_maximalAtlas a)
    (placedSideCoordinate_mem_groupoid a)
  have hpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hz₀ : halfTurnProjection p ∈ e₀.source :=
    (halfTurnSlabChart_side (a := a) (p := p)
      ⟨by dsimp [a]; exact sub_lt_self p.1.1 hpos,
        by dsimp [a]; exact lt_add_of_pos_right p.1.1 hpos⟩).1
  have hzk : halfTurnProjection p ∈ k.source := ⟨hz₀, mem_univ _⟩
  obtain ⟨e, ℓ, he, hℓ, hz, hW, hH⟩ := isPLHalfSpacePairAt_crossingProductSide
    (k (halfTurnProjection p))
  have heG : e ∈ plGroupoid 3 := by
    have h := (he (OpenPartialHomeomorph.refl _) (by simp)).2
    simpa only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using h
  refine ⟨k.trans e, ℓ, trans_mem_atlas hk heG, hℓ, ⟨hzk, hz⟩, ?_, ?_⟩
  · intro q hq
    exact (side_chart_pair a hq.1.1).1.trans (hW (k q) hq.2)
  · intro q hq
    exact (side_chart_pair a hq.1.1).2.trans (hH (k q) hq.2)

theorem isPLBoundarySide_twistedStripCell :
    IsPLBoundarySide twistedStripCell twistedStripSide (frontier twistedStripSide) := by
  refine ⟨image_subset_iff.mpr twistedStripCell_mapsTo_side,
    isClosed_twistedStripSide, isClosed_frontier, ?_,
    fun z _ => isPLHalfSpacePairAt_twistedStripSide z⟩
  rintro y ⟨x, ⟨hx, hnot⟩, rfl⟩
  have hside := twistedStripCell_mapsTo_side hx
  by_contra hint
  apply hnot
  rw [← twistedStripCell_preimage_frontier_side]
  exact ⟨hx, subset_closure hside, hint⟩

end DifferentialGeometry.Topology.PiecewiseLinear
