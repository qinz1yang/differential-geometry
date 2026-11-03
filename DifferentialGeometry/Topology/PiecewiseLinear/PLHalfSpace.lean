module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryAdaptation
public import Mathlib.Analysis.Convolution

@[expose] public section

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
