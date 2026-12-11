module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldEuclidBijective
public import DifferentialGeometry.Geometry.Euclidean.EuclidShapeFold
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Set Metric
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean

variable (σ : Geometry.Euclidean.EuclidShape)

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wallNbhd : Fin 3 → Set ℂ
  | 0 => σ.wallNbhdZero
  | 1 => σ.wallNbhdOne
  | 2 => σ.wallNbhdTwo

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.isOpen_wallNbhd (i : Fin 3) : IsOpen (σ.wallNbhd i) := by
  fin_cases i
  · exact σ.isOpen_wallNbhdZero
  · exact σ.isOpen_wallNbhdOne
  · exact σ.isOpen_wallNbhdTwo

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wall_mem_wallNbhd (i : Fin 3) {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0)
    (hw : σ.wallSide i z = 0) : z ∈ σ.wallNbhd i := by
  fin_cases i
  · exact σ.wall_mem_wallNbhdZero hz h0 hw
  · exact σ.wall_mem_wallNbhdOne hz h0 hw
  · exact σ.wall_mem_wallNbhdTwo hz h0 hw

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.refl_mapsTo_wallNbhd (i : Fin 3) : MapsTo (σ.refl i) (σ.wallNbhd i) (σ.wallNbhd i) := by
  fin_cases i
  · exact σ.refl_mapsTo_wallNbhdZero
  · exact σ.refl_mapsTo_wallNbhdOne
  · exact σ.refl_mapsTo_wallNbhdTwo

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.preFold_refl (i : Fin 3) {z : ℂ} (hz : z ∈ σ.wallNbhd i) :
    σ.preFold (σ.refl i z) = conj (σ.preFold z) := by
  fin_cases i
  · exact σ.preFold_refl_zero hz
  · exact σ.preFold_refl_one hz
  · exact σ.preFold_refl_two hz

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.coreRadius_lt_of_strip {i : Fin 3} {z : ℂ} (h : |σ.wallSide i z| < σ.cornerShrink) :
    σ.coreRadius < ‖z - σ.incenter‖ := by
  have hm : 0 < σ.coreMargin := σ.core_consts.1
  have : σ.coreRadius + σ.coreMargin < ‖z - σ.incenter‖ := by
    fin_cases i
    · exact σ.core_lt_of_strip_zero h
    · exact σ.core_lt_of_strip_one h
    · exact σ.core_lt_of_strip_two h
  exact lt_trans (lt_add_of_pos_right σ.coreRadius hm) this

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.far_of_wallNbhd (i : Fin 3) {z : ℂ} (hz : z ∈ σ.wallNbhd i) :
    z ≠ 0 ∧ z ∈ σ.goodSet ∧ σ.coreRadius < ‖z - σ.incenter‖ := by
  fin_cases i
  · obtain ⟨⟨a1, a2, a3, -⟩, -⟩ := hz
    refine ⟨fun h0 => ?_, a3, σ.coreRadius_lt_of_strip (i := 0) a1⟩
    rw [h0, norm_zero, zero_re, add_zero] at a2
    exact lt_irrefl _ a2
  · obtain ⟨⟨a1, a2, a3, -⟩, -⟩ := hz
    refine ⟨fun h0 => ?_, a3, σ.coreRadius_lt_of_strip (i := 1) a1⟩
    rw [h0, norm_zero, zero_re, add_zero] at a2
    exact lt_irrefl _ a2
  · obtain ⟨⟨a1, a3, -⟩, -⟩ := hz
    refine ⟨fun h0 => ?_, a3, σ.coreRadius_lt_of_strip (i := 2) a1⟩
    have := σ.norm_of_strip_two a1
    rw [h0, norm_zero] at this
    exact absurd this (not_lt_of_ge (le_of_lt σ.params.2.2.2.2.2.2.1))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.strip_of_near (i : Fin 3) {z v : ℂ} (hv : σ.wallSide i v = 0)
    (h : ‖z - v‖ < σ.cornerShrink) : |σ.wallSide i z| < σ.cornerShrink := by
  have := σ.abs_wallSide_sub_le i z v
  rw [hv, sub_zero] at this
  exact lt_of_le_of_lt this h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.cornerShrink_lt_germRadius : σ.cornerShrink < σ.germRadius := by
  unfold Geometry.Euclidean.EuclidShape.cornerShrink Geometry.Euclidean.EuclidShape.germRadius
  exact div_lt_div_of_pos_left σ.inradius_pos (by norm_num) (by norm_num)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.cornerShrink_lt_outerGermRadius : σ.cornerShrink < σ.outerGermRadius := by
  unfold Geometry.Euclidean.EuclidShape.cornerShrink Geometry.Euclidean.EuclidShape.outerGermRadius
  exact div_lt_div_of_pos_left σ.inradius_pos (by norm_num) (by norm_num)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.cornerShrink_lt_half : σ.cornerShrink < 1 / 2 := by
  unfold Geometry.Euclidean.EuclidShape.cornerShrink
  exact lt_trans (div_lt_self σ.inradius_pos (by norm_num)) σ.inradius_lt_half

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.ne_zero_of_near_vertexOne {z : ℂ} (h : ‖z - σ.vertexOne‖ < σ.cornerShrink) : z ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg, σ.norm_vertexOne] at h
  exact absurd h (not_lt_of_ge (le_trans (le_of_lt σ.cornerShrink_lt_half) σ.half_le_sin_θ₂))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.ne_zero_of_near_vertexTwo {z : ℂ} (h : ‖z - σ.vertexTwo‖ < σ.cornerShrink) : z ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg, σ.norm_vertexTwo] at h
  exact absurd h (not_lt_of_ge (le_trans (le_of_lt σ.cornerShrink_lt_half) σ.half_le_sin_θ₁))

end DifferentialGeometry.Geometry.Euclidean.EuclidShape

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape



theorem exists_foldData_flat (σ : CompactShape) (h : σ.curv = .flat) : Nonempty σ.FoldData := by
  set τ := σ.toEuclidShape h with hτ
  obtain ⟨F, U, hUo, h0U, hTU, hUmem, hF, hdet, hagree, hinj, hmaps⟩ := τ.exists_foldCore
  have hfar : ∀ z, τ.coreRadius < ‖z - τ.incenter‖ → F z = τ.preFold z := fun z hz =>
    hagree z hz.le
  have hstripU : ∀ (i : Fin 3) (z : ℂ), z ≠ 0 → z ∈ τ.goodSet →
      |τ.wallSide i z| < τ.cornerShrink → z ∈ U ∧ F z = τ.preFold z := by
    intro i z hz0 hg hs
    have hc := τ.coreRadius_lt_of_strip hs
    exact ⟨hUmem z hz0 hg hc, hfar z hc⟩
  have hgood : ∀ i (z : ℂ), z ∈ τ.wallNbhd i → z ∈ U ∧ F z = τ.preFold z := by
    intro i z hz
    obtain ⟨hz0, hg, hc⟩ := τ.far_of_wallNbhd i hz
    exact ⟨hUmem z hz0 hg hc, hfar z hc⟩
  have hreal : ∀ i, ∀ z ∈ τ.triangle, z ≠ 0 → τ.wallSide i z = 0 → (F z).im = 0 := by
    intro i z hz hz0 hw
    have hV := τ.wall_mem_wallNbhd i hz hz0 hw
    have e := τ.preFold_refl i hV
    rw [τ.refl_of_wallSide_eq_zero hw, ← (hgood i z hV).2] at e
    exact Complex.conj_eq_iff_im.1 e.symm
  have hv1 : F τ.vertexOne = 3 / 2 := by
    have hs := τ.strip_of_near 2 τ.wallSide_two_vertexOne
      (by rw [sub_self, norm_zero]; exact τ.cornerShrink_pos)
    rw [hfar _ (τ.coreRadius_lt_of_strip hs), τ.preFold_eq_apexOne (by
      change ‖_ - _‖ < _
      rw [sub_self, norm_zero]
      exact τ.params.2.2.2.2.2.2.2.2.2.2.2.2.1), Geometry.Euclidean.EuclidShape.apexOne, τ.rotOne_vertexOne,
      zero_pow (by have := τ.two_le_p₁; omega)]
    simp only [zero_div, add_zero]
  have hv2 : F τ.vertexTwo = -(3 / 2) := by
    have hs := τ.strip_of_near 2 τ.wallSide_two_vertexTwo
      (by rw [sub_self, norm_zero]; exact τ.cornerShrink_pos)
    rw [hfar _ (τ.coreRadius_lt_of_strip hs), τ.preFold_eq_apexTwo (by
      change ‖_ - _‖ < _
      rw [sub_self, norm_zero]
      exact τ.params.2.2.2.2.2.2.2.2.2.2.2.2.1), Geometry.Euclidean.EuclidShape.apexTwo, τ.rotTwo_vertexTwo,
      zero_pow (by have := τ.two_le_p₂; omega)]
    simp only [zero_div, add_zero]
  have houter : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < τ.cornerShrink →
      z ∈ U ∧ F z = DifferentialGeometry.Geometry.Euclidean.compactOuterGerm σ.p₃ z := by
    intro z hz0 hz
    have hpo : z ∈ τ.pieceOuter := ⟨hz0, hz.trans τ.cornerShrink_lt_outerGermRadius⟩
    have hs := τ.strip_of_near 0 τ.wallSide_zero_zero (by rwa [sub_zero])
    obtain ⟨hU, hFz⟩ := hstripU 0 z (norm_pos_iff.1 hz0)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hpo))))))) hs
    exact ⟨hU, hFz.trans (τ.preFold_eq_outer hpo)⟩
  have hbij := Geometry.Euclidean.EuclidShape.bijOn_of_local hUo hTU hF (fun z hz h1 h2 => (hdet z hz h1 h2).ne')
    hreal hinj hmaps hv1 hv2 τ.cornerShrink_pos fun z hz0 hz => (houter z hz0 hz).2
  rw [← triangle_flat h] at hTU hbij
  refine ⟨{
    U := U
    f := F
    isOpen_U := hUo
    U_subset_plane := by rw [plane_flat h]; exact subset_univ U
    zero_not_mem_U := h0U
    triangle_diff_subset_U := hTU
    contDiffOn_f := hF
    det_fderiv_pos := fun z hz h1 h2 => by
      rw [vertexOne_flat h] at h1
      rw [vertexTwo_flat h] at h2
      exact hdet z hz h1 h2
    V := τ.wallNbhd
    isOpen_V := τ.isOpen_wallNbhd
    V_subset_U := fun i z hz => (hgood i z hz).1
    V_subset_reflChart := fun i => by rw [reflChart_flat h]; exact subset_univ _
    foldWall_diff_subset_V := fun i z hz => by
      rw [foldWall_flat h] at hz
      exact τ.wall_mem_wallNbhd i hz.1.1 hz.2 hz.1.2
    refl_mapsTo_V := fun i z hz => by
      rw [refl_flat h]
      exact τ.refl_mapsTo_wallNbhd i hz
    f_refl := fun i z hz => by
      rw [refl_flat h, (hgood i _ (τ.refl_mapsTo_wallNbhd i hz)).2, (hgood i z hz).2]
      exact τ.preFold_refl i hz
    bijOn_f := hbij
    apexRadius := fun _ => τ.cornerShrink
    apexRadius_pos := fun _ => τ.cornerShrink_pos
    f_apexOne := fun z hz => by
      rw [apexDisc_flat h, vertexOne_flat h] at hz
      change ‖z - τ.vertexOne‖ < τ.cornerShrink at hz
      have hpa : z ∈ τ.pieceApexOne := hz.trans τ.cornerShrink_lt_germRadius
      obtain ⟨hU, hFz⟩ := hstripU 2 z (τ.ne_zero_of_near_vertexOne hz)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hpa))))))))
        (τ.strip_of_near 2 τ.wallSide_two_vertexOne hz)
      refine ⟨hU, ?_⟩
      rw [hFz, τ.preFold_eq_apexOne hpa, Geometry.Euclidean.EuclidShape.apexOne, rotOne_flat h]
      rfl
    f_apexTwo := fun z hz => by
      rw [apexDisc_flat h, vertexTwo_flat h] at hz
      change ‖z - τ.vertexTwo‖ < τ.cornerShrink at hz
      have hpa : z ∈ τ.pieceApexTwo := hz.trans τ.cornerShrink_lt_germRadius
      obtain ⟨hU, hFz⟩ := hstripU 2 z (τ.ne_zero_of_near_vertexTwo hz)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hpa))))))))
        (τ.strip_of_near 2 τ.wallSide_two_vertexTwo hz)
      refine ⟨hU, ?_⟩
      rw [hFz, τ.preFold_eq_apexTwo hpa, Geometry.Euclidean.EuclidShape.apexTwo, rotTwo_flat h]
      rfl
    f_outer := fun z hz0 hz => houter z hz0 hz }⟩



theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.nonempty_foldData (σ : Geometry.Euclidean.EuclidShape) : Nonempty σ.toCompactShape.FoldData :=
  σ.toCompactShape.exists_foldData_flat σ.toCompactShape_curv

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape
