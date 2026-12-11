module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatCover
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatFold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert




section Sectors

variable {σ : Euclidean.EuclidShape}

end Sectors

section Surj

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (h0 : d.orbChi = 0)
  (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData)

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometryFlatFold.flatDatum C hc h3 h0 D

theorem flatMap_of_triangle {x : ModelCoordinates} (hz : SolidTorus.planeOf x ∈ (𝒦).σ.triangle)
    (hz0 : SolidTorus.planeOf x ≠ 0) (hz1 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexOne)
    (hz2 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexTwo) :
    ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = C.closedChart hc h3 ((𝒦).liftP x) ∧ x ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦) := by
  have hcov := ClosedTriangleGeometryFlatCover.triangle_diff_subset_cover (𝒦).D ⟨hz, hz0⟩
  simp only [mem_union] at hcov
  have hdom : ∀ h : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D ∨ SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D ∨
      SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D ∨ SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D, x ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦) := by
    intro h
    change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦)
    simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union, mem_ofPred_eq]
    rcases h with hm | hd | hd | hd
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hd)))
    · exact Or.inl (Or.inr hd)
    · exact Or.inr hd
  rcases hcov with ((hm | hd) | hd) | hd
  · exact ⟨ClosedTriangleGeometryFlatFold.flatMap_of_main C hc h3 h0 D hm, hdom (Or.inl hm)⟩
  · refine ⟨?_, hdom (Or.inr (Or.inl hd))⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 _ hd]
    exact ClosedTriangleGeometryFlatFold.tubeOne_eq_liftP C hc h3 h0 D hd (Geometry.Euclidean.EuclidShape.triangle_sector_one hz hz1)
  · refine ⟨?_, hdom (Or.inr (Or.inr (Or.inl hd)))⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 _ hd]
    exact ClosedTriangleGeometryFlatFold.tubeTwo_eq_liftP C hc h3 h0 D hd (Geometry.Euclidean.EuclidShape.triangle_sector_two hz hz2)
  · refine ⟨?_, hdom (Or.inr (Or.inr (Or.inr hd)))⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 _ hd]
    exact ClosedTriangleGeometryFlatFold.tubeThree_eq_liftP C hc h3 h0 D hd (Geometry.Euclidean.EuclidShape.triangle_sector_three hz hz0)

theorem flatMap_of_conjTriangle {x : ModelCoordinates}
    (hz : conj (SolidTorus.planeOf x) ∈ (𝒦).σ.triangle) (hz0 : conj (SolidTorus.planeOf x) ≠ 0)
    (hz1 : conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexOne) (hz2 : conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexTwo) :
    ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = C.closedChart hc h3 ((𝒦).liftM x) ∧ x ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦) := by
  have hcov := ClosedTriangleGeometryFlatCover.triangle_diff_subset_cover (𝒦).D ⟨hz, hz0⟩
  simp only [mem_union] at hcov
  have hdom : ∀ h : conj (SolidTorus.planeOf x) ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D ∨ SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOneMirror (𝒦).D ∨
      SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D ∨ SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D, x ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦) := by
    intro h
    change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦)
    simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union, mem_ofPred_eq]
    rcases h with hm | hd | hd | hd
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
    · exact Or.inl (Or.inl (Or.inr hd))
    · exact Or.inl (Or.inr hd)
    · exact Or.inr hd
  have hconj : ∀ {S : Set ℂ}, (∀ w ∈ S, conj w ∈ S) → conj (SolidTorus.planeOf x) ∈ S → SolidTorus.planeOf x ∈ S :=
    fun hS h => by simpa using hS _ h
  rcases hcov with ((hm | hd) | hd) | hd
  · exact ⟨ClosedTriangleGeometryFlatFold.flatMap_of_conjMain C hc h3 h0 D hm, hdom (Or.inl hm)⟩
  · have hd' : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOneMirror (𝒦).D := (ClosedTriangleGeometryFlatDiscs.mem_discOneMirror_iff _).2 hd
    refine ⟨?_, hdom (Or.inr (Or.inl hd'))⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discOneMirror C hc h3 _ hd']
    exact ClosedTriangleGeometryFlatFold.tubeOne_eq_liftM C hc h3 h0 D hd (Geometry.Euclidean.EuclidShape.triangle_sector_one hz hz1)
  · have hd' : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D := hconj (fun w hw => ClosedTriangleGeometryFlatLifts.conj_mem_discTwo _ hw) hd
    refine ⟨?_, hdom (Or.inr (Or.inr (Or.inl hd')))⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 _ hd']
    exact ClosedTriangleGeometryFlatFold.tubeTwo_eq_liftM C hc h3 h0 D hd' (Geometry.Euclidean.EuclidShape.triangle_sector_two hz hz2)
  · have hd' : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D := hconj (fun w hw => ClosedTriangleGeometryFlatLifts.conj_mem_discThree _ hw) hd
    refine ⟨?_, hdom (Or.inr (Or.inr (Or.inr hd')))⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 _ hd']
    exact ClosedTriangleGeometryFlatFold.tubeThree_eq_liftM C hc h3 h0 D hd' (Geometry.Euclidean.EuclidShape.triangle_sector_three hz hz0)

theorem surjective_flatMap (q : W.pieceInterior ⊤) :
    ∃ x ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦), ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = q := by
  have hℓ := (𝒦).ℓ_ne
  rcases C.exists_closedChart_eq hc h3 q with ⟨y, hy, rfl⟩ | ⟨m, w, rfl⟩
  · obtain ⟨hy7, hy1, hy2⟩ := hy
    by_cases him : 0 ≤ y.1.im
    · obtain ⟨z, ⟨hzT, hz0⟩, hfz⟩ := (bijOn_f' (𝒦).D).surjOn (⟨hy7, him⟩ : y.1 ∈ basePlusSeven)
      have hz1 : z ≠ (𝒦).σ.vertexOne := by
        rintro rfl; exact hy1 (hfz.symm.trans (ClosedTriangleGeometryFlatWalls.f_vertexOne _))
      have hz2 : z ≠ (𝒦).σ.vertexTwo := by
        rintro rfl; exact hy2 (hfz.symm.trans (ClosedTriangleGeometryFlatWalls.f_vertexTwo _))
      obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq (y.2 * ((𝒦).psiC z)⁻¹)
      set x := SolidTorus.ofPlane z ((𝒦).ℓ * s) with hx
      have hpx : SolidTorus.planeOf x = z := SolidTorus.planeOf_ofPlane _ _
      obtain ⟨hF, hdom⟩ := flatMap_of_triangle C hc h3 h0 D (x := x) (hpx ▸ hzT) (hpx ▸ hz0)
        (hpx ▸ hz1) (hpx ▸ hz2)
      refine ⟨x, hdom, ?_⟩
      rw [hF]
      congr 1
      unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftP
      rw [hpx, hfz, hx, SolidTorus.ofPlane_apply_two, mul_div_cancel_left₀ _ hℓ, hs, inv_mul_cancel_right]
    · push Not at him
      have hc7 : conj y.1 ∈ basePlusSeven := ⟨by rw [Complex.norm_conj]; exact hy7,
        by rw [conj_im]; linarith only [him]⟩
      obtain ⟨z, ⟨hzT, hz0⟩, hfz⟩ := (bijOn_f' (𝒦).D).surjOn hc7
      have hz1 : z ≠ (𝒦).σ.vertexOne := by
        rintro rfl
        apply hy1
        have := congrArg conj (hfz.symm.trans (ClosedTriangleGeometryFlatWalls.f_vertexOne _))
        rwa [Complex.conj_conj, map_div₀, map_ofNat, map_ofNat] at this
      have hz2 : z ≠ (𝒦).σ.vertexTwo := by
        rintro rfl
        apply hy2
        have := congrArg conj (hfz.symm.trans (ClosedTriangleGeometryFlatWalls.f_vertexTwo _))
        rwa [Complex.conj_conj, map_neg, map_div₀, map_ofNat, map_ofNat] at this
      obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq (y.2⁻¹ * ((𝒦).psiC z)⁻¹)
      set x := SolidTorus.ofPlane (conj z) ((𝒦).c₀ - (𝒦).ℓ * s) with hx
      have hpx : conj (SolidTorus.planeOf x) = z := by rw [hx, SolidTorus.planeOf_ofPlane, Complex.conj_conj]
      obtain ⟨hF, hdom⟩ := flatMap_of_conjTriangle C hc h3 h0 D (x := x) (hpx ▸ hzT)
        (hpx ▸ hz0) (hpx ▸ hz1) (hpx ▸ hz2)
      refine ⟨x, hdom, ?_⟩
      rw [hF]
      congr 1
      unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftM ClosedTriangleGeometryFlatLifts.FlatDatum.liftP conjPair
      rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, hpx, hfz, Complex.conj_conj, ClosedTriangleGeometryFlatLifts.reflectMap_two, hx, SolidTorus.ofPlane_apply_two,
        sub_sub_cancel, mul_div_cancel_left₀ _ hℓ, hs, inv_mul_cancel_right, inv_inv]
  · obtain ⟨j, rfl⟩ := (C.closedHoleEquiv hc h3).surjective m
    fin_cases j
    · obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq w
      set x := SolidTorus.ofPlane 0 ((𝒦).ℓ * (s / (𝒦).σ.p₃ - (𝒦).betaThree)) with hx
      have hpx : SolidTorus.planeOf x = 0 := SolidTorus.planeOf_ofPlane _ _
      have hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D := by
        change ‖SolidTorus.planeOf x‖ < _; rw [hpx, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radThree_pos _
      refine ⟨x, ?_, ?_⟩
      · change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦)
        simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
        exact Or.inr hd
      · rw [ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 _ hd]
        congr 1
        unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeThree ClosedTriangleGeometryFlatLifts.FlatDatum.sThree
        rw [hpx, mul_zero, zero_mul, hx, SolidTorus.ofPlane_apply_two, mul_div_cancel_left₀ _ hℓ,
          sub_add_cancel, mul_div_cancel₀ _ (by exact_mod_cast (𝒦).p₃_pos.ne'), hs]
    · obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq w
      set x := SolidTorus.ofPlane (𝒦).σ.vertexOne
        ((𝒦).ℓ * (s / (𝒦).σ.p₁ - (𝒦).betaOne (𝒦).σ.vertexOne)) with hx
      have hpx : SolidTorus.planeOf x = (𝒦).σ.vertexOne := SolidTorus.planeOf_ofPlane _ _
      have hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D := by
        change ‖SolidTorus.planeOf x - _‖ < _; rw [hpx, sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radOne_pos _
      refine ⟨x, ?_, ?_⟩
      · change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦)
        simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr hd)))
      · rw [ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 _ hd]
        congr 1
        unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeOne ClosedTriangleGeometryFlatLifts.FlatDatum.sOne
        rw [hpx, (𝒦).σ.rotOne_vertexOne, zero_mul, hx, SolidTorus.ofPlane_apply_two,
          mul_div_cancel_left₀ _ hℓ, sub_add_cancel,
          mul_div_cancel₀ _ (by exact_mod_cast (𝒦).p₁_pos.ne'), hs]
    · obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq w
      set x := SolidTorus.ofPlane (𝒦).σ.vertexTwo
        ((𝒦).ℓ * (s / (𝒦).σ.p₂ - (𝒦).betaTwo (𝒦).σ.vertexTwo)) with hx
      have hpx : SolidTorus.planeOf x = (𝒦).σ.vertexTwo := SolidTorus.planeOf_ofPlane _ _
      have hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D := by
        change ‖SolidTorus.planeOf x - _‖ < _; rw [hpx, sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radTwo_pos _
      refine ⟨x, ?_, ?_⟩
      · change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦)
        simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
        exact Or.inl (Or.inr hd)
      · rw [ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 _ hd]
        congr 1
        unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeTwo ClosedTriangleGeometryFlatLifts.FlatDatum.sTwo
        rw [hpx, (𝒦).σ.rotTwo_vertexTwo, zero_mul, hx, SolidTorus.ofPlane_apply_two,
          mul_div_cancel_left₀ _ hℓ, sub_add_cancel,
          mul_div_cancel₀ _ (by exact_mod_cast (𝒦).p₂_pos.ne'), hs]

end Surj



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
