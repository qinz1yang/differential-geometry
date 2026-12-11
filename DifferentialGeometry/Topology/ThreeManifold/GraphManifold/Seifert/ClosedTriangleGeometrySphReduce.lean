module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatReduce
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphRel
public import DifferentialGeometry.Analysis.Complex.Circle
public import DifferentialGeometry.Analysis.Complex.Argument
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphReduce






def sphReducedSet (K : SphDatum) : Set ModelCoordinates :=
  {y | SolidTorus.planeOf y = K.σ.vertexOne ∨ SolidTorus.planeOf y = K.σ.vertexTwo ∨ SolidTorus.planeOf y = 0 ∨
    (SolidTorus.planeOf y ∈ K.σ.triangle ∧ SolidTorus.planeOf y ≠ 0 ∧ SolidTorus.planeOf y ≠ K.σ.vertexOne ∧
      SolidTorus.planeOf y ≠ K.σ.vertexTwo) ∨
    (conj (SolidTorus.planeOf y) ∈ K.σ.triangle ∧ conj (SolidTorus.planeOf y) ≠ 0 ∧
      conj (SolidTorus.planeOf y) ≠ K.σ.vertexOne ∧ conj (SolidTorus.planeOf y) ≠ K.σ.vertexTwo)}

section Group

theorem screwSph_mul_neg (v : ℂ) (θ s : ℝ) : screwSph v θ s * screwSph v (-θ) (-s) = 1 := by
  have h0 : fibreLiftS3 0 = 1 := by
    apply Prod.ext
    · rfl
    · simp [fibreLiftS3]
  simp only [screwSph, mul_assoc]
  rw [← mul_assoc (recentreInvS3 v) (recentreS3 v), recentreInvS3_mul_recentreS3, one_mul,
    ← mul_assoc (screwLiftS3 0 θ s), screwLiftS3_mul, add_neg_cancel, add_neg_cancel,
    screwLiftS3_zero, h0, one_mul, recentreS3_mul_recentreInvS3]

theorem hopfParam_screwChart_neg {v : ℂ} {θ s : ℝ} {y : ModelCoordinates}
    (h1 : 1 + conj v * SolidTorus.planeOf y ≠ 0)
    (h2 : 1 - conj v * SolidTorus.planeOf (screwDiffeomorph (-θ) (-s) (centred v y)) ≠ 0)
    (h3 : 1 + conj v * SolidTorus.planeOf (screwChart v (-θ) (-s) y) ≠ 0)
    (h4 : 1 - conj v * SolidTorus.planeOf (screwDiffeomorph θ s (centred v (screwChart v (-θ) (-s) y))) ≠
      0) :
    hopfParam (screwChart v θ s (screwChart v (-θ) (-s) y)) = hopfParam y := by
  rw [← s3Diffeo_screwSph h3 h4, ← s3Diffeo_screwSph h1 h2, ← s3Diffeo_mul_apply,
    screwSph_mul_neg]
  exact Equiv.ext_iff.mp (map_one s3Perm) _

end Group

section Surj

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi)
  (D : (C.closedSphShape hc h3 hχ).FoldData) (L : SphLayout (ClosedTriangleGeometrySphFold.sphDatum C hc h3 hχ D))

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometrySphFold.sphDatum C hc h3 hχ D

theorem sphFoldMap_of_triangle {x : ModelCoordinates} (hz : SolidTorus.planeOf x ∈ (𝒦).σ.triangle)
    (hz0 : SolidTorus.planeOf x ≠ 0) (hz1 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexOne)
    (hz2 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexTwo) :
    ClosedTriangleGeometrySphFold.sphFoldMap L C hc h3 x = C.closedChart hc h3 ((𝒦).liftP x) ∧ SolidTorus.planeOf x ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  have hcov := L.cover ⟨hz, hz0⟩
  simp only [mem_union] at hcov
  have hdom : ∀ _ : SolidTorus.planeOf x ∈ L.mainSet ∨ SolidTorus.planeOf x ∈ L.discOne ∨
      SolidTorus.planeOf x ∈ L.discTwo ∨ SolidTorus.planeOf x ∈ L.discThree, SolidTorus.planeOf x ∈ ClosedTriangleGeometrySphFold.sphBase L := by
    intro h
    simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union, mem_ofPred_eq]
    rcases h with hm | hd | hd | hd
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hd)))
    · exact Or.inl (Or.inr hd)
    · exact Or.inr hd
  rcases hcov with ((hm | hd) | hd) | hd
  · exact ⟨ClosedTriangleGeometrySphFold.sphFoldMap_of_main C hc h3 hχ D L hm, hdom (Or.inl hm)⟩
  · refine ⟨?_, hdom (Or.inr (Or.inl hd))⟩
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discOne L C hc h3 hd]
    exact ClosedTriangleGeometrySphFold.tubeOne_eq_liftP C hc h3 hχ D L hd ⟨ClosedTriangleGeometrySphFold.rotOne_ne_zero L hd hz1,
      arg_window_of_sector (𝒦).σ.θ₁_pos (L.triangle_sector_one _ hz hd hz1)⟩
  · refine ⟨?_, hdom (Or.inr (Or.inr (Or.inl hd)))⟩
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discTwo L C hc h3 hd]
    exact ClosedTriangleGeometrySphFold.tubeTwo_eq_liftP C hc h3 hχ D L hd ⟨ClosedTriangleGeometrySphFold.rotTwo_ne_zero L hd hz2,
      arg_window_of_sector (𝒦).σ.θ₂_pos (L.triangle_sector_two _ hz hd hz2)⟩
  · refine ⟨?_, hdom (Or.inr (Or.inr (Or.inr hd)))⟩
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discThree L C hc h3 hd]
    exact ClosedTriangleGeometrySphFold.tubeThree_eq_liftP C hc h3 hχ D L hd ⟨hz0,
      arg_window_of_sector (𝒦).σ.θ₃_pos (L.triangle_sector_three _ hz hd hz0)⟩

theorem sphFoldMap_of_conjTriangle {x : ModelCoordinates}
    (hz : conj (SolidTorus.planeOf x) ∈ (𝒦).σ.triangle) (hz0 : conj (SolidTorus.planeOf x) ≠ 0)
    (hz1 : conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexOne) (hz2 : conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexTwo) :
    ClosedTriangleGeometrySphFold.sphFoldMap L C hc h3 x = C.closedChart hc h3 ((𝒦).liftM x) ∧ SolidTorus.planeOf x ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  have hcov := L.cover ⟨hz, hz0⟩
  simp only [mem_union] at hcov
  have hdom : ∀ _ : conj (SolidTorus.planeOf x) ∈ L.mainSet ∨ SolidTorus.planeOf x ∈ L.discOneMirror ∨
      SolidTorus.planeOf x ∈ L.discTwo ∨ SolidTorus.planeOf x ∈ L.discThree, SolidTorus.planeOf x ∈ ClosedTriangleGeometrySphFold.sphBase L := by
    intro h
    simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union, mem_ofPred_eq]
    rcases h with hm | hd | hd | hd
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
    · exact Or.inl (Or.inl (Or.inr hd))
    · exact Or.inl (Or.inr hd)
    · exact Or.inr hd
  rcases hcov with ((hm | hd) | hd) | hd
  · exact ⟨ClosedTriangleGeometrySphFold.sphFoldMap_of_conjMain C hc h3 hχ D L hm, hdom (Or.inl hm)⟩
  · have hd' : SolidTorus.planeOf x ∈ L.discOneMirror := hd
    refine ⟨?_, hdom (Or.inr (Or.inl hd'))⟩
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discOneMirror L C hc h3 hd']
    exact ClosedTriangleGeometrySphFold.tubeOne_eq_liftM C hc h3 hχ D L hd ⟨ClosedTriangleGeometrySphFold.rotOne_ne_zero L hd hz1,
      arg_window_of_sector (𝒦).σ.θ₁_pos (L.triangle_sector_one _ hz hd hz1)⟩
  · have hd' : SolidTorus.planeOf x ∈ L.discTwo := by
      have := L.conj_mem_discTwo hd
      rwa [conj_conj] at this
    refine ⟨?_, hdom (Or.inr (Or.inr (Or.inl hd')))⟩
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discTwo L C hc h3 hd']
    exact ClosedTriangleGeometrySphFold.tubeTwo_eq_liftM C hc h3 hχ D L hd' ⟨ClosedTriangleGeometrySphFold.rotTwo_ne_zero L hd hz2,
      arg_window_of_sector (𝒦).σ.θ₂_pos (L.triangle_sector_two _ hz hd hz2)⟩
  · have hd' : SolidTorus.planeOf x ∈ L.discThree := by
      have := L.conj_mem_discThree hd
      rwa [conj_conj] at this
    refine ⟨?_, hdom (Or.inr (Or.inr (Or.inr hd')))⟩
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discThree L C hc h3 hd']
    exact ClosedTriangleGeometrySphFold.tubeThree_eq_liftM C hc h3 hχ D L hd' ⟨hz0,
      arg_window_of_sector (𝒦).σ.θ₃_pos (L.triangle_sector_three _ hz hd hz0)⟩

theorem vertexOne_mem_discOne : (𝒦).σ.vertexOne ∈ L.discOne := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg _)))
  · rw [rotOne_eq_of_sph (𝒦).hσ]
    simp [discV, L.radOne_pos]

theorem vertexTwo_mem_discTwo : (𝒦).σ.vertexTwo ∈ L.discTwo := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg _)))
  · rw [rotTwo_eq_of_sph (𝒦).hσ]
    simp [discV, L.radTwo_pos]

theorem zero_mem_discThree : (0 : ℂ) ∈ L.discThree := by
  change ‖(0 : ℂ)‖ < L.radThree
  rw [norm_zero]
  exact L.radThree_pos

theorem rotOne_vertexOne : (𝒦).σ.rotOne (𝒦).σ.vertexOne = 0 := by
  rw [rotOne_eq_of_sph (𝒦).hσ]
  simp [discV]

theorem rotTwo_vertexTwo : (𝒦).σ.rotTwo (𝒦).σ.vertexTwo = 0 := by
  rw [rotTwo_eq_of_sph (𝒦).hσ]
  simp [discV]

theorem surjective_sphFoldMap (q : W.pieceInterior ⊤) :
    ∃ x : ModelCoordinates, SolidTorus.planeOf x ∈ ClosedTriangleGeometrySphFold.sphBase L ∧ ClosedTriangleGeometrySphFold.sphFoldMap L C hc h3 x = q := by
  have hℓ := (𝒦).ℓ_ne
  rcases C.exists_closedChart_eq hc h3 q with ⟨y, hy, rfl⟩ | ⟨m, w, rfl⟩
  · obtain ⟨hy7, hy1, hy2⟩ := hy
    by_cases him : 0 ≤ y.1.im
    · obtain ⟨z, ⟨hzT, hz0⟩, hfz⟩ := (𝒦).D.bijOn_f.surjOn (⟨hy7, him⟩ : y.1 ∈ basePlusSeven)
      have hz1 : z ≠ (𝒦).σ.vertexOne := by
        rintro rfl; exact hy1 (hfz.symm.trans ((𝒦).D.f_vertexOne))
      have hz2 : z ≠ (𝒦).σ.vertexTwo := by
        rintro rfl; exact hy2 (hfz.symm.trans ((𝒦).D.f_vertexTwo))
      obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq (y.2 * ((𝒦).psiC z)⁻¹)
      set x := SolidTorus.ofPlane z ((𝒦).ℓ * s) with hx
      have hpx : SolidTorus.planeOf x = z := SolidTorus.planeOf_ofPlane _ _
      obtain ⟨hF, hdom⟩ := sphFoldMap_of_triangle C hc h3 hχ D L (x := x) (hpx ▸ hzT)
        (hpx ▸ hz0) (hpx ▸ hz1) (hpx ▸ hz2)
      refine ⟨x, hdom, ?_⟩
      rw [hF]
      congr 1
      unfold SphDatum.liftP
      rw [hpx, hfz, hx, SolidTorus.ofPlane_apply_two, mul_div_cancel_left₀ _ hℓ, hs, inv_mul_cancel_right]
    · push Not at him
      have hc7 : conj y.1 ∈ basePlusSeven := ⟨by rw [Complex.norm_conj]; exact hy7,
        by rw [conj_im]; linarith⟩
      obtain ⟨z, ⟨hzT, hz0⟩, hfz⟩ := (𝒦).D.bijOn_f.surjOn hc7
      have hz1 : z ≠ (𝒦).σ.vertexOne := by
        rintro rfl
        apply hy1
        have := congrArg conj (hfz.symm.trans ((𝒦).D.f_vertexOne))
        rwa [Complex.conj_conj, map_div₀, map_ofNat, map_ofNat] at this
      have hz2 : z ≠ (𝒦).σ.vertexTwo := by
        rintro rfl
        apply hy2
        have := congrArg conj (hfz.symm.trans ((𝒦).D.f_vertexTwo))
        rwa [Complex.conj_conj, map_neg, map_div₀, map_ofNat, map_ofNat] at this
      obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq (y.2⁻¹ * ((𝒦).psiC z)⁻¹)
      set x := SolidTorus.ofPlane (conj z) ((𝒦).c₀ - (𝒦).ℓ * s) with hx
      have hpx : conj (SolidTorus.planeOf x) = z := by rw [hx, SolidTorus.planeOf_ofPlane, Complex.conj_conj]
      obtain ⟨hF, hdom⟩ := sphFoldMap_of_conjTriangle C hc h3 hχ D L (x := x) (hpx ▸ hzT)
        (hpx ▸ hz0) (hpx ▸ hz1) (hpx ▸ hz2)
      refine ⟨x, hdom, ?_⟩
      rw [hF]
      congr 1
      unfold SphDatum.liftM SphDatum.liftP conjPair
      rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, hpx, hfz, Complex.conj_conj, ClosedTriangleGeometryFlatLifts.reflectMap_two, hx, SolidTorus.ofPlane_apply_two,
        sub_sub_cancel, mul_div_cancel_left₀ _ hℓ, hs, inv_mul_cancel_right, inv_inv]
  · obtain ⟨j, rfl⟩ := (C.closedHoleEquiv hc h3).surjective m
    fin_cases j
    · obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq w
      set x := SolidTorus.ofPlane 0 ((𝒦).ℓ * (s / (𝒦).σ.p₃ - (𝒦).betaThree)) with hx
      have hpx : SolidTorus.planeOf x = 0 := SolidTorus.planeOf_ofPlane _ _
      have hd : SolidTorus.planeOf x ∈ L.discThree := by rw [hpx]; exact zero_mem_discThree C hc h3 hχ D L
      refine ⟨x, ?_, ?_⟩
      · simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
        exact Or.inr hd
      · rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discThree L C hc h3 hd]
        congr 1
        unfold SphDatum.tubeThree SphDatum.sThree
        rw [hpx, mul_zero, zero_mul, hx, SolidTorus.ofPlane_apply_two, mul_div_cancel_left₀ _ hℓ,
          sub_add_cancel, mul_div_cancel₀ _ (by exact_mod_cast (𝒦).p₃_pos.ne'), hs]
    · obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq w
      set x := SolidTorus.ofPlane (𝒦).σ.vertexOne
        ((𝒦).ℓ * (s / (𝒦).σ.p₁ - (𝒦).betaOne (𝒦).σ.vertexOne)) with hx
      have hpx : SolidTorus.planeOf x = (𝒦).σ.vertexOne := SolidTorus.planeOf_ofPlane _ _
      have hd : SolidTorus.planeOf x ∈ L.discOne := by
        rw [hpx]; exact vertexOne_mem_discOne C hc h3 hχ D L
      refine ⟨x, ?_, ?_⟩
      · simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr hd)))
      · rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discOne L C hc h3 hd]
        congr 1
        unfold SphDatum.tubeOne SphDatum.sOne
        rw [hpx, rotOne_vertexOne C hc h3 hχ D, zero_mul, hx, SolidTorus.ofPlane_apply_two,
          mul_div_cancel_left₀ _ hℓ, sub_add_cancel,
          mul_div_cancel₀ _ (by exact_mod_cast (𝒦).p₁_pos.ne'), hs]
    · obtain ⟨s, hs⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold.exists_eC_eq w
      set x := SolidTorus.ofPlane (𝒦).σ.vertexTwo
        ((𝒦).ℓ * (s / (𝒦).σ.p₂ - (𝒦).betaTwo (𝒦).σ.vertexTwo)) with hx
      have hpx : SolidTorus.planeOf x = (𝒦).σ.vertexTwo := SolidTorus.planeOf_ofPlane _ _
      have hd : SolidTorus.planeOf x ∈ L.discTwo := by
        rw [hpx]; exact vertexTwo_mem_discTwo C hc h3 hχ D L
      refine ⟨x, ?_, ?_⟩
      · simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
        exact Or.inl (Or.inr hd)
      · rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discTwo L C hc h3 hd]
        congr 1
        unfold SphDatum.tubeTwo SphDatum.sTwo
        rw [hpx, rotTwo_vertexTwo C hc h3 hχ D, zero_mul, hx, SolidTorus.ofPlane_apply_two,
          mul_div_cancel_left₀ _ hℓ, sub_add_cancel,
          mul_div_cancel₀ _ (by exact_mod_cast (𝒦).p₂_pos.ne'), hs]

end Surj

section Reduce

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi)
  (D : (C.closedSphShape hc h3 hχ).FoldData) (L : SphLayout (ClosedTriangleGeometrySphFold.sphDatum C hc h3 hχ D))

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometrySphFold.sphDatum C hc h3 hχ D

set_option hygiene false in
local notation "ℛ" => ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L))
  (sphMap (ClosedTriangleGeometrySphFold.sphFoldMap L C hc h3))

theorem foldRel_refl_base {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ ClosedTriangleGeometrySphFold.sphBase L) :
    (ℛ) (hopfParam y) (hopfParam y) :=
  ClosedTriangleGeometryRelation.FoldRel.refl (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)).isOpen
    (hopfParam_mem_sphDomain (ClosedTriangleGeometrySphFold.isOpen_sphBase L) hy)

theorem eq_vertexOne_of_rotOne {z : ℂ} (hd : z ∈ L.discOne) (h : (𝒦).σ.rotOne z = 0) :
    z = (𝒦).σ.vertexOne := by
  by_contra hne
  exact ClosedTriangleGeometrySphFold.rotOne_ne_zero L hd hne h

theorem eq_vertexTwo_of_rotTwo {z : ℂ} (hd : z ∈ L.discTwo) (h : (𝒦).σ.rotTwo z = 0) :
    z = (𝒦).σ.vertexTwo := by
  by_contra hne
  exact ClosedTriangleGeometrySphFold.rotTwo_ne_zero L hd hne h

theorem ne_vertices_of_discOne {z : ℂ} (hd : z ∈ L.discOne) (h : (𝒦).σ.rotOne z ≠ 0) :
    z ≠ 0 ∧ z ≠ (𝒦).σ.vertexOne ∧ z ≠ (𝒦).σ.vertexTwo := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact disjoint_left.mp L.disjoint_one_three hd (zero_mem_discThree C hc h3 hχ D L)
  · rintro rfl
    exact h (rotOne_vertexOne C hc h3 hχ D)
  · rintro rfl
    exact disjoint_left.mp L.disjoint_one_two hd (vertexTwo_mem_discTwo C hc h3 hχ D L)

theorem ne_vertices_of_discTwo {z : ℂ} (hd : z ∈ L.discTwo) (h : (𝒦).σ.rotTwo z ≠ 0) :
    z ≠ 0 ∧ z ≠ (𝒦).σ.vertexOne ∧ z ≠ (𝒦).σ.vertexTwo := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact disjoint_left.mp L.disjoint_two_three hd (zero_mem_discThree C hc h3 hχ D L)
  · rintro rfl
    exact disjoint_left.mp L.disjoint_one_two (vertexOne_mem_discOne C hc h3 hχ D L) hd
  · rintro rfl
    exact h (rotTwo_vertexTwo C hc h3 hχ D)

theorem ne_vertices_of_discThree {z : ℂ} (hd : z ∈ L.discThree) (h : z ≠ 0) :
    z ≠ 0 ∧ z ≠ (𝒦).σ.vertexOne ∧ z ≠ (𝒦).σ.vertexTwo := by
  refine ⟨h, ?_, ?_⟩
  · rintro rfl
    exact disjoint_left.mp L.disjoint_one_three (vertexOne_mem_discOne C hc h3 hχ D L) hd
  · rintro rfl
    exact disjoint_left.mp L.disjoint_two_three (vertexTwo_mem_discTwo C hc h3 hχ D L) hd

theorem rotOne_screwChart_one {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ L.discOne) :
    (𝒦).σ.rotOne (SolidTorus.planeOf (screwChart (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁)
      (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁) y)) =
        (Circle.exp (-2 * Real.pi / (𝒦).σ.p₁) : ℂ) * (𝒦).σ.rotOne (SolidTorus.planeOf y) := by
  have hden := L.discOne_den _ hy (-2 * Real.pi / (𝒦).σ.p₁)
  have hy' : 1 - conj (𝒦).σ.vertexOne * SolidTorus.planeOf (screwDiffeomorph (-2 * Real.pi / (𝒦).σ.p₁)
      (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁) (centred (𝒦).σ.vertexOne y)) ≠ 0 := by
    rw [planeOf_screwDiffeomorph, planeOf_centred]
    exact hden
  have hx' := (ClosedTriangleGeometrySphRel.screwChart_mem_discOne C hc h3 hχ D L hy).1
  rw [rotOne_eq_of_sph (𝒦).hσ, rotOne_eq_of_sph (𝒦).hσ, disc_screwChart hy.1 hy' hx',
    Circle.coe_exp]
  ring

theorem rotTwo_screwChart_two {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ L.discTwo) :
    (𝒦).σ.rotTwo (SolidTorus.planeOf (screwChart (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂)
      (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) y)) =
        (Circle.exp (-2 * Real.pi / (𝒦).σ.p₂) : ℂ) * (𝒦).σ.rotTwo (SolidTorus.planeOf y) := by
  have hden := L.discTwo_den _ hy (-2 * Real.pi / (𝒦).σ.p₂)
  have hy' : 1 - conj (𝒦).σ.vertexTwo * SolidTorus.planeOf (screwDiffeomorph (-2 * Real.pi / (𝒦).σ.p₂)
      (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) (centred (𝒦).σ.vertexTwo y)) ≠ 0 := by
    rw [planeOf_screwDiffeomorph, planeOf_centred]
    exact hden
  have hx' := (ClosedTriangleGeometrySphRel.screwChart_mem_discTwo C hc h3 hχ D L hy).1
  rw [rotTwo_eq_of_sph (𝒦).hσ, rotTwo_eq_of_sph (𝒦).hσ, disc_screwChart hy.1 hy' hx',
    Circle.coe_exp]
  ring

theorem iterate_screwOne {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discOne) (k : ℕ) :
    (ℛ) (hopfParam x) (hopfParam ((screwChart (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁)
        (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁))^[k] x)) ∧
      SolidTorus.planeOf ((screwChart (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁)
        (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁))^[k] x) ∈ L.discOne ∧
      (𝒦).σ.rotOne (SolidTorus.planeOf ((screwChart (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁)
        (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁))^[k] x)) =
        (Circle.exp (-2 * Real.pi / (𝒦).σ.p₁) : ℂ) ^ k * (𝒦).σ.rotOne (SolidTorus.planeOf x) := by
  induction k with
  | zero =>
    exact ⟨foldRel_refl_base C hc h3 hχ D L (ClosedTriangleGeometrySphRel.disc_mem_base_one C hc h3 hχ D L hd), hd,
      by simp⟩
  | succ k ih =>
    obtain ⟨hr, hd', hrot⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨hr.trans (ClosedTriangleGeometrySphRel.foldRel_screwOne C hc h3 hχ D L hd'),
      ClosedTriangleGeometrySphRel.screwChart_mem_discOne C hc h3 hχ D L hd', ?_⟩
    rw [rotOne_screwChart_one C hc h3 hχ D L hd', hrot, pow_succ]
    ring

theorem iterate_screwTwo {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discTwo) (k : ℕ) :
    (ℛ) (hopfParam x) (hopfParam ((screwChart (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂)
        (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂))^[k] x)) ∧
      SolidTorus.planeOf ((screwChart (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂)
        (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂))^[k] x) ∈ L.discTwo ∧
      (𝒦).σ.rotTwo (SolidTorus.planeOf ((screwChart (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂)
        (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂))^[k] x)) =
        (Circle.exp (-2 * Real.pi / (𝒦).σ.p₂) : ℂ) ^ k * (𝒦).σ.rotTwo (SolidTorus.planeOf x) := by
  induction k with
  | zero =>
    exact ⟨foldRel_refl_base C hc h3 hχ D L (ClosedTriangleGeometrySphRel.disc_mem_base_two C hc h3 hχ D L hd), hd,
      by simp⟩
  | succ k ih =>
    obtain ⟨hr, hd', hrot⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨hr.trans (ClosedTriangleGeometrySphRel.foldRel_screwTwo C hc h3 hχ D L hd'),
      ClosedTriangleGeometrySphRel.screwChart_mem_discTwo C hc h3 hχ D L hd', ?_⟩
    rw [rotTwo_screwChart_two C hc h3 hχ D L hd', hrot, pow_succ]
    ring

theorem iterate_screwThree {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discThree) (k : ℕ) :
    (ℛ) (hopfParam x)
        (hopfParam ((screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift)^[k] x)) ∧
      SolidTorus.planeOf ((screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift)^[k] x) ∈
        L.discThree ∧
      SolidTorus.planeOf ((screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift)^[k] x) =
        (Circle.exp (-2 * Real.pi / (𝒦).σ.p₃) : ℂ) ^ k * SolidTorus.planeOf x := by
  induction k with
  | zero =>
    exact ⟨foldRel_refl_base C hc h3 hχ D L (ClosedTriangleGeometrySphRel.disc_mem_base_three C hc h3 hχ D L hd), hd,
      by simp⟩
  | succ k ih =>
    obtain ⟨hr, hd', hrot⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨hr.trans (ClosedTriangleGeometrySphRel.foldRel_screwThree C hc h3 hχ D L hd'),
      ClosedTriangleGeometrySphRel.screwZero_mem_discThree C hc h3 hχ D L hd', ?_⟩
    rw [(𝒦).planeOf_screwZero, hrot, pow_succ]
    ring

theorem exists_reduced_discOne {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discOne) :
    ∃ y, (ℛ) (hopfParam x) (hopfParam y) ∧ y ∈ sphReducedSet (𝒦) := by
  by_cases h : (𝒦).σ.rotOne (SolidTorus.planeOf x) = 0
  · exact ⟨x, foldRel_refl_base C hc h3 hχ D L (ClosedTriangleGeometrySphRel.disc_mem_base_one C hc h3 hχ D L hd),
      Or.inl (eq_vertexOne_of_rotOne C hc h3 hχ D L hd h)⟩
  have hθ := (𝒦).σ.θ₁_pos
  have hθ' := (𝒦).σ.θ₁_le
  obtain ⟨k, hk1, hk2⟩ := Complex.exists_rot_window (a := -(𝒦).σ.θ₁) (𝒦).p₁_pos (𝒦).θ₁_mul
    (by linarith only [hθ, hθ', Real.pi_pos]) (by linarith only [hθ, hθ', Real.pi_pos]) h
  obtain ⟨hr, hd', hrot⟩ := iterate_screwOne C hc h3 hχ D L hd k
  rw [← hrot] at hk1 hk2
  set z := SolidTorus.planeOf ((screwChart (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁)
    (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁))^[k] x) with hz
  have hne : (𝒦).σ.rotOne z ≠ 0 := by
    rw [hrot]
    exact DifferentialGeometry.Analysis.Complex.circle_pow_mul_ne_zero _ _ h
  by_cases hs : 0 ≤ arg ((𝒦).σ.rotOne z)
  · exact ⟨_, hr, Or.inr (Or.inr (Or.inr (Or.inl ⟨L.discOne_sector _ hd' hs
        (by linarith only [hk1, hk2, hs, hθ, hθ', Real.pi_pos]),
      ne_vertices_of_discOne C hc h3 hχ D L hd' hne⟩)))⟩
  · have hs' : arg ((𝒦).σ.rotOne z) < 0 := not_le.mp hs
    refine ⟨_, hr.trans (ClosedTriangleGeometrySphRel.foldRel_screwThree_discOne C hc h3 hχ D L hd'), ?_⟩
    have hd'' := L.refl_one_mem_discOne hd'
    have hrr := CompactShape.rotOne_refl_one_sph (𝒦).hσ z
    have ha := Complex.arg_conj_of_neg hs'
    have hne' : (𝒦).σ.rotOne ((𝒦).σ.refl 1 z) ≠ 0 := by
      rw [hrr, map_ne_zero]
      exact hne
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rw [(𝒦).conj_planeOf_screwZero]
    exact ⟨L.discOne_sector _ hd'' (by rw [hrr, ha]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos])
        (by rw [hrr, ha]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos]),
      ne_vertices_of_discOne C hc h3 hχ D L hd'' hne'⟩

theorem exists_reduced_discTwo {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discTwo) :
    ∃ y, (ℛ) (hopfParam x) (hopfParam y) ∧ y ∈ sphReducedSet (𝒦) := by
  by_cases h : (𝒦).σ.rotTwo (SolidTorus.planeOf x) = 0
  · exact ⟨x, foldRel_refl_base C hc h3 hχ D L (ClosedTriangleGeometrySphRel.disc_mem_base_two C hc h3 hχ D L hd),
      Or.inr (Or.inl (eq_vertexTwo_of_rotTwo C hc h3 hχ D L hd h))⟩
  have hθ := (𝒦).σ.θ₂_pos
  have hθ' := (𝒦).σ.θ₂_le
  obtain ⟨k, hk1, hk2⟩ := Complex.exists_rot_window (a := 0) (𝒦).p₂_pos (𝒦).θ₂_mul
    (by linarith only [Real.pi_pos]) (by linarith only [hθ, hθ', Real.pi_pos]) h
  obtain ⟨hr, hd', hrot⟩ := iterate_screwTwo C hc h3 hχ D L hd k
  rw [← hrot] at hk1 hk2
  set z := SolidTorus.planeOf ((screwChart (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂)
    (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂))^[k] x) with hz
  have hne : (𝒦).σ.rotTwo z ≠ 0 := by
    rw [hrot]
    exact DifferentialGeometry.Analysis.Complex.circle_pow_mul_ne_zero _ _ h
  refine ⟨_, hr, ?_⟩
  by_cases hs : arg ((𝒦).σ.rotTwo z) ≤ (𝒦).σ.θ₂
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L.discTwo_sector _ hd' hk1 hs,
      ne_vertices_of_discTwo C hc h3 hχ D L hd' hne⟩)))
  · have hs' : (𝒦).σ.θ₂ < arg ((𝒦).σ.rotTwo z) := not_le.mp hs
    have hcw : conj ((𝒦).σ.rotTwo z) ≠ 0 := (map_ne_zero _).2 hne
    have hneg : arg (conj ((𝒦).σ.rotTwo z)) = -arg ((𝒦).σ.rotTwo z) := by
      rw [arg_conj,
        ite_eq_right_iff.mpr (fun h' =>
          absurd h' (by linarith only [h', hs', hk1, hk2, hθ, hθ', Real.pi_pos]))]
    have hr' : (𝒦).σ.rotTwo (conj z) =
        exp ((2 * (𝒦).σ.θ₂ : ℝ) * I) * conj ((𝒦).σ.rotTwo z) := by
      rw [rotTwo_conj_sph (𝒦).hσ]
      congr 2
      push_cast
      ring
    have harg : arg ((𝒦).σ.rotTwo (conj z)) = 2 * (𝒦).σ.θ₂ - arg ((𝒦).σ.rotTwo z) := by
      rw [hr', Complex.arg_exp_mul_of_mem hcw (by rw [hneg]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos])
        (by rw [hneg]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos]), hneg]
      ring
    have hd'' := L.conj_mem_discTwo hd'
    have hne' : (𝒦).σ.rotTwo (conj z) ≠ 0 := by
      rw [hr']
      exact mul_ne_zero (Complex.exp_ne_zero _) hcw
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨L.discTwo_sector _ hd''
      (by rw [harg]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos])
        (by rw [harg]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos]),
      ne_vertices_of_discTwo C hc h3 hχ D L hd'' hne'⟩)))

theorem exists_reduced_discThree {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discThree) :
    ∃ y, (ℛ) (hopfParam x) (hopfParam y) ∧ y ∈ sphReducedSet (𝒦) := by
  by_cases h : SolidTorus.planeOf x = 0
  · exact ⟨x, foldRel_refl_base C hc h3 hχ D L (ClosedTriangleGeometrySphRel.disc_mem_base_three C hc h3 hχ D L hd),
      Or.inr (Or.inr (Or.inl h))⟩
  have hθ := (𝒦).σ.θ₃_pos
  have hθ' := (𝒦).σ.θ₃_le
  obtain ⟨k, hk1, hk2⟩ := Complex.exists_rot_window (a := -(𝒦).σ.θ₃) (𝒦).p₃_pos (𝒦).θ₃_mul
    (by linarith only [hθ, hθ', Real.pi_pos]) (by linarith only [hθ, hθ', Real.pi_pos]) h
  obtain ⟨hr, hd', hrot⟩ := iterate_screwThree C hc h3 hχ D L hd k
  rw [← hrot] at hk1 hk2
  set z := SolidTorus.planeOf ((screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift)^[k] x) with hz
  have hne : z ≠ 0 := by
    rw [hrot]
    exact DifferentialGeometry.Analysis.Complex.circle_pow_mul_ne_zero _ _ h
  refine ⟨_, hr, ?_⟩
  by_cases hs : 0 ≤ arg z
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L.discThree_sector _ hd' hs
        (by linarith only [hk1, hk2, hs, hθ, hθ', Real.pi_pos]),
      ne_vertices_of_discThree C hc h3 hχ D L hd' hne⟩)))
  · have hs' : arg z < 0 := not_le.mp hs
    have ha := Complex.arg_conj_of_neg hs'
    have hd'' := L.conj_mem_discThree hd'
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨L.discThree_sector _ hd''
      (by rw [ha]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos])
        (by rw [ha]; linarith only [hk1, hk2, hs', hθ, hθ', Real.pi_pos]),
      ne_vertices_of_discThree C hc h3 hχ D L hd'' ((map_ne_zero _).2 hne)⟩)))

theorem refl_one_refl_one (z : ℂ) : (𝒦).σ.refl 1 ((𝒦).σ.refl 1 z) = z := by
  change exp (2 * ((𝒦).σ.θ₃ : ℂ) * I) * conj (exp (2 * ((𝒦).σ.θ₃ : ℂ) * I) * conj z) = z
  rw [map_mul, conj_conj, ← exp_conj, ← mul_assoc, ← exp_add]
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I]
  ring_nf
  rw [exp_zero, one_mul]

theorem screwZero_neg (y : ModelCoordinates) :
    screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift
      (screwDiffeomorph (-(𝒦).screwZeroAngle) (-(𝒦).screwZeroShift) y) = y :=
  ClosedTriangleGeometrySphRel.screwDiffeomorph_screwDiffeomorph _ _ y

theorem planeOf_screwZero_neg (y : ModelCoordinates) :
    SolidTorus.planeOf (screwDiffeomorph (-(𝒦).screwZeroAngle) (-(𝒦).screwZeroShift) y) =
      (𝒦).σ.refl 1 (conj (SolidTorus.planeOf y)) := by
  have h := (𝒦).conj_planeOf_screwZero
    (screwDiffeomorph (-(𝒦).screwZeroAngle) (-(𝒦).screwZeroShift) y)
  rw [screwZero_neg C hc h3 hχ D] at h
  rw [h, refl_one_refl_one C hc h3 hχ D]

theorem exists_reduced_discOneMirror {y : ModelCoordinates} (hd : SolidTorus.planeOf y ∈ L.discOneMirror) :
    ∃ y₀, (ℛ) (hopfParam y) (hopfParam y₀) ∧ y₀ ∈ sphReducedSet (𝒦) := by
  have hd' : SolidTorus.planeOf (screwDiffeomorph (-(𝒦).screwZeroAngle) (-(𝒦).screwZeroShift) y) ∈
      L.discOne := by
    rw [planeOf_screwZero_neg C hc h3 hχ D]
    exact L.refl_one_mem_discOne hd
  have hr := ClosedTriangleGeometrySphRel.foldRel_screwThree_discOne C hc h3 hχ D L hd'
  rw [screwZero_neg C hc h3 hχ D] at hr
  obtain ⟨y₀, hr₀, hy₀⟩ := exists_reduced_discOne C hc h3 hχ D L hd'
  exact ⟨y₀, hr.symm.trans hr₀, hy₀⟩

theorem exists_reduced_main {y : ModelCoordinates} (hm : SolidTorus.planeOf y ∈ L.mainSet) :
    ∃ y₀, (ℛ) (hopfParam y) (hopfParam y₀) ∧ y₀ ∈ sphReducedSet (𝒦) := by
  have hb := ClosedTriangleGeometrySphRel.main_mem_base C hc h3 hχ D L hm
  by_cases hT : SolidTorus.planeOf y ∈ (𝒦).σ.triangle
  · exact ⟨y, foldRel_refl_base C hc h3 hχ D L hb,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, L.main_ne _ hm⟩)))⟩
  have hO : ∀ {w : ℂ}, w ∈ (𝒦).σ.openTriangle →
      w ∈ (𝒦).σ.triangle ∧ w ≠ 0 ∧ w ≠ (𝒦).σ.vertexOne ∧ w ≠ (𝒦).σ.vertexTwo :=
    fun hw => ⟨(𝒦).σ.openTriangle_subset hw, L.main_ne _ (Or.inl (Or.inl (Or.inl hw)))⟩
  rcases hm with ((h | h) | h) | h
  · exact absurd ((𝒦).σ.openTriangle_subset h) hT
  · exact ⟨y, foldRel_refl_base C hc h3 hχ D L hb,
      Or.inr (Or.inr (Or.inr (Or.inr (hO (L.patchZero_out _ h hT)))))⟩
  · refine ⟨_, ClosedTriangleGeometrySphRel.foldRel_screwThree_patchOne C hc h3 hχ D L h,
      Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    rw [(𝒦).conj_planeOf_screwZero]
    exact hO (L.patchOne_out _ h hT)
  · refine ⟨_, ClosedTriangleGeometrySphRel.foldRel_screwTwoInv_patchTwo C hc h3 hχ D L h,
      Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    rw [ClosedTriangleGeometrySphRel.screwTwoInv_mem_conjMain C hc h3 hχ D]
    exact hO (L.patchTwo_out _ h hT)

theorem conj_den_neg {v : ℂ} (hv : conj v = v) (θ : ℝ) (z : ℂ) :
    conj (1 - conj v * (exp (((-θ : ℝ) : ℂ) * I) * discV v z)) =
      1 - conj v * (exp ((θ : ℂ) * I) * discV v (conj z)) := by
  rw [discV_conj_of_real hv, map_sub, map_one, map_mul, map_mul, ← exp_conj, hv]
  congr 4
  simp only [map_mul, conj_ofReal, conj_I]
  push_cast
  ring

theorem planeOf_screwChart_neg_two (y : ModelCoordinates) :
    SolidTorus.planeOf (screwChart (𝒦).σ.vertexTwo (-(2 * Real.pi / (𝒦).σ.p₂))
      (-((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂)) y) = (𝒦).σ.refl 2 (conj (SolidTorus.planeOf y)) := by
  have hv := CompactShape.conj_vertexTwo_sph (𝒦).σ
  have hE : conj (exp (((2 * Real.pi / (𝒦).σ.p₂ : ℝ) : ℂ) * I)) =
      exp (((-(2 * Real.pi / (𝒦).σ.p₂) : ℝ) : ℂ) * I) := by
    rw [← exp_conj]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  rw [← conj_conj ((𝒦).σ.refl 2 _), (𝒦).conj_refl_two_sph, SphDatum.planeOf_screwChart,
    discV_conj_of_real hv]
  simp only [map_div₀, map_add, map_sub, map_one, map_mul, conj_conj, hv, hE]

theorem exists_reduced_conjMain {y : ModelCoordinates} (hm : conj (SolidTorus.planeOf y) ∈ L.mainSet) :
    ∃ y₀, (ℛ) (hopfParam y) (hopfParam y₀) ∧ y₀ ∈ sphReducedSet (𝒦) := by
  have hb := ClosedTriangleGeometrySphRel.conjMain_mem_base C hc h3 hχ D L hm
  by_cases hT : conj (SolidTorus.planeOf y) ∈ (𝒦).σ.triangle
  · exact ⟨y, foldRel_refl_base C hc h3 hχ D L hb,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hT, L.main_ne _ hm⟩)))⟩
  have hO : ∀ {w : ℂ}, w ∈ (𝒦).σ.openTriangle →
      w ∈ (𝒦).σ.triangle ∧ w ≠ 0 ∧ w ≠ (𝒦).σ.vertexOne ∧ w ≠ (𝒦).σ.vertexTwo :=
    fun hw => ⟨(𝒦).σ.openTriangle_subset hw, L.main_ne _ (Or.inl (Or.inl (Or.inl hw)))⟩
  have hwm := hm
  rcases hm with ((h | h) | h) | h
  · exact absurd ((𝒦).σ.openTriangle_subset h) hT
  · have hi := L.patchZero_out _ h hT
    rw [conj_conj] at hi
    exact ⟨y, foldRel_refl_base C hc h3 hχ D L hb, Or.inr (Or.inr (Or.inr (Or.inl (hO hi))))⟩
  · have hp := planeOf_screwZero_neg C hc h3 hχ D y
    have hp1 : SolidTorus.planeOf (screwDiffeomorph (-(𝒦).screwZeroAngle) (-(𝒦).screwZeroShift) y) ∈
        L.patchOne := by
      rw [hp]
      exact (L.patchOne_spec _ h).2.2
    have hr := ClosedTriangleGeometrySphRel.foldRel_screwThree_patchOne C hc h3 hχ D L hp1
    rw [screwZero_neg C hc h3 hχ D] at hr
    refine ⟨_, hr.symm, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [hp]
    exact hO (L.patchOne_out _ h hT)
  · have hv := CompactShape.conj_vertexTwo_sph (𝒦).σ
    have hp := planeOf_screwChart_neg_two C hc h3 hχ D y
    have hrp := (L.patchTwo_spec _ h).2.2.2.2
    have hp2 : SolidTorus.planeOf (screwChart (𝒦).σ.vertexTwo (-(2 * Real.pi / (𝒦).σ.p₂))
        (-((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂)) y) ∈ L.patchTwo := by
      rw [hp]
      exact hrp
    have h1 : 1 + conj (𝒦).σ.vertexTwo * SolidTorus.planeOf y ≠ 0 := by
      have e : 1 + conj (𝒦).σ.vertexTwo * SolidTorus.planeOf y =
          conj (1 + conj (𝒦).σ.vertexTwo * conj (SolidTorus.planeOf y)) := by
        simp only [map_add, map_one, map_mul, conj_conj, hv]
      rw [e, map_ne_zero]
      exact slitPlane_ne_zero (L.main_slit _ hwm).2
    have h2 : 1 - conj (𝒦).σ.vertexTwo * SolidTorus.planeOf (screwDiffeomorph (-(2 * Real.pi / (𝒦).σ.p₂))
        (-((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂)) (centred (𝒦).σ.vertexTwo y)) ≠ 0 := by
      rw [planeOf_screwDiffeomorph, planeOf_centred]
      intro h0
      apply ClosedTriangleGeometrySphRel.den_patchTwo C hc h3 hχ D L h
      have := congrArg conj h0
      rw [conj_den_neg hv, map_zero] at this
      exact this
    have h3' : 1 + conj (𝒦).σ.vertexTwo * SolidTorus.planeOf (screwChart (𝒦).σ.vertexTwo
        (-(2 * Real.pi / (𝒦).σ.p₂)) (-((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂)) y) ≠ 0 :=
      slitPlane_ne_zero (L.main_slit _ (Or.inr hp2)).2
    have h4 : 1 - conj (𝒦).σ.vertexTwo * SolidTorus.planeOf (screwDiffeomorph (2 * Real.pi / (𝒦).σ.p₂)
        ((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) (centred (𝒦).σ.vertexTwo (screwChart (𝒦).σ.vertexTwo
          (-(2 * Real.pi / (𝒦).σ.p₂)) (-((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂)) y))) ≠ 0 := by
      rw [planeOf_screwDiffeomorph, planeOf_centred]
      exact ClosedTriangleGeometrySphRel.den_patchTwo C hc h3 hχ D L hp2
    have hr := ClosedTriangleGeometrySphRel.foldRel_screwTwoInv_patchTwo C hc h3 hχ D L hp2
    rw [hopfParam_screwChart_neg h1 h2 h3' h4] at hr
    refine ⟨_, hr.symm, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [hp]
    exact hO (L.patchTwo_out _ h hT)

theorem exists_foldRel_reduced {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ ClosedTriangleGeometrySphFold.sphBase L) :
    ∃ y₀, ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L))
      (sphMap (ClosedTriangleGeometrySphFold.sphFoldMap L C hc h3)) (hopfParam y) (hopfParam y₀) ∧
        y₀ ∈ sphReducedSet (ClosedTriangleGeometrySphFold.sphDatum C hc h3 hχ D) := by
  simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union, mem_ofPred_eq] at hy
  rcases hy with ((((hm | hm) | hd) | hd) | hd) | hd
  · exact exists_reduced_main C hc h3 hχ D L hm
  · exact exists_reduced_conjMain C hc h3 hχ D L hm
  · exact exists_reduced_discOne C hc h3 hχ D L hd
  · exact exists_reduced_discOneMirror C hc h3 hχ D L hd
  · exact exists_reduced_discTwo C hc h3 hχ D L hd
  · exact exists_reduced_discThree C hc h3 hχ D L hd

end Reduce





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphReduce
