/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceProductTube
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Order.BourbakiWitt
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem scale_mem_bentSheetPos_iff {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {p : (ℝ × ℝ) × ℝ} (hp : p ∈ spliceCylinder) :
    crossingProductTubeScale r hr.ne' p ∈ bentSheetPos ↔ p ∈ bentSheetPos := by
  have hb := mem_spliceSquare.mp hp.1
  have hs := mem_spliceSquare.mp (crossingProductTubeScale_mapsTo_cylinder hr hr1 hp).1
  change r * p.1.1 ∈ Icc (-1 : ℝ) 1 ∧ r * p.1.2 ∈ Icc (-1 : ℝ) 1 at hs
  simp only [bentSheetPos, mem_prod, mem_bentArcPos, crossingProductTubeScale_apply]
  constructor
  · rintro ⟨h | h, ht⟩
    · exact ⟨Or.inl ⟨⟨by nlinarith [h.1.1], hb.1.2⟩,
        (mul_eq_zero.mp h.2).resolve_left hr.ne'⟩, ht⟩
    · exact ⟨Or.inr ⟨(mul_eq_zero.mp h.1).resolve_left hr.ne',
        hb.2.1, by nlinarith [h.2.2]⟩, ht⟩
  · rintro ⟨h | h, ht⟩
    · exact ⟨Or.inl ⟨⟨mul_nonneg hr.le h.1.1, hs.1.2⟩,
        by rw [h.2, mul_zero]⟩, ht⟩
    · exact ⟨Or.inr ⟨by rw [h.1, mul_zero], hs.2.1,
        mul_nonpos_of_nonneg_of_nonpos hr.le h.2.2⟩, ht⟩

private theorem scale_mem_bentSheetNeg_iff {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {p : (ℝ × ℝ) × ℝ} (hp : p ∈ spliceCylinder) :
    crossingProductTubeScale r hr.ne' p ∈ bentSheetNeg ↔ p ∈ bentSheetNeg := by
  have hb := mem_spliceSquare.mp hp.1
  have hs := mem_spliceSquare.mp (crossingProductTubeScale_mapsTo_cylinder hr hr1 hp).1
  change r * p.1.1 ∈ Icc (-1 : ℝ) 1 ∧ r * p.1.2 ∈ Icc (-1 : ℝ) 1 at hs
  simp only [bentSheetNeg, mem_prod, mem_bentArcNeg, crossingProductTubeScale_apply]
  constructor
  · rintro ⟨h | h, ht⟩
    · exact ⟨Or.inl ⟨⟨hb.1.1, by nlinarith [h.1.2]⟩,
        (mul_eq_zero.mp h.2).resolve_left hr.ne'⟩, ht⟩
    · exact ⟨Or.inr ⟨(mul_eq_zero.mp h.1).resolve_left hr.ne',
        by nlinarith [h.2.1], hb.2.2⟩, ht⟩
  · rintro ⟨h | h, ht⟩
    · exact ⟨Or.inl ⟨⟨hs.1.1, mul_nonpos_of_nonneg_of_nonpos hr.le h.1.2⟩,
        by rw [h.2, mul_zero]⟩, ht⟩
    · exact ⟨Or.inr ⟨by rw [h.1, mul_zero], mul_nonneg hr.le h.2.1, hs.2.2⟩, ht⟩

private theorem scale_image_sheet {r : ℝ} (hr : 0 < r) {Q : Set ((ℝ × ℝ) × ℝ)}
    (hQ : Q ⊆ spliceCylinder)
    (hmem : ∀ p ∈ spliceCylinder, crossingProductTubeScale r hr.ne' p ∈ Q ↔ p ∈ Q) :
    crossingProductTubeScale r hr.ne' '' Q =
      Q ∩ crossingProductTubeScale r hr.ne' '' spliceCylinder := by
  apply Subset.antisymm
  · rintro z ⟨p, hp, rfl⟩
    exact ⟨(hmem p (hQ hp)).mpr hp, p, hQ hp, rfl⟩
  · rintro z ⟨hz, p, hp, rfl⟩
    exact ⟨p, (hmem p hp).mp hz, rfl⟩

private theorem restricted_coordinate_homeomorph
    {c : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {Q : Set ((ℝ × ℝ) × ℝ)}
    (h : IsPLHomeomorphOn c S Q) (hQ : IsPolyhedron Q)
    (e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (heQ : e '' Q = Q ∩ e '' spliceCylinder) :
    IsPLHomeomorphOn (e.symm ∘ c) (S ∩ c ⁻¹' (e '' spliceCylinder)) Q := by
  have hepoly : IsPolyhedron (e '' spliceCylinder) :=
    isHPolytope_spliceCylinder.isPolyhedron.image_affineEquiv e.toAffineEquiv
  have hP := h.isPolyhedron_preimage (hQ.inter hepoly) inter_subset_left
  have hset : S ∩ c ⁻¹' (Q ∩ e '' spliceCylinder) =
      S ∩ c ⁻¹' (e '' spliceCylinder) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, h.bijOn.mapsTo hx.1, hx.2⟩⟩
  rw [hset] at hP
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((h.isPiecewiseAffineOn.mono_of_isPolyhedron hP inter_subset_left).affine_comp
      e.symm.toLinearMap.toAffineMap)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, heq⟩ := heQ.symm.subset ⟨h.bijOn.mapsTo hx.1, hx.2⟩
    change e.symm (c x) ∈ Q
    rw [← heq, e.symm_apply_apply]
    exact hq
  · intro x hx y hy hxy
    exact h.bijOn.injOn hx.1 hy.1 (e.symm.injective hxy)
  · intro q hq
    have heq := heQ.subset ⟨q, hq, rfl⟩
    obtain ⟨x, hx, hcx⟩ := h.bijOn.surjOn heq.1
    refine ⟨x, ⟨hx, by rw [mem_preimage, hcx]; exact heq.2⟩, ?_⟩
    change e.symm (c x) = q
    rw [hcx, e.symm_apply_apply]

private theorem square_interior_of_not_boundary {p : ℝ × ℝ} (hp : p ∈ spliceSquare)
    (hn : p ∉ spliceSquareBoundary) : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  have hb := mem_spliceSquare.mp hp
  have hn' : ¬(p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1) :=
    fun h => hn (mem_spliceSquareBoundary.mpr ⟨hp, h⟩)
  exact ⟨⟨lt_of_le_of_ne hb.1.1 (Ne.symm (fun h => hn' (Or.inl h))),
      lt_of_le_of_ne hb.1.2 (fun h => hn' (Or.inr (Or.inl h)))⟩,
    lt_of_le_of_ne hb.2.1 (Ne.symm (fun h => hn' (Or.inr (Or.inr (Or.inl h))))),
    lt_of_le_of_ne hb.2.2 (fun h => hn' (Or.inr (Or.inr (Or.inr h))))⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {chart : (ℝ × ℝ) × ℝ → M} {G : SingularTwoCell M}

private theorem coordinate_mem_cylinder (R : PLCrossSeamReading chart G)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R.tubeSource) :
    (R.coord x).2 ∈ spliceCylinder := by
  rcases hx with hx | hx
  · have h := R.isPLHomeomorphOn_pos.bijOn.mapsTo hx
    exact ⟨bentArcPos_subset_spliceSquare h.1, h.2⟩
  · have h := R.isPLHomeomorphOn_neg.bijOn.mapsTo hx
    exact ⟨bentArcNeg_subset_spliceSquare h.1, h.2⟩

private theorem continuousOn_coordinate (R : PLCrossSeamReading chart G) :
    ContinuousOn (fun x => (R.coord x).2) R.tubeSource :=
  (R.isPLHomeomorphOn_pos.isPiecewiseAffineOn.union_of_isClosed
    R.isPLHomeomorphOn_neg.isPiecewiseAffineOn R.isPolyhedron_sourcePos.isClosed
    R.isPolyhedron_sourceNeg.isClosed).continuousOn

private theorem restricted_coordinate_lateral (R : PLCrossSeamReading chart G)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ R.tubeSource ∩ (fun z => (R.coord z).2) ⁻¹'
      (crossingProductTubeScale r hr.ne' '' spliceCylinder))
    (hxf : x ∈ closure (G.domain \ (R.tubeSource ∩ (fun z => (R.coord z).2) ⁻¹'
      (crossingProductTubeScale r hr.ne' '' spliceCylinder)))) :
    (crossingProductTubeScale r hr.ne').symm (R.coord x).2 ∈
      spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 := by
  let e := crossingProductTubeScale r hr.ne'
  let c := fun z => (R.coord z).2
  let q := e.symm (c x)
  have hq : q ∈ spliceCylinder := by
    obtain ⟨p, hp, hep⟩ := hx.2
    change e p = c x at hep
    simpa only [q, ← hep, ContinuousLinearEquiv.symm_apply_apply] using hp
  by_contra hlat
  have hqi := square_interior_of_not_boundary hq.1 (fun h => hlat ⟨h, hq.2⟩)
  have heq : c x = e q := (e.apply_symm_apply (c x)).symm
  have hci : (c x).1 ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [heq]
    change (-1 < r * q.1.1 ∧ r * q.1.1 < 1) ∧ (-1 < r * q.1.2 ∧ r * q.1.2 < 1)
    constructor
    · constructor <;>
        nlinarith [mul_lt_mul_of_pos_left hqi.1.1 hr, mul_lt_mul_of_pos_left hqi.1.2 hr]
    · constructor <;>
        nlinarith [mul_lt_mul_of_pos_left hqi.2.1 hr, mul_lt_mul_of_pos_left hqi.2.2 hr]
  have hnface : x ∉ R.face := by
    intro hf
    have hb := (mem_spliceSquareBoundary.mp (R.overlap_lateral x ⟨hx.1, hf⟩).1).2
    rcases hb with hb | hb | hb | hb <;>
      simp only [c] at hci <;> rcases hci with ⟨⟨h1, h2⟩, h3, h4⟩ <;> linarith
  have hsource : R.tubeSource ∈ 𝓝[G.domain] x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (R.isPolyhedron_face.isClosed.isOpen_compl.mem_nhds hnface)]
      with z hz hzf
    exact ((R.tubeSource_union_face.symm ▸ hz) : z ∈ R.tubeSource ∪ R.face).resolve_right hzf
  have hcont : ContinuousWithinAt (e.symm ∘ c) G.domain x :=
    (e.symm.continuous.continuousAt.comp_continuousWithinAt
      (continuousOn_coordinate R x hx.1)).mono_left (nhdsWithin_le_of_mem hsource)
  have hopen : IsOpen {p : (ℝ × ℝ) × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1} :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage continuous_fst
  have hpre := hcont.preimage_mem_nhdsWithin (hopen.mem_nhds hqi)
  have hnew : R.tubeSource ∩ c ⁻¹' (e '' spliceCylinder) ∈ 𝓝[G.domain] x := by
    filter_upwards [hsource, hpre] with z hz hzi
    refine ⟨hz, e.symm (c z), ⟨?_, (coordinate_mem_cylinder R hz).2⟩,
      e.apply_symm_apply (c z)⟩
    exact mem_spliceSquare.mpr ⟨⟨hzi.1.1.le, hzi.1.2.le⟩, hzi.2.1.le, hzi.2.2.le⟩
  obtain ⟨O, hO, hxO, hOP⟩ := mem_nhdsWithin.mp hnew
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.mp hxf O hO hxO
  exact hy.2 (hOP ⟨hyO, hy.1⟩)

theorem PLCrossSeamReading.nonempty_scale (R : PLCrossSeamReading chart G)
    (hchart : InjOn chart spliceCylinder) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Nonempty (PLCrossSeamReading (chart ∘ crossingProductTubeScale r hr.ne') G) := by
  let e := crossingProductTubeScale r hr.ne'
  let c := fun z => (R.coord z).2
  let Sp := R.sourcePos ∩ c ⁻¹' (e '' spliceCylinder)
  let Sn := R.sourceNeg ∩ c ⁻¹' (e '' spliceCylinder)
  have hs : Sp ∪ Sn = R.tubeSource ∩ c ⁻¹' (e '' spliceCylinder) := by
    ext x
    simp only [Sp, Sn, PLCrossSeamReading.tubeSource, mem_union, mem_inter_iff]
    tauto
  have hpos : IsPLHomeomorphOn (e.symm ∘ c) Sp bentSheetPos :=
    restricted_coordinate_homeomorph R.isPLHomeomorphOn_pos
      isPLBall_bentSheetPos.isPolyhedron e
      (scale_image_sheet hr (fun _ h => ⟨bentArcPos_subset_spliceSquare h.1, h.2⟩)
        (fun _ h => scale_mem_bentSheetPos_iff hr hr1 h))
  have hneg : IsPLHomeomorphOn (e.symm ∘ c) Sn bentSheetNeg :=
    restricted_coordinate_homeomorph R.isPLHomeomorphOn_neg
      isPLBall_bentSheetNeg.isPolyhedron e
      (scale_image_sheet hr (fun _ h => ⟨bentArcNeg_subset_spliceSquare h.1, h.2⟩)
        (fun _ h => scale_mem_bentSheetNeg_iff hr hr1 h))
  have hSp : IsPolyhedron Sp := by
    rw [← hpos.symm.image_eq]
    exact isPLBall_bentSheetPos.isPolyhedron.image_of_isPiecewiseAffineOn
      hpos.symm.isPiecewiseAffineOn hpos.symm.bijOn.injOn
  have hSn : IsPolyhedron Sn := by
    rw [← hneg.symm.image_eq]
    exact isPLBall_bentSheetNeg.isPolyhedron.image_of_isPiecewiseAffineOn
      hneg.symm.isPiecewiseAffineOn hneg.symm.bijOn.injOn
  have hsub : Sp ∪ Sn ⊆ G.domain := by
    rw [hs]
    exact inter_subset_left.trans R.source_subset_domain
  have hsource : Sp ∪ Sn = G.domain ∩ ⇑G ⁻¹' ((chart ∘ e) '' spliceCylinder) := by
    rw [hs]
    apply Subset.antisymm
    · rintro x ⟨hx, p, hp, hep⟩
      refine ⟨R.source_subset_domain hx, p, hp, ?_⟩
      change chart (e p) = G x
      exact (congrArg chart hep).trans (R.reglued_eq hx).symm
    · rintro x ⟨hx, p, hp, hpx⟩
      have hep := crossingProductTubeScale_mapsTo_cylinder hr hr1 hp
      have hxold : x ∈ R.tubeSource := by
        rw [R.tubeSource_eq]
        exact ⟨hx, e p, hep, hpx⟩
      refine ⟨hxold, p, hp, ?_⟩
      exact hchart hep (coordinate_mem_cylinder R hxold) (hpx.trans (R.reglued_eq hxold))
  have hcover : Sp ∪ Sn ∪ closure (G.domain \ (Sp ∪ Sn)) = G.domain := by
    apply Subset.antisymm
    · exact union_subset hsub
        (closure_minimal sdiff_subset G.isPLBall_domain.isPolyhedron.isClosed)
    · intro x hx
      by_cases hp : x ∈ Sp ∪ Sn
      · exact Or.inl hp
      · exact Or.inr (subset_closure ⟨hx, hp⟩)
  refine ⟨{
    coord := fun x => ((R.coord x).1, e.symm (c x))
    sourcePos := Sp
    sourceNeg := Sn
    face := closure (G.domain \ (Sp ∪ Sn))
    isPLHomeomorphOn_pos := hpos
    isPLHomeomorphOn_neg := hneg
    coord_fst_pos := fun x hx => R.coord_fst_pos x hx.1
    coord_fst_neg := fun x hx => R.coord_fst_neg x hx.1
    source_eq := hsource
    isPolyhedron_face := G.isPLBall_domain.isPolyhedron.closure_sdiff (hSp.union hSn)
    union_eq := hcover
    reglued_eq := ?_
    overlap_lateral := ?_
    boundary_iff_end := ?_ }⟩
  · intro x hx
    change G x = chart (e (e.symm (c x)))
    rw [e.apply_symm_apply]
    exact R.reglued_eq ((hs.subset hx).1)
  · intro x hx
    apply restricted_coordinate_lateral R hr hr1 (hs.subset hx.1)
    simpa only [hs] using hx.2
  · intro x hx
    exact R.boundary_iff_end x (hs.subset hx).1

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def bandParameter (r c s : ℝ) : ℝ := (s - c) / r + c

noncomputable def narrowBand (r c : ℝ) : Set (ℝ × ℝ) :=
  Icc (c - r / 2) (c + r / 2) ×ˢ Icc (0 : ℝ) 1

noncomputable def bandMap (r c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (bandParameter r c p.1, p.2)

private theorem bandParameter_mul {r : ℝ} (hr : r ≠ 0) (c s : ℝ) :
    r * (bandParameter r c s - c) = s - c := by
  dsimp [bandParameter]
  rw [add_sub_cancel_right, ← mul_div_assoc]
  exact mul_div_cancel_left₀ _ hr

private theorem bandParameter_lower {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    bandParameter r c (c - r / 2) = c - 1 / 2 := by
  dsimp [bandParameter]
  rw [show c - r / 2 - c = -(r / 2) by ring,
    show (-(r / 2)) / r = -(1 / 2) by rw [div_eq_iff hr]; ring]
  ring

private theorem bandParameter_upper {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    bandParameter r c (c + r / 2) = c + 1 / 2 := by
  dsimp [bandParameter]
  rw [show c + r / 2 - c = r / 2 by ring,
    show (r / 2) / r = 1 / 2 by rw [div_eq_iff hr]; ring]
  ring

private theorem bandParameter_mem {r : ℝ} (hr : 0 < r) {c s : ℝ} :
    bandParameter r c s ∈ Icc (c - 1 / 2) (c + 1 / 2) ↔
      s ∈ Icc (c - r / 2) (c + r / 2) := by
  have heq := bandParameter_mul hr.ne' c s
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith only [heq, hr, h1], by nlinarith only [heq, hr, h2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith only [heq, hr, h1], by nlinarith only [heq, hr, h2]⟩

private theorem bijOn_bandMap {r : ℝ} (hr : 0 < r) (c : ℝ) :
    BijOn (bandMap r c) (narrowBand r c)
      (Icc (c - 1 / 2) (c + 1 / 2) ×ˢ Icc (0 : ℝ) 1) := by
  refine ⟨fun p hp => ⟨(bandParameter_mem hr).mpr hp.1, hp.2⟩, ?_, ?_⟩
  · intro p _ q _ hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    change p.2 = q.2 at h2
    apply Prod.ext ?_ h2
    have hp := bandParameter_mul hr.ne' c p.1
    have hq := bandParameter_mul hr.ne' c q.1
    change bandParameter r c p.1 = bandParameter r c q.1 at h1
    rw [h1] at hp
    linarith only [hp, hq]
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    have heq : bandParameter r c (c + r * (s - c)) = s := by
      dsimp [bandParameter]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
      ring
    refine ⟨(c + r * (s - c), t), ⟨?_, ht⟩, ?_⟩
    · apply (bandParameter_mem hr).mp
      rwa [heq]
    · exact Prod.ext heq rfl

private theorem isPiecewiseAffineOn_bandMap (r c : ℝ) :
    IsPiecewiseAffineOn (bandMap r c) univ := by
  have h1 : IsPiecewiseAffineOn (bandParameter r c) univ :=
    (isPiecewiseAffineOn_of_affine (seamLine r⁻¹ (c - r⁻¹ * c)) isOpen_univ).congr
      fun s _ => by dsimp [bandParameter, seamLine]; ring
  have h2 : IsPiecewiseAffineOn (id : ℝ → ℝ) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.id ℝ ℝ) isOpen_univ
  have h := h1.prodMap h2
  rw [univ_prod_univ] at h
  exact h.congr fun _ _ => rfl

private theorem isPLHomeomorphOn_bandMap {r : ℝ} (hr : 0 < r) (c : ℝ) :
    IsPLHomeomorphOn (bandMap r c) (narrowBand r c)
      (Icc (c - 1 / 2) (c + 1 / 2) ×ˢ Icc (0 : ℝ) 1) := by
  have hpoly : IsPolyhedron (narrowBand r c) :=
    isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    ((isPiecewiseAffineOn_bandMap r c).mono_of_isPolyhedron hpoly (subset_univ _))
    (bijOn_bandMap hr c)

noncomputable def narrowSheetPos (r : ℝ) : (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
  seamSheetPos ∘ bandMap r (3 / 2)

noncomputable def narrowSheetNeg (r : ℝ) : (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
  seamSheetNeg ∘ bandMap r (7 / 2)

theorem isPLHomeomorphOn_narrowSheetPos {r : ℝ} (hr : 0 < r) :
    IsPLHomeomorphOn (narrowSheetPos r) (narrowBand r (3 / 2)) bentSheetPos := by
  have h := isPLHomeomorphOn_bandMap hr (3 / 2)
  rw [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num,
    show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num] at h
  exact h.trans isPLHomeomorphOn_seamSheetPos

theorem isPLHomeomorphOn_narrowSheetNeg {r : ℝ} (hr : 0 < r) :
    IsPLHomeomorphOn (narrowSheetNeg r) (narrowBand r (7 / 2)) bentSheetNeg := by
  have h := isPLHomeomorphOn_bandMap hr (7 / 2)
  rw [show (7 / 2 - 1 / 2 : ℝ) = 3 by norm_num,
    show (7 / 2 + 1 / 2 : ℝ) = 4 by norm_num] at h
  exact h.trans isPLHomeomorphOn_seamSheetNeg

private theorem scale_narrowSheetPos {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    crossingProductTubeScale r hr.ne' (narrowSheetPos r p) = seamSheetPos p := by
  have heq : r * (3 - 2 * bandParameter r (3 / 2) p.1) = 3 - 2 * p.1 := by
    have h := bandParameter_mul hr.ne' (3 / 2) p.1
    nlinarith only [h]
  change ((r * max (3 - 2 * bandParameter r (3 / 2) p.1) 0,
    r * min (3 - 2 * bandParameter r (3 / 2) p.1) 0), p.2) = _
  rw [mul_max_of_nonneg _ _ hr.le, mul_min_of_nonneg _ _ hr.le, heq, mul_zero]
  rfl

private theorem scale_narrowSheetNeg {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    crossingProductTubeScale r hr.ne' (narrowSheetNeg r p) = seamSheetNeg p := by
  have heq : r * (2 * bandParameter r (7 / 2) p.1 - 7) = 2 * p.1 - 7 := by
    have h := bandParameter_mul hr.ne' (7 / 2) p.1
    nlinarith only [h]
  change ((r * min (2 * bandParameter r (7 / 2) p.1 - 7) 0,
    r * max (2 * bandParameter r (7 / 2) p.1 - 7) 0), p.2) = _
  rw [mul_min_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le, heq, mul_zero]
  rfl

private theorem narrowBand_subset_pos {r : ℝ} (hr1 : r ≤ 1) :
    narrowBand r (3 / 2) ⊆ seamRectPos := by
  rintro p ⟨⟨h1, h2⟩, ht⟩
  exact ⟨⟨by linarith only [h1, hr1], by linarith only [h2, hr1]⟩, ht⟩

private theorem narrowBand_subset_neg {r : ℝ} (hr1 : r ≤ 1) :
    narrowBand r (7 / 2) ⊆ seamRectNeg := by
  rintro p ⟨⟨h1, h2⟩, ht⟩
  exact ⟨⟨by linarith only [h1, hr1], by linarith only [h2, hr1]⟩, ht⟩

private theorem narrowSheetPos_mem_cylinder {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} :
    narrowSheetPos r p ∈ spliceCylinder ↔ p ∈ narrowBand r (3 / 2) := by
  constructor
  · rintro ⟨hsq, ht⟩
    rcases mem_spliceSquare.mp hsq with ⟨⟨_, hx⟩, ⟨hy, _⟩⟩
    change max (3 - 2 * bandParameter r (3 / 2) p.1) 0 ≤ 1 at hx
    change -1 ≤ min (3 - 2 * bandParameter r (3 / 2) p.1) 0 at hy
    have hx' := (le_max_left (3 - 2 * bandParameter r (3 / 2) p.1) 0).trans hx
    have hy' := hy.trans (min_le_left (3 - 2 * bandParameter r (3 / 2) p.1) 0)
    refine ⟨(bandParameter_mem hr).mp ⟨?_, ?_⟩, ht⟩
    · linarith only [hx']
    · linarith only [hy']
  · intro hp
    have h := (isPLHomeomorphOn_narrowSheetPos hr).bijOn.mapsTo hp
    exact ⟨bentArcPos_subset_spliceSquare h.1, h.2⟩

private theorem narrowSheetNeg_mem_cylinder {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} :
    narrowSheetNeg r p ∈ spliceCylinder ↔ p ∈ narrowBand r (7 / 2) := by
  constructor
  · rintro ⟨hsq, ht⟩
    rcases mem_spliceSquare.mp hsq with ⟨⟨hx, _⟩, ⟨_, hy⟩⟩
    change -1 ≤ min (2 * bandParameter r (7 / 2) p.1 - 7) 0 at hx
    change max (2 * bandParameter r (7 / 2) p.1 - 7) 0 ≤ 1 at hy
    have hx' := hx.trans (min_le_left (2 * bandParameter r (7 / 2) p.1 - 7) 0)
    have hy' := (le_max_left (2 * bandParameter r (7 / 2) p.1 - 7) 0).trans hy
    refine ⟨(bandParameter_mem hr).mp ⟨?_, ?_⟩, ht⟩
    · linarith only [hx']
    · linarith only [hy']
  · intro hp
    have h := (isPLHomeomorphOn_narrowSheetNeg hr).bijOn.mapsTo hp
    exact ⟨bentArcNeg_subset_spliceSquare h.1, h.2⟩

noncomputable def narrowCoord (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Bool × ((ℝ × ℝ) × ℝ) :=
  if (seamWitnessPlane.symm x).1 ≤ 5 / 2 then
    (true, narrowSheetPos r (seamWitnessPlane.symm x))
  else (false, narrowSheetNeg r (seamWitnessPlane.symm x))

private theorem narrowCoord_of_mem_pos {r : ℝ} (hr1 : r ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ seamWitnessPlane '' narrowBand r (3 / 2)) :
    narrowCoord r x = (true, narrowSheetPos r (seamWitnessPlane.symm x)) := by
  have h := narrowBand_subset_pos hr1 (mem_image_seamWitnessPlane.mp hx)
  exact ite_eq_left (by linarith only [h.1.2])

private theorem narrowCoord_of_mem_neg {r : ℝ} (hr1 : r ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ seamWitnessPlane '' narrowBand r (7 / 2)) :
    narrowCoord r x = (false, narrowSheetNeg r (seamWitnessPlane.symm x)) := by
  have h := narrowBand_subset_neg hr1 (mem_image_seamWitnessPlane.mp hx)
  exact ite_eq_right (by linarith only [h.1.1])

private theorem product_reglued_eq_pos {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ seamWitnessReading.sourcePos) :
    crossRegluedProductCell x =
      crossingProductTubeChart r hr.ne' (narrowSheetPos r (seamWitnessPlane.symm x)) := by
  have h := mem_image_seamWitnessPlane.mp hx
  change spliceEmbedding (crossRegluedProductMap (seamWitnessPlane.symm x)) =
    spliceEmbedding (crossingProductTubeScale r hr.ne' _)
  rw [scale_narrowSheetPos hr, crossRegluedProductMap_eq_seamModelMap (by linarith only [h.1.2]),
    seamModelMap_eq_seamSheetPos h.1.1 h.1.2]

private theorem product_reglued_eq_neg {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ seamWitnessReading.sourceNeg) :
    crossRegluedProductCell x =
      crossingProductTubeChart r hr.ne' (narrowSheetNeg r (seamWitnessPlane.symm x)) := by
  have h := mem_image_seamWitnessPlane.mp hx
  change spliceEmbedding (crossRegluedProductMap (seamWitnessPlane.symm x)) =
    spliceEmbedding (crossingProductTubeScale r hr.ne' _)
  rw [scale_narrowSheetNeg hr, crossRegluedProductMap_eq_seamModelMap h.1.2,
    seamModelMap_eq_seamSheetNeg h.1.1 h.1.2]

theorem narrow_source_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (seamWitnessPlane '' narrowBand r (3 / 2)) ∪
      (seamWitnessPlane '' narrowBand r (7 / 2)) =
        crossRegluedProductCell.domain ∩ crossRegluedProductCell ⁻¹'
          (crossingProductTubeChart r hr.ne' '' spliceCylinder) := by
  apply Subset.antisymm
  · rintro x (hx | hx)
    · have hp := mem_image_seamWitnessPlane.mp hx
      have hold : x ∈ seamWitnessReading.sourcePos :=
        image_mono (narrowBand_subset_pos hr1) hx
      exact ⟨crossRegluedProductReading.source_subset_domain (Or.inl hold),
        narrowSheetPos r (seamWitnessPlane.symm x),
        (narrowSheetPos_mem_cylinder hr).mpr hp, (product_reglued_eq_pos hr hold).symm⟩
    · have hp := mem_image_seamWitnessPlane.mp hx
      have hold : x ∈ seamWitnessReading.sourceNeg :=
        image_mono (narrowBand_subset_neg hr1) hx
      exact ⟨crossRegluedProductReading.source_subset_domain (Or.inr hold),
        narrowSheetNeg r (seamWitnessPlane.symm x),
        (narrowSheetNeg_mem_cylinder hr).mpr hp, (product_reglued_eq_neg hr hold).symm⟩
  · rintro x ⟨hxd, q, hq, hqx⟩
    have hold : x ∈ crossRegluedProductReading.tubeSource := by
      rw [crossRegluedProductReading.tubeSource_eq]
      refine ⟨hxd, crossingProductTubeScale r hr.ne' q,
        crossingProductTubeScale_mapsTo_cylinder hr hr1 hq, hqx⟩
    rcases hold with hpos | hneg
    · have heq := (crossingProductTubeChart r hr.ne').injective
        ((product_reglued_eq_pos hr hpos).symm.trans hqx.symm)
      apply Or.inl
      apply mem_image_seamWitnessPlane.mpr
      apply (narrowSheetPos_mem_cylinder hr).mp
      exact heq.symm ▸ hq
    · have heq := (crossingProductTubeChart r hr.ne').injective
        ((product_reglued_eq_neg hr hneg).symm.trans hqx.symm)
      apply Or.inr
      apply mem_image_seamWitnessPlane.mpr
      apply (narrowSheetNeg_mem_cylinder hr).mp
      exact heq.symm ▸ hq

noncomputable def narrowFace (r : ℝ) : Set (ℝ × ℝ) :=
  ((Icc 0 (3 / 2 - r / 2) ×ˢ Icc (0 : ℝ) 1) ∪
    (Icc (3 / 2 + r / 2) (7 / 2 - r / 2) ×ˢ Icc (0 : ℝ) 1)) ∪
      (Icc (7 / 2 + r / 2) 5 ×ˢ Icc (0 : ℝ) 1)

theorem isPolyhedron_narrowFace (r : ℝ) : IsPolyhedron (narrowFace r) :=
  ((isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron).union
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)).union
      (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)

private theorem narrow_union {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    narrowBand r (3 / 2) ∪ narrowBand r (7 / 2) ∪ narrowFace r = seamSourceRect := by
  apply Subset.antisymm
  · rintro p ((⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩) |
      ((⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩) | ⟨⟨h1, h2⟩, ht⟩)) <;>
      exact ⟨⟨by linarith only [h1, hr, hr1], by linarith only [h2, hr, hr1]⟩, ht⟩
  · rintro p ⟨⟨hp0, hp5⟩, ht⟩
    rcases le_or_gt p.1 (3 / 2 - r / 2) with h1 | h1
    · exact Or.inr (Or.inl (Or.inl ⟨⟨hp0, h1⟩, ht⟩))
    rcases le_or_gt p.1 (3 / 2 + r / 2) with h2 | h2
    · exact Or.inl (Or.inl ⟨⟨h1.le, h2⟩, ht⟩)
    rcases le_or_gt p.1 (7 / 2 - r / 2) with h3 | h3
    · exact Or.inr (Or.inl (Or.inr ⟨⟨h2.le, h3⟩, ht⟩))
    rcases le_or_gt p.1 (7 / 2 + r / 2) with h4 | h4
    · exact Or.inl (Or.inr ⟨⟨h3.le, h4⟩, ht⟩)
    · exact Or.inr (Or.inr ⟨⟨h4.le, hp5⟩, ht⟩)

noncomputable def crossRegluedProductTubeReading {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    PLCrossSeamReading (crossingProductTubeChart r hr.ne') crossRegluedProductCell where
  coord := narrowCoord r
  sourcePos := seamWitnessPlane '' narrowBand r (3 / 2)
  sourceNeg := seamWitnessPlane '' narrowBand r (7 / 2)
  face := seamWitnessPlane '' narrowFace r
  isPLHomeomorphOn_pos :=
    ((isPLHomeomorphOn_seamWitnessPlaneSymm
      (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)).trans
        (isPLHomeomorphOn_narrowSheetPos hr)).congr fun x hx => by
          rw [narrowCoord_of_mem_pos hr1 hx]
          rfl
  isPLHomeomorphOn_neg :=
    ((isPLHomeomorphOn_seamWitnessPlaneSymm
      (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)).trans
        (isPLHomeomorphOn_narrowSheetNeg hr)).congr fun x hx => by
          rw [narrowCoord_of_mem_neg hr1 hx]
          rfl
  coord_fst_pos := fun _ hx => by rw [narrowCoord_of_mem_pos hr1 hx]
  coord_fst_neg := fun _ hx => by rw [narrowCoord_of_mem_neg hr1 hx]
  source_eq := narrow_source_eq hr hr1
  isPolyhedron_face := isPolyhedron_image_seamWitnessPlane (isPolyhedron_narrowFace r)
  union_eq := by
    rw [← image_union, ← image_union, narrow_union hr hr1]
    rfl
  reglued_eq := by
    rintro x (hx | hx)
    · have hold : x ∈ seamWitnessReading.sourcePos :=
        image_mono (narrowBand_subset_pos hr1) hx
      change crossRegluedProductCell x =
        crossingProductTubeChart r hr.ne' (crossSeamInclude (narrowCoord r x))
      rw [narrowCoord_of_mem_pos hr1 hx]
      exact product_reglued_eq_pos hr hold
    · have hold : x ∈ seamWitnessReading.sourceNeg :=
        image_mono (narrowBand_subset_neg hr1) hx
      change crossRegluedProductCell x =
        crossingProductTubeChart r hr.ne' (crossSeamInclude (narrowCoord r x))
      rw [narrowCoord_of_mem_neg hr1 hx]
      exact product_reglued_eq_neg hr hold
  overlap_lateral := by
    rintro x ⟨hx | hx, hf⟩
    · have hp := mem_image_seamWitnessPlane.mp hx
      have hface := mem_image_seamWitnessPlane.mp hf
      rw [narrowCoord_of_mem_pos hr1 hx]
      refine ⟨?_, hp.2⟩
      change seamBentPos (bandParameter r (3 / 2) (seamWitnessPlane.symm x).1) ∈ _
      rcases hface with (⟨⟨_, hb⟩, _⟩ | ⟨⟨hb, _⟩, _⟩) | ⟨⟨hb, _⟩, _⟩
      · rw [le_antisymm hb hp.1.1, bandParameter_lower hr.ne']
        convert seamBentPos_one_mem using 1
        norm_num
      · rw [le_antisymm hp.1.2 hb, bandParameter_upper hr.ne']
        convert seamBentPos_two_mem using 1
        norm_num
      · linarith only [hb, hp.1.2]
    · have hp := mem_image_seamWitnessPlane.mp hx
      have hface := mem_image_seamWitnessPlane.mp hf
      rw [narrowCoord_of_mem_neg hr1 hx]
      refine ⟨?_, hp.2⟩
      change seamBentNeg (bandParameter r (7 / 2) (seamWitnessPlane.symm x).1) ∈ _
      rcases hface with (⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩) | ⟨⟨hb, _⟩, _⟩
      · linarith only [hb, hp.1.1]
      · rw [le_antisymm hb hp.1.1, bandParameter_lower hr.ne']
        convert seamBentNeg_three_mem using 1
        norm_num
      · rw [le_antisymm hp.1.2 hb, bandParameter_upper hr.ne']
        convert seamBentNeg_four_mem using 1
        norm_num
  boundary_iff_end := by
    rintro x (hx | hx)
    · have hold : x ∈ seamWitnessReading.sourcePos :=
        image_mono (narrowBand_subset_pos hr1) hx
      have h := crossRegluedProductReading.boundary_iff_end x (Or.inl hold)
      change x ∈ frontier crossRegluedProductCell.domain ↔
        (seamWitnessCoord x).2.2 = 0 ∨ (seamWitnessCoord x).2.2 = 1 at h
      rw [seamWitnessCoord_of_mem_pos hold] at h
      rw [narrowCoord_of_mem_pos hr1 hx]
      exact h
    · have hold : x ∈ seamWitnessReading.sourceNeg :=
        image_mono (narrowBand_subset_neg hr1) hx
      have h := crossRegluedProductReading.boundary_iff_end x (Or.inr hold)
      change x ∈ frontier crossRegluedProductCell.domain ↔
        (seamWitnessCoord x).2.2 = 0 ∨ (seamWitnessCoord x).2.2 = 1 at h
      rw [seamWitnessCoord_of_mem_neg hold] at h
      rw [narrowCoord_of_mem_neg hr1 hx]
      exact h

theorem crossRegluedProductTubeReading_tubeSource_ssubset {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    (crossRegluedProductTubeReading hr hr1).tubeSource ⊂ crossRegluedProductCell.domain :=
  (crossRegluedProductTubeReading hr hr1).source_ssubset_domain

end DifferentialGeometry.Topology.PiecewiseLinear
