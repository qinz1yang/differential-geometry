module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationPairing

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

section RightLift

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)
  (i : Fin F.count) (φ : CuspHalfSpace → M.Carrier)

theorem tubeOpen_subset_collar_image_slab (j : Fin F.count) :
    tubeOpen F j ⊆ F.collar j '' (univ ×ˢ Icc (-7 / 8 : ℝ) (7 / 8)) :=
  image_mono (prod_mono (subset_refl _) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))

theorem mem_cutSet_of_out
    (hout : ∀ p ∈ cuspDomain, 1 ≤ p.2.val 0 →
      ∀ j, φ p ∉ F.collar j '' (univ ×ˢ Icc (-7 / 8 : ℝ) (7 / 8))) :
    ∀ p ∈ cuspDomain, 1 ≤ p.2.val 0 → φ p ∈ cutSet F := by
  intro p hp h1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact hout p hp h1 j (tubeOpen_subset_collar_image_slab F j hj)

def liftPt (x : M.Carrier) (hx : x ∈ cutSet F) : (cutCarrier F).Carrier := ⟨x, hx⟩

theorem liftPt_val (x : M.Carrier) (hx : x ∈ cutSet F) : (liftPt F x hx).1 = x := rfl

variable (hmem : ∀ p ∈ cuspDomain, 1 ≤ p.2.val 0 → φ p ∈ cutSet F)

def rightLift : CuspHalfSpace → (cutCarrier F).Carrier := fun p =>
  open Classical in
  if h : 1 ≤ p.2.val 0 ∧ p ∈ cuspDomain then liftPt F (φ p) (hmem p h.2 h.1)
  else smoothSideCollar F i one_eq_one_or_eq_neg_one p

include hmem in
theorem rightLift_of_lt {p : CuspHalfSpace} (h : p.2.val 0 < 1) :
    rightLift F i φ hmem p = smoothSideCollar F i one_eq_one_or_eq_neg_one p := by
  unfold rightLift
  exact dite_eq_right (fun h' => absurd h'.1 (not_le.mpr h))

include hmem in
theorem rightLift_val_of_ge {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (h : 1 ≤ p.2.val 0) :
    (rightLift F i φ hmem p).1 = φ p := by
  have : rightLift F i φ hmem p = liftPt F (φ p) (hmem p hp h) := by
    unfold rightLift; exact dite_eq_left ⟨h, hp⟩
  rw [this]; rfl

include hmem in
theorem rightLift_val
    (hcol : ∀ p : CuspHalfSpace, p.2.val 0 < 1 → φ p = F.collar i (p.1, p.2.val 0))
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (h : 7/8 < p.2.val 0) :
    (rightLift F i φ hmem p).1 = φ p := by
  by_cases h1 : 1 ≤ p.2.val 0
  · exact rightLift_val_of_ge F i φ hmem hp h1
  · push Not at h1
    rw [rightLift_of_lt F i φ hmem h1, smoothSideCollar_val F i one_eq_one_or_eq_neg_one h1, hcol p h1,
      one_mul, psi_of_ge h.le]

include hmem in
theorem rmapK_rightLift
    (hcol : ∀ p : CuspHalfSpace, p.2.val 0 < 1 → φ p = F.collar i (p.1, p.2.val 0))
    (hout : ∀ p ∈ cuspDomain, 1 ≤ p.2.val 0 →
      ∀ j, φ p ∉ F.collar j '' (univ ×ˢ Icc (-7 / 8 : ℝ) (7 / 8)))
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) :
    rmapK F (rightLift F i φ hmem p) = φ p := by
  by_cases h1 : 1 ≤ p.2.val 0
  · have hv := rightLift_val_of_ge F i φ hmem hp h1
    change rmap (rightLift F i φ hmem p) = _
    rw [rmap_eq_val (x := rightLift F i φ hmem p) (by rw [hv]; exact hout p hp h1), hv]
  · push Not at h1
    rw [rightLift_of_lt F i φ hmem h1, rmapK_rightCollar F i h1, hcol p h1]

include hmem in
theorem contMDiffOn_rightLift
    (hcol : ∀ p : CuspHalfSpace, p.2.val 0 < 1 → φ p = F.collar i (p.1, p.2.val 0))
    (hsm : ContMDiffOn halfCollarModel (𝓡 3) ∞ φ cuspDomain) :
    ContMDiffOn halfCollarModel (cutCarrier F).model ∞
      (rightLift F i φ hmem) cuspDomain := by
  have hcoord : Continuous (fun p : CuspHalfSpace => p.2.val 0) :=
    (contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd :
      ContMDiff halfCollarModel 𝓘(ℝ, ℝ) ∞ (fun p : CuspHalfSpace => p.2.val 0)).continuous
  refine contMDiffOn_of_locally_contMDiffOn fun x hx => ?_
  by_cases h1 : x.2.val 0 < 1
  · refine ⟨{p | p.2.val 0 < 1}, isOpen_lt hcoord continuous_const, h1, ?_⟩
    refine (((smoothSideCollar F i one_eq_one_or_eq_neg_one).contMDiffOn).mono ?_).congr ?_
    · exact fun p hp => hp.2
    · exact fun p hp => rightLift_of_lt F i φ hmem hp.2
  · push Not at h1
    refine ⟨{p | 7 / 8 < p.2.val 0}, isOpen_lt continuous_const hcoord, (show (7 : ℝ) / 8 < x.2.val 0 by linarith), ?_⟩
    refine ((cutAtlas F).contMDiffOn_iff_subtype_val _ _).mpr ?_
    refine (hsm.mono inter_subset_left).congr ?_
    exact fun p hp => rightLift_val F i φ hmem hcol hp.1 hp.2

include hmem in
theorem rightLift_zero (t : Torus) :
    rightLift F i φ hmem (t, halfZero) = sideTorus F i one_eq_one_or_eq_neg_one t := by
  rw [rightLift_of_lt F i φ hmem (p := (t, halfZero)) (by change (0 : ℝ) < 1; norm_num)]
  exact smoothSideCollar_zero F i one_eq_one_or_eq_neg_one t

theorem mem_boundary_of_val (x : (cutCarrier F).Carrier) (t : Torus)
    (hx : x.1 = F.collar i (t, 1 / 2)) :
    x ∈ (cutCarrier F).model.boundary (cutCarrier F).Carrier :=
  (cutIncl_boundary_iff_exists_collar_eq F x).mpr ⟨i, Or.inl ⟨t, hx⟩⟩

theorem exists_rightLift
    (hcol : ∀ p : CuspHalfSpace, p.2.val 0 < 1 → φ p = F.collar i (p.1, p.2.val 0))
    (hout : ∀ p ∈ cuspDomain, 1 ≤ p.2.val 0 →
      ∀ j, φ p ∉ F.collar j '' (univ ×ˢ Icc (-7 / 8 : ℝ) (7 / 8)))
    (hsm : ContMDiffOn halfCollarModel (𝓡 3) ∞ φ cuspDomain) :
    ∃ L : CuspHalfSpace → (cutCarrier F).Carrier,
      ContMDiffOn halfCollarModel (cutCarrier F).model ∞ L cuspDomain ∧
      (∀ p ∈ cuspDomain, rmapK F (L p) = φ p) ∧
      (∀ t, L (t, halfZero) = sideTorus F i one_eq_one_or_eq_neg_one t) ∧
      (∀ t, L (t, halfZero) ∈ (cutCarrier F).model.boundary (cutCarrier F).Carrier) := by
  have hmem := mem_cutSet_of_out F φ hout
  refine ⟨rightLift F i φ hmem, contMDiffOn_rightLift F i φ hmem hcol hsm,
    fun p hp => rmapK_rightLift F i φ hmem hcol hout hp, rightLift_zero F i φ hmem,
    fun t => ?_⟩
  refine mem_boundary_of_val F i _ t ?_
  rw [rightLift_zero F i φ hmem t]
  change F.collar i (t, sideParam 1 0) = _
  simp [sideParam]

end RightLift

end DifferentialGeometry.RicciFlow.LongTime
