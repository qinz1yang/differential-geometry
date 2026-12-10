module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HalfSpaceLiftPoint
public import DifferentialGeometry.Analysis.Complex.Circle
public import DifferentialGeometry.Topology.Manifold.DiffeomorphOrientationDichotomy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugCutComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugSideBall
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugSideFill
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
  (hlin : E.IsLinearSeam j)

def boundedPlugSideFillDiffeomorph (t : Bool) : E3 ≃ₘ[ℝ] E3 :=
  (E.exists_boundedPlugSideFill h hlin t).choose

theorem boundedPlugSideFill_inverse_bound (t : Bool) (q : ℂ × Circle) (h3 : ‖q.1‖ < 3)
    (h2 : sgnR t * E.boundedPlugSideLevel h t q ≤ 2) :
    ‖(E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q)‖ ≤ 1 :=
  (E.exists_boundedPlugSideFill h hlin t).choose_spec.1 q h3 h2

def boundedPlugSideFillGerm (t : Bool) : Set E3 :=
  (E.exists_boundedPlugSideFill h hlin t).choose_spec.2.2.choose

theorem boundedPlugSideFillGerm_spec (t : Bool) :
    IsOpen (E.boundedPlugSideFillGerm h hlin t) ∧
      sphere (0 : E3) 1 ⊆ E.boundedPlugSideFillGerm h hlin t ∧
      E.boundedPlugSideFillGerm h hlin t ⊆ shellSet ∧
      ∀ x ∈ E.boundedPlugSideFillGerm h hlin t,
        E.boundedPlugSideFillDiffeomorph h hlin t x = E.boundedPlugSideShellMap h hlin t x :=
  (E.exists_boundedPlugSideFill h hlin t).choose_spec.2.2.choose_spec

theorem boundedPlugSideLift_ne_tube {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) {z : S2} {lv : ℝ} (hlv : |lv| < 3)
    (hne : E.boundedPlugSideLevel h t q ≠ lv) :
    E.boundedPlugSideLiftMap h hlin t q ≠ E.boundedSplitTubeMap h hlin (z, lv) := by
  intro he
  obtain ⟨q', hq', h3, hlev, he'⟩ := E.boundedPlugSideLift_cover h hlin t z hlv
  rw [← he'] at he
  have hh := E.boundedPlugSideLiftMap_injOn h hlin t hq hq' he
  rw [hh] at hne
  exact hne hlev

variable (d : PartialDiffeomorph sphereSignedCollarModel W.model
  (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior) {n : ℕ} (A : Geometrization.GraphPresentation.BoundaryTori W n)
  (hA : W.model.boundary W.Carrier = A.image)
  (hav : ∀ i, Disjoint (A.collar i).target d.target)
  (heq : ∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s))

def boundedPlugSideSolidIndex (t : Bool) : Fin 2 := if t then 0 else 1

theorem boundedPlugSideSolidIndex_sign (t : Bool) :
    boundedPlugCapShellSign (boundedPlugSideSolidIndex t) = sgnR t := by
  cases t <;> rfl

include heq in
theorem boundedPlugSideLift_offZero {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (hlev : E.boundedPlugSideLevel h t q ≠ 0) :
    E.boundedPlugSideLiftMap h hlin t q ∉ sphereCutAmbientZero (boundedPlugCutCollars d) := by
  intro hz
  obtain ⟨k, z, he⟩ := mem_iUnion.mp hz
  change d (z, 0) = _ at he
  rw [heq] at he
  exact E.boundedPlugSideLift_ne_tube h hlin hq (by norm_num) hlev he.symm

def boundedPlugSideRealLift (t : Bool) (q : ℂ × Circle) :
    (boundedPlugCutCarrier d hs).Carrier :=
  sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
    (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
    (E.boundedPlugSideLiftMap h hlin t q)

include heq in
theorem boundedPlugSideRealLift_fold {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (hlev : E.boundedPlugSideLevel h t q ≠ 0) :
    sphereCutFold (boundedPlugCutCollars d) (E.boundedPlugSideRealLift h hlin d hs t q) =
      E.boundedPlugSideLiftMap h hlin t q :=
  sphereCutAmbientPartialDiffeomorph_fold _ _ _ _
    (E.boundedPlugSideLift_offZero h hlin d heq hq hlev)

include heq in
theorem boundedPlugSideRealLift_coreOpen {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (hlev : E.boundedPlugSideLevel h t q ≠ 0) :
    E.boundedPlugSideRealLift h hlin d hs t q ∈
      (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCoreOpen := by
  intro hx
  obtain ⟨k, z, hz⟩ := mem_iUnion.mp hx
  have hf := congrArg (sphereCutFold (boundedPlugCutCollars d)) hz
  have hp : (z, halfZero) ∈ sphereHalfCollarSource := by change (0 : ℝ) < 1; norm_num
  change sphereCutFold (boundedPlugCutCollars d)
    (sphereCutFullCollar (boundedPlugCutCollars d) (boundedPlugCutCollars_source d hs)
      (Subsingleton.pairwise) 0 (sphereCutBoundarySide k) (z, halfZero)) = _ at hf
  rw [sphereCutFullCollar_fold _ _ _ _ _ _ hp] at hf
  rw [E.boundedPlugSideRealLift_fold h hlin d hs heq hq hlev] at hf
  have hh : d (z, 0) = E.boundedPlugSideLiftMap h hlin t q := by
    change d (z, if sphereCutBoundarySide k then -(0 : ℝ) else 0) = _ at hf
    simpa only [neg_zero, ite_self] using hf
  apply E.boundedPlugSideLift_offZero h hlin d heq hq hlev
  exact mem_iUnion.mpr ⟨0, z, hh⟩

def boundedPlugSideRealMap (t : Bool) (q : ℂ × Circle) :
    (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCarrier.Carrier :=
  (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCore
    (E.boundedPlugSideRealLift h hlin d hs t q)

def boundedPlugSideFakeMap (t : Bool) (q : ℂ × Circle) :
    (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCarrier.Carrier :=
  boundedPlugSideBallMap d hs hI A hA hav E h hlin (boundedPlugSideSolidIndex t)
    ((2 : ℝ) • (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q))

def boundedPlugSideCappedMap (t : Bool) (q : ℂ × Circle) :
    (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCarrier.Carrier :=
  if ‖q.1‖ < 3 ∧ sgnR t * E.boundedPlugSideLevel h t q ≤ 2 then
    E.boundedPlugSideFakeMap h hlin d hs hI A hA hav t q
  else E.boundedPlugSideRealMap h hlin d hs hI A hA hav t q

include heq in
theorem boundedPlugSideRealLift_local {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (h3 : ‖q.1‖ < 3)
    (hlev : E.boundedPlugSideLevel h t q ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (boundedPlugCutCarrier d hs).model ∞
      (E.boundedPlugSideRealLift h hlin d hs t) q := by
  have hx := E.boundedPlugSideLift_offZero h hlin d heq hq hlev
  have hsource : E.boundedPlugSideLiftMap h hlin t q ∈
      (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
        (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)).source := by
    rw [sphereCutAmbientPartialDiffeomorph_source]
    exact hx
  exact (E.boundedPlugSideLiftMap_local h hlin t q hq h3).comp _ _
    ((sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
      (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)).isLocalDiffeomorphAt
        W.model (boundedPlugCutCarrier d hs).model ∞ hsource)

include heq in
theorem boundedPlugSideRealMap_local {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (h3 : ‖q.1‖ < 3)
    (hlev : E.boundedPlugSideLevel h t q ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1))
      (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCarrier.model ∞
      (E.boundedPlugSideRealMap h hlin d hs hI A hA hav t) q := by
  let B := boundedPlugCutBoundary d hs hI A hA hav
  let := B.sphereCapQuotientChartedSpace
  let hx := E.boundedPlugSideRealLift_coreOpen h hlin d hs hI A hA hav heq hq hlev
  let y : B.sphereCapCoreOpen := ⟨E.boundedPlugSideRealLift h hlin d hs t q, hx⟩
  let P := B.sphereCapCoreOpenDiffeomorph B.exists_sphereCapQuotientAtlas.choose_spec.2 y
  have hys : E.boundedPlugSideRealLift h hlin d hs t q ∈ P.source := by
    rw [B.sphereCapCoreOpenDiffeomorph_source]
    exact hx
  have hl := E.boundedPlugSideRealLift_local h hlin d hs heq hq h3 hlev
  have hp := P.isLocalDiffeomorphAt (boundedPlugCutCarrier d hs).model (𝓡∂ 3) ∞ hys
  have hc := hl.comp (𝓡∂ 3) B.SphereCapQuotient hp
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (hg := hc)
  filter_upwards [hl.contMDiffAt.continuousAt.preimage_mem_nhds
    (B.sphereCapCoreOpen.isOpen.mem_nhds hx)] with x hx
  exact (B.sphereCapCoreOpenDiffeomorph_apply
    B.exists_sphereCapQuotientAtlas.choose_spec.2 y hx).symm

theorem boundedPlugSideFake_eq_real {t : Bool} {q : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (hV : (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q) ∈
      E.boundedPlugSideFillGerm h hlin t) :
    E.boundedPlugSideFakeMap h hlin d hs hI A hA hav t q =
      E.boundedPlugSideRealMap h hlin d hs hI A hA hav t q := by
  set x := (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q) with hx
  have hg := E.boundedPlugSideFillGerm_spec h hlin t
  have hxs := hg.2.2.1 hV
  obtain ⟨h1, h2, hlev⟩ := E.boundedPlugSideShellMap_spec h hlin t hxs
  have hGx : E.boundedPlugSideFillDiffeomorph h hlin t x = torusPD q :=
    (E.boundedPlugSideFillDiffeomorph h hlin t).apply_symm_apply _
  rw [hg.2.2.2 x hV] at hGx
  have hx4 : ‖(E.boundedPlugSideLiftInverse h hlin t
      (E.boundedSplitTubeMap h hlin (shellDir t x))).1‖ < 4 := by linarith [h1.1]
  have hq4 : ‖q.1‖ < 4 := by linarith
  have hq : E.boundedPlugSideLiftInverse h hlin t
      (E.boundedSplitTubeMap h hlin (shellDir t x)) = q := torusPD_injOn hx4 hq4 hGx
  rw [hq] at h2
  have hx0 : x ≠ 0 := fun hz => by have hh := hxs.1; rw [hz, norm_zero] at hh; linarith
  have hn : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  change boundedPlugSideBallMap d hs hI A hA hav E h hlin (boundedPlugSideSolidIndex t)
    ((2 : ℝ) • x) = _
  rw [boundedPlugSideBallMap_outer d hs hI A hA hav E h hlin _ _
    (by rw [hn]; linarith [hxs.1]), boundedPlugSideSolidIndex_sign]
  have hraw : (sphereDirection SphericalCapping.poleS2 ((2 : ℝ) • x), sgnR t * ‖(2 : ℝ) • x‖) =
      shellDir t x := by
    refine Prod.ext ?_ ?_
    · conv_lhs => rw [← norm_smul_sphereDirection SphericalCapping.poleS2 hx0, smul_smul]
      exact sphereDirection_pos_smul SphericalCapping.poleS2 _ (by positivity)
    · change sgnR t * ‖(2 : ℝ) • x‖ = 2 * sgnR t * ‖x‖
      rw [hn]
      ring
  exact congrArg (fun y : W.Carrier =>
    (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCore
      (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
        (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise) y))
    ((congrArg (E.boundedSplitTubeMap h hlin) hraw).trans h2.symm)

theorem boundedPlugSideCappedMap_fake {t : Bool} {q : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (h2 : sgnR t * E.boundedPlugSideLevel h t q ≤ 2) :
    E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t q =
      E.boundedPlugSideFakeMap h hlin d hs hI A hA hav t q :=
  ite_eq_left ⟨h3, h2⟩

theorem boundedPlugSideCappedMap_real {t : Bool} {q : ℂ × Circle}
    (h2 : 2 < sgnR t * E.boundedPlugSideLevel h t q) :
    E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t q =
      E.boundedPlugSideRealMap h hlin d hs hI A hA hav t q :=
  ite_eq_right (fun hc => (not_le.mpr h2) hc.2)

theorem boundedPlugSideFillGerm_of_level {t : Bool} {q : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (h2 : sgnR t * E.boundedPlugSideLevel h t q = 2) :
    (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q) ∈
      E.boundedPlugSideFillGerm h hlin t := by
  have hL : E.boundedPlugSideLevel h t q = 2 * sgnR t := by
    have hh := sgnR_mul_self t
    linear_combination sgnR t * h2 - E.boundedPlugSideLevel h t q * hh
  have hlev3 : |E.boundedPlugSideLevel h t q| < 3 := by
    rw [hL, mul_comm, SplitCharts.abs_sgnR_mul]
    norm_num
  have hqd : q ∈ E.boundedPlugSideLiftDomain h t := ⟨h3, by rw [h2]; norm_num⟩
  obtain ⟨p, hp⟩ := E.boundedPlugSideTube_cover h hlin t
    (E.boundedPlugSideDom_of_mem_domain h hqd) h3 hlev3
  have hpn : ‖(p : E3)‖ = 1 := norm_eq_of_mem_sphere p
  have hdir : shellDir t (p : E3) = (p, E.boundedPlugSideLevel h t q) := by
    refine Prod.ext ?_ ?_
    · change sphereDirection SphericalCapping.poleS2 (p : E3) = p
      have hh := sphereDirection_pos_smul SphericalCapping.poleS2 p one_pos
      rwa [one_smul] at hh
    · change 2 * sgnR t * ‖(p : E3)‖ = _
      rw [hpn, hL]
      ring
  have hg := E.boundedPlugSideFillGerm_spec h hlin t
  have hpV := hg.2.1 p.2
  have hG : E.boundedPlugSideFillDiffeomorph h hlin t (p : E3) = torusPD q := by
    rw [hg.2.2.2 _ hpV, boundedPlugSideShellMap, hdir, hp,
      E.boundedPlugSideLiftInverse_lift h hlin hqd]
  rw [← hG, Diffeomorph.symm_apply_apply]
  exact hpV

include heq in
theorem boundedPlugSideFakeMap_local {t : Bool} {q : ℂ × Circle} (h4 : ‖q.1‖ < 4)
    (h5 : ‖(2 : ℝ) • (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q)‖ < 5 / 2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1))
      (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCarrier.model ∞
      (E.boundedPlugSideFakeMap h hlin d hs hI A hA hav t) q := by
  let L : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) (by norm_num))).toContinuousLinearEquiv
  have a1 := torusPD.isLocalDiffeomorphAt _ _ ∞ (x := q) h4
  have a2 := a1.comp _ _ ((E.boundedPlugSideFillDiffeomorph h hlin t).symm.isLocalDiffeomorph
    (torusPD q))
  have a3 := a2.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph
    ((E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q)))
  exact a3.comp _ _ (boundedPlugSideBallMap_local d hs hI A hA hav E h hlin heq
    (boundedPlugSideSolidIndex t) _ h5)

theorem boundedPlugSideCappedMap_eq_fake {t : Bool} {q : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (hV : (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q) ∈
      E.boundedPlugSideFillGerm h hlin t) :
    E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t q =
      E.boundedPlugSideFakeMap h hlin d hs hI A hA hav t q := by
  by_cases h2 : sgnR t * E.boundedPlugSideLevel h t q ≤ 2
  · exact E.boundedPlugSideCappedMap_fake h hlin d hs hI A hA hav h3 h2
  · rw [E.boundedPlugSideCappedMap_real h hlin d hs hI A hA hav (not_le.mp h2)]
    exact (E.boundedPlugSideFake_eq_real h hlin d hs hI A hA hav h3 hV).symm

include heq in
theorem boundedPlugSideCappedMap_local (t : Bool) (q : ℂ × Circle) (h3 : ‖q.1‖ < 3) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1))
      (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCarrier.model ∞
      (E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t) q := by
  have hg := E.boundedPlugSideFillGerm_spec h hlin t
  have hct : ContinuousOn (fun q : ℂ × Circle =>
      (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q)) {q | ‖q.1‖ < 4} :=
    (E.boundedPlugSideFillDiffeomorph h hlin t).symm.continuous.comp_continuousOn
      torusPD.toOpenPartialHomeomorph.continuousOn
  have hcn : Continuous fun q : ℂ × Circle => ‖q.1‖ := continuous_norm.comp continuous_fst
  have hO3 : IsOpen {q : ℂ × Circle | ‖q.1‖ < 3} := isOpen_lt hcn continuous_const
  by_cases hV : (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q) ∈
      E.boundedPlugSideFillGerm h hlin t
  · have hU : IsOpen ({q : ℂ × Circle | ‖q.1‖ < 3} ∩
        (fun q : ℂ × Circle => (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q)) ⁻¹'
          E.boundedPlugSideFillGerm h hlin t) :=
      (hct.mono (t := {q : ℂ × Circle | ‖q.1‖ < 3}) fun q (hq : ‖q.1‖ < 3) =>
        show ‖q.1‖ < 4 by linarith).isOpen_inter_preimage
        hO3 hg.1
    refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_
      (E.boundedPlugSideFakeMap_local h hlin d hs hI A hA hav heq
        (t := t) (q := q) (by linarith) ?_)
    · exact eventuallyEq_of_mem (hU.mem_nhds ⟨h3, hV⟩) fun q' hq' =>
        E.boundedPlugSideCappedMap_eq_fake h hlin d hs hI A hA hav hq'.1 hq'.2
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [(hg.2.2.1 hV).2]
  · rcases lt_trichotomy (sgnR t * E.boundedPlugSideLevel h t q) 2 with hlt | he | hgt
    · refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_
        (E.boundedPlugSideFakeMap_local h hlin d hs hI A hA hav heq
        (t := t) (q := q) (by linarith) ?_)
      · exact eventuallyEq_of_mem ((E.boundedPlugSideFakeSet_open h t).mem_nhds ⟨h3, hlt⟩)
          fun q' hq' => E.boundedPlugSideCappedMap_fake h hlin d hs hI A hA hav hq'.1 hq'.2.le
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [E.boundedPlugSideFill_inverse_bound h hlin t q h3 hlt.le]
    · exact absurd (E.boundedPlugSideFillGerm_of_level h hlin h3 he) hV
    · have hc : ContinuousOn (fun q : ℂ × Circle => sgnR t * E.boundedPlugSideLevel h t q)
          {q | ‖q.1‖ < 3} :=
        (continuousOn_const.mul (E.boundedPlugSideLevel_continuousOn h t)).mono fun q hq =>
          show ‖q.1‖ ≤ 3 from le_of_lt hq
      have hU : IsOpen ({q : ℂ × Circle | ‖q.1‖ < 3} ∩
          (fun q : ℂ × Circle => sgnR t * E.boundedPlugSideLevel h t q) ⁻¹' Ioi 2) :=
        hc.isOpen_inter_preimage hO3 isOpen_Ioi
      have hqd : E.boundedPlugSideDom h t q := ⟨h3.le, by linarith⟩
      have hne : E.boundedPlugSideLevel h t q ≠ 0 := by
        intro he
        rw [he, mul_zero] at hgt
        linarith
      refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_
        (E.boundedPlugSideRealMap_local h hlin d hs hI A hA hav heq hqd h3 hne)
      exact eventuallyEq_of_mem (hU.mem_nhds ⟨h3, hgt⟩) fun q' hq' =>
        E.boundedPlugSideCappedMap_real h hlin d hs hI A hA hav hq'.2

include heq in
theorem boundedPlugSideRealMap_injOn (t : Bool) :
    InjOn (E.boundedPlugSideRealMap h hlin d hs hI A hA hav t)
      {q | E.boundedPlugSideDom h t q ∧ E.boundedPlugSideLevel h t q ≠ 0} := by
  intro q hq q' hq' he
  let B := boundedPlugCutBoundary d hs hI A hA hav
  have hl : E.boundedPlugSideRealLift h hlin d hs t q =
      E.boundedPlugSideRealLift h hlin d hs t q' := B.sphereCapCore_injective he
  have hf := congrArg (sphereCutFold (boundedPlugCutCollars d)) hl
  rw [E.boundedPlugSideRealLift_fold h hlin d hs heq hq.1 hq.2,
    E.boundedPlugSideRealLift_fold h hlin d hs heq hq'.1 hq'.2] at hf
  exact E.boundedPlugSideLiftMap_injOn h hlin t hq.1 hq'.1 hf

include heq in
theorem boundedPlugSideRealMap_ne_ball {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (hlev : E.boundedPlugSideLevel h t q ≠ 0)
    (i : Fin 2) (w : ClosedCell 3) :
    E.boundedPlugSideRealMap h hlin d hs hI A hA hav t q ≠
      (boundedPlugCutBoundary d hs hI A hA hav).sphereCapBall i w := by
  intro he
  let B := boundedPlugCutBoundary d hs hI A hA hav
  have hm : B.sphereCapCore (E.boundedPlugSideRealLift h hlin d hs t q) ∈
      range B.sphereCapCore ∩ range (B.sphereCapBall i) :=
    ⟨mem_range_self _, ⟨w, he.symm⟩⟩
  obtain ⟨z, hz⟩ := (B.sphereCapCore_ball_intersection i).subset hm
  have hc := B.sphereCapCore_injective hz
  exact E.boundedPlugSideRealLift_coreOpen h hlin d hs hI A hA hav heq hq hlev
    (mem_iUnion.mpr ⟨i, z, hc⟩)

include heq in
theorem boundedPlugSideFakeMap_ne_real {t : Bool} {q q' : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (h2 : sgnR t * E.boundedPlugSideLevel h t q ≤ 2)
    (hq' : E.boundedPlugSideDom h t q')
    (hgt : 2 < sgnR t * E.boundedPlugSideLevel h t q') :
    E.boundedPlugSideFakeMap h hlin d hs hI A hA hav t q ≠
      E.boundedPlugSideRealMap h hlin d hs hI A hA hav t q' := by
  intro he
  let B := boundedPlugCutBoundary d hs hI A hA hav
  let x := (2 : ℝ) • (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q)
  have hx2 : ‖x‖ ≤ 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [E.boundedPlugSideFill_inverse_bound h hlin t q h3 h2]
  have hne : E.boundedPlugSideLevel h t q' ≠ 0 := by
    intro he
    rw [he, mul_zero] at hgt
    linarith
  by_cases hx1 : ‖x‖ ≤ 1
  · have hm := boundedPlugSideBallMap_cap d hs hI A hA hav E h hlin
      (boundedPlugSideSolidIndex t) x hx1
    have hb := B.boundedPlugWholeCap_eq (boundedPlugSideSolidIndex t) ⟨x, hx1⟩
    exact E.boundedPlugSideRealMap_ne_ball h hlin d hs hI A hA hav heq hq' hne
      (boundedPlugSideSolidIndex t) (boundedPlugCapBallDiffeomorph ⟨x, hx1⟩)
        (he.symm.trans (hm.trans hb))
  · have hx1 : 1 < ‖x‖ := lt_of_not_ge hx1
    have hsh := boundedPlugSideBallMap_shell d hs hI A hA hav E h hlin
      (boundedPlugSideSolidIndex t) x hx1
    have hcore : B.sphereCapCore (boundedPlugCapShellLift d hs E h hlin
        (boundedPlugSideSolidIndex t) (ULift.up (sphereDirection SphericalCapping.poleS2 x), ‖x‖)) =
        B.sphereCapCore (E.boundedPlugSideRealLift h hlin d hs t q') := hsh.symm.trans he
    have hl := B.sphereCapCore_injective hcore
    have hf := congrArg (sphereCutFold (boundedPlugCutCollars d)) hl
    rw [boundedPlugCapShellLift_fold d hs E h hlin heq _ _ hx1 (by linarith),
      E.boundedPlugSideRealLift_fold h hlin d hs heq hq' hne] at hf
    have hp := boundedPlugCapShell_profile_bounds hx1 (by linarith : ‖x‖ < 5 / 2)
    have hp2 : boundedPlugCapProfile ‖x‖ ≤ 2 := by
      have hh := boundedPlugCapProfile_strictMono.monotone hx2
      rwa [boundedPlugCapProfile_outer (by norm_num : (3 / 2 : ℝ) ≤ 2)] at hh
    have ha : |sgnR t * boundedPlugCapProfile ‖x‖| < 3 := by
      rw [SplitCharts.abs_sgnR_mul, abs_of_pos hp.1]
      linarith
    have hlev : E.boundedPlugSideLevel h t q' ≠ sgnR t * boundedPlugCapProfile ‖x‖ := by
      intro he
      rw [he, ← mul_assoc, sgnR_mul_self, one_mul] at hgt
      linarith
    exact E.boundedPlugSideLift_ne_tube h hlin hq' ha hlev
      (hf.symm.trans (congrArg (E.boundedSplitTubeMap h hlin) (Prod.ext rfl (by
        exact congrArg (fun v => v * boundedPlugCapProfile ‖x‖)
          (boundedPlugSideSolidIndex_sign t)))))

include heq in
theorem boundedPlugSideCappedMap_injOn (t : Bool) :
    InjOn (E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t)
      {q : ℂ × Circle | ‖q.1‖ ≤ 3} := by
  intro q hq q' hq' he
  have hcases (q : ℂ × Circle) (hq : ‖q.1‖ ≤ 3) :
      (‖q.1‖ < 3 ∧ sgnR t * E.boundedPlugSideLevel h t q ≤ 2 ∧
        E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t q =
          E.boundedPlugSideFakeMap h hlin d hs hI A hA hav t q) ∨
      (E.boundedPlugSideDom h t q ∧ 2 < sgnR t * E.boundedPlugSideLevel h t q ∧
        E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t q =
          E.boundedPlugSideRealMap h hlin d hs hI A hA hav t q) := by
    by_cases hc : ‖q.1‖ < 3 ∧ sgnR t * E.boundedPlugSideLevel h t q ≤ 2
    · exact Or.inl ⟨hc.1, hc.2, E.boundedPlugSideCappedMap_fake h hlin d hs hI A hA hav
        hc.1 hc.2⟩
    · have hgt : 2 < sgnR t * E.boundedPlugSideLevel h t q := by
        by_cases hr : ‖q.1‖ < 3
        · exact lt_of_not_ge (fun h2 => hc ⟨hr, h2⟩)
        · linarith [E.boundedPlugSideLevel_gt_three h t (by linarith) hq]
      exact Or.inr ⟨⟨hq, by linarith⟩, hgt,
        E.boundedPlugSideCappedMap_real h hlin d hs hI A hA hav hgt⟩
  rcases hcases q hq with ⟨h3, h2, hqv⟩ | ⟨hd, hgt, hqv⟩ <;>
    rcases hcases q' hq' with ⟨h3', h2', hqv'⟩ | ⟨hd', hgt', hqv'⟩ <;> rw [hqv, hqv'] at he
  · have hn (r : ℂ × Circle) (hr : ‖r.1‖ < 3)
        (h2r : sgnR t * E.boundedPlugSideLevel h t r ≤ 2) :
        (2 : ℝ) • (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD r) ∈
          ball (0 : E3) (5 / 2) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [E.boundedPlugSideFill_inverse_bound h hlin t r hr h2r]
    have hh := boundedPlugSideBallMap_injOn d hs hI A hA hav E h hlin heq
      (boundedPlugSideSolidIndex t) (hn q h3 h2) (hn q' h3' h2') he
    have hs := smul_right_injective E3 (by norm_num : (2 : ℝ) ≠ 0) hh
    have ht := (E.boundedPlugSideFillDiffeomorph h hlin t).symm.injective hs
    have hq4 : ‖q.1‖ < 4 := by linarith
    have hq4' : ‖q'.1‖ < 4 := by linarith
    exact torusPD_injOn hq4 hq4' ht
  · exact (E.boundedPlugSideFakeMap_ne_real h hlin d hs hI A hA hav heq
      h3 h2 hd' hgt' he).elim
  · exact (E.boundedPlugSideFakeMap_ne_real h hlin d hs hI A hA hav heq
      h3' h2' hd hgt he.symm).elim
  · have hn (r : ℂ × Circle) (hg : 2 < sgnR t * E.boundedPlugSideLevel h t r) :
        E.boundedPlugSideLevel h t r ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hg
      linarith
    exact E.boundedPlugSideRealMap_injOn h hlin d hs hI A hA hav heq t
      ⟨hd, hn q hgt⟩ ⟨hd', hn q' hgt'⟩ he

theorem boundedPlugSideCappedMap_collar (t : Bool) (p : Torus) {s : ℝ}
    (hs0 : 0 ≤ s) (hs3 : s < 1 / 3) (hδ : s < (E.splitData h).δ) :
    E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t
      ((3 - 3 * s / 2 : ℝ) • (p.1 : ℂ), p.2) =
        (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCore
          (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
            (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
            (E.toTorus.cutMap (E.toTorus.sideCollar (E.boundedPlugSidePort h t)
              (germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
                (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁ p,
                halfSpacePoint s hs0)))) := by
  have hn := norm_three_sub_smul (s := s) (by linarith) p.1
  have hlev := E.boundedPlugSideLevel_gt_three h t (q :=
    ((3 - 3 * s / 2 : ℝ) • (p.1 : ℂ), p.2)) (by dsimp only; rw [hn]; linarith)
      (by dsimp only; rw [hn]; linarith)
  rw [E.boundedPlugSideCappedMap_real h hlin d hs hI A hA hav (by linarith)]
  exact congrArg (fun y : W.Carrier =>
    (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCore
      (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
        (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise) y))
    (E.boundedPlugSideLiftMap_collar h hlin t p hs0 hs3 hδ)

theorem boundedPlugSideLiftMap_external (hc : E.toTorus.components.count = 2)
    (hn : E.toTorus.pairing.count = 1) (t : Bool) (p : Torus) {s : ℝ}
    (hs0 : 0 ≤ s) (hs3 : s < 1 / 3) (hδ : s < (E.splitData h).δ) :
    E.boundedPlugSideLiftMap h hlin t ((3 - 3 * s / 2 : ℝ) • (p.1 : ℂ), p.2) =
      E.toTorus.external.collar (E.fibrePlugSideExternalEquiv h hc hn t)
        (germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
          (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁ p,
          halfSpacePoint s hs0) := by
  let τ := germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
    (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁ p
  have hp : (τ, halfSpacePoint s hs0) ∈ halfCollarSource := by change s < 1; linarith
  have hh := (E.splitData h).hH (sidePort (E.plugHostSide h) t)
    (τ, halfSpacePoint s hs0) hp hδ
  have hv := congrArg (fun z => E.toTorus.cutMap z.val) hh
  rw [E.toTorus.pieceCollar_apply _ _ hp] at hv
  have he := E.fibrePlug_external_germ h hc (E.fibrePlugSideExternalEquiv h hc hn t)
    (τ, halfSpacePoint s hs0) hp hδ
  rw [E.fibrePlugSideExternalEquiv_port h hc hn] at he
  exact (E.boundedPlugSideLiftMap_collar h hlin t p hs0 hs3 hδ).trans (hv.trans he.symm)

theorem boundedPlugSideCappedMap_retained_collar (hc : E.toTorus.components.count = 2)
    (hn : E.toTorus.pairing.count = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (havρ : ∀ r, Disjoint ((E.toTorus.external.shrink hρ hρ1).collar r).target d.target)
    (t : Bool) (p : Torus) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hs3 : ρ * s < 1 / 3) (hδ : ρ * s < (E.splitData h).δ) :
    let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ
    E.boundedPlugSideCappedMap h hlin d hs hI (E.toTorus.external.shrink hρ hρ1)
      (E.toTorus.external_exhausted.trans
        (E.toTorus.external.shrink_image hρ hρ1).symm) havρ t
      ((3 - 3 * (ρ * s) / 2 : ℝ) • (p.1 : ℂ), p.2) =
        B.sphereCapRetained.collar (E.fibrePlugSideExternalEquiv h hc hn t)
          (germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
            (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁ p,
            halfSpacePoint s hs0) := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ
  let τ := germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
    (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁ p
  let r := E.fibrePlugSideExternalEquiv h hc hn t
  have hp : (τ, halfSpacePoint s hs0) ∈ halfCollarSource := hs1
  have hl := E.boundedPlugSideLiftMap_external h hlin hc hn t p
    (mul_nonneg hρ.le hs0) hs3 hδ
  have hret := B.sphereCapRetained_collar r hp
  have hcEq : B.tori.collar r (τ, halfSpacePoint s hs0) =
      sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
        (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
        (E.toTorus.external.collar r (τ, halfSpacePoint (ρ * s) (mul_nonneg hρ.le hs0))) := by
    change sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
      (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
      ((E.toTorus.external.shrink hρ hρ1).collar r (τ, halfSpacePoint s hs0)) = _
    rw [Geometrization.GraphPresentation.BoundaryTori.shrink_collar_apply, halfSpaceScale_halfPoint]
  have hnative : E.boundedPlugSideCappedMap h hlin d hs hI
      (E.toTorus.external.shrink hρ hρ1)
      (E.toTorus.external_exhausted.trans
        (E.toTorus.external.shrink_image hρ hρ1).symm) havρ t
      ((3 - 3 * (ρ * s) / 2 : ℝ) • (p.1 : ℂ), p.2) =
        B.sphereCapCore (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
          (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
          (E.toTorus.external.collar r (τ, halfSpacePoint (ρ * s) (mul_nonneg hρ.le hs0)))) := by
    have hn := norm_three_sub_smul (s := ρ * s) (by linarith [mul_nonneg hρ.le hs0]) p.1
    have hgt := E.boundedPlugSideLevel_gt_three h t (q :=
      ((3 - 3 * (ρ * s) / 2 : ℝ) • (p.1 : ℂ), p.2))
      (by dsimp only; rw [hn]; linarith) (by dsimp only; rw [hn]; linarith [mul_nonneg hρ.le hs0])
    rw [E.boundedPlugSideCappedMap_real h hlin d hs hI
      (E.toTorus.external.shrink hρ hρ1)
      (E.toTorus.external_exhausted.trans
        (E.toTorus.external.shrink_image hρ hρ1).symm) havρ (by linarith)]
    exact congrArg (fun y : W.Carrier => B.sphereCapCore
      (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
        (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise) y)) hl
  exact hnative.trans ((congrArg B.sphereCapCore hcEq).symm.trans hret.symm)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end

section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
  (hlin : E.IsLinearSeam j)

theorem boundedPlugSideSolid_lift_cover (t : Bool) {z : ℂ} (hz : ‖z‖ ≤ 3) (w : Circle)
    (hside : E.boundedPlugSideSolidMap h (z, w) ∈ E.fibrePlugSide h hlin t)
    (hn : E.toTorus.pairing.count = 1) :
    ∃ q : ℂ × Circle, E.boundedPlugSideDom h t q ∧
      0 < sgnR t * E.boundedPlugSideLevel h t q ∧
      E.boundedPlugSideLiftMap h hlin t q = E.boundedPlugSideSolidMap h (z, w) := by
  have he₀ := (E.boundedSplitCharts h hlin).he₀
  set q : ℂ × Circle := ((1 / 2 : ℝ) • z, w ^ (E.boundedSplitCharts h hlin).e₀) with hqdef
  have hq32 : ‖q.1‖ ≤ 3 / 2 := by
    change ‖(1 / 2 : ℝ) • z‖ ≤ 3 / 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hq3 : ‖q.1‖ ≤ 3 := by linarith
  have hs := (E.fibrePlug_solid_side_iff h hlin hn (clampDisc z, w) t).mp hside
  have hlev : 0 < sgnR t * E.boundedPlugSideLevel h t q := by
    rw [E.boundedPlugSideLevel_of_le h t (by linarith)]
    have hR : 2 ≤ MoveSplitCappedSideModelFamily.vRadius (E.plugHostSide h) (2 * ‖q.1‖) :=
      two_le_vRadius _ (by positivity) (by linarith)
    have hh := (GraphManifold.Decomposition.fibrePlug_strip_boundary_sign (E.plugHostSide h) t hR
      (w ^ (E.boundedSplitCharts h hlin).e₀)).mpr hs
    convert hh using 1
  refine ⟨q, ⟨hq3, by linarith⟩, hlev, ?_⟩
  unfold boundedPlugSideLiftMap boundedPlugSideLiftPoint
  rw [ite_eq_left hq32]
  have e1 : (2 : ℝ) • q.1 = z := by
    change (2 : ℝ) • (1 / 2 : ℝ) • z = z
    rw [smul_smul]
    norm_num
  have e2 : q.2 ^ (E.boundedSplitCharts h hlin).e₀ = w := DifferentialGeometry.Analysis.circle_zpow_involution_of_sign he₀ w
  rw [e1, e2]
  rfl

theorem boundedPlugSideSolidMap_host_boundary (τ : Torus) :
    E.boundedPlugSideSolidMap h ((3 : ℝ) • (τ.1 : ℂ), τ.2) =
      E.boundedPlugSideHostMap h (planarCollarFormula 3 (E.plugHostSide h)
        (((E.crossMap j b τ).1 : ℂ), 0), (E.crossMap j b τ).2) := by
  change E.toTorus.cutMap (E.boundedPlugSideSolidPoint h ((3 : ℝ) • (τ.1 : ℂ)) τ.2) =
    E.toTorus.cutMap (E.boundedPlugSideHostPoint h
      (planarCollarFormula 3 (E.plugHostSide h) (((E.crossMap j b τ).1 : ℂ), 0))
      (E.crossMap j b τ).2)
  rw [E.boundedPlugSideSolidPoint_boundary h, E.boundedPlugSideHostPoint_collar h]
  unfold ElementaryPresentation.plugHostSide
  rw [Equiv.apply_symm_apply]
  have e0 := E.cutMap_sideCollar_eq_seam j b τ 0 le_rfl zero_lt_one
  have e1 := E.cutMap_sideCollar_eq_seam j (!b) (E.crossMap j b τ) 0 le_rfl zero_lt_one
  rw [E.leftOfSide_not_crossMap, sideHeight_not] at e1
  change E.toTorus.cutMap (E.toTorus.sideCollar (E.seamSide j b) (τ, halfSpacePoint 0 le_rfl)) =
    E.toTorus.cutMap (E.toTorus.sideCollar (E.seamSide j !b)
      (E.crossMap j b τ, halfSpacePoint 0 le_rfl))
  rw [e0, e1]
  cases b <;> simp [sideHeight]

theorem boundedPlugSideHost_lift_cover (t : Bool) {z : ℂ} (hz : z ∈ planarModel 3)
    (ν : Circle) (hside : E.boundedPlugSideHostMap h (z, ν) ∈ E.fibrePlugSide h hlin t)
    (hn : E.toTorus.pairing.count = 1) :
    ∃ q : ℂ × Circle, E.boundedPlugSideDom h t q ∧
      0 < sgnR t * E.boundedPlugSideLevel h t q ∧
      E.boundedPlugSideLiftMap h hlin t q = E.boundedPlugSideHostMap h (z, ν) := by
  have he₁ := (E.boundedSplitCharts h hlin).he₁
  set l := E.plugHostSide h with hl
  have ht : 0 < sgnR t * stripLevel l (hostInv l z) := by
    have hh := (E.fibrePlug_host_side_iff h hlin hn (clampPants z, ν) t).mp hside
    change 0 < sgnR t * stripLevel l (hostInv l (clampPants z).val.down) at hh
    simpa only [clampPants_val hz] using hh
  obtain ⟨⟨u, ρ⟩, hρ, hpt⟩ := exists_point_eq l t hz
  simp only at hρ hpt
  rcases eq_or_lt_of_le hρ.1 with h32 | h32
  · subst h32
    have key : MoveSplitCappedProfile.hostChart l ((sideData l t).point (u, 3 / 2)) =
        planarCollarFormula 3 l ((u : ℂ), (4 * (3 / 2) - 6) / 3) :=
      (E.boundedPlugSideCharts h hlin).hostChart_point_of_le t (by norm_num) (by norm_num)
    rw [hpt, hostChart_hostInv, show (4 * (3 / 2 : ℝ) - 6) / 3 = 0 by norm_num] at key
    set τ := (E.crossMap j b).symm (u, ν) with hτ
    have hc : E.crossMap j b τ = (u, ν) := (E.crossMap j b).apply_symm_apply _
    have hglue := E.boundedPlugSideSolidMap_host_boundary h τ
    rw [hc, ← key] at hglue
    have hz3 : ‖(3 : ℝ) • (τ.1 : ℂ)‖ ≤ 3 := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num)]
    obtain ⟨q, hq, hs, he⟩ := E.boundedPlugSideSolid_lift_cover h hlin t hz3 τ.2
      (hglue.symm ▸ hside) hn
    exact ⟨q, hq, hs, he.trans hglue⟩
  · set θ : Circle := (ν * (u ^ ((E.boundedSplitCharts h hlin).e₀ *
      (E.boundedSplitCharts h hlin).d))⁻¹) ^ (E.boundedSplitCharts h hlin).e₁ with hθ
    set q : ℂ × Circle := (ρ • (θ : ℂ), u) with hqdef
    have hnorm : ‖q.1‖ = ρ := by
      change ‖ρ • (θ : ℂ)‖ = ρ
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
    have hu : unitOf q.1 = θ := unitOf_smul (by linarith) θ
    have hlev : E.boundedPlugSideLevel h t q = stripLevel l (hostInv l z) := by
      unfold boundedPlugSideLevel
      rw [hnorm]
      change stripLevel l ((sideData l t).point (u, ρ)) = _
      rw [hpt]
    refine ⟨q, ⟨by rw [hnorm]; exact hρ.2, ?_⟩, by rw [hlev]; exact ht, ?_⟩
    · rw [hlev]
      linarith
    · unfold boundedPlugSideLiftMap boundedPlugSideLiftPoint
      rw [ite_eq_right (by rw [hnorm]; linarith)]
      have e1 : MoveSplitCappedProfile.hostChart (E.plugHostSide h)
          ((sideData (E.plugHostSide h) t).point (q.2, ‖q.1‖)) = z := by
        rw [hnorm]
        change MoveSplitCappedProfile.hostChart l ((sideData l t).point (u, ρ)) = z
        rw [hpt, hostChart_hostInv]
      have e2 : E.boundedPlugSideFibre h hlin q = ν := by
        unfold boundedPlugSideFibre
        rw [hu, hθ, DifferentialGeometry.Analysis.circle_zpow_involution_of_sign he₁, mul_comm ν, mul_inv_cancel_left]
      rw [e1, e2]
      rfl

theorem boundedPlugSide_lift_cover (hn : E.toTorus.pairing.count = 1) (t : Bool)
    {y : W.Carrier} (hy : y ∈ E.fibrePlugSide h hlin t) :
    ∃ q : ℂ × Circle, E.boundedPlugSideDom h t q ∧
      0 < sgnR t * E.boundedPlugSideLevel h t q ∧ E.boundedPlugSideLiftMap h hlin t q = y := by
  rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · have hz : v.1.val.down ∈ planarModel 3 :=
      (mem_planarSet_iff (Or.inr rfl) _).mp v.1.property
    have hcl : clampPants.{u} v.1.val.down = v.1 := by
      apply Subtype.ext
      exact clampPants_val hz
    have he : E.boundedPlugSideHostMap h (v.1.val.down, v.2) =
        E.toTorus.cutMap ((E.splitData h).ΘH v).val := by
      unfold boundedPlugSideHostMap boundedPlugSideHostPoint boundedModelHostPoint
      rw [hcl]
    have hm : E.boundedPlugSideHostMap h (v.1.val.down, v.2) ∈ E.fibrePlugSide h hlin t :=
      he.symm ▸ Or.inl ⟨v, hv, rfl⟩
    obtain ⟨q, hq, hl, hqv⟩ := E.boundedPlugSideHost_lift_cover h hlin t hz v.2 hm hn
    exact ⟨q, hq, hl, hqv.trans he⟩
  · have hz : ‖v.1.val.down‖ ≤ 3 := (mem_discSet_iff _).mp v.1.property
    have hcl : clampDisc.{u} v.1.val.down = v.1 := by
      apply Subtype.ext
      exact clampDisc_val hz
    have he : E.boundedPlugSideSolidMap h (v.1.val.down, v.2) =
        E.toTorus.cutMap ((E.splitData h).ΘV v).val := by
      unfold boundedPlugSideSolidMap boundedPlugSideSolidPoint
      rw [hcl]
    have hm : E.boundedPlugSideSolidMap h (v.1.val.down, v.2) ∈ E.fibrePlugSide h hlin t :=
      he.symm ▸ Or.inr ⟨v, hv, rfl⟩
    obtain ⟨q, hq, hl, hqv⟩ := E.boundedPlugSideSolid_lift_cover h hlin t hz v.2 hm hn
    exact ⟨q, hq, hl, hqv.trans he⟩

theorem boundedPlugSideLift_mem_side (hn : E.toTorus.pairing.count = 1) (t : Bool)
    (q : ℂ × Circle) (hq : E.boundedPlugSideDom h t q)
    (hl : 0 < sgnR t * E.boundedPlugSideLevel h t q) :
    E.boundedPlugSideLiftMap h hlin t q ∈ E.fibrePlugSide h hlin t := by
  by_cases h32 : ‖q.1‖ ≤ 3 / 2
  · unfold boundedPlugSideLiftMap boundedPlugSideLiftPoint
    rw [ite_eq_left h32]
    apply (E.fibrePlug_solid_side_iff h hlin hn
      (clampDisc ((2 : ℝ) • q.1), q.2 ^ (E.boundedSplitCharts h hlin).e₀) t).mpr
    rw [DifferentialGeometry.Analysis.circle_zpow_involution_of_sign (E.boundedSplitCharts h hlin).he₀]
    rw [E.boundedPlugSideLevel_of_le h t (by linarith)] at hl
    have hR : 2 ≤ MoveSplitCappedSideModelFamily.vRadius (E.plugHostSide h) (2 * ‖q.1‖) :=
      two_le_vRadius _ (by positivity) (by linarith)
    apply (GraphManifold.Decomposition.fibrePlug_strip_boundary_sign (E.plugHostSide h) t hR q.2).mp
    convert hl using 1
  · have hz := E.boundedPlugSide_hostPoint_planar h hq (lt_of_not_ge h32).le
    unfold boundedPlugSideLiftMap boundedPlugSideLiftPoint
    rw [ite_eq_right h32]
    apply (E.fibrePlug_host_side_iff h hlin hn
      (clampPants (MoveSplitCappedProfile.hostChart (E.plugHostSide h)
        ((sideData (E.plugHostSide h) t).point (q.2, ‖q.1‖))),
        E.boundedPlugSideFibre h hlin q) t).mpr
    change 0 < sgnR t * stripLevel (E.plugHostSide h)
      (hostInv (E.plugHostSide h) (clampPants (MoveSplitCappedProfile.hostChart (E.plugHostSide h)
        ((sideData (E.plugHostSide h) t).point (q.2, ‖q.1‖)))).val.down)
    rw [clampPants_val hz, hostInv_hostChart]
    exact hl

variable (d : PartialDiffeomorph sphereSignedCollarModel W.model
  (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior) {n : ℕ} (A : Geometrization.GraphPresentation.BoundaryTori W n)
  (hA : W.model.boundary W.Carrier = A.image)
  (hav : ∀ i, Disjoint (A.collar i).target d.target)
  (heq : ∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s))

theorem boundedPlugSideCappedMap_cover_ballMap (t : Bool) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 2) :
    ∃ q : ℂ × Circle, ‖q.1‖ ≤ 3 ∧
      E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t q =
        boundedPlugSideBallMap d hs hI A hA hav E h hlin (boundedPlugSideSolidIndex t) x := by
  have hz : ‖(1 / 2 : ℝ) • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  obtain ⟨q, h3, h2, hG⟩ := (E.exists_boundedPlugSideFill h hlin t).choose_spec.2.1
    ((1 / 2 : ℝ) • x) hz
  change E.boundedPlugSideFillDiffeomorph h hlin t ((1 / 2 : ℝ) • x) = torusPD q at hG
  refine ⟨q, h3.le, ?_⟩
  rw [E.boundedPlugSideCappedMap_fake h hlin d hs hI A hA hav h3 h2]
  change boundedPlugSideBallMap d hs hI A hA hav E h hlin (boundedPlugSideSolidIndex t)
    ((2 : ℝ) • (E.boundedPlugSideFillDiffeomorph h hlin t).symm (torusPD q)) = _
  rw [← hG, Diffeomorph.symm_apply_apply, smul_smul]
  norm_num

theorem boundedPlugSideBallMap_cover_tube (t : Bool) (z : SphereTwo) {s : ℝ}
    (hs0 : 0 < s) (hs2 : s ≤ 2) :
    ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 2 ∧
      boundedPlugSideBallMap d hs hI A hA hav E h hlin (boundedPlugSideSolidIndex t) x =
        (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCore
          (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
            (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
            (E.boundedSplitTubeMap h hlin (z, sgnR t * s))) := by
  let r := boundedPlugCapProfileDiffeomorph.symm s
  have hr : boundedPlugCapProfile r = s := by
    simpa only [boundedPlugCapProfileDiffeomorph_apply] using
      boundedPlugCapProfileDiffeomorph.apply_symm_apply s
  have hr1 : 1 < r := by
    by_contra hn
    have hh := boundedPlugCapProfile_strictMono.monotone (le_of_not_gt hn)
    rw [hr, boundedPlugCapProfile_inner (by norm_num : (1 : ℝ) ≤ 5 / 4)] at hh
    linarith
  have hr2 : r ≤ 2 := by
    by_contra hn
    have hh := boundedPlugCapProfile_strictMono (lt_of_not_ge hn)
    rw [hr, boundedPlugCapProfile_outer (by norm_num : (3 / 2 : ℝ) ≤ 2)] at hh
    linarith
  have hnorm : ‖r • (z : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r), norm_eq_of_mem_sphere z, mul_one]
  refine ⟨r • (z : EuclideanSpace ℝ (Fin 3)), by rw [hnorm]; exact hr2, ?_⟩
  have hmap := boundedPlugSideBallMap_shell d hs hI A hA hav E h hlin
    (boundedPlugSideSolidIndex t) (r • (z : EuclideanSpace ℝ (Fin 3))) (by rw [hnorm]; exact hr1)
  have hp : (ULift.up (sphereDirection SphericalCapping.poleS2 (r • (z : EuclideanSpace ℝ (Fin 3)))),
      ‖r • (z : EuclideanSpace ℝ (Fin 3))‖) = (ULift.up z, r) := by
    refine Prod.ext ?_ hnorm
    exact congrArg ULift.up (sphereDirection_pos_smul SphericalCapping.poleS2 z (by linarith))
  have hraw : (z, boundedPlugCapShellSign (boundedPlugSideSolidIndex t) *
      boundedPlugCapProfile r) = (z, sgnR t * s) := by
    rw [boundedPlugSideSolidIndex_sign, hr]
  exact hmap.trans ((congrArg (boundedPlugCapShell d hs hI A hA hav E h hlin
    (boundedPlugSideSolidIndex t)) hp).trans
      (congrArg (fun q : SphereTwo × ℝ => (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCore
        (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
          (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
          (E.boundedSplitTubeMap h hlin q))) hraw))

theorem boundedPlugSideCappedMap_cover_real {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (hl : 0 < sgnR t * E.boundedPlugSideLevel h t q) :
    ∃ q' : ℂ × Circle, ‖q'.1‖ ≤ 3 ∧
      E.boundedPlugSideCappedMap h hlin d hs hI A hA hav t q' =
        E.boundedPlugSideRealMap h hlin d hs hI A hA hav t q := by
  by_cases hgt : 2 < sgnR t * E.boundedPlugSideLevel h t q
  · exact ⟨q, hq.1, E.boundedPlugSideCappedMap_real h hlin d hs hI A hA hav hgt⟩
  · have h2 := le_of_not_gt hgt
    have h3 : ‖q.1‖ < 3 := by
      by_contra hn
      have hh := E.boundedPlugSideLevel_gt_three h t (q := q) (by linarith) hq.1
      linarith
    have ha : |E.boundedPlugSideLevel h t q| < 3 := by
      rw [← SplitCharts.abs_sgnR_mul t, abs_of_pos hl]
      linarith
    obtain ⟨z, hz⟩ := E.boundedPlugSideTube_cover h hlin t hq h3 ha
    obtain ⟨x, hx, hm⟩ := E.boundedPlugSideBallMap_cover_tube h hlin d hs hI A hA hav
      t z hl h2
    obtain ⟨q', hq', he⟩ := E.boundedPlugSideCappedMap_cover_ballMap h hlin d hs hI A hA hav
      t x hx
    have hraw : sgnR t * (sgnR t * E.boundedPlugSideLevel h t q) =
        E.boundedPlugSideLevel h t q := by rw [← mul_assoc, sgnR_mul_self, one_mul]
    have hpoint : (z, sgnR t * (sgnR t * E.boundedPlugSideLevel h t q)) =
        (z, E.boundedPlugSideLevel h t q) := Prod.ext rfl hraw
    have htube : E.boundedSplitTubeMap h hlin
        (z, sgnR t * (sgnR t * E.boundedPlugSideLevel h t q)) =
        E.boundedPlugSideLiftMap h hlin t q :=
      (congrArg (E.boundedSplitTubeMap h hlin) hpoint).trans hz
    refine ⟨q', hq', he.trans (hm.trans ?_)⟩
    exact congrArg (fun y : W.Carrier => (boundedPlugCutBoundary d hs hI A hA hav).sphereCapCore
      (sphereCutAmbientPartialDiffeomorph (boundedPlugCutCollars d)
        (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise) y)) htube
variable (hc : E.toTorus.components.count = 2) (hn : E.toTorus.pairing.count = 1)
  {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (havρ : ∀ r, Disjoint ((E.toTorus.external.shrink hρ hρ1).collar r).target d.target)

abbrev boundedPlugSideCanonicalMap (t : Bool) :=
  E.boundedPlugSideCappedMap h hlin d hs hI (E.toTorus.external.shrink hρ hρ1)
    (E.toTorus.external_exhausted.trans (E.toTorus.external.shrink_image hρ hρ1).symm) havρ t

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideSolidIndex_side (t : Bool) :
    (!sphereCutBoundarySide (boundedPlugSideSolidIndex t)) = t := by
  cases t <;> rfl

include heq in
set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideRealMap_mem_component {t : Bool} {q : ℂ × Circle}
    (hq : E.boundedPlugSideDom h t q) (hl : 0 < sgnR t * E.boundedPlugSideLevel h t q) :
    E.boundedPlugSideRealMap h hlin d hs hI (E.toTorus.external.shrink hρ hρ1)
      (E.toTorus.external_exhausted.trans (E.toTorus.external.shrink_image hρ hρ1).symm)
      havρ t q ∈ (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI havρ).piece
        (boundedPlugSideSolidIndex t) := by
  apply (E.fibrePlugCapComponents_core_mem h hlin hc hn d hs heq hρ hρ1 hI havρ _ _).mpr
  apply (E.fibrePlugCutComponents_piece h hlin hc hn d hs heq
    (boundedPlugSideSolidIndex t)).symm.subset
  apply Or.inl
  change sphereCutFold (boundedPlugCutCollars d) (E.boundedPlugSideRealLift h hlin d hs t q) ∈
    E.fibrePlugSide h hlin (!sphereCutBoundarySide (boundedPlugSideSolidIndex t))
  rw [boundedPlugSideSolidIndex_side, E.boundedPlugSideRealLift_fold h hlin d hs heq hq (by
    have hg : sgnR t * E.boundedPlugSideLevel h t q ≠ 0 := ne_of_gt hl
    exact fun he => hg (by rw [he, mul_zero]))]
  exact E.boundedPlugSideLift_mem_side h hlin hn t q hq hl

include heq in
set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideBallMap_mem_component (t : Bool) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 2) :
    boundedPlugSideBallMap d hs hI (E.toTorus.external.shrink hρ hρ1)
      (E.toTorus.external_exhausted.trans (E.toTorus.external.shrink_image hρ hρ1).symm)
      havρ E h hlin (boundedPlugSideSolidIndex t) x ∈
        (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI havρ).piece
          (boundedPlugSideSolidIndex t) := by
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [boundedPlugSideBallMap_cap _ _ _ _ _ _ _ _ _ _ _ hx1]
    exact E.fibrePlugCapComponents_wholeCap_owned h hlin hc hn d hs heq hρ hρ1 hI havρ _ _
  · rw [boundedPlugSideBallMap_shell _ _ _ _ _ _ _ _ _ _ _ (lt_of_not_ge hx1)]
    apply (E.fibrePlugCapComponents_core_mem h hlin hc hn d hs heq hρ hρ1 hI havρ _ _).mpr
    apply (E.fibrePlugCutComponents_piece h hlin hc hn d hs heq
      (boundedPlugSideSolidIndex t)).symm.subset
    apply Or.inl
    change sphereCutFold (boundedPlugCutCollars d)
      (boundedPlugCapShellLift d hs E h hlin (boundedPlugSideSolidIndex t)
        (ULift.up (sphereDirection SphericalCapping.poleS2 x), ‖x‖)) ∈
        E.fibrePlugSide h hlin (!sphereCutBoundarySide (boundedPlugSideSolidIndex t))
    rw [boundedPlugSideSolidIndex_side, boundedPlugCapShellLift_fold d hs E h hlin heq _ _
      (lt_of_not_ge hx1)
      (by change ‖x‖ < 5 / 2; linarith)]
    change E.boundedSplitTubeMap h hlin
      ((sphereDirection SphericalCapping.poleS2 x), boundedPlugCapShellSign (boundedPlugSideSolidIndex t) *
        boundedPlugCapProfile ‖x‖) ∈ E.fibrePlugSide h hlin t
    rw [boundedPlugSideSolidIndex_sign]
    have hp0 : 0 < boundedPlugCapProfile ‖x‖ := by
      have hh := boundedPlugCapProfile_strictMono (lt_of_not_ge hx1)
      rw [boundedPlugCapProfile_inner (by norm_num : (1 : ℝ) ≤ 5 / 4)] at hh
      linarith
    have hp2 : boundedPlugCapProfile ‖x‖ ≤ 2 := by
      have hh := boundedPlugCapProfile_strictMono.monotone hx
      rwa [boundedPlugCapProfile_outer (by norm_num : (3 / 2 : ℝ) ≤ 2)] at hh
    apply E.fibrePlug_tube_side h hlin t
    · rw [SplitCharts.abs_sgnR_mul, abs_of_pos hp0]; linarith
    · rw [← mul_assoc, sgnR_mul_self, one_mul]; exact hp0

include heq in
set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideCanonicalMap_mem_component (t : Bool) {q : ℂ × Circle}
    (hq : ‖q.1‖ ≤ 3) :
    E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t q ∈
      (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI havρ).piece
        (boundedPlugSideSolidIndex t) := by
  by_cases hf : ‖q.1‖ < 3 ∧ sgnR t * E.boundedPlugSideLevel h t q ≤ 2
  · rw [boundedPlugSideCanonicalMap, E.boundedPlugSideCappedMap_fake h hlin d hs hI
      (E.toTorus.external.shrink hρ hρ1) _ havρ hf.1 hf.2]
    apply E.boundedPlugSideBallMap_mem_component h hlin d hs hI heq hc hn hρ hρ1 havρ
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := E.boundedPlugSideFill_inverse_bound h hlin t q hf.1 hf.2
    linarith
  · have hl : 2 < sgnR t * E.boundedPlugSideLevel h t q := by
      by_cases h3 : ‖q.1‖ < 3
      · exact lt_of_not_ge (fun h2 => hf ⟨h3, h2⟩)
      · have hh := E.boundedPlugSideLevel_gt_three h t (q := q) (by linarith) hq
        linarith
    rw [boundedPlugSideCanonicalMap, E.boundedPlugSideCappedMap_real h hlin d hs hI
      (E.toTorus.external.shrink hρ hρ1) _ havρ hl]
    exact E.boundedPlugSideRealMap_mem_component h hlin d hs hI heq hc hn hρ hρ1 havρ
      ⟨hq, by linarith⟩ (by linarith)
include heq in
set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideCore_cover_component (t : Bool)
    (x : (boundedPlugCutCarrier d hs).Carrier)
    (hx : x ∈ (E.fibrePlugCutComponents h hlin hc hn d hs heq).piece
      (boundedPlugSideSolidIndex t)) :
    ∃ q : ℂ × Circle, ‖q.1‖ ≤ 3 ∧
      E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t q =
        (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCore x := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ
  let A' := E.toTorus.external.shrink hρ hρ1
  have hA' := E.toTorus.external_exhausted.trans (E.toTorus.external.shrink_image hρ hρ1).symm
  have hx' := (E.fibrePlugCutComponents_piece h hlin hc hn d hs heq
    (boundedPlugSideSolidIndex t)).subset hx
  rw [boundedPlugSideSolidIndex_side] at hx'
  rcases hx' with hx | ⟨z, rfl⟩
  · obtain ⟨q, hq, hl, he⟩ := E.boundedPlugSide_lift_cover h hlin hn t hx
    have hlev : E.boundedPlugSideLevel h t q ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hl
      exact lt_irrefl _ hl
    have ho : x ∈ sphereCutOffZero (boundedPlugCutCollars d) := by
      intro hz
      obtain ⟨k, z, hz⟩ := mem_iUnion.mp hz
      change d (z, 0) = sphereCutFold (boundedPlugCutCollars d) x at hz
      rw [heq] at hz
      have hnot : sphereCutFold (boundedPlugCutCollars d) x ∉
          range (fun z : SphereTwo => E.boundedSplitTubeMap h hlin (z, 0)) := by
        apply (E.fibrePlug_sphere_complement h hlin hn hc).symm.subset
        cases t
        · exact Or.inl hx
        · exact Or.inr hx
      exact hnot ⟨z.down, hz⟩
    have hreal : E.boundedPlugSideRealLift h hlin d hs t q = x := by
      refine sphereCutFold_injOn_offZero (boundedPlugCutCollars d)
        (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise) ?_ ho ?_
      · change sphereCutFold (boundedPlugCutCollars d)
          (E.boundedPlugSideRealLift h hlin d hs t q) ∉
            sphereCutAmbientZero (boundedPlugCutCollars d)
        rw [E.boundedPlugSideRealLift_fold h hlin d hs heq hq hlev]
        exact E.boundedPlugSideLift_offZero h hlin d heq hq hlev
      · exact (E.boundedPlugSideRealLift_fold h hlin d hs heq hq hlev).trans he
    obtain ⟨q', hq', hh⟩ := E.boundedPlugSideCappedMap_cover_real h hlin d hs hI A' hA' havρ
      hq hl
    refine ⟨q', hq', hh.trans ?_⟩
    exact congrArg B.sphereCapCore hreal
  · have hsphere : B.sphereMap (boundedPlugSideSolidIndex t) z =
        sphereCutZero (boundedPlugCutCollars d) 0
          (sphereCutBoundarySide (boundedPlugSideSolidIndex t)) z :=
      sphereCutFullCollar_zero _ _ _ _ _ _
    have ha := B.sphereCap_attachment (boundedPlugSideSolidIndex t) z
    rw [hsphere] at ha
    obtain ⟨y, hy, hm⟩ := (boundedPlugSideBallMap_cap_image d hs hI A' hA' havρ E h hlin
      (boundedPlugSideSolidIndex t)).symm.subset
        (mem_range_self (closureSphereToBall z))
    obtain ⟨q, hq, he⟩ := E.boundedPlugSideCappedMap_cover_ballMap h hlin d hs hI A' hA' havρ
      t y (by have hh := mem_closedBall_zero_iff.mp hy; linarith)
    exact ⟨q, hq, he.trans (hm.trans ha.symm)⟩

include heq in
set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideCanonicalMap_image (t : Bool) :
    E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t ''
      {q : ℂ × Circle | ‖q.1‖ ≤ 3} =
        ((E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI havρ).piece
          (boundedPlugSideSolidIndex t) :
            Set (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.Carrier) := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ
  let D := E.fibrePlugCutComponents h hlin hc hn d hs heq
  let A' := E.toTorus.external.shrink hρ hρ1
  have hA' := E.toTorus.external_exhausted.trans (E.toTorus.external.shrink_image hρ hρ1).symm
  apply Subset.antisymm
  · rintro y ⟨q, hq, rfl⟩
    exact E.boundedPlugSideCanonicalMap_mem_component h hlin d hs hI heq hc hn hρ hρ1 havρ t hq
  · intro y hy
    change y ∈ (B.sphereCapComponents D).piece (boundedPlugSideSolidIndex t) at hy
    have hy' := (B.sphereCapComponents_piece D (boundedPlugSideSolidIndex t)).subset hy
    rcases hy' with ⟨x, hx, rfl⟩ | hy
    · exact E.boundedPlugSideCore_cover_component h hlin d hs hI heq hc hn hρ hρ1 havρ t x hx
    · obtain ⟨k, hk, z, rfl⟩ := mem_iUnion.mp hy
      have howner := E.fibrePlugCutBoundary_sphere_owner h hlin hc hn d hs heq
        hρ hρ1 hI havρ k
      change B.sphereCapComponentOwner D k = k at howner
      rw [howner] at hk
      subst k
      obtain ⟨x, hx, hm⟩ := (boundedPlugSideBallMap_cap_image d hs hI A' hA' havρ E h hlin
        (boundedPlugSideSolidIndex t)).symm.subset (mem_range_self z)
      obtain ⟨q, hq, he⟩ := E.boundedPlugSideCappedMap_cover_ballMap h hlin d hs hI A' hA' havρ
        t x (by have hh := mem_closedBall_zero_iff.mp hx; linarith)
      exact ⟨q, hq, he.trans hm⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end

section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
  (hlin : E.IsLinearSeam j)
  (d : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior)
  (heq : ∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s))
  (hc : E.toTorus.components.count = 2) (hn : E.toTorus.pairing.count = 1)
  {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (havρ : ∀ r, Disjoint ((E.toTorus.external.shrink hρ hρ1).collar r).target d.target)

abbrev boundedPlugSideComponent (t : Bool) :=
  (E.fibrePlugCapComponents h hlin hc hn d hs heq hρ hρ1 hI havρ).piece
    (boundedPlugSideSolidIndex t)

def boundedPlugSideComponentMap (t : Bool) (x : solidSet.{u}) :
    E.boundedPlugSideComponent h hlin d hs hI heq hc hn hρ hρ1 havρ t :=
  ⟨E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t (x.val.1.down, x.val.2),
    E.boundedPlugSideCanonicalMap_mem_component h hlin d hs hI heq hc hn hρ hρ1 havρ t
      ((mem_solidSet_iff x.val).mp x.property)⟩

theorem boundedPlugSideComponentMap_apply (t : Bool) (x : solidSet.{u}) :
    (E.boundedPlugSideComponentMap h hlin d hs hI heq hc hn hρ hρ1 havρ t x).val =
      E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t
        (x.val.1.down, x.val.2) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideComponentMap_bijective (t : Bool) :
    Bijective (E.boundedPlugSideComponentMap h hlin d hs hI heq hc hn hρ hρ1 havρ t) := by
  constructor
  · intro x y he
    have hmap := congrArg Subtype.val he
    have hh := E.boundedPlugSideCappedMap_injOn h hlin d hs hI
      (E.toTorus.external.shrink hρ hρ1) _ havρ heq t
      ((mem_solidSet_iff x.val).mp x.property) ((mem_solidSet_iff y.val).mp y.property) hmap
    apply Subtype.ext
    exact Prod.ext (ULift.ext (congrArg Prod.fst hh)) (congrArg (fun p : ℂ × Circle => p.2) hh)
  · intro y
    obtain ⟨q, hq, hm⟩ := (E.boundedPlugSideCanonicalMap_image h hlin d hs hI heq
      hc hn hρ hρ1 havρ t).symm.subset y.property
    refine ⟨⟨(ULift.up q.1, q.2), (mem_solidSet_iff _).mpr hq⟩, ?_⟩
    exact Subtype.ext hm

private def boundedPlugSolidDown :
    (PlaneLift.{u} × Circle) ≃ₘ⟮(𝓘(ℝ, ℂ)).prod (𝓡 1),
      (𝓘(ℝ, ℂ)).prod (𝓡 1)⟯ ℂ × Circle :=
  (uliftDiffeomorph 𝓘(ℝ, ℂ) ℂ).symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)

private theorem boundedPlugSolidDown_apply (x : PlaneLift.{u} × Circle) :
    boundedPlugSolidDown x = (x.1.down, x.2) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideComponentMap_local_interior (t : Bool) (x : solidSet.{u})
    (hx : ‖x.val.1.down‖ < 3) :
    IsLocalDiffeomorphAt (𝓡∂ 3)
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.model ∞
      (E.boundedPlugSideComponentMap h hlin d hs hI heq hc hn hρ hρ1 havρ t) x := by
  have hopen : IsOpen {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 3} :=
    isOpen_lt (continuous_norm.comp
      ((Homeomorph.ulift : PlaneLift.{u} ≃ₜ ℂ).continuous.comp continuous_fst)) continuous_const
  have hi : x.val ∈ interior solidSet := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hopen.mem_nhds hx) fun p hp => (mem_solidSet_iff p).mpr hp.le)
  have hv := solidAtlas.isLocalDiffeomorphAt_subtype_val hi
  have hd := hv.comp _ _ (boundedPlugSolidDown.isLocalDiffeomorph x.val)
  have hm := E.boundedPlugSideCappedMap_local h hlin d hs hI
    (E.toTorus.external.shrink hρ hρ1)
    (E.toTorus.external_exhausted.trans
      (E.toTorus.external.shrink_image hρ hρ1).symm) havρ heq t (x.val.1.down, x.val.2) hx
  have ha := hd.comp _ _ hm
  exact isLocalDiffeomorphAt_subtypeCodRestrict
    (fun y : solidSet => E.boundedPlugSideCanonicalMap_mem_component h hlin d hs hI heq
      hc hn hρ hρ1 havρ t ((mem_solidSet_iff y.val).mp y.property)) ha
def boundedPlugSideBoundaryCoordinates :
    (Torus × EuclideanHalfSpace 1) ≃ₘ⟮halfCollarModel, halfCollarModel⟯
      Torus × EuclideanHalfSpace 1 :=
  (germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
    (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁).prodCongr
      (halfSpaceScale (inv_pos.mpr hρ))

private theorem boundedPlugSideBoundaryCoordinates_apply
    (p : Torus × EuclideanHalfSpace 1) :
    E.boundedPlugSideBoundaryCoordinates h hlin hρ p =
      (germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
        (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁ p.1,
        halfSpacePoint (ρ⁻¹ * p.2.val 0) (mul_nonneg (inv_nonneg.mpr hρ.le) p.2.property)) := by
  refine Prod.ext rfl ?_
  exact (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq _ (halfSpaceScale_coord (inv_pos.mpr hρ) p.2).symm).symm.trans
    (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg _ _)

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideCanonicalMap_solidCollar (t : Bool)
    (p : Torus × EuclideanHalfSpace 1) (hp1 : p.2.val 0 < 1)
    (hpρ : p.2.val 0 < ρ) (hp3 : p.2.val 0 < 1 / 3)
    (hpδ : p.2.val 0 < (E.splitData h).δ) :
    E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t
      ((solidCollar.{u} 1 p).val.1.down, (solidCollar.{u} 1 p).val.2) =
        (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapRetained.collar
          (E.fibrePlugSideExternalEquiv h hc hn t)
            (E.boundedPlugSideBoundaryCoordinates h hlin hρ p) := by
  have hsc : p ∈ halfCollarSource := hp1
  have hs0 : 0 ≤ ρ⁻¹ * p.2.val 0 := mul_nonneg (inv_nonneg.mpr hρ.le) p.2.property
  have hs1 : ρ⁻¹ * p.2.val 0 < 1 := by
    rw [inv_mul_lt_iff₀ hρ]
    simpa only [mul_one] using hpρ
  have hsρ : ρ * (ρ⁻¹ * p.2.val 0) = p.2.val 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
  have hh := E.boundedPlugSideCappedMap_retained_collar h hlin d hs hI hc hn
    hρ hρ1 havρ t p.1 hs0 hs1 (hsρ.symm ▸ hp3) (hsρ.symm ▸ hpδ)
  rw [hsρ] at hh
  rw [solidCollar_apply_val 1 hsc, seamRadius_one]
  rw [E.boundedPlugSideBoundaryCoordinates_apply h hlin hρ]
  have hr : 3 + 3 * -(p.2.val 0) / 2 = 3 - 3 * p.2.val 0 / 2 := by ring
  simpa only [hr] using hh

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideComponentMap_local_boundary (t : Bool) (p : Torus) :
    IsLocalDiffeomorphAt (𝓡∂ 3)
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.model ∞
      (E.boundedPlugSideComponentMap h hlin d hs hI heq hc hn hρ hρ1 havρ t)
        (solidCollar.{u} 1 (p, halfZero)) := by
  let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ
  let R := E.boundedPlugSideBoundaryCoordinates h hlin hρ
  let T := B.sphereCapRetained.collar (E.fibrePlugSideExternalEquiv h hc hn t)
  let f : solidSet.{u} → B.sphereCapCarrier.Carrier := fun x =>
    E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t (x.val.1.down, x.val.2)
  have hpR : R (p, halfZero) ∈ T.source := by
    rw [B.sphereCapRetained.source_eq]
    change (R (p, halfZero)).2.val 0 < 1
    rw [E.boundedPlugSideBoundaryCoordinates_apply h hlin hρ]
    change ρ⁻¹ * (0 : ℝ) < 1
    simp
  have hR := R.isLocalDiffeomorph (p, halfZero)
  have hT := T.isLocalDiffeomorphAt halfCollarModel B.sphereCapCarrier.model ∞ hpR
  have hh := hR.comp _ _ hT
  have he : (f ∘ (solidCollar.{u} 1)) =ᶠ[𝓝 (p, halfZero)] (T ∘ R) := by
    have hc0 : Continuous fun y : Torus × EuclideanHalfSpace 1 => y.2.val 0 :=
      (EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hN := ((isOpen_lt hc0 continuous_const).mem_nhds
      (show (p, halfZero).2.val 0 < min 1 (min ρ (min (1 / 3) (E.splitData h).δ)) by
        change (0 : ℝ) < min 1 (min ρ (min (1 / 3) (E.splitData h).δ))
        exact lt_min zero_lt_one (lt_min hρ (lt_min (by norm_num) (E.splitData h).hδ))))
    filter_upwards [hN] with y hy
    have hy1 := (lt_min_iff.mp hy).1
    have hyρ := (lt_min_iff.mp (lt_min_iff.mp hy).2).1
    have hy3 := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hy).2).2).1
    have hyδ := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hy).2).2).2
    exact E.boundedPlugSideCanonicalMap_solidCollar h hlin d hs hI hc hn hρ hρ1 havρ
      t y hy1 hyρ hy3 hyδ
  have hcomp := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq he hh
  have hsc := (solidCollar.{u} 1).isLocalDiffeomorphAt halfCollarModel (𝓡∂ 3) ∞
    (zero_mem_halfCollarSource p)
  have hf := DifferentialGeometry.isLocalDiffeomorphAt_of_comp hcomp hsc
  exact isLocalDiffeomorphAt_subtypeCodRestrict
    (fun y : solidSet => E.boundedPlugSideCanonicalMap_mem_component h hlin d hs hI heq
      hc hn hρ hρ1 havρ t ((mem_solidSet_iff y.val).mp y.property)) hf

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideComponentMap_local (t : Bool) :
    IsLocalDiffeomorph (𝓡∂ 3)
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.model ∞
      (E.boundedPlugSideComponentMap h hlin d hs hI heq hc hn hρ hρ1 havρ t) := by
  intro x
  rcases lt_or_eq_of_le ((mem_solidSet_iff x.val).mp x.property) with hx | hx
  · exact E.boundedPlugSideComponentMap_local_interior h hlin d hs hI heq hc hn hρ hρ1 havρ
      t x hx
  · let θ : Circle := unitOf x.val.1.down
    have he : solidCollar.{u} 1 ((θ, x.val.2), halfZero) = x := by
      apply Subtype.ext
      rw [solidCollar_zero_val]
      refine Prod.ext (ULift.ext ?_) rfl
      exact hx ▸ norm_smul_unitOf x.val.1.down
    rw [← he]
    exact E.boundedPlugSideComponentMap_local_boundary h hlin d hs hI heq hc hn hρ hρ1 havρ
      t (θ, x.val.2)
def boundedPlugSideSolidDiffeomorph (t : Bool) :
    solidSet.{u} ≃ₘ⟮𝓡∂ 3,
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.model⟯
        E.boundedPlugSideComponent h hlin d hs hI heq hc hn hρ hρ1 havρ t :=
  IsLocalDiffeomorph.diffeomorphOfBijective
    (E.boundedPlugSideComponentMap_local h hlin d hs hI heq hc hn hρ hρ1 havρ t)
    (E.boundedPlugSideComponentMap_bijective h hlin d hs hI heq hc hn hρ hρ1 havρ t)

theorem boundedPlugSideSolidDiffeomorph_apply (t : Bool) (x : solidSet.{u}) :
    (E.boundedPlugSideSolidDiffeomorph h hlin d hs hI heq hc hn hρ hρ1 havρ t x).val =
      E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t
        (x.val.1.down, x.val.2) := by
  rfl

def boundedPlugSideDiffeomorph (t : Bool) :
    ((discPlanarBase.{u} 1).surface.Carrier × Circle) ≃ₘ⟮
      (Geometrization.GraphPresentation.SurfaceModel.model (discPlanarBase.{u} 1).surface.kind).prod (𝓡 1),
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.model⟯
        E.boundedPlugSideComponent h hlin d hs hI heq hc hn hρ hρ1 havρ t :=
  solidDiffeomorph.trans (E.boundedPlugSideSolidDiffeomorph h hlin d hs hI heq
    hc hn hρ hρ1 havρ t)

theorem boundedPlugSideDiffeomorph_apply (t : Bool)
    (x : (discPlanarBase.{u} 1).surface.Carrier × Circle) :
    (E.boundedPlugSideDiffeomorph h hlin d hs hI heq hc hn hρ hρ1 havρ t x).val =
      E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t
        (x.1.val.down, x.2) := by
  rfl

theorem boundedPlugSideDiffeomorph_retained_collar (t : Bool) (p : Torus) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hs3 : ρ * s < 1 / 3)
    (hsδ : ρ * s < (E.splitData h).δ) :
    (E.boundedPlugSideDiffeomorph h hlin d hs hI heq hc hn hρ hρ1 havρ t
      ((discPlanarBase.{u} 1).collar 0
        (p.1, halfSpacePoint (ρ * s) (mul_nonneg hρ.le hs0)), p.2)).val =
          (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapRetained.collar
            (E.fibrePlugSideExternalEquiv h hc hn t)
              (germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
                (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁ p,
                  halfSpacePoint s hs0) := by
  have hρs1 : ρ * s < 1 := lt_of_lt_of_le hs3 (by norm_num)
  rw [E.boundedPlugSideDiffeomorph_apply]
  change E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t
    ((discCollar.{u} 1 (p.1, halfSpacePoint (ρ * s) (mul_nonneg hρ.le hs0))).val.down, p.2) = _
  rw [discCollar_apply_val 1 hρs1, seamRadius_one]
  have hh := E.boundedPlugSideCappedMap_retained_collar h hlin d hs hI hc hn
    hρ hρ1 havρ t p hs0 hs1 hs3 hsδ
  change E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t
    ((3 + 3 * -(ρ * s) / 2) • (p.1 : ℂ), p.2) = _
  have hr : 3 + 3 * -(ρ * s) / 2 = 3 - 3 * (ρ * s) / 2 := by ring
  simpa only [hr] using hh

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSideSolidDiffeomorph_orientation_dichotomy (t : Bool) :
    let B := E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ
    let O := B.sphereCapCarrier.orientation.restrictOpen
      (E.boundedPlugSideComponent h hlin d hs hI heq hc hn hρ hρ1 havρ t)
    let f := E.boundedPlugSideSolidDiffeomorph h hlin d hs hI heq hc hn hρ hρ1 havρ t
    f.preservesOrientation (solidAtlas.orientation planeCircleOrientation) O ∨
      f.preservesOrientation (solidAtlas.orientation planeCircleOrientation).opposite O := by
  exact Diffeomorph.preservesOrientation_or_preservesOrientation_opposite_of_preconnected_source
    (E.boundedPlugSideSolidDiffeomorph h hlin d hs hI heq hc hn hρ hρ1 havρ t) _ _
def boundedPlugSolidReflection : solidSet.{u} ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ solidSet.{u} :=
  (solidDiffeomorph.symm.trans
    ((Diffeomorph.refl (𝓡∂ 2) discSet.{u} ∞).prodCongr circleInvDiffeo)).trans solidDiffeomorph

theorem boundedPlugSolidReflection_apply (x : solidSet.{u}) :
    (boundedPlugSolidReflection x).val = (x.val.1, x.val.2⁻¹) := rfl

theorem boundedPlugSolidReflection_collar (p : Torus × EuclideanHalfSpace 1) :
    boundedPlugSolidReflection.{u} (solidCollar 1 p) =
      solidCollar 1 ((p.1.1, p.1.2⁻¹), p.2) := rfl

private def boundedPlugProductOrientation :
    ManifoldOrientation ((𝓡∂ 2).prod (𝓡 1)) (discSet.{u} × Circle) 3 :=
  DifferentialGeometry.productOrientation (𝓡∂ 2) (𝓡 1) (by norm_num) (by norm_num)
    (discAtlas.orientation (uliftOrientation 𝓘(ℝ, ℂ) ℂ planeOrientation)) circleOrientation

set_option backward.isDefEq.respectTransparency false in
theorem boundedPlugSolidReflection_negative :
    boundedPlugSolidReflection.{u}.preservesOrientation
      (solidAtlas.orientation planeCircleOrientation)
        (solidAtlas.orientation planeCircleOrientation).opposite := by
  let P := boundedPlugProductOrientation.{u}
  let O := solidAtlas.{u}.orientation planeCircleOrientation
  let R := (Diffeomorph.refl (𝓡∂ 2) discSet.{u} ∞).prodCongr circleInvDiffeo
  have hR : R.preservesOrientation P P.opposite := by
    have hh := Diffeomorph.prodCongr_preservesOrientation (by norm_num : 1 ≤ 2) le_rfl
      (Diffeomorph.refl (𝓡∂ 2) discSet.{u} ∞) circleInvDiffeo
      (Diffeomorph.preservesOrientation_refl
        (discAtlas.orientation (uliftOrientation 𝓘(ℝ, ℂ) ℂ planeOrientation)))
      DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.circleInvDiffeo_preservesOrientation
    rw [← DifferentialGeometry.productOrientation_right_opposite] at hh
    exact hh
  have : ConnectedSpace discSet.{u} := discSurface.{u}.connected
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite_of_preconnected_source
      solidDiffeomorph.{u} P O with hS | hS
  · exact Diffeomorph.preservesOrientation_trans
      (Diffeomorph.preservesOrientation_trans (Diffeomorph.preservesOrientation_symm hS) hR)
        (Diffeomorph.preservesOrientation_opposite hS)
  · have hR' : R.preservesOrientation P.opposite P := by
      have hh := Diffeomorph.preservesOrientation_opposite hR
      simpa only [ManifoldOrientation.opposite_opposite] using hh
    have hS' : solidDiffeomorph.{u}.preservesOrientation P O.opposite := by
      have hh := Diffeomorph.preservesOrientation_opposite hS
      simpa only [ManifoldOrientation.opposite_opposite] using hh
    exact Diffeomorph.preservesOrientation_trans
      (Diffeomorph.preservesOrientation_trans (Diffeomorph.preservesOrientation_symm hS) hR') hS'

set_option backward.isDefEq.respectTransparency false in
theorem exists_boundedPlugSidePositiveDiffeomorph (t : Bool) :
    ∃ (ε : Bool) (f : solidSet.{u} ≃ₘ⟮𝓡∂ 3,
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.model⟯
        E.boundedPlugSideComponent h hlin d hs hI heq hc hn hρ hρ1 havρ t),
      f.preservesOrientation (solidAtlas.orientation planeCircleOrientation)
        ((E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapCarrier.orientation.restrictOpen
          (E.boundedPlugSideComponent h hlin d hs hI heq hc hn hρ hρ1 havρ t)) ∧
      (∀ x : solidSet.{u}, (f x).val =
        E.boundedPlugSideCanonicalMap h hlin d hs hI hρ hρ1 havρ t
          (x.val.1.down, if ε then x.val.2⁻¹ else x.val.2)) ∧
      ∀ p : Torus, ∀ s : ℝ, ∀ hs0 : 0 ≤ s, s < 1 → ρ * s < 1 / 3 →
        ρ * s < (E.splitData h).δ →
        (f (solidCollar 1 (p, halfSpacePoint (ρ * s) (mul_nonneg hρ.le hs0)))).val =
          (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapRetained.collar
            (E.fibrePlugSideExternalEquiv h hc hn t)
              (germHol ((E.boundedSplitCharts h hlin).e₀ * (E.boundedSplitCharts h hlin).d)
                (E.boundedSplitCharts h hlin).e₁ (E.boundedSplitCharts h hlin).he₁
                  (p.1, if ε then p.2⁻¹ else p.2), halfSpacePoint s hs0) := by
  let f := E.boundedPlugSideSolidDiffeomorph h hlin d hs hI heq hc hn hρ hρ1 havρ t
  rcases E.boundedPlugSideSolidDiffeomorph_orientation_dichotomy h hlin d hs hI heq
    hc hn hρ hρ1 havρ t with hf | hf
  · refine ⟨false, f, hf, fun x => rfl, ?_⟩
    intro p s hs0 hs1 hs3 hsδ
    exact E.boundedPlugSideDiffeomorph_retained_collar h hlin d hs hI heq hc hn
      hρ hρ1 havρ t p hs0 hs1 hs3 hsδ
  · refine ⟨true, boundedPlugSolidReflection.trans f,
      Diffeomorph.preservesOrientation_trans boundedPlugSolidReflection_negative hf,
      fun x => rfl, ?_⟩
    intro p s hs0 hs1 hs3 hsδ
    change (f (boundedPlugSolidReflection
      (solidCollar 1 (p, halfSpacePoint (ρ * s) (mul_nonneg hρ.le hs0))))).val = _
    rw [boundedPlugSolidReflection_collar]
    exact E.boundedPlugSideDiffeomorph_retained_collar h hlin d hs hI heq hc hn
      hρ hρ1 havρ t (p.1, p.2⁻¹) hs0 hs1 hs3 hsδ

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end
