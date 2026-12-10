module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.QuotientTransport
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SphereCapProfileSmooth
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.UnitLaw

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Function
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.ConnectedSum

lemma capPoint_boundary (P : SphereUnitFilling.S3) (w : Metric.sphere (0 : SphereUnitFilling.E3) 1) :
    (SphereUnitFilling.capPoint P ((SphereUnitFilling.sphereBallChart P).boundaryMap w) : SphereUnitFilling.E3) = (2 : ℝ) • (w : SphereUnitFilling.E3) := by
  have hw1 : ‖(w : SphereUnitFilling.E3)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using w.2
  have hbm : ((SphereUnitFilling.sphereBallChart P).boundaryMap w : SphereUnitFilling.S3)
      = (stereographic' 3 P).symm (-((2 : ℝ) • (w : SphereUnitFilling.E3))) := by
    change (SphereUnitFilling.sphereChartPartial P).toPartialEquiv.toFun (w : SphereUnitFilling.E3) = _
    rw [SphereUnitFilling.sphereChartPartial_apply]
  have hxne : -((2 : ℝ) • (w : SphereUnitFilling.E3)) ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hw1, mul_one, norm_zero] at hnorm
    norm_num at hnorm
  have hanti := DifferentialGeometry.Topology.Manifold.stereographicInverse_antipodal
    (n := 3) (north := P) (x := -((2 : ℝ) • (w : SphereUnitFilling.E3))) hxne
  rw [SphereUnitFilling.capPoint_apply, hbm, ← hanti]
  rw [(stereographic' 3 P).right_inv (SphereUnitFilling.mem_target_stereographic P _)]
  have hxnorm : ‖-((2 : ℝ) • (w : SphereUnitFilling.E3))‖ = 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hw1, mul_one]
  rw [hxnorm]
  norm_num

lemma capPoint_radial (P : SphereUnitFilling.S3) (w : Metric.sphere (0 : SphereUnitFilling.E3) 1) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hr : ρ ∈ Set.Icc 1 2) :
    (SphereUnitFilling.capPoint P ((SphereUnitFilling.sphereBallChart P).radialMap w ρ hr) : SphereUnitFilling.E3) = (2 / ρ) • (w : SphereUnitFilling.E3) := by
  have hw1 : ‖(w : SphereUnitFilling.E3)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using w.2
  have hρpos : (0 : ℝ) < ρ := by linarith
  have hbm : ((SphereUnitFilling.sphereBallChart P).radialMap w ρ hr : SphereUnitFilling.S3)
      = (stereographic' 3 P).symm (-((2 : ℝ) • (ρ • (w : SphereUnitFilling.E3)))) := by
    change (SphereUnitFilling.sphereChartPartial P).toPartialEquiv.toFun (ρ • (w : SphereUnitFilling.E3)) = _
    rw [SphereUnitFilling.sphereChartPartial_apply]
  have hxne : -((2 : ℝ) • (ρ • (w : SphereUnitFilling.E3))) ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    simp only [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρpos, hw1, mul_one,
      norm_zero] at hnorm
    linarith
  have hanti := DifferentialGeometry.Topology.Manifold.stereographicInverse_antipodal
    (n := 3) (north := P) (x := -((2 : ℝ) • (ρ • (w : SphereUnitFilling.E3)))) hxne
  rw [SphereUnitFilling.capPoint_apply, hbm, ← hanti]
  rw [(stereographic' 3 P).right_inv (SphereUnitFilling.mem_target_stereographic P _)]
  have hxnorm : ‖-((2 : ℝ) • (ρ • (w : SphereUnitFilling.E3)))‖ = 2 * ρ := by
    simp only [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρpos, hw1, mul_one]
  rw [hxnorm]
  have hcoef : (-4 / (2 * ρ) ^ 2) • (-((2 : ℝ) • (ρ • (w : SphereUnitFilling.E3)))) = (2 / ρ) • (w : SphereUnitFilling.E3) := by
    rw [smul_neg, ← neg_smul, smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  rw [hcoef]

theorem capRadialMap_capPoint_boundary (P : SphereUnitFilling.S3) (z : Metric.sphere (0 : SphereUnitFilling.E3) 1) :
    capRadialMap (SphereUnitFilling.capPoint P ((SphereUnitFilling.sphereBallChart P).boundaryMap (SphereUnitFilling.sphereAnti z))) = (z : SphereUnitFilling.E3) := by
  rw [capPoint_boundary]
  have hneg : (SphereUnitFilling.sphereAnti z : SphereUnitFilling.E3) = -(z : SphereUnitFilling.E3) := by
    rw [SphereUnitFilling.sphereAnti_eq_neg]
    rfl
  rw [hneg]
  have hz : ‖(-(z : SphereUnitFilling.E3))‖ = 1 := by
    rw [norm_neg]
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2
  rw [capRadialMap_two_smul hz, neg_neg]

theorem capRadialMap_capPoint_radialRightClamp (P : SphereUnitFilling.S3) (z : Metric.sphere (0 : SphereUnitFilling.E3) 1)
    (p : ConnectedSumQuotient.CollarDomain) (hp : (p.2 : ℝ) < 0) :
    capRadialMap (SphereUnitFilling.capPoint P
        (ConnectedSumQuotient.radialRightClamp (SphereUnitFilling.sphereBallChart P) (SphereUnitFilling.sphereAnti z) p)) =
      (1 + (p.2 : ℝ)) • (z : SphereUnitFilling.E3) := by
  have ht1 : (p.2 : ℝ) < 1 / 2 := p.2.2.2
  have ht2 : -(1 / 2 : ℝ) < (p.2 : ℝ) := p.2.2.1
  have h1 : (1 : ℝ) ≤ 1 - (p.2 : ℝ) := by linarith
  have h2 : 1 - (p.2 : ℝ) ≤ 3 / 2 := by linarith
  have hr : 1 - (p.2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨h1, by linarith⟩
  rw [ConnectedSumQuotient.radialRightClamp_of_neg (SphereUnitFilling.sphereBallChart P) (SphereUnitFilling.sphereAnti z) p hp]
  rw [capPoint_radial P (SphereUnitFilling.sphereAnti z) h1 hr]
  have hz : ‖((SphereUnitFilling.sphereAnti z : Metric.sphere (0 : SphereUnitFilling.E3) 1) : SphereUnitFilling.E3)‖ = 1 := by
    have hneg : (SphereUnitFilling.sphereAnti z : SphereUnitFilling.E3) = -(z : SphereUnitFilling.E3) := by
      rw [SphereUnitFilling.sphereAnti_eq_neg]
      rfl
    rw [hneg, norm_neg]
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2
  rw [capRadialMap_two_div_smul_of_le hz h1 h2]
  have hneg : (SphereUnitFilling.sphereAnti z : SphereUnitFilling.E3) = -(z : SphereUnitFilling.E3) := by
    rw [SphereUnitFilling.sphereAnti_eq_neg]
    rfl
  rw [hneg]
  module

lemma capPoint_surjective (P : SphereUnitFilling.S3) : Function.Surjective (SphereUnitFilling.capPoint P) := by
  rintro ⟨v, hv⟩
  have hv' : ‖v‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  have hmem : (-((stereographic' 3 P).symm v) : SphereUnitFilling.S3) ∉
      (SphereUnitFilling.sphereBallChart P).chart '' Metric.ball (0 : SphereUnitFilling.E3) 1 := by
    refine (SphereUnitFilling.not_mem_chart_ball_iff P _).mpr ?_
    have hcoe : ((-((stereographic' 3 P).symm v) : SphereUnitFilling.S3) : SphereUnitFilling.E4) =
        -(((stereographic' 3 P).symm v : SphereUnitFilling.S3) : SphereUnitFilling.E4) := by simp
    rw [hcoe, inner_neg_left, SphereUnitFilling.inner_stereographic_symm_apply]
    have hden : (0 : ℝ) < ‖v‖ ^ 2 + 4 := by nlinarith [sq_nonneg ‖v‖]
    have hnum : ‖v‖ ^ 2 - 4 ≤ 0 := by nlinarith [norm_nonneg v]
    have hq := div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
    linarith
  refine ⟨⟨-((stereographic' 3 P).symm v), hmem⟩, Subtype.ext ?_⟩
  rw [SphereUnitFilling.capPoint_apply]
  have harg : (-(↑(⟨-((stereographic' 3 P).symm v), hmem⟩ :
      (SphereUnitFilling.sphereBallChart P).Punctured) : SphereUnitFilling.S3) : SphereUnitFilling.S3) = (stereographic' 3 P).symm v := by simp
  rw [harg]
  exact (stereographic' 3 P).right_inv (SphereUnitFilling.mem_target_stereographic P v)

lemma neg_mem_compl_of_mem_punctured (P : SphereUnitFilling.S3) (x : (SphereUnitFilling.sphereBallChart P).Punctured) :
    (-(x : SphereUnitFilling.S3) : SphereUnitFilling.S3) ∈ ({P}ᶜ : Set SphereUnitFilling.S3) := by
  intro hx
  have hcap : 0 ≤ ⟪((x : SphereUnitFilling.S3) : SphereUnitFilling.E4), (P : SphereUnitFilling.E4)⟫_ℝ :=
    (SphereUnitFilling.not_mem_chart_ball_iff P (x : SphereUnitFilling.S3)).mp x.2
  have hneg : ⟪((-((x : SphereUnitFilling.S3)) : SphereUnitFilling.S3) : SphereUnitFilling.E4), (P : SphereUnitFilling.E4)⟫_ℝ ≤ 0 := by
    have hcoe : ((-((x : SphereUnitFilling.S3)) : SphereUnitFilling.S3) : SphereUnitFilling.E4) = -((x : SphereUnitFilling.S3) : SphereUnitFilling.E4) := by simp
    rw [hcoe, inner_neg_left]
    linarith
  rw [hx, inner_self_eq_norm_sq_to_K, SphereUnitFilling.norm_coe_sphere P] at hneg
  norm_num at hneg

section Fill

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]

def capFillMap (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M) :
    (SphereUnitFilling.sphereBallChart P).Punctured → {x : M // x ∈ c.chart '' Metric.closedBall (0 : SphereUnitFilling.E3) 1} :=
  fun x => ⟨c.chart (capRadialMap (SphereUnitFilling.capPoint P x)),
    ⟨capRadialMap (SphereUnitFilling.capPoint P x), by
      rw [← capRadialMap_image_closedBall]
      exact ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using (SphereUnitFilling.capPoint P x).2,
        rfl⟩, rfl⟩⟩

omit [T2Space M] in
@[simp]
lemma capFillMap_val (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M)
    (x : (SphereUnitFilling.sphereBallChart P).Punctured) :
    (capFillMap P c x : M) = c.chart (capRadialMap (SphereUnitFilling.capPoint P x)) := rfl

omit [T2Space M] in
lemma capFillMap_mem (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M)
    (x : (SphereUnitFilling.sphereBallChart P).Punctured) :
    capRadialMap (SphereUnitFilling.capPoint P x) ∈ c.chart.source :=
  c.closedBall_one_subset_source (by
    rw [← capRadialMap_image_closedBall]
    exact ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using (SphereUnitFilling.capPoint P x).2,
      rfl⟩)

omit [T2Space M] in
lemma continuous_capFillMap (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M) :
    Continuous (capFillMap P c) := by
  refine Continuous.subtype_mk ?_ _
  have hcont : Continuous fun x : (SphereUnitFilling.sphereBallChart P).Punctured => capRadialMap (SphereUnitFilling.capPoint P x) :=
    contDiff_capRadialMap.continuous.comp
      (continuous_subtype_val.comp (SphereUnitFilling.continuous_capPoint P))
  exact c.chart.contMDiffOn_toFun.continuousOn.comp_continuous hcont (capFillMap_mem P c)

omit [T2Space M] in
lemma capFillMap_injective (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M) :
    Function.Injective (capFillMap P c) := by
  intro x y hxy
  have h1 : capRadialMap (SphereUnitFilling.capPoint P x) = capRadialMap (SphereUnitFilling.capPoint P y) :=
    c.chart.toPartialEquiv.injOn (capFillMap_mem P c x) (capFillMap_mem P c y)
      (congrArg Subtype.val hxy)
  have h2 := capRadialMap_injOn (SphereUnitFilling.capPoint P x).2 (SphereUnitFilling.capPoint P y).2 h1
  have h3 : (stereographic' 3 P) (-(x : SphereUnitFilling.S3)) = (stereographic' 3 P) (-(y : SphereUnitFilling.S3)) := by
    rw [SphereUnitFilling.capPoint_apply, SphereUnitFilling.capPoint_apply] at h2
    exact h2
  have h4 : (-(x : SphereUnitFilling.S3) : SphereUnitFilling.S3) = -(y : SphereUnitFilling.S3) := by
    rw [← (stereographic' 3 P).left_inv
        (SphereUnitFilling.mem_source_stereographic P (neg_mem_compl_of_mem_punctured P x)),
      ← (stereographic' 3 P).left_inv
        (SphereUnitFilling.mem_source_stereographic P (neg_mem_compl_of_mem_punctured P y)), h3]
  exact Subtype.ext (neg_injective h4)

omit [T2Space M] in
lemma capFillMap_surjective (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M) :
    Function.Surjective (capFillMap P c) := by
  rintro ⟨y, w, hw, rfl⟩
  have hw1 : ‖w‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hwmem : w ∈ Metric.closedBall (0 : SphereUnitFilling.E3) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw1
  obtain ⟨v, hv, hvw⟩ := capRadialMap_surjOn hwmem
  obtain ⟨x, hx⟩ := capPoint_surjective P
    ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  exact ⟨x, Subtype.ext (by rw [capFillMap_val, hx, hvw])⟩

noncomputable def capFill (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M) :
    (SphereUnitFilling.sphereBallChart P).Punctured ≃ₜ {x : M // x ∈ c.chart '' Metric.closedBall (0 : SphereUnitFilling.E3) 1} :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (capFillMap P c)
      ⟨capFillMap_injective P c, capFillMap_surjective P c⟩)
    (continuous_capFillMap P c)

@[simp]
lemma capFill_apply (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M)
    (x : (SphereUnitFilling.sphereBallChart P).Punctured) :
    capFill P c x = capFillMap P c x := rfl

theorem capFill_boundary (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M)
    (z : Metric.sphere (0 : SphereUnitFilling.E3) 1) :
    capFill P c ((SphereUnitFilling.sphereBallChart P).boundaryMap (SphereUnitFilling.sphereAnti z)) =
      ⟨c.chart z, ⟨z, Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp z.2)), rfl⟩⟩ := by
  refine Subtype.ext ?_
  rw [capFill_apply, capFillMap_val, capRadialMap_capPoint_boundary]

theorem capFill_radialRightClamp (P : SphereUnitFilling.S3) (c : BallChart 3 (𝓡 3) M)
    (z : Metric.sphere (0 : SphereUnitFilling.E3) 1) (p : ConnectedSumQuotient.CollarDomain)
    (hp : (p.2 : ℝ) < 0) :
    capFill P c (ConnectedSumQuotient.radialRightClamp (SphereUnitFilling.sphereBallChart P) (SphereUnitFilling.sphereAnti z) p) =
      ⟨c.chart ((1 + (p.2 : ℝ)) • (z : SphereUnitFilling.E3)),
        ⟨(1 + (p.2 : ℝ)) • (z : SphereUnitFilling.E3), by
          rw [Metric.mem_closedBall, dist_zero_right,
            BallChart.norm_radial z (by linarith [p.2.2.1])]
          linarith [p.2.2.2], rfl⟩⟩ := by
  refine Subtype.ext ?_
  rw [capFill_apply, capFillMap_val, capRadialMap_capPoint_radialRightClamp P z p hp]

end Fill
end DifferentialGeometry.Topology.ThreeManifold.ConnectedSum

namespace DifferentialGeometry.Topology.ThreeManifold.ConnectedSum



universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3}

noncomputable def uliftSphereHomeomorph :
    ULift.{u} SphereUnitFilling.S3 ≃ₜ SphereUnitFilling.S3 where
  toFun x := ULift.down x
  invFun x := ULift.up x
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

@[simp]
theorem uliftSphereHomeomorph_apply (x : ULift.{u} SphereUnitFilling.S3) :
    uliftSphereHomeomorph x = ULift.down x := rfl

theorem puncturedImage_ulift (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u) :
    uliftSphereHomeomorph '' (d.toBallChart.chart '' Metric.ball (0 : csE3) 1)
      = (SphereUnitFilling.sphereBallChart P).chart '' Metric.ball (0 : csE3) 1 := by
  ext y
  constructor
  · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (hd v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ULift.up ((SphereUnitFilling.sphereBallChart P).chart v),
      ⟨v, hv, ((congrArg ULift.up (hd v).symm).trans (ULift.up_down _)).symm⟩, rfl⟩

theorem puncturedHomeomorph_apply_val (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (q : d.toBallChart.Punctured) :
    ((BallChart.puncturedHomeomorphOfImage d.toBallChart
        (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
        (puncturedImage_ulift P d hd) q
      : (SphereUnitFilling.sphereBallChart P).Punctured) : SphereUnitFilling.S3)
      = ULift.down q.1 := rfl

noncomputable def unitFillingOfSphereChart (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold) :
    UnitFilling c d boundaryAttachment where
  fill := (BallChart.puncturedHomeomorphOfImage d.toBallChart
      (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
      (puncturedImage_ulift P d hd)).trans (ConnectedSum.capFill P c.toBallChart)
  map_boundary := by
    intro z
    refine Subtype.ext ?_
    rw [Homeomorph.trans_apply]
    have hbd : (BallChart.puncturedHomeomorphOfImage d.toBallChart
          (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
          (puncturedImage_ulift P d hd))
          (d.toBallChart.boundaryMap (boundaryAttachment.1 z))
        = (SphereUnitFilling.sphereBallChart P).boundaryMap
          (SphereUnitFilling.sphereAnti z) := by
      refine Subtype.ext ?_
      rw [puncturedHomeomorph_apply_val P d hd]
      rw [BallChart.boundaryMap_val]
      exact hd (SphereUnitFilling.sphereAnti z)
    rw [hbd]
    exact congrArg Subtype.val
      (ConnectedSum.capFill_boundary P c.toBallChart z)

@[simp]
theorem unitFillingOfSphereChart_fill (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold)
    (q : d.toBallChart.Punctured) :
    @DFunLike.coe
      (@BallChart.Punctured (EuclideanSpace ℝ (Fin 3)) _ _
        (EuclideanSpace ℝ (Fin 3)) _ 3 (𝓡 3) (ULift.{u} SphereUnitFilling.S3)
        standardThreeSphereLift.{u}.topology standardThreeSphereLift.{u}.charts
        d.toBallChart ≃ₜ
        {x : M.Carrier // x ∈ BallImage c}) _ _ _
      (unitFillingOfSphereChart P d hd c).fill q
      = (ConnectedSum.capFill P c.toBallChart)
        ((BallChart.puncturedHomeomorphOfImage d.toBallChart
          (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
          (puncturedImage_ulift P d hd)) q) := rfl

theorem ballComplementCollar_unitFillingOfSphereChart (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold) :
    BallComplementCollar (unitFillingOfSphereChart P d hd c) := by
  intro p hp
  have hbd : (BallChart.puncturedHomeomorphOfImage d.toBallChart
        (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
        (puncturedImage_ulift P d hd))
        (ConnectedSumQuotient.radialRightClamp d.toBallChart
          (boundaryAttachment.1 p.1) p)
      = ConnectedSumQuotient.radialRightClamp
          (SphereUnitFilling.sphereBallChart P) (SphereUnitFilling.sphereAnti p.1) p := by
    refine Subtype.ext ?_
    rw [puncturedHomeomorph_apply_val P d hd]
    rw [ConnectedSumQuotient.radialRightClamp_of_neg d.toBallChart
      (boundaryAttachment.1 p.1) p hp]
    rw [ConnectedSumQuotient.radialRightClamp_of_neg
      (SphereUnitFilling.sphereBallChart P) (SphereUnitFilling.sphereAnti p.1) p hp]
    refine (congrArg ULift.down (BallChart.radialMap_val (c := d.toBallChart)
      (boundaryAttachment.1 p.1) (1 - (p.2 : ℝ)) _)).trans ?_
    exact hd _
  have hfill := congrArg Subtype.val
    (unitFillingOfSphereChart_fill P d hd c
      (ConnectedSumQuotient.radialRightClamp d.toBallChart (boundaryAttachment.1 p.1) p))
  rw [hbd] at hfill
  exact hfill.trans (congrArg Subtype.val
    (ConnectedSum.capFill_radialRightClamp P c.toBallChart p.1 p hp))



end DifferentialGeometry.Topology.ThreeManifold.ConnectedSum
