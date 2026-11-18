module

public import DifferentialGeometry.Geometry.Collapse.SphereLoopModel.SphereLoopKleinerLott
public import DifferentialGeometry.Analysis.Calculus.SqrtLipschitz
public import DifferentialGeometry.Geometry.Collapse.MetricRank.NotSmallFactor
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction
public import DifferentialGeometry.Geometry.Metric.Approximation.SmallFactorExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Geometry.Collapse.SphereLoopModel.SphereLoopCentres
public import DifferentialGeometry.Geometry.Collapse.MetricRank.ThinOnlyRank
public import DifferentialGeometry.Geometry.Metric.Approximation.Cylinder

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff
open scoped EuclideanSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

section

attribute [local instance] sphereMetricSpace

private abbrev cylinderMetric (ℓ : LoopLen) : MetricSpace (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) := by
  letI : MetricSpace S2 := sphereMetricSpace
  exact inferInstance

private def loopCylinderEquiv (ℓ : LoopLen) :
    DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1 ≃ LoopC ℓ where
  toFun y := ⟨(y.fst, AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero y.snd)⟩
  invFun x := WithLp.toLp 2 (x.point.1,
    (AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero).symm x.point.2)
  left_inv x := by
    change WithLp.toLp 2 (x.fst,
      (AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero).symm
        ((AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero) x.snd)) = x
    rw [AddEquiv.symm_apply_apply]
    exact WithLp.toLp_ofLp (p := 2) x
  right_inv x := by
    cases x with
    | mk point =>
      change (⟨(point.1,
        (AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero)
          ((AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero).symm point.2))⟩ : LoopC ℓ) = ⟨point⟩
      rw [AddEquiv.apply_symm_apply]

private theorem loopCylinderEquiv_fst (ℓ : LoopLen) (x : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) :
    (loopCylinderEquiv ℓ x).point.1 = x.fst := rfl

private theorem loopCylinderEquiv_snd (ℓ : LoopLen) (x : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) :
    (loopCylinderEquiv ℓ x).point.2 =
      AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero x.snd := rfl

private theorem loopDiffeo_symm_loopCylinderEquiv_snd (ℓ : LoopLen)
    (x : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) (t : ℝ) (ht : ((t : ℝ) : AddCircle ℓ.1) = x.snd) :
    (((loopDiffeo ℓ).symm (loopCylinderEquiv ℓ x)).2 : AddCircle (1 : ℝ)) =
      ((t - ℓ.1 ^ 2 : ℝ) / ℓ.1 : ℝ) := by
  change ((AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero x.snd -
    ((ℓ.1 : ℝ) : AddCircle (1 : ℝ))) : AddCircle (1 : ℝ)) =
    ((t - ℓ.1 ^ 2 : ℝ) / ℓ.1 : ℝ)
  rw [← ht]
  rw [AddCircle.equivAddCircle_apply_mk]
  rw [show (t - ℓ.1 ^ 2) / ℓ.1 = t * (ℓ.1⁻¹ * 1) - ℓ.1 by field_simp]
  rw [← AddCircle.coe_sub]

private theorem loopDiffeo_symm_loopCylinderEquiv_eq (ℓ : LoopLen)
    (x : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) (t : ℝ)
    (ht : ((t : ℝ) : AddCircle ℓ.1) = x.snd) :
    (loopDiffeo ℓ).symm (loopCylinderEquiv ℓ x) =
      loopCoverS ℓ.1 0 (x.fst, t - ℓ.1 ^ 2) := by
  apply Prod.ext
  · rfl
  · simpa only [loopCoverS, circleCoverS, Prod.map, id, add_zero] using
      loopDiffeo_symm_loopCylinderEquiv_snd ℓ x t ht

private theorem loopCylinder_dist (ℓ : LoopLen)
    (x y : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) :
    @dist (LoopC ℓ) (loop ℓ).toDist (loopCylinderEquiv ℓ x) (loopCylinderEquiv ℓ y) =
      @dist (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) (cylinderMetric ℓ).toDist x y := by
  let t : ℝ := (AddCircle.equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) x.snd).val
  let s : ℝ := (AddCircle.equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) y.snd).val
  have htx : ((t : ℝ) : AddCircle ℓ.1) = x.snd := by
    simpa only [t] using AddCircle.coe_equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) (y := x.snd)
  have hty : ((s : ℝ) : AddCircle ℓ.1) = y.snd := by
    simpa only [s] using AddCircle.coe_equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) (y := y.snd)
  have hx : x = WithLp.toLp 2 (x.fst, (t : AddCircle ℓ.1)) := by
    apply (WithLp.equiv 2 _).injective
    simp only [WithLp.equiv_apply]
    exact Prod.ext rfl htx.symm
  have hy : y = WithLp.toLp 2 (y.fst, (s : AddCircle ℓ.1)) := by
    apply (WithLp.equiv 2 _).injective
    simp only [WithLp.equiv_apply]
    exact Prod.ext rfl hty.symm
  have hL : @dist (LoopC ℓ) (loop ℓ).toDist (loopCylinderEquiv ℓ x) (loopCylinderEquiv ℓ y) =
      ⨅ n : ℤ, Real.sqrt (sphereDist x.fst y.fst ^ 2 +
        ((t - ℓ.1 ^ 2) - (s - ℓ.1 ^ 2) - n * ℓ.1) ^ 2) := by
    rw [dist3_loopDist, loopDiffeo_symm_loopCylinderEquiv_eq ℓ x t htx,
      loopDiffeo_symm_loopCylinderEquiv_eq ℓ y s hty, loopDist_eq_iInf_round ℓ.1 0 ℓ.2]
  have hR : @dist (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) (cylinderMetric ℓ).toDist x y =
      ⨅ n : ℤ, Real.sqrt (sphereDist x.fst y.fst ^ 2 +
        (t - s - n * ℓ.1) ^ 2) := by
    rw [hx, hy]
    simpa only [sphereMetricSpace_dist_eq_sphereDist, WithLp.toLp_fst] using
      (dist_prod_circle_eq_iInf (Z := S2) ℓ.2 x.fst y.fst t s)
  rw [hL, hR]
  congr 1
  funext n
  congr 2
  ring

private theorem loopCylinder_dist_rescaled (ℓ : LoopLen) (R : ℝ) (hR : 0 < R)
    (x y : LoopC ℓ) :
    @dist (LoopC ℓ) ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x y =
      @dist (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1)
        ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toDist
        ((loopCylinderEquiv ℓ).symm x) ((loopCylinderEquiv ℓ).symm y) := by
  rw [MetricSpace.rescale_dist, MetricSpace.rescale_dist]
  have h := loopCylinder_dist ℓ ((loopCylinderEquiv ℓ).symm x) ((loopCylinderEquiv ℓ).symm y)
  simpa only [Equiv.apply_symm_apply] using congrArg (fun z => R⁻¹ * z) h

private def loopKLAOfCylinder {Y : Type*} [MetricSpace Y]
    (ℓ : LoopLen) (R : ℝ) (hR : 0 < R)
    {pCyl : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1} {q : Y} {δ : ℝ}
    (f : @KleinerLottApprox (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) Y
      ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _ pCyl q δ) :
    @KleinerLottApprox (LoopC ℓ) Y
      ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _
      (loopCylinderEquiv ℓ pCyl) q δ := by
  let e := loopCylinderEquiv ℓ
  letI : MetricSpace (LoopC ℓ) := (loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)
  letI : MetricSpace (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) :=
    (cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)
  letI : PseudoMetricSpace (LoopC ℓ) := ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace
  letI : PseudoMetricSpace (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) :=
    ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace
  have hball (x : LoopC ℓ) :
      e.symm x ∈ Metric.ball pCyl δ⁻¹ ↔ x ∈ Metric.ball (e pCyl) δ⁻¹ := by
    rw [Metric.mem_ball, Metric.mem_ball]
    have hd := loopCylinder_dist_rescaled ℓ R hR x (e pCyl)
    rw [e.symm_apply_apply] at hd
    rw [← hd]
  refine {
    error_pos := f.error_pos
    error_lt_one := f.error_lt_one
    toFun := fun x => f.toFun (e.symm x)
    basepoint := ?_
    distortion := ?_
    coverage := ?_ }
  · change f.toFun (e.symm (e pCyl)) = q
    rw [e.symm_apply_apply, f.basepoint]
  · intro x hx x' hx'
    have hx1 : e.symm x ∈ Metric.ball pCyl δ⁻¹ := (hball x).mpr hx
    have hx2 : e.symm x' ∈ Metric.ball pCyl δ⁻¹ := (hball x').mpr hx'
    have hd := loopCylinder_dist_rescaled ℓ R hR x x'
    have hf := f.distortion (e.symm x) hx1 (e.symm x') hx2
    rwa [← hd] at hf
  · intro y hy
    have himg : (fun x => f.toFun (e.symm x)) '' Metric.ball (e pCyl) δ⁻¹ =
        f.toFun '' Metric.ball pCyl δ⁻¹ := by
      rw [← Set.image_image]
      apply congrArg (fun s => f.toFun '' s)
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hball x).mpr hx
      · intro hz
        have hz' : e z ∈ Metric.ball (e pCyl) δ⁻¹ := by
          rw [Metric.mem_ball] at hz ⊢
          have hd := loopCylinder_dist_rescaled ℓ R hR (e z) (e pCyl)
          rw [e.symm_apply_apply, e.symm_apply_apply] at hd
          exact hd.trans_lt hz
        exact ⟨e z, hz', by simp only [e, Equiv.symm_apply_apply]⟩
    rw [himg]
    exact f.coverage y hy

private theorem loopKLA_of_cylinder {Y : Type*} [MetricSpace Y]
    (ℓ : LoopLen) (R : ℝ) (hR : 0 < R)
    {pCyl : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1} {q : Y} {δ : ℝ}
    (f : @KleinerLottApprox (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) Y
      ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _ pCyl q δ) :
    Nonempty (@KleinerLottApprox (LoopC ℓ) Y
      ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _
      (loopCylinderEquiv ℓ pCyl) q δ) :=
  ⟨loopKLAOfCylinder (ℓ := ℓ) (R := R) (hR := hR) (pCyl := pCyl) (q := q) (δ := δ) f⟩

end

section Rank

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}

theorem loopRank_eq_one (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1)
    (hβ1' : β 1 < 1) (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20)
    (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) (p : LoopC ℓ) :
    scaledSplittingRank.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β p = 1 := by
  have hδ : 0 < β 1 / 2 := half_pos hβ1
  have hδ1 : β 1 / 2 < 1 := by linarith
  have hℓ' : 4 * R / (β 1 / 2) ≤ ℓ.1 := by
    have : 4 * R / (β 1 / 2) = 8 * R / β 1 := by field_simp; ring
    linarith
  obtain ⟨Z, mZ, z, hZ, ⟨f⟩⟩ := exists_kleinerLottApprox_loop_with_bounded_fibre ℓ hR hδ hδ1 hℓ' hD0 p
  exact scaledSplittingRank_eq_one_of_thin_line_only (hρ := fun _ => hR) (m := loop ℓ)
    f hZ hthin (by linarith) hβ1' hβ2 hβ3

theorem loopStratum_one_eq_univ (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0)
    (hβ1 : 0 < β 1) (hβ1' : β 1 < 1) (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20)
    (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) :
    scaledSplittingStratum.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β 1 = univ :=
  eq_univ_of_forall fun p => loopRank_eq_one ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ p

theorem loopStratum_ne_one_empty (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0)
    (hβ1 : 0 < β 1) (hβ1' : β 1 < 1) (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20)
    (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) {k : Fin 4} (hk : k ≠ 1) :
    scaledSplittingStratum.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β k = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => hk (Fin.ext ?_)
  change scaledSplittingRank.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β p = k.val at hp
  rw [loopRank_eq_one ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ p] at hp
  exact hp.symm

theorem loopNotEdge (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1)
    (hβ1' : β 1 < 1) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1)
    {Δ b s : ℝ} (hΔ : 1 ≤ Δ) (hbs : b + s ≤ 1 / 100) (p : LoopC ℓ) :
    ¬ @isEdgePoint.{0, 0} (LoopC ℓ) ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) p Δ b
      s := by
  have hδ : 0 < β 1 / 2 := half_pos hβ1
  have hδ1 : β 1 / 2 < 1 := by linarith
  have hℓ' : 4 * R / (β 1 / 2) ≤ ℓ.1 := by
    have : 4 * R / (β 1 / 2) = 8 * R / β 1 := by field_simp; ring
    linarith
  exact @not_isEdgePoint_of_thin_line.{0, 0, 0} (LoopC ℓ)
    ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) p Δ b s (β 1 / 2) (D0 / R) hΔ hbs hthin
    (exists_kleinerLottApprox_loop_with_bounded_fibre ℓ hR hδ hδ1 hℓ' hD0 p)

theorem loopSlimFactor (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1)
    (hβ1' : β 1 < 1) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) {Δ : ℝ}
    (hΔ : 1 ≤ Δ) (p : LoopC ℓ) :
    ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ Metric.diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox (LoopC ℓ) (WithLp 2 (ℝ × Z))
        ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _ p (WithLp.toLp 2 ((0 : ℝ), z))
        (β 1)) := by
  have hℓ' : 4 * R / β 1 ≤ ℓ.1 := by
    have : 4 * R / β 1 ≤ 8 * R / β 1 := by
      apply div_le_div_of_nonneg_right _ hβ1.le
      linarith
    linarith
  let mS : MetricSpace S2 := sphereMetricSpace
  let mCyl : MetricSpace (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) := by
    letI := mS
    exact inferInstance
  let mCylR : MetricSpace (DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1) :=
    mCyl.rescale R⁻¹ (inv_pos.mpr hR)
  let mLoopR : MetricSpace (LoopC ℓ) := (loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)
  let mZ : MetricSpace S2 := mS.rescale R⁻¹ (inv_pos.mpr hR)
  let mTarget : MetricSpace (WithLp 2 (ℝ × S2)) := by
    letI := mZ
    exact inferInstance
  let pCyl : DifferentialGeometry.MetricGeometry.Cylinder S2 ℓ.1 :=
    (loopCylinderEquiv ℓ).symm p
  have hpCyl : loopCylinderEquiv ℓ pCyl = p := by
    simp only [pCyl, Equiv.apply_symm_apply]
  have hfst : pCyl.fst = p.point.1 := rfl
  obtain ⟨f⟩ := cylinder_kleinerLottApprox (Z := S2) (mZ := mS) (l := ℓ.1)
    (R := R) (δ := β 1) hR hβ1 hβ1' hℓ' pCyl
  have hf' : Nonempty (@KleinerLottApprox (LoopC ℓ) (WithLp 2 (ℝ × S2)) mLoopR mTarget
      p (WithLp.toLp 2 ((0 : ℝ), pCyl.fst)) (β 1)) := by
    obtain ⟨f'⟩ := loopKLA_of_cylinder (ℓ := ℓ) (R := R) (hR := hR)
      (pCyl := pCyl) (q := WithLp.toLp 2 ((0 : ℝ), pCyl.fst)) (δ := β 1) f
    exact ⟨by simpa only [hpCyl] using f'⟩
  have hZ : ∀ a b : S2, @dist S2 mZ.toDist a b ≤ D0 / R := by
    intro a b
    rw [MetricSpace.rescale_dist, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hD0 a b) (inv_nonneg.mpr hR.le)
  refine ⟨S2, mZ, p.point.1, ?_, ?_, ?_⟩
  · exact @Metric.isBounded_iff S2 mZ.toPseudoMetricSpace |>.mpr
      ⟨D0 / R, fun a _ b _ => hZ a b⟩
  · have hD00 : 0 ≤ D0 / R :=
      le_trans (@dist_nonneg S2 mZ.toPseudoMetricSpace p.point.1 p.point.1)
        (hZ p.point.1 p.point.1)
    have hdiam : @Metric.diam S2 mZ.toPseudoMetricSpace (univ : Set S2) ≤ D0 / R :=
      @Metric.diam_le_of_forall_dist_le S2 (univ : Set S2) mZ.toPseudoMetricSpace (D0 / R)
        hD00 (fun a _ b _ => hZ a b)
    have hβhalf : 0 < β 1 / 2 := half_pos hβ1
    linarith
  · simpa only [hfst] using hf'

end Rank

end DifferentialGeometry.Geometry.Collapse
