module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Nonlinear.EulerLagrange
public import DifferentialGeometry.Analysis.Calculus.ContDiff.PartialDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Calculus.Variation

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

noncomputable def quadraticLagrangian
    (A : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ) {L : ℝ}
    (u : timeH1 X L) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (A t (u.toFun t) (u.deriv t)) (u.deriv t) +
    V t (u.toFun t)

noncomputable def quadraticVariationalForce
    (A : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ) (t : ℝ) (x y : X) : X :=
  (1 / 2 : ℝ) • EulerLagrange.coeffForce (fderiv ℝ (A t) x) y +
    (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (V t) x)

theorem inner_quadraticVariationalForce
    (A : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ) (t : ℝ) (x y w : X) :
    inner ℝ (quadraticVariationalForce A V t x y) w =
      (1 / 2 : ℝ) * inner ℝ ((fderiv ℝ (A t) x w) y) y +
        fderiv ℝ (V t) x w := by
  unfold quadraticVariationalForce
  rw [inner_add_left, real_inner_smul_left, EulerLagrange.coeffForce_apply]
  have hdual : (InnerProductSpace.toDual ℝ X)
      ((InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (V t) x)) =
        fderiv ℝ (V t) x :=
    (InnerProductSpace.toDual ℝ X).apply_symm_apply _
  have hw := congrArg (fun L : X →L[ℝ] ℝ => L w) hdual
  rw [InnerProductSpace.toDual_apply_apply] at hw
  rw [hw]

private theorem quadraticKinetic_line_at
    (B : X → X →L[ℝ] X)
    (DB : X → X →L[ℝ] (X →L[ℝ] X))
    (x p w q : X) (c : ℝ)
    (hB : HasFDerivAt B (DB (x + c • w)) (x + c • w))
    (hself : IsSelfAdjoint (B (x + c • w))) :
    HasDerivAt
      (fun z : ℝ ↦ inner ℝ (B (x + z • w) (p + z • q)) (p + z • q))
      (inner ℝ (((DB (x + c • w)) w) (p + c • q)) (p + c • q) +
        2 * inner ℝ (B (x + c • w) (p + c • q)) q) c := by
  let xc : ℝ → X := fun z ↦ x + z • w
  let pc : ℝ → X := fun z ↦ p + z • q
  have hxc : HasDerivAt xc w c := by
    change HasDerivAt (fun z : ℝ => x + id z • w) w c
    simpa only [one_smul] using ((hasDerivAt_id c).smul_const w).const_add x
  have hpc : HasDerivAt pc q c := by
    change HasDerivAt (fun z : ℝ => p + id z • q) q c
    simpa only [one_smul] using ((hasDerivAt_id c).smul_const q).const_add p
  have hBc : HasDerivAt (fun z ↦ B (xc z)) ((DB (xc c)) w) c := by
    change HasDerivAt (B ∘ xc) ((DB (xc c)) w) c
    exact hB.comp_hasDerivAt c hxc
  have hBpc : HasDerivAt (fun z ↦ B (xc z) (pc z))
      (((DB (xc c)) w) (pc c) + B (xc c) q) c := hBc.clm_apply hpc
  have hinner := hBpc.inner ℝ hpc
  have hsym : inner ℝ (B (xc c) q) (pc c) =
      inner ℝ (B (xc c) (pc c)) q := by
    calc
      inner ℝ (B (xc c) q) (pc c) =
          inner ℝ (pc c) (B (xc c) q) := real_inner_comm _ _
      _ = inner ℝ (B (xc c) (pc c)) q := by
        exact (hself.isSymmetric (pc c) q).symm
  simpa only [xc, pc, inner_add_left, hsym, two_mul, add_assoc, add_comm,
    add_left_comm] using hinner

private theorem quadraticLagrangian_line_at
    (A : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ) (t : ℝ)
    (x p w q : X) (c : ℝ)
    (hA : HasFDerivAt (A t) (fderiv ℝ (A t) (x + c • w)) (x + c • w))
    (hself : IsSelfAdjoint (A t (x + c • w)))
    (hV : HasFDerivAt (V t)
      (innerSL ℝ ((InnerProductSpace.toDual ℝ X).symm
        (fderiv ℝ (V t) (x + c • w)))) (x + c • w)) :
    HasDerivAt
      (fun z : ℝ ↦
        (1 / 2 : ℝ) * inner ℝ (A t (x + z • w) (p + z • q)) (p + z • q) +
          V t (x + z • w))
      (inner ℝ (quadraticVariationalForce A V t (x + c • w) (p + c • q)) w +
        inner ℝ (A t (x + c • w) (p + c • q)) q) c := by
  have hkin := quadraticKinetic_line_at (A t)
    (fun z : X => fderiv ℝ (A t) z) x p w q c hA hself
  have hkin' := hkin.const_mul (1 / 2 : ℝ)
  have hline : HasDerivAt (fun z : ℝ ↦ x + z • w) w c := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id c).smul_const w).const_add x
  have hdualw : inner ℝ ((InnerProductSpace.toDual ℝ X).symm
      (fderiv ℝ (V t) (x + c • w))) w = fderiv ℝ (V t) (x + c • w) w := by
    have hdual : (InnerProductSpace.toDual ℝ X)
        ((InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (V t) (x + c • w))) =
          fderiv ℝ (V t) (x + c • w) :=
      (InnerProductSpace.toDual ℝ X).apply_symm_apply _
    have hw := congrArg (fun L : X →L[ℝ] ℝ => L w) hdual
    simpa only [InnerProductSpace.toDual_apply_apply] using hw
  have hVd : HasDerivAt (fun z : ℝ ↦ V t (x + z • w))
      (fderiv ℝ (V t) (x + c • w) w) c := by
    have h := hV.comp_hasDerivAt c hline
    simpa only [Function.comp_def, innerSL_apply_apply, hdualw] using h
  have hsum := hkin'.add hVd
  refine hsum.congr_deriv ?_
  rw [inner_quadraticVariationalForce]
  ring

private theorem coeff_int_deriv_bound
    (B : X →L[ℝ] X)
    (DB : X →L[ℝ] (X →L[ℝ] X))
    (du dv val : X) (c CB CD V : ℝ)
    (hCB0 : 0 ≤ CB) (hCD0 : 0 ≤ CD) (hV0 : 0 ≤ V)
    (hcabs : ‖c‖ ≤ 1) (hb : ‖B‖ ≤ CB) (hvb : ‖val‖ ≤ V)
    (hdb : ∀ x y : X, ‖DB x y‖ ≤ CD * ‖x‖ * ‖y‖) :
    ‖inner ℝ (EulerLagrange.coeffForce DB (du + c • dv)) val +
      2 * inner ℝ (B (du + c • dv)) dv‖ ≤
      (2 * CD * V + 3 * CB) * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
  let z : X := du + c • dv
  have hz : ‖z‖ ≤ ‖du‖ + ‖dv‖ := by
    calc
      ‖z‖ ≤ ‖du‖ + ‖c • dv‖ := norm_add_le _ _
      _ = ‖du‖ + ‖c‖ * ‖dv‖ := by rw [norm_smul]
      _ ≤ ‖du‖ + 1 * ‖dv‖ := by gcongr
      _ = ‖du‖ + ‖dv‖ := by ring
  have hforce :
      ‖inner ℝ (EulerLagrange.coeffForce DB z) val‖ ≤
        CD * (‖du‖ + ‖dv‖) ^ 2 * V := by
    rw [EulerLagrange.coeffForce_apply]
    calc
      ‖inner ℝ (DB val z) z‖ ≤ ‖DB val z‖ * ‖z‖ := norm_inner_le_norm _ _
      _ ≤ (CD * ‖val‖ * ‖z‖) * ‖z‖ := by
        gcongr
        exact hdb val z
      _ ≤ (CD * V * (‖du‖ + ‖dv‖)) * (‖du‖ + ‖dv‖) := by gcongr
      _ = (CD * (‖du‖ + ‖dv‖) ^ 2) * V := by ring
      _ = CD * (‖du‖ + ‖dv‖) ^ 2 * V := rfl
  have hmom :
      ‖2 * inner ℝ (B z) dv‖ ≤
        2 * CB * (‖du‖ + ‖dv‖) * ‖dv‖ := by
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * ‖inner ℝ (B z) dv‖ ≤ 2 * (‖B z‖ * ‖dv‖) := by
        gcongr
        exact norm_inner_le_norm _ _
      _ ≤ 2 * ((‖B‖ * ‖z‖) * ‖dv‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ((CB * (‖du‖ + ‖dv‖)) * ‖dv‖) := by gcongr
      _ = 2 * CB * (‖du‖ + ‖dv‖) * ‖dv‖ := by ring
  change ‖inner ℝ (EulerLagrange.coeffForce DB z) val +
    2 * inner ℝ (B z) dv‖ ≤ (2 * CD * V + 3 * CB) * (‖du‖ ^ 2 + ‖dv‖ ^ 2)
  have hsumSq : (‖du‖ + ‖dv‖) ^ 2 ≤
      2 * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖du‖ - ‖dv‖)]
  have hforceQuad :
      CD * (‖du‖ + ‖dv‖) ^ 2 * V ≤
        2 * CD * V * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
    calc
      CD * (‖du‖ + ‖dv‖) ^ 2 * V =
          (CD * V) * (‖du‖ + ‖dv‖) ^ 2 := by ring
      _ ≤ (CD * V) * (2 * (‖du‖ ^ 2 + ‖dv‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsumSq (mul_nonneg hCD0 hV0)
      _ = _ := by ring
  have hcrossBase :
      2 * (‖du‖ + ‖dv‖) * ‖dv‖ ≤
        3 * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖du‖ - ‖dv‖), sq_nonneg ‖du‖]
  have hmomQuad :
      2 * CB * (‖du‖ + ‖dv‖) * ‖dv‖ ≤
        3 * CB * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
    calc
      2 * CB * (‖du‖ + ‖dv‖) * ‖dv‖ =
          CB * (2 * (‖du‖ + ‖dv‖) * ‖dv‖) := by ring
      _ ≤ CB * (3 * (‖du‖ ^ 2 + ‖dv‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcrossBase hCB0
      _ = _ := by ring
  calc
    _ ≤ ‖inner ℝ (EulerLagrange.coeffForce DB z) val‖ +
        ‖2 * inner ℝ (B z) dv‖ := norm_add_le _ _
    _ ≤ CD * (‖du‖ + ‖dv‖) ^ 2 * V +
        2 * CB * (‖du‖ + ‖dv‖) * ‖dv‖ := add_le_add hforce hmom
    _ ≤ 2 * CD * V * (‖du‖ ^ 2 + ‖dv‖ ^ 2) +
        3 * CB * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := add_le_add hforceQuad hmomQuad
    _ = (2 * CD * V + 3 * CB) * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by ring

private theorem coeff_int_deriv_meas
    {L : ℝ} (hL : 0 ≤ L)
    (B : ℝ → X → X →L[ℝ] X)
    (DB : ℝ → X → X →L[ℝ] (X →L[ℝ] X))
    (u v : timeH1 X L)
    (hA0 : AEStronglyMeasurable (fun r => B r (u.toFun r)) (timeMeasure L))
    (hD0Meas : AEStronglyMeasurable (fun r => DB r (u.toFun r))
      (timeMeasure L)) :
    AEStronglyMeasurable (EulerLagrange.coeffLineDeriv B DB u v 0)
      (volume.restrict (uIoc (0 : ℝ) L)) := by
  have hpMeas := Lp.aestronglyMeasurable u.deriv
  have hvMeas : AEStronglyMeasurable v.toFun (timeMeasure L) := by
    simpa only [timeMeasure] using
      v.continuousOn_toFun.aestronglyMeasurable measurableSet_Icc
  have hvdMeas := Lp.aestronglyMeasurable v.deriv
  have hcfCont : Continuous
      (fun q : (X →L[ℝ] (X →L[ℝ] X)) × X => EulerLagrange.coeffForce q.1 q.2) := by
    unfold EulerLagrange.coeffForce
    fun_prop
  have hforce := hcfCont.comp_aestronglyMeasurable (hD0Meas.prodMk hpMeas)
  have hBvec : AEStronglyMeasurable
      (fun r => B r (u.toFun r) (u.deriv r)) (timeMeasure L) := by
    have heval : Continuous (fun q : (X →L[ℝ] X) × X => q.1 q.2) := by
      fun_prop
    exact heval.comp_aestronglyMeasurable (hA0.prodMk hpMeas)
  have hinner : Continuous (fun q : X × X => inner ℝ q.1 q.2) := by
    fun_prop
  have hfirst := hinner.comp_aestronglyMeasurable (hforce.prodMk hvMeas)
  have hsecond := (hinner.comp_aestronglyMeasurable
    (hBvec.prodMk hvdMeas)).const_mul 2
  have hm := hfirst.add hsecond
  have hm' : AEStronglyMeasurable
      (fun r => inner ℝ (EulerLagrange.coeffForce (DB r (u.toFun r)) (u.deriv r)) (v.toFun r) +
        2 * inner ℝ (B r (u.toFun r) (u.deriv r)) (v.deriv r))
      (volume.restrict (uIoc (0 : ℝ) L)) := by
    simp only [timeMeasure] at hm
    rw [uIoc_of_le hL, restrict_Ioc_eq_restrict_Icc]
    refine hm.congr (Eventually.of_forall fun r => ?_)
    rfl
  refine hm'.congr (Eventually.of_forall fun r => ?_)
  simp only [EulerLagrange.coeffLineDeriv, zero_smul, add_zero]

omit [CompleteSpace X] in
private theorem intervalIntegrable_coeffLineLag
    {L : ℝ} (hL : 0 ≤ L) (B : ℝ → X → X →L[ℝ] X)
    (u v : timeH1 X L) (C : NNReal)
    (hcont : ContinuousOn
      (fun q : ℝ × ℝ => B q.2 (u.toFun q.2 + q.1 • v.toFun q.2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L))
    (hbound : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L,
      ‖B q.2 (u.toFun q.2 + q.1 • v.toFun q.2)‖ ≤ (C : ℝ)) :
    ∀ c ∈ Icc (-1 : ℝ) 1,
      IntervalIntegrable
        (fun r => inner ℝ
          (B r ((u + c • v).toFun r) ((u + c • v).deriv r))
          ((u + c • v).deriv r)) volume 0 L := by
  intro c hc
  let wc : timeH1 X L := u + c • v
  have hAc : ContinuousOn
      (fun r => B r (u.toFun r + c • v.toFun r)) (Icc (0 : ℝ) L) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun r hr => ⟨hc, hr⟩)
  have hAcMeas : AEStronglyMeasurable (fun r => B r (wc.toFun r))
      (timeMeasure L) := by
    have heq : EqOn (fun r => B r (u.toFun r + c • v.toFun r))
        (fun r => B r (wc.toFun r)) (Icc (0 : ℝ) L) := by
      intro r hr
      simp only [wc, timeH1.toFun_add u (c • v) hr,
        timeH1.toFun_smul c v hr]
    simpa only [timeMeasure] using
      (hAc.congr heq.symm).aestronglyMeasurable measurableSet_Icc
  have hAcb : ∀ᵐ r ∂timeMeasure L, ‖B r (wc.toFun r)‖ ≤ (C : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simp only [wc, timeH1.toFun_add u (c • v) hr,
      timeH1.toFun_smul c v hr]
    exact hbound (c, r) ⟨hc, hr⟩
  exact timeQuad_int (fun r => B r (wc.toFun r)) hAcMeas C hAcb hL wc.deriv

omit [CompleteSpace X] in
private theorem eventually_aestronglyMeasurable_coeffLineLag
    {L : ℝ} (hL : 0 ≤ L) (B : ℝ → X → X →L[ℝ] X)
    (u v : timeH1 X L)
    (hcont : ContinuousOn
      (fun q : ℝ × ℝ => B q.2 (u.toFun q.2 + q.1 • v.toFun q.2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L)) :
    ∀ᶠ c in nhds (0 : ℝ), AEStronglyMeasurable
      (EulerLagrange.coeffLineLag B u v c) (volume.restrict (uIoc (0 : ℝ) L)) := by
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)] with c hc
  have hAc : ContinuousOn
      (fun r => B r (u.toFun r + c • v.toFun r)) (Icc (0 : ℝ) L) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun r hr => ⟨hc, hr⟩)
  have hAcMeas : AEStronglyMeasurable
      (fun r => B r (u.toFun r + c • v.toFun r)) (timeMeasure L) := by
    simpa only [timeMeasure] using
      hAc.aestronglyMeasurable measurableSet_Icc
  have hpMeas : AEStronglyMeasurable
      (fun r => u.deriv r + c • v.deriv r) (timeMeasure L) :=
    (Lp.aestronglyMeasurable u.deriv).add
      ((Lp.aestronglyMeasurable v.deriv).const_smul c)
  have heval : Continuous (fun q : (X →L[ℝ] X) × X => q.1 q.2) := by
    fun_prop
  have hinner : Continuous (fun q : X × X => inner ℝ q.1 q.2) := by
    fun_prop
  have hm := hinner.comp_aestronglyMeasurable
    (AEStronglyMeasurable.prodMk
      (heval.comp_aestronglyMeasurable
        (AEStronglyMeasurable.prodMk hAcMeas hpMeas)) hpMeas)
  simp only [timeMeasure] at hm
  rw [uIoc_of_le hL, restrict_Ioc_eq_restrict_Icc]
  refine hm.congr (Eventually.of_forall fun r => ?_)
  rfl

private theorem timeCoeff_action_line_of_contDiffOn
    {L : ℝ} (hL : 0 ≤ L) (B : ℝ → X → X →L[ℝ] X)
    {W : Set (ℝ × X)} (hW : IsOpen W)
    (hB : ContDiffOn ℝ 1 (Function.uncurry B) W)
    (u v : timeH1 X L)
    (hpath : ∀ t ∈ Icc (0 : ℝ) L,
      ∀ c ∈ Icc (-1 : ℝ) 1, (t, u.toFun t + c • v.toFun t) ∈ W)
    (hself : ∀ t x, (t, x) ∈ W → IsSelfAdjoint (B t x)) :
    (∀ c ∈ Icc (-1 : ℝ) 1, IntervalIntegrable
      (fun r => inner ℝ (B r ((u + c • v).toFun r)
        ((u + c • v).deriv r)) ((u + c • v).deriv r)) volume 0 L) ∧
      IntervalIntegrable
        (EulerLagrange.coeffLineDeriv B (fun t x => fderiv ℝ (B t) x) u v 0)
        volume 0 L ∧
        HasDerivAt (fun c : ℝ => EulerLagrange.timeCoeffAction B (u + c • v))
          (∫ t in (0 : ℝ)..L,
            EulerLagrange.coeffLineDeriv B (fun t x => fderiv ℝ (B t) x) u v 0 t) 0 := by
  let DB : ℝ → X → X →L[ℝ] (X →L[ℝ] X) := fun t x => fderiv ℝ (B t) x
  have hDB : ContDiffOn ℝ 0
      (fun p : ℝ × X => fderiv ℝ (B p.1) p.2) W :=
    DifferentialGeometry.Analysis.Calculus.contDiffOn_partialFDeriv_of_succ hW hB
  have hDBcont : ContinuousOn
      (fun p : ℝ × X => fderiv ℝ (B p.1) p.2) W := hDB.continuousOn
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L
  let pos : ℝ × ℝ → X := fun q => u.toFun q.2 + q.1 • v.toFun q.2
  have hpos : ContinuousOn pos K :=
    (u.continuousOn_toFun.comp continuousOn_snd fun q hq => by exact hq.2).add
      (continuousOn_fst.smul
        (v.continuousOn_toFun.comp continuousOn_snd fun q hq => hq.2))
  have hpair : ContinuousOn (fun q : ℝ × ℝ => (q.2, pos q)) K :=
    continuousOn_snd.prodMk hpos
  have hpair_mem : MapsTo (fun q : ℝ × ℝ => (q.2, pos q)) K W := by
    intro q hq
    exact hpath q.2 hq.2 q.1 hq.1
  have hBJoint : ContinuousOn (fun q : ℝ × ℝ => B q.2 (pos q)) K :=
    hB.continuousOn.comp hpair hpair_mem
  have hDBJoint : ContinuousOn
      (fun q : ℝ × ℝ => fderiv ℝ (B q.2) (pos q)) K :=
    hDBcont.comp hpair hpair_mem
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨CB₀, hCB₀⟩ := hKcompact.bddAbove_image
    (continuous_norm.comp_continuousOn hBJoint)
  let CB : ℝ := max CB₀ 0
  have hCB0 : 0 ≤ CB := le_max_right CB₀ 0
  have hCB : ∀ q ∈ K, ‖B q.2 (pos q)‖ ≤ CB := by
    intro q hq
    exact (hCB₀ ⟨q, hq, rfl⟩).trans (le_max_left CB₀ 0)
  obtain ⟨CD₀, hCD₀⟩ := hKcompact.bddAbove_image
    (continuous_norm.comp_continuousOn hDBJoint)
  let CD : ℝ := max CD₀ 0
  have hCD0 : 0 ≤ CD := le_max_right CD₀ 0
  have hCD : ∀ q ∈ K, ‖fderiv ℝ (B q.2) (pos q)‖ ≤ CD := by
    intro q hq
    exact (hCD₀ ⟨q, hq, rfl⟩).trans (le_max_left CD₀ 0)
  have hB_on : ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) L →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        HasFDerivAt (B r) (DB r (u.toFun r + c • v.toFun r))
          (u.toFun r + c • v.toFun r) := by
    filter_upwards [] with r hr c hc
    have hr' : r ∈ Icc (0 : ℝ) L := by
      simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr
    have hp : (r, u.toFun r + c • v.toFun r) ∈ W :=
      hpath r hr' c hc
    have hfull : HasFDerivAt (Function.uncurry B)
        (fderiv ℝ (Function.uncurry B) (r, u.toFun r + c • v.toFun r))
        (r, u.toFun r + c • v.toFun r) :=
      (hB.contDiffAt (hW.mem_nhds hp)).differentiableAt (by norm_num)
        |>.hasFDerivAt
    have hinr : HasFDerivAt
        (fun x : X => (r, x)) (ContinuousLinearMap.inr ℝ ℝ X)
        (u.toFun r + c • v.toFun r) :=
      (hasFDerivAt_const (𝕜 := ℝ) (x := u.toFun r + c • v.toFun r)
        (c := r)).prodMk (hasFDerivAt_id (u.toFun r + c • v.toFun r))
    have hslice := hfull.comp (u.toFun r + c • v.toFun r) hinr
    change HasFDerivAt (Function.uncurry B ∘ Prod.mk r)
      (fderiv ℝ (Function.uncurry B ∘ Prod.mk r)
        (u.toFun r + c • v.toFun r)) (u.toFun r + c • v.toFun r)
    rw [hslice.fderiv]
    exact hslice
  have hself_on : ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) L →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        IsSelfAdjoint (B r (u.toFun r + c • v.toFun r)) := by
    filter_upwards [] with r hr c hc
    have hr' : r ∈ Icc (0 : ℝ) L := by
      simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr
    exact hself r (u.toFun r + c • v.toFun r) (hpath r hr' c hc)
  let CBn : NNReal := ⟨CB, hCB0⟩
  have hlagInt := intervalIntegrable_coeffLineLag hL B u v CBn hBJoint
    (fun q hq => by
      change ‖B q.2 (u.toFun q.2 + q.1 • v.toFun q.2)‖ ≤ CB
      exact hCB q hq)
  have hlineMeas : ∀ᶠ c in nhds (0 : ℝ),
      AEStronglyMeasurable (EulerLagrange.coeffLineLag B u v c)
        (volume.restrict (uIoc (0 : ℝ) L)) :=
    eventually_aestronglyMeasurable_coeffLineLag hL B u v hBJoint
  have hA0 : AEStronglyMeasurable
      (fun r => B r (u.toFun r)) (timeMeasure L) := by
    have hc : ContinuousOn (fun r => B r (pos (0, r)))
        (Icc (0 : ℝ) L) :=
      hBJoint.comp' (continuousOn_const.prodMk continuousOn_id)
        (fun _ hr => ⟨by norm_num, hr⟩)
    simpa only [timeMeasure, pos, zero_smul, add_zero] using
      hc.aestronglyMeasurable measurableSet_Icc
  have hA0b : ∀ᵐ r ∂timeMeasure L,
      ‖B r (u.toFun r)‖ ≤ (CBn : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    change ‖B r (u.toFun r)‖ ≤ CB
    have h := hCB (0, r) ⟨by norm_num, hr⟩
    simpa only [pos, zero_smul, add_zero] using h
  have hint : IntervalIntegrable
      (EulerLagrange.coeffLineLag B u v 0) volume 0 L := by
    refine (timeQuad_int (fun r => B r (u.toFun r))
      hA0 CBn hA0b hL u.deriv).congr ?_
    intro r _
    simp only [EulerLagrange.coeffLineLag, zero_smul, add_zero]
  have hD0Meas : AEStronglyMeasurable
      (fun r => DB r (u.toFun r)) (timeMeasure L) := by
    have hc : ContinuousOn (fun r => fderiv ℝ (B r) (pos (0, r)))
        (Icc (0 : ℝ) L) :=
      hDBJoint.comp' (continuousOn_const.prodMk continuousOn_id)
        (fun _ hr => ⟨by norm_num, hr⟩)
    simpa only [timeMeasure, DB, pos, zero_smul, add_zero] using
      hc.aestronglyMeasurable measurableSet_Icc
  have hdlineMeas : AEStronglyMeasurable
      (EulerLagrange.coeffLineDeriv B DB u v 0)
      (volume.restrict (uIoc (0 : ℝ) L)) :=
    coeff_int_deriv_meas hL B DB u v hA0 hD0Meas
  obtain ⟨V₀, hV₀⟩ := isCompact_Icc.bddAbove_image
    v.continuousOn_toFun.norm
  let V : ℝ := max V₀ 0
  have hV0 : 0 ≤ V := le_max_right V₀ 0
  have hV : ∀ r ∈ Icc (0 : ℝ) L, ‖v.toFun r‖ ≤ V := by
    intro r hr
    exact (hV₀ ⟨r, hr, rfl⟩).trans (le_max_left V₀ 0)
  let C : ℝ := 2 * CD * V + 3 * CB
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    positivity
  let bound : ℝ → ℝ := fun r =>
    C * (‖u.deriv r‖ ^ 2 + ‖v.deriv r‖ ^ 2)
  have hbound : ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) L →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        ‖EulerLagrange.coeffLineDeriv B DB u v c r‖ ≤ bound r := by
    filter_upwards [] with r hr c hc
    have hr' : r ∈ Icc (0 : ℝ) L := by
      simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr
    have hcabs : ‖c‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact hc
    have hdb : ∀ x y : X, ‖fderiv ℝ (B r) (pos (c, r)) x y‖ ≤
        CD * ‖x‖ * ‖y‖ := by
      intro x y
      calc
        ‖fderiv ℝ (B r) (pos (c, r)) x y‖ ≤
            ‖fderiv ℝ (B r) (pos (c, r)) x‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (B r) (pos (c, r))‖ * ‖x‖) * ‖y‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (CD * ‖x‖) * ‖y‖ := by
          gcongr
          exact hCD (c, r) ⟨hc, hr'⟩
        _ = CD * ‖x‖ * ‖y‖ := by ring
    exact coeff_int_deriv_bound (B r (pos (c, r)))
      (fderiv ℝ (B r) (pos (c, r))) (u.deriv r) (v.deriv r)
      (v.toFun r) c CB CD V hCB0 hCD0 hV0
      hcabs (hCB (c, r) ⟨hc, hr'⟩) (hV r hr') hdb
  have huSq : Integrable (fun r => ‖u.deriv r‖ ^ 2) (timeMeasure L) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.deriv)).mp
      (Lp.memLp u.deriv)
  have hvSq : Integrable (fun r => ‖v.deriv r‖ ^ 2) (timeMeasure L) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v.deriv)).mp
      (Lp.memLp v.deriv)
  have hboundInt : IntervalIntegrable bound volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL]
    with_unfolding_all exact (huSq.add hvSq).const_mul C
  have hmain := timeCoeff_line_on hL B DB u v hB_on hself_on bound
    hlineMeas hint hdlineMeas hbound hboundInt
  exact ⟨hlagInt, hmain⟩

private theorem timeNlinPot_line_of_contDiffOn
    {L : ℝ} (hL : 0 ≤ L) (V : ℝ → X → ℝ)
    {W : Set (ℝ × X)} (hW : IsOpen W)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) W)
    (u v : timeH1 X L)
    (hpath : ∀ t ∈ Icc (0 : ℝ) L,
      ∀ c ∈ Icc (-1 : ℝ) 1, (t, u.toFun t + c • v.toFun t) ∈ W) :
    (∀ c ∈ Icc (-1 : ℝ) 1, IntervalIntegrable
      (fun t => V t (u.toFun t + c • v.toFun t)) volume 0 L) ∧
      IntervalIntegrable
        (fun t => inner ℝ
          ((InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (V t) (u.toFun t)))
          (v.toFun t)) volume 0 L ∧
        HasDerivAt
          (fun c : ℝ => ∫ t in (0 : ℝ)..L, V t (u.toFun t + c • v.toFun t))
          (∫ t in (0 : ℝ)..L, inner ℝ
            ((InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (V t) (u.toFun t)))
            (v.toFun t)) 0 := by
  let G : ℝ → X → X := fun t x =>
    (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (V t) x)
  let pos : ℝ → ℝ → X := fun c t => u.toFun t + c • v.toFun t
  have hpos (c : ℝ) : ContinuousOn (pos c) (Icc (0 : ℝ) L) :=
    u.continuousOn_toFun.add (continuousOn_const.smul v.continuousOn_toFun)
  have hpair_mem (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) :
      MapsTo (fun t : ℝ => (t, pos c t)) (Icc (0 : ℝ) L) W := by
    intro t ht
    exact hpath t ht c hc
  have hfdV : ContDiffOn ℝ 0
      (fun p : ℝ × X => fderiv ℝ (V p.1) p.2) W :=
    DifferentialGeometry.Analysis.Calculus.contDiffOn_partialFDeriv_of_succ hW hV
  have hGcont : ContinuousOn (fun p : ℝ × X => G p.1 p.2) W := by
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp_continuousOn
      hfdV.continuousOn
  have hgrad : ∀ t x, (t, x) ∈ W →
      HasFDerivAt (V t) (innerSL ℝ (G t x)) x := by
    intro t x hx
    have hfull : HasFDerivAt (Function.uncurry V)
        (fderiv ℝ (Function.uncurry V) (t, x)) (t, x) :=
      (hV.contDiffAt (hW.mem_nhds hx)).differentiableAt (by norm_num)
        |>.hasFDerivAt
    have hinr : HasFDerivAt (fun y : X => (t, y))
        (ContinuousLinearMap.inr ℝ ℝ X) x :=
      (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := t)).prodMk
        (hasFDerivAt_id x)
    have hslice := hfull.comp x hinr
    have hder : HasFDerivAt (V t) (fderiv ℝ (V t) x) x := by
      change HasFDerivAt (Function.uncurry V ∘ Prod.mk t)
        (fderiv ℝ (Function.uncurry V ∘ Prod.mk t) x) x
      rw [hslice.fderiv]
      exact hslice
    have hdual : (InnerProductSpace.toDual ℝ X) (G t x)
        = fderiv ℝ (V t) x :=
      (InnerProductSpace.toDual ℝ X).apply_symm_apply _
    have hfun : (InnerProductSpace.toDual ℝ X) (G t x)
        = innerSL ℝ (G t x) := by
      ext y
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [← hfun, hdual]
    exact hder
  let lag : ℝ → ℝ → ℝ := fun c t => V t (pos c t)
  let dLag : ℝ → ℝ → ℝ := fun c t =>
    inner ℝ (G t (pos c t)) (v.toFun t)
  have hlagCont (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) :
      ContinuousOn (lag c) (uIcc (0 : ℝ) L) := by
    rw [uIcc_of_le hL]
    have h1 : ContinuousOn (fun t : ℝ => (t, pos c t)) (Icc (0 : ℝ) L) :=
      continuousOn_id.prodMk (hpos c)
    have h2 := hV.continuousOn.comp h1 (hpair_mem c hc)
    change ContinuousOn (fun t => V t (pos c t)) (Icc (0 : ℝ) L) at h2
    simpa only [lag] using h2
  have hdCont (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) :
      ContinuousOn (dLag c) (uIcc (0 : ℝ) L) := by
    rw [uIcc_of_le hL]
    have hGc : ContinuousOn (fun t => G t (pos c t)) (Icc (0 : ℝ) L) := by
      have h1 : ContinuousOn (fun t : ℝ => (t, pos c t)) (Icc (0 : ℝ) L) :=
        continuousOn_id.prodMk (hpos c)
      have h2 := hGcont.comp h1 (hpair_mem c hc)
      change ContinuousOn (fun t => G t (pos c t)) (Icc (0 : ℝ) L) at h2
      simpa only [G, pos] using h2
    exact hGc.inner v.continuousOn_toFun
  have hslice (c t : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1)
      (ht : t ∈ Icc (0 : ℝ) L) :
      HasDerivAt (fun z : ℝ => lag z t) (dLag c t) c := by
    have hline : HasDerivAt (fun z : ℝ => u.toFun t + z • v.toFun t)
        (v.toFun t) c := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id c).smul_const (v.toFun t)).const_add (u.toFun t)
    have hVd := (hgrad t (pos c t) (hpath t ht c hc)).comp_hasDerivAt c hline
    simpa only [lag, dLag, pos, Function.comp_def, innerSL_apply_apply] using hVd
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ uIcc (0 : ℝ) L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  have hdJoint : ContinuousOn (fun p : ℝ × ℝ => dLag p.1 p.2) K := by
    have hposK : ContinuousOn (fun p : ℝ × ℝ => pos p.1 p.2) K := by
      exact (u.continuousOn_toFun.comp continuousOn_snd
        (fun p hp => by simpa [uIcc_of_le hL] using hp.2)).add
        (continuousOn_fst.smul (v.continuousOn_toFun.comp continuousOn_snd
          (fun p hp => by simpa [uIcc_of_le hL] using hp.2)))
    have hG' : ContinuousOn
        (fun p : ℝ × ℝ => G p.2 (pos p.1 p.2)) K := by
      have h1 : ContinuousOn
          (fun p : ℝ × ℝ => (p.2, pos p.1 p.2)) K :=
        continuousOn_snd.prodMk hposK
      have h2 := hGcont.comp h1 (fun p hp =>
        hpath p.2 (by simpa [uIcc_of_le hL] using hp.2) p.1 hp.1)
      change ContinuousOn (fun p : ℝ × ℝ => G p.2 (pos p.1 p.2)) K at h2
      exact h2
    exact hG'.inner (v.continuousOn_toFun.comp continuousOn_snd
      (fun p hp => by simpa [uIcc_of_le hL] using hp.2))
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image hdJoint.norm
  let C : ℝ := max C₀ 0
  have hC : ∀ p ∈ K, ‖dLag p.1 p.2‖ ≤ C := by
    intro p hp
    exact (hC₀ ⟨p, hp, rfl⟩).trans (le_max_left C₀ 0)
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := lag) (F' := dLag) (x₀ := (0 : ℝ)) (μ := volume)
      (s := Icc (-1 : ℝ) 1) (a := (0 : ℝ)) (b := L)
      (bound := fun _ : ℝ => C)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (by
        filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1)] with c hc
        exact ((hlagCont c hc).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hlagCont 0 (by norm_num)).intervalIntegrable)
      (((hdCont 0 (by norm_num)).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
      (Eventually.of_forall fun t ht c hc =>
        hC (c, t) ⟨hc, by simpa [uIcc_of_le hL] using uIoc_subset_uIcc ht⟩)
      continuousOn_const.intervalIntegrable
      (Eventually.of_forall fun t ht c hc =>
        hslice c t hc (by simpa [uIcc_of_le hL] using uIoc_subset_uIcc ht))
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simpa only [lag, pos, uIcc_of_le hL] using
      (hlagCont c hc).intervalIntegrable
  · simpa only [dLag, G, pos, zero_smul, add_zero, uIcc_of_le hL] using
      (hdCont 0 (by norm_num)).intervalIntegrable
  · simpa only [lag, dLag, G, pos, zero_smul, add_zero] using hparam.2

theorem hasDerivAt_integral_quadraticLagrangian_line
    {L : ℝ} (hL : 0 ≤ L) (u v : timeH1 X L)
    (A : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ)
    {W : Set (ℝ × X)} (hW : IsOpen W)
    (hA : ContDiffOn ℝ 1 (Function.uncurry A) W)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) W)
    (hpath : ∀ t ∈ Icc (0 : ℝ) L,
      ∀ c ∈ Icc (-1 : ℝ) 1, (t, u.toFun t + c • v.toFun t) ∈ W)
    (hself : ∀ t x, (t, x) ∈ W → IsSelfAdjoint (A t x)) :
    HasDerivAt
      (fun c : ℝ => ∫ t in (0 : ℝ)..L,
        quadraticLagrangian A V (u + c • v) t)
      (∫ t in (0 : ℝ)..L,
        inner ℝ (quadraticVariationalForce A V t (u.toFun t) (u.deriv t))
          (v.toFun t) +
        inner ℝ (A t (u.toFun t) (u.deriv t)) (v.deriv t)) 0 := by
  let G : ℝ → X → X := fun t x =>
    (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (V t) x)
  have hkin := timeCoeff_action_line_of_contDiffOn hL A hW hA u v hpath hself
  have hpot := timeNlinPot_line_of_contDiffOn hL V hW hV u v hpath
  have hkinHalf := hkin.2.2.const_mul (1 / 2 : ℝ)
  have hsum := hkinHalf.add hpot.2.2
  have hpointV (c t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      V t ((u + c • v).toFun t) = V t (u.toFun t + c • v.toFun t) := by
    rw [timeH1.toFun_add u (c • v) ht, timeH1.toFun_smul c v ht]
  have heq : ∀ᶠ c in nhds (0 : ℝ),
      (∫ t in (0 : ℝ)..L, quadraticLagrangian A V (u + c • v) t) =
        (1 / 2 : ℝ) * EulerLagrange.timeCoeffAction A (u + c • v) +
          ∫ t in (0 : ℝ)..L, V t (u.toFun t + c • v.toFun t) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with c hc
    have hVint : IntervalIntegrable
        (fun t => V t ((u + c • v).toFun t)) volume 0 L :=
      (hpot.1 c hc).congr (fun t ht =>
        (hpointV c t (by simpa [uIcc_of_le hL] using uIoc_subset_uIcc ht)).symm)
    have hVeq : (∫ t in (0 : ℝ)..L, V t ((u + c • v).toFun t)) =
        ∫ t in (0 : ℝ)..L, V t (u.toFun t + c • v.toFun t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hpointV c t (by simpa [uIcc_of_le hL] using ht)
    rw [EulerLagrange.timeCoeffAction]
    rw [← intervalIntegral.integral_const_mul]
    rw [← hVeq]
    have hkinInt : IntervalIntegrable
        (fun t => (1 / 2 : ℝ) * inner ℝ
          (A t ((u + c • v).toFun t) ((u + c • v).deriv t))
          ((u + c • v).deriv t)) volume 0 L :=
      (hkin.1 c hc).const_mul (1 / 2 : ℝ)
    rw [← intervalIntegral.integral_add hkinInt hVint]
    apply intervalIntegral.integral_congr
    intro t ht
    rfl
  have heq' : (fun c : ℝ =>
        (1 / 2 : ℝ) * EulerLagrange.timeCoeffAction A (u + c • v) +
          ∫ t in (0 : ℝ)..L, V t (u.toFun t + c • v.toFun t)) =ᶠ[nhds (0 : ℝ)]
      (fun c : ℝ => ∫ t in (0 : ℝ)..L,
        quadraticLagrangian A V (u + c • v) t) := by
    filter_upwards [heq] with c hc
    exact hc.symm
  have heq'' : ((fun y : ℝ => (1 / 2 : ℝ) * EulerLagrange.timeCoeffAction A (u + y • v)) +
      fun c : ℝ => ∫ t in (0 : ℝ)..L, V t (u.toFun t + c • v.toFun t)) =ᶠ[nhds (0 : ℝ)]
      (fun c : ℝ => ∫ t in (0 : ℝ)..L,
        quadraticLagrangian A V (u + c • v) t) := by
    filter_upwards [heq] with c hc
    simpa only [Pi.add_apply] using hc.symm
  have hder := hsum.congr_of_eventuallyEq heq''.symm
  refine hder.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (hkin.2.1.const_mul (1 / 2 : ℝ)) hpot.2.1]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [inner_quadraticVariationalForce]
  have hdual : inner ℝ ((InnerProductSpace.toDual ℝ X).symm
      (fderiv ℝ (V t) (u.toFun t))) (v.toFun t) =
      fderiv ℝ (V t) (u.toFun t) (v.toFun t) := by
    have h := congrArg (fun L : X →L[ℝ] ℝ => L (v.toFun t))
      ((InnerProductSpace.toDual ℝ X).apply_symm_apply
        (fderiv ℝ (V t) (u.toFun t)))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  simp only [EulerLagrange.coeffLineDeriv, zero_smul, add_zero, EulerLagrange.coeffForce_apply, hdual]
  ring

end DifferentialGeometry.Analysis.Calculus.Variation

end
