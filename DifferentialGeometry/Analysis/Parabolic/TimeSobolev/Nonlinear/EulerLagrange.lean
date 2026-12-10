module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Analysis.Calculus.Variation.EulerLagrange

@[expose] public section

section TimeSobolevNonlinearAction

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

def timeNlinPot (V : ℝ → X → ℝ) (u : timeH1 X T) : ℝ :=
  ∫ t in (0 : ℝ)..T, V t (u.toFun t)

def timeNlinAction
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (V : ℝ → X → ℝ) (u : timeH1 X T) : ℝ :=
  timeQuad A hA C hC u.deriv + timeNlinPot V u

theorem coeffQuad_line
    (B : X → X →L[ℝ] X)
    (DB : X → X →L[ℝ] (X →L[ℝ] X))
    (hB : ∀ x, HasFDerivAt B (DB x) x)
    (hself : ∀ x, IsSelfAdjoint (B x))
    (x p w q : X) (c : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦
        inner ℝ (B (x + z • w) (p + z • q)) (p + z • q))
      (inner ℝ (((DB (x + c • w)) w) (p + c • q)) (p + c • q) +
        2 * inner ℝ (B (x + c • w) (p + c • q)) q) c := by
  let xc : ℝ → X := fun z ↦ x + z • w
  let pc : ℝ → X := fun z ↦ p + z • q
  have hxc : HasDerivAt xc w c := by
    simpa only [xc, id_eq, one_smul] using
      ((hasDerivAt_id c).smul_const w).const_add x
  have hpc : HasDerivAt pc q c := by
    simpa only [pc, id_eq, one_smul] using
      ((hasDerivAt_id c).smul_const q).const_add p
  have hBc : HasDerivAt (fun z ↦ B (xc z)) ((DB (xc c)) w) c :=
    (hB (xc c)).comp_hasDerivAt c hxc
  have hBpc : HasDerivAt (fun z ↦ B (xc z) (pc z))
      (((DB (xc c)) w) (pc c) + B (xc c) q) c :=
    hBc.clm_apply hpc
  have hinner := hBpc.inner ℝ hpc
  have hsym : inner ℝ (B (xc c) q) (pc c) =
      inner ℝ (B (xc c) (pc c)) q := by
    calc
      inner ℝ (B (xc c) q) (pc c) =
          inner ℝ (pc c) (B (xc c) q) := real_inner_comm _ _
      _ = inner ℝ (B (xc c) (pc c)) q :=
        (hself (xc c)).isSymmetric (pc c) q |>.symm
  simpa only [xc, pc, inner_add_left, hsym, two_mul, add_assoc, add_comm,
    add_left_comm] using hinner

theorem timeCoeff_line
    (hT : 0 ≤ T)
    (B : ℝ → X → X →L[ℝ] X)
    (DB : ℝ → X → X →L[ℝ] (X →L[ℝ] X))
    (hB : ∀ t x, HasFDerivAt (B t) (DB t x) x)
    (hself : ∀ t x, IsSelfAdjoint (B t x))
    (u v : timeH1 X T)
    (bound : ℝ → ℝ)
    (hmeas : ∀ᶠ c in nhds (0 : ℝ),
      AEStronglyMeasurable (Calculus.Variation.EulerLagrange.coeffLineLag B u v c)
        (volume.restrict (uIoc (0 : ℝ) T)))
    (hint : IntervalIntegrable (Calculus.Variation.EulerLagrange.coeffLineLag B u v 0) volume 0 T)
    (hdmeas : AEStronglyMeasurable (Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v 0)
      (volume.restrict (uIoc (0 : ℝ) T)))
    (hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1, ‖Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v c t‖ ≤ bound t)
    (hboundInt : IntervalIntegrable bound volume 0 T) :
    IntervalIntegrable (Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v 0) volume 0 T ∧
      HasDerivAt (fun c : ℝ ↦ Calculus.Variation.EulerLagrange.timeCoeffAction B (u + c • v))
        (∫ t in (0 : ℝ)..T, Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v 0 t) 0 := by
  have hslice (c t : ℝ) :
      HasDerivAt (fun z : ℝ ↦ Calculus.Variation.EulerLagrange.coeffLineLag B u v z t)
        (Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v c t) c := by
    have h := coeffQuad_line (B t) (DB t) (hB t) (hself t)
      (u.toFun t) (u.deriv t) (v.toFun t) (v.deriv t) c
    simpa only [Calculus.Variation.EulerLagrange.coeffLineLag, Calculus.Variation.EulerLagrange.coeffLineDeriv, Calculus.Variation.EulerLagrange.coeffForce_apply] using h
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := Calculus.Variation.EulerLagrange.coeffLineLag B u v) (F' := Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v)
      (x₀ := (0 : ℝ)) (μ := volume) (s := Icc (-1 : ℝ) 1)
      (a := (0 : ℝ)) (b := T) (bound := bound)
      (Icc_mem_nhds (by norm_num) (by norm_num)) hmeas hint hdmeas hbound
      hboundInt (Eventually.of_forall fun t _ c _ ↦ hslice c t)
  refine ⟨hparam.1, ?_⟩
  have hlineEq (c : ℝ) : Calculus.Variation.EulerLagrange.timeCoeffAction B (u + c • v) =
      ∫ t in (0 : ℝ)..T, Calculus.Variation.EulerLagrange.coeffLineLag B u v c t := by
    unfold Calculus.Variation.EulerLagrange.timeCoeffAction
    have hderiv : ⇑((u + c • v).deriv) =ᵐ[timeMeasure T]
        fun t ↦ u.deriv t + c • v.deriv t := by
      have hdadd : (u + c • v).deriv = u.deriv + (c • v).deriv :=
        timeH1.deriv_add u (c • v)
      have hdsmul : (c • v).deriv = c • v.deriv :=
        timeH1.deriv_smul c v
      rw [hdadd, hdsmul]
      filter_upwards [Lp.coeFn_add u.deriv (c • v.deriv),
        Lp.coeFn_smul c v.deriv] with t hadd hsmul
      calc
        (u.deriv + c • v.deriv) t = u.deriv t + (c • v.deriv) t := by
          simpa only [Pi.add_apply] using hadd
        _ = u.deriv t + c • v.deriv t := by
          exact congrArg (fun z ↦ u.deriv t + z)
            (by simpa only [Pi.smul_apply] using hsmul)
    have hderiv' : ⇑((u + c • v).deriv) =ᵐ[volume.restrict (uIoc (0 : ℝ) T)]
        fun t ↦ u.deriv t + c • v.deriv t := by
      have hsub : uIoc (0 : ℝ) T ⊆ Icc (0 : ℝ) T :=
        by simpa only [uIcc_of_le hT] using
          (uIoc_subset_uIcc : uIoc (0 : ℝ) T ⊆ uIcc (0 : ℝ) T)
      have hm := hderiv.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))
      simpa only [timeMeasure] using hm
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hderiv', ae_restrict_mem measurableSet_uIoc] with t hd ht
    have ht' : t ∈ Icc (0 : ℝ) T :=
      by simpa only [uIcc_of_le hT] using uIoc_subset_uIcc ht
    change inner ℝ (B t ((u + c • v).toFun t) ((u + c • v).deriv t))
      ((u + c • v).deriv t) = Calculus.Variation.EulerLagrange.coeffLineLag B u v c t
    rw [timeH1.toFun_add u (c • v) ht',
      timeH1.toFun_smul c v ht', hd]
    rfl
  exact hparam.2.congr_of_eventuallyEq (Eventually.of_forall hlineEq)

omit [CompleteSpace X] in
theorem timeNlinPot_line
    (hT : 0 ≤ T)
    (V : ℝ → X → ℝ) (G : ℝ → X → X)
    (hVcont : Continuous (fun p : ℝ × X ↦ V p.1 p.2))
    (hGcont : Continuous (fun p : ℝ × X ↦ G p.1 p.2))
    (hgrad : ∀ t x, HasFDerivAt (V t) (innerSL ℝ (G t x)) x)
    (u v : timeH1 X T) :
    HasDerivAt (fun c : ℝ ↦ timeNlinPot V (u + c • v))
      (∫ t in (0 : ℝ)..T, inner ℝ (G t (u.toFun t)) (v.toFun t)) 0 := by
  let lag : ℝ → ℝ → ℝ := fun c t ↦
    V t (u.toFun t + c • v.toFun t)
  let dLag : ℝ → ℝ → ℝ := fun c t ↦
    inner ℝ (G t (u.toFun t + c • v.toFun t)) (v.toFun t)
  have hu : ContinuousOn u.toFun (Icc (0 : ℝ) T) :=
    u.continuousOn_toFun
  have hv : ContinuousOn v.toFun (Icc (0 : ℝ) T) :=
    v.continuousOn_toFun
  have hlagCont (c : ℝ) : ContinuousOn (lag c) (uIcc (0 : ℝ) T) := by
    rw [uIcc_of_le hT]
    apply hVcont.continuousOn.comp
      (continuousOn_id.prodMk (hu.add (continuousOn_const.smul hv)))
    exact Set.mapsTo_univ _ _
  have hdCont (c : ℝ) : ContinuousOn (dLag c) (uIcc (0 : ℝ) T) := by
    rw [uIcc_of_le hT]
    have hGc : ContinuousOn
        (fun t ↦ G t (u.toFun t + c • v.toFun t)) (Icc (0 : ℝ) T) := by
      apply hGcont.continuousOn.comp
        (continuousOn_id.prodMk (hu.add (continuousOn_const.smul hv)))
      exact Set.mapsTo_univ _ _
    exact hGc.inner hv
  have hslice (c t : ℝ) : HasDerivAt (fun z : ℝ ↦ lag z t) (dLag c t) c := by
    have hline : HasDerivAt (fun z : ℝ ↦ u.toFun t + z • v.toFun t)
        (v.toFun t) c := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id c).smul_const (v.toFun t)).const_add (u.toFun t)
    simpa only [lag, dLag, Function.comp_def, innerSL_apply_apply] using
      (hgrad t (u.toFun t + c • v.toFun t)).comp_hasDerivAt c hline
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ uIcc (0 : ℝ) T
  have hdJoint : ContinuousOn (fun p : ℝ × ℝ ↦ dLag p.1 p.2) K := by
    have hu' : ContinuousOn (fun p : ℝ × ℝ ↦ u.toFun p.2) K :=
      hu.comp continuousOn_snd (fun p hp ↦ by
        simpa only [uIcc_of_le hT] using hp.2)
    have hv' : ContinuousOn (fun p : ℝ × ℝ ↦ v.toFun p.2) K :=
      hv.comp continuousOn_snd (fun p hp ↦ by
        simpa only [uIcc_of_le hT] using hp.2)
    have hG' : ContinuousOn
        (fun p : ℝ × ℝ ↦
          G p.2 (u.toFun p.2 + p.1 • v.toFun p.2)) K := by
      apply hGcont.continuousOn.comp
        (continuousOn_snd.prodMk (hu'.add (continuousOn_fst.smul hv')))
      exact Set.mapsTo_univ _ _
    exact hG'.inner hv'
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C₀, hC₀⟩ := hKcompact.bddAbove_image hdJoint.norm
  let B : ℝ := max C₀ 0
  have hB : ∀ p ∈ K, ‖dLag p.1 p.2‖ ≤ B := by
    intro p hp
    exact (hC₀ ⟨p, hp, rfl⟩).trans (le_max_left C₀ 0)
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := lag) (F' := dLag) (x₀ := (0 : ℝ)) (μ := volume)
      (s := Icc (-1 : ℝ) 1) (a := (0 : ℝ)) (b := T)
      (bound := fun _ : ℝ ↦ B)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun c ↦
        ((hlagCont c).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hlagCont 0).intervalIntegrable)
      (((hdCont 0).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun t ht c hc ↦
        hB (c, t) ⟨hc, uIoc_subset_uIcc ht⟩)
      continuousOn_const.intervalIntegrable
      (Eventually.of_forall fun t _ c _ ↦ hslice c t)
  have hlineEq (c : ℝ) : timeNlinPot V (u + c • v) = ∫ t in (0 : ℝ)..T, lag c t := by
    unfold timeNlinPot
    apply intervalIntegral.integral_congr
    intro t ht
    change V t ((u + c • v).toFun t) = lag c t
    rw [timeH1.toFun_add u (c • v) (by simpa only [uIcc_of_le hT] using ht),
      timeH1.toFun_smul c v (by simpa only [uIcc_of_le hT] using ht)]
  with_unfolding_all
    simpa only [dLag, zero_smul, add_zero] using
      hparam.2.congr_of_eventuallyEq (Eventually.of_forall fun c ↦ hlineEq c)

theorem timeNlin_euler
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (V : ℝ → X → ℝ) (G : ℝ → X → X)
    (hVcont : Continuous (fun p : ℝ × X ↦ V p.1 p.2))
    (hGcont : Continuous (fun p : ℝ × X ↦ G p.1 p.2))
    (hgrad : ∀ t x, HasFDerivAt (V t) (innerSL ℝ (G t x)) x)
    (u : timeH1 X T)
    (hmin : IsLocalMinOn (timeNlinAction A hA C hC V)
      (Calculus.Variation.EulerLagrange.sameTimeEnds u) u) :
    let F : ℝ → X := fun t ↦ G t (u.toFun t)
    IntegrableOn F (Icc (0 : ℝ) T) volume ∧
      ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
        2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
          ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0 := by
  dsimp only
  have hu : ContinuousOn u.toFun (Icc (0 : Real) T) :=
    u.continuousOn_toFun
  have hFcont : ContinuousOn (fun t ↦ G t (u.toFun t)) (Icc (0 : Real) T) := by
    apply hGcont.continuousOn.comp (continuousOn_id.prodMk hu)
    exact Set.mapsTo_univ _ _
  refine ⟨hFcont.integrableOn_Icc, ?_⟩
  intro v hv0 hvT
  exact DifferentialGeometry.Analysis.Calculus.Variation.weak_eulerLagrange_of_isLocalMin_of_hasDerivAt_integral
    hT.le A hA C hC hself (timeNlinPot V) u (fun t => G t (u.toFun t))
    (fun v => timeNlinPot_line hT.le V G hVcont hGcont hgrad u v)
    (by exact hmin) v hv0 hvT

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
end TimeSobolevNonlinearAction

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X]
variable {T : ℝ}

def timeCoeffPot
    (B : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ)
    (u : timeH1 X T) : ℝ :=
  Calculus.Variation.EulerLagrange.timeCoeffAction B u + timeNlinPot V u

omit [FiniteDimensional ℝ X] in
theorem coeffForce_norm
    (DB : X →L[ℝ] (X →L[ℝ] X)) (p : X) :
    ‖Calculus.Variation.EulerLagrange.coeffForce DB p‖ ≤ ‖DB‖ * ‖p‖ ^ 2 := by
  rw [← (InnerProductSpace.toDual ℝ X).norm_map]
  simp only [Calculus.Variation.EulerLagrange.coeffForce, (InnerProductSpace.toDual ℝ X).apply_symm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg DB) (sq_nonneg ‖p‖)) ?_
  intro w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply]
  calc
    ‖inner ℝ p ((DB w) p)‖ ≤ ‖p‖ * ‖(DB w) p‖ := norm_inner_le_norm _ _
    _ ≤ ‖p‖ * (‖DB w‖ * ‖p‖) := by
      gcongr
      exact (DB w).le_opNorm p
    _ ≤ ‖p‖ * ((‖DB‖ * ‖w‖) * ‖p‖) := by
      gcongr
      exact DB.le_opNorm w
    _ = (‖DB‖ * ‖p‖ ^ 2) * ‖w‖ := by ring

omit [FiniteDimensional ℝ X] in
private theorem coeffQuad_at
    (B : X → X →L[ℝ] X)
    (DB : X → X →L[ℝ] (X →L[ℝ] X))
    (x p w q : X) (c : ℝ)
    (hB : HasFDerivAt B (DB (x + c • w)) (x + c • w))
    (hself : IsSelfAdjoint (B (x + c • w))) :
    HasDerivAt
      (fun z : ℝ ↦
        inner ℝ (B (x + z • w) (p + z • q)) (p + z • q))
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

omit [FiniteDimensional ℝ X] in
theorem timeCoeff_line_on
    (hT : 0 ≤ T)
    (B : ℝ → X → X →L[ℝ] X)
    (DB : ℝ → X → X →L[ℝ] (X →L[ℝ] X))
    (u v : timeH1 X T)
    (hB_on : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        HasFDerivAt (B t) (DB t (u.toFun t + c • v.toFun t))
          (u.toFun t + c • v.toFun t))
    (hself_on : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        IsSelfAdjoint (B t (u.toFun t + c • v.toFun t)))
    (bound : ℝ → ℝ)
    (hmeas : ∀ᶠ c in nhds (0 : ℝ),
      AEStronglyMeasurable (Calculus.Variation.EulerLagrange.coeffLineLag B u v c)
        (volume.restrict (uIoc (0 : ℝ) T)))
    (hint : IntervalIntegrable (Calculus.Variation.EulerLagrange.coeffLineLag B u v 0) volume 0 T)
    (hdmeas : AEStronglyMeasurable (Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v 0)
      (volume.restrict (uIoc (0 : ℝ) T)))
    (hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1, ‖Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v c t‖ ≤ bound t)
    (hboundInt : IntervalIntegrable bound volume 0 T) :
    IntervalIntegrable (Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v 0) volume 0 T ∧
      HasDerivAt (fun c : ℝ ↦ Calculus.Variation.EulerLagrange.timeCoeffAction B (u + c • v))
        (∫ t in (0 : ℝ)..T, Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v 0 t) 0 := by
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun z : ℝ ↦ Calculus.Variation.EulerLagrange.coeffLineLag B u v z t)
          (Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v c t) c := by
    filter_upwards [hB_on, hself_on] with t hBt hst
    intro ht c hc
    have h := coeffQuad_at (B t) (DB t) (u.toFun t) (u.deriv t)
      (v.toFun t) (v.deriv t) c (hBt ht c hc) (hst ht c hc)
    simpa only [Calculus.Variation.EulerLagrange.coeffLineLag, Calculus.Variation.EulerLagrange.coeffLineDeriv, Calculus.Variation.EulerLagrange.coeffForce_apply] using h
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := Calculus.Variation.EulerLagrange.coeffLineLag B u v) (F' := Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u v)
      (x₀ := (0 : ℝ)) (μ := volume) (s := Icc (-1 : ℝ) 1)
      (a := (0 : ℝ)) (b := T) (bound := bound)
      (Icc_mem_nhds (by norm_num) (by norm_num)) hmeas hint hdmeas hbound
      hboundInt hdiff
  refine ⟨hparam.1, ?_⟩
  have hlineEq (c : ℝ) : Calculus.Variation.EulerLagrange.timeCoeffAction B (u + c • v) =
      ∫ t in (0 : ℝ)..T, Calculus.Variation.EulerLagrange.coeffLineLag B u v c t := by
    unfold Calculus.Variation.EulerLagrange.timeCoeffAction
    have hderiv : ⇑((u + c • v).deriv) =ᵐ[timeMeasure T]
        fun t ↦ u.deriv t + c • v.deriv t := by
      rw [timeH1.deriv_add, timeH1.deriv_smul]
      filter_upwards [Lp.coeFn_add u.deriv (c • v.deriv),
        Lp.coeFn_smul c v.deriv] with t hadd hsmul
      calc
        (u.deriv + c • v.deriv) t = u.deriv t + (c • v.deriv) t := by
          simpa only [Pi.add_apply] using hadd
        _ = u.deriv t + c • v.deriv t := congrArg (fun z ↦ u.deriv t + z)
          (by simpa only [Pi.smul_apply] using hsmul)
    have hderiv' : ⇑((u + c • v).deriv) =ᵐ[volume.restrict (uIoc (0 : ℝ) T)]
        fun t ↦ u.deriv t + c • v.deriv t := by
      have hsub : uIoc (0 : ℝ) T ⊆ Icc (0 : ℝ) T := by
        simpa only [uIcc_of_le hT] using
          (uIoc_subset_uIcc : uIoc (0 : ℝ) T ⊆ uIcc (0 : ℝ) T)
      have hm := hderiv.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))
      simpa only [timeMeasure] using hm
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hderiv', ae_restrict_mem measurableSet_uIoc] with t hd ht
    have ht' : t ∈ Icc (0 : ℝ) T := by
      simpa only [uIcc_of_le hT] using uIoc_subset_uIcc ht
    change inner ℝ (B t ((u + c • v).toFun t) ((u + c • v).deriv t))
      ((u + c • v).deriv t) = Calculus.Variation.EulerLagrange.coeffLineLag B u v c t
    rw [timeH1.toFun_add u (c • v) ht', timeH1.toFun_smul c v ht', hd]
    rfl
  exact hparam.2.congr_of_eventuallyEq (Eventually.of_forall hlineEq)

omit [FiniteDimensional ℝ X] in
private theorem coeffForce_cont : Continuous
    (fun q : (X →L[ℝ] (X →L[ℝ] X)) × X ↦ Calculus.Variation.EulerLagrange.coeffForce q.1 q.2) := by
  unfold Calculus.Variation.EulerLagrange.coeffForce
  fun_prop

omit [FiniteDimensional ℝ X] in
theorem timeCoeff_euler
    (hT : 0 < T)
    (B : ℝ → X → X →L[ℝ] X)
    (DB : ℝ → X → X →L[ℝ] (X →L[ℝ] X))
    (V : ℝ → X → ℝ) (G : ℝ → X → X)
    (hVcont : Continuous (fun p : ℝ × X ↦ V p.1 p.2))
    (hGcont : Continuous (fun p : ℝ × X ↦ G p.1 p.2))
    (hgrad : ∀ t x, HasFDerivAt (V t) (innerSL ℝ (G t x)) x)
    (u : timeH1 X T)
    (hA : AEStronglyMeasurable (fun t ↦ B t (u.toFun t)) (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖B t (u.toFun t)‖ ≤ (C : ℝ))
    (hDBm : AEStronglyMeasurable (fun t ↦ DB t (u.toFun t)) (timeMeasure T))
    (D : NNReal)
    (hD : ∀ᵐ t ∂timeMeasure T, ‖DB t (u.toFun t)‖ ≤ (D : ℝ))
    (hactInt : IntervalIntegrable
      (fun t ↦ inner ℝ (B t (u.toFun t) (u.deriv t)) (u.deriv t))
      volume 0 T)
    (scale : timeH1 X T → ℝ)
    (hscale : ∀ v, 0 < scale v)
    (lineBound : timeH1 X T → ℝ → ℝ)
    (hlineMeas : ∀ v, ∀ᶠ c in nhds (0 : ℝ),
      AEStronglyMeasurable (Calculus.Variation.EulerLagrange.coeffLineLag B u (scale v • v) c)
        (volume.restrict (uIoc (0 : ℝ) T)))
    (hdlineMeas : ∀ v,
      AEStronglyMeasurable (Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u (scale v • v) 0)
      (volume.restrict (uIoc (0 : ℝ) T)))
    (hB_on : ∀ v, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        HasFDerivAt
          (B t) (DB t (u.toFun t + c • (scale v • v).toFun t))
          (u.toFun t + c • (scale v • v).toFun t))
    (hself_on : ∀ v, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        IsSelfAdjoint (B t (u.toFun t + c • (scale v • v).toFun t)))
    (hlineDom : ∀ v, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
      ∀ c ∈ Icc (-1 : ℝ) 1,
        ‖Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u (scale v • v) c t‖ ≤ lineBound v t)
    (hlineInt : ∀ v, IntervalIntegrable (lineBound v) volume 0 T)
    (hmin : IsLocalMinOn (timeCoeffPot B V) (Calculus.Variation.EulerLagrange.sameTimeEnds u) u) :
    let A : ℝ → X →L[ℝ] X := fun t ↦ B t (u.toFun t)
    let F : ℝ → X := fun t ↦
      Calculus.Variation.EulerLagrange.coeffForce (DB t (u.toFun t)) (u.deriv t) + G t (u.toFun t)
    IntegrableOn F (Icc (0 : ℝ) T) volume ∧
      ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
        2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
          ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0 := by
  dsimp only
  have hline (v : timeH1 X T) :
      HasDerivAt (fun c : Real ↦ Calculus.Variation.EulerLagrange.timeCoeffAction B (u + c • (scale v • v)))
        (∫ t in (0 : Real)..T, Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u (scale v • v) 0 t) 0 ∧
      IntervalIntegrable
        (fun t : Real ↦ Calculus.Variation.EulerLagrange.coeffLineDeriv B DB u (scale v • v) 0 t) volume 0 T := by
    let w : timeH1 X T := scale v • v
    have hint : IntervalIntegrable (Calculus.Variation.EulerLagrange.coeffLineLag B u w 0) volume 0 T := by
      refine hactInt.congr ?_
      intro t _
      simp only [Calculus.Variation.EulerLagrange.coeffLineLag, w, zero_smul, add_zero]
    have h := timeCoeff_line_on hT.le B DB u w
      (by simpa only [w] using hB_on v)
      (by simpa only [w] using hself_on v)
      (lineBound v) (by simpa only [w] using hlineMeas v) hint
      (by simpa only [w] using hdlineMeas v)
      (by simpa only [w] using hlineDom v) (hlineInt v)
    exact ⟨h.2, h.1⟩
  have hpot (v : timeH1 X T) :
      HasDerivAt
        (fun c : Real ↦ ∫ t in (0 : Real)..T, V t ((u + c • (scale v • v)).toFun t))
        (∫ t in (0 : Real)..T,
          inner Real (G t (u.toFun t)) ((scale v • v).toFun t)) 0 :=
    timeNlinPot_line hT.le V G hVcont hGcont hgrad u (scale v • v)
  have hmin' : IsLocalMinOn
      (fun w => Calculus.Variation.EulerLagrange.timeCoeffAction B w + ∫ t in (0 : Real)..T, V t (w.toFun t))
      (Calculus.Variation.EulerLagrange.sameTimeEnds u) u := by
    change IsLocalMinOn (timeCoeffPot B V) (Calculus.Variation.EulerLagrange.sameTimeEnds u) u
    exact hmin
  have hFint : IntegrableOn
      (fun t => Calculus.Variation.EulerLagrange.coeffForce (DB t (u.toFun t)) (u.deriv t) + G t (u.toFun t))
      (Icc (0 : Real) T) volume := by
    let Fc : Real → X := fun t ↦ Calculus.Variation.EulerLagrange.coeffForce (DB t (u.toFun t)) (u.deriv t)
    let Fp : Real → X := fun t ↦ G t (u.toFun t)
    have hFcMeas : AEStronglyMeasurable Fc (timeMeasure T) := by
      have hp : AEStronglyMeasurable
          (fun t ↦ (DB t (u.toFun t), u.deriv t)) (timeMeasure T) :=
        hDBm.prodMk (Lp.aestronglyMeasurable u.deriv)
      have hc := (coeffForce_cont (X := X)).comp_aestronglyMeasurable hp
      simpa only [Fc] using hc
    have hsq : Integrable (fun t ↦ ‖u.deriv t‖ ^ 2) (timeMeasure T) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.deriv)).mp
        (Lp.memLp u.deriv)
    have hFc : Integrable Fc (timeMeasure T) := by
      refine Integrable.mono' (hsq.const_mul (D : Real)) hFcMeas ?_
      filter_upwards [hD] with t ht
      calc
        ‖Fc t‖ ≤ ‖DB t (u.toFun t)‖ * ‖u.deriv t‖ ^ 2 :=
          coeffForce_norm _ _
        _ ≤ (D : Real) * ‖u.deriv t‖ ^ 2 := by gcongr
    have hFpCont : ContinuousOn Fp (Icc (0 : Real) T) := by
      apply hGcont.continuousOn.comp (continuousOn_id.prodMk u.continuousOn_toFun)
      exact Set.mapsTo_univ _ _
    have hFp : Integrable Fp (timeMeasure T) := by
      change IntegrableOn Fp (Icc (0 : Real) T)
      exact hFpCont.integrableOn_Icc
    have hF := hFc.add hFp
    change IntegrableOn (fun t => Fc t + Fp t) (Icc (0 : Real) T) volume at hF
    simpa only [Fc, Fp] using hF
  constructor
  · exact hFint
  · intro v hv0 hvT
    exact (DifferentialGeometry.Analysis.Calculus.Variation.weak_eulerLagrange_of_isLocalMin_coefficientPotential
      hT B DB V G u hA C hC hDBm D hD hGcont v hv0 hvT (scale v) (hscale v)
      (hline v).1 (hline v).2 (hpot v) hmin').2

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
