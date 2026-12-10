module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import DifferentialGeometry.Analysis.Calculus.Variation.EulerLagrange.Defs
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.Basic

public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Calculus.Variation.EulerLagrange

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace Real X] [CompleteSpace X]
variable {T : Real}

theorem timeOp_inner_comm
    (A : Real → X →L[Real] X)
    (hA : AEStronglyMeasurable A (Parabolic.TimeSobolev.timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂Parabolic.TimeSobolev.timeMeasure T, ‖A t‖ ≤ (C : Real))
    (hself : ∀ᵐ t ∂Parabolic.TimeSobolev.timeMeasure T, IsSelfAdjoint (A t))
    (u v : Parabolic.TimeSobolev.timeL2 X T) :
    inner Real (Parabolic.TimeSobolev.timeOp A hA C hC u) v =
      inner Real u (Parabolic.TimeSobolev.timeOp A hA C hC v) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Parabolic.TimeSobolev.timeOp_apply_ae A hA C hC u,
    Parabolic.TimeSobolev.timeOp_apply_ae A hA C hC v, hself] with t hu hv ht
  rw [hu, hv]
  exact ht.isSymmetric (u t) (v t)

theorem timeQuad_line
    (A : Real → X →L[Real] X)
    (hA : AEStronglyMeasurable A (Parabolic.TimeSobolev.timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂Parabolic.TimeSobolev.timeMeasure T, ‖A t‖ ≤ (C : Real))
    (hself : ∀ᵐ t ∂Parabolic.TimeSobolev.timeMeasure T, IsSelfAdjoint (A t))
    (u v : Parabolic.TimeSobolev.timeL2 X T) :
    HasDerivAt (fun c : Real ↦ Parabolic.TimeSobolev.timeQuad A hA C hC (u + c • v))
      (2 * inner Real (Parabolic.TimeSobolev.timeOp A hA C hC u) v) 0 := by
  let L : Parabolic.TimeSobolev.timeL2 X T →L[Real] Parabolic.TimeSobolev.timeL2 X T := Parabolic.TimeSobolev.timeOp A hA C hC
  have huv : HasDerivAt (fun c : Real ↦ u + c • v) v 0 := by
    simpa only [id_eq, one_smul, zero_smul, add_zero] using
      ((hasDerivAt_id (0 : Real)).smul_const v).const_add u
  have hLuv : HasDerivAt (fun c : Real ↦ L (u + c • v)) (L v) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 huv
  have hinner := hLuv.inner Real huv
  have hsymm : inner Real (L v) u = inner Real (L u) v := by
    calc
      inner Real (L v) u = inner Real u (L v) := (real_inner_comm (L v) u).symm
      _ = inner Real (L u) v := by
        simpa only [L] using (timeOp_inner_comm A hA C hC hself u v).symm
  simpa only [Parabolic.TimeSobolev.timeQuad, L, zero_smul, add_zero, hsymm, two_mul] using hinner

theorem coeffForce_apply
    (DB : X →L[Real] (X →L[Real] X)) (p w : X) :
    inner Real (coeffForce DB p) w = inner Real ((DB w) p) p := by
  have h := congrArg (fun L : X →L[Real] Real ↦ L w)
    ((InnerProductSpace.toDual Real X).apply_symm_apply
      ((innerSL Real p).comp ((ContinuousLinearMap.apply Real X p).comp DB)))
  simpa only [coeffForce, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, real_inner_comm] using h


section CoeffLineIntegrability

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace Real Y]
  [FiniteDimensional Real Y]

theorem intervalIntegrable_coeffLineLag
    {L : Real} (hL : 0 ≤ L) (B : Real → Y → Y →L[Real] Y)
    (u v : Parabolic.TimeSobolev.timeH1 Y L) (C : NNReal)
    (hcont : ContinuousOn
      (fun q : Real × Real ↦ B q.2 (u.toFun q.2 + q.1 • v.toFun q.2))
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L))
    (hbound : ∀ q ∈ Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L,
      ‖B q.2 (u.toFun q.2 + q.1 • v.toFun q.2)‖ ≤ (C : Real)) :
    ∀ c ∈ Icc (-1 : Real) 1,
      IntervalIntegrable
        (fun r ↦ inner Real
          (B r ((u + c • v).toFun r) ((u + c • v).deriv r))
          ((u + c • v).deriv r)) volume 0 L := by
  intro c hc
  let wc : Parabolic.TimeSobolev.timeH1 Y L := u + c • v
  have hAc : ContinuousOn
      (fun r ↦ B r (u.toFun r + c • v.toFun r)) (Icc (0 : Real) L) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun r hr ↦ ⟨hc, hr⟩)
  have hAcMeas : AEStronglyMeasurable (fun r ↦ B r (wc.toFun r))
      (Parabolic.TimeSobolev.timeMeasure L) := by
    have heq : EqOn (fun r ↦ B r (u.toFun r + c • v.toFun r))
        (fun r ↦ B r (wc.toFun r)) (Icc (0 : Real) L) := by
      intro r hr
      simp only [wc, Parabolic.TimeSobolev.timeH1.toFun_add u (c • v) hr,
        Parabolic.TimeSobolev.timeH1.toFun_smul c v hr]
    simpa only [Parabolic.TimeSobolev.timeMeasure] using
      (hAc.congr heq.symm).aestronglyMeasurable measurableSet_Icc
  have hAcb : ∀ᵐ r ∂Parabolic.TimeSobolev.timeMeasure L, ‖B r (wc.toFun r)‖ ≤ (C : Real) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simp only [wc, Parabolic.TimeSobolev.timeH1.toFun_add u (c • v) hr,
      Parabolic.TimeSobolev.timeH1.toFun_smul c v hr]
    exact hbound (c, r) ⟨hc, hr⟩
  exact Parabolic.TimeSobolev.timeQuad_int (fun r ↦ B r (wc.toFun r))
    hAcMeas C hAcb hL wc.deriv

theorem eventually_aestronglyMeasurable_coeffLineLag
    {L : Real} (hL : 0 ≤ L) (B : Real → Y → Y →L[Real] Y)
    (u v : Parabolic.TimeSobolev.timeH1 Y L)
    (hcont : ContinuousOn
      (fun q : Real × Real ↦ B q.2 (u.toFun q.2 + q.1 • v.toFun q.2))
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)) :
    ∀ᶠ c in nhds (0 : Real), AEStronglyMeasurable
      (coeffLineLag B u v c) (volume.restrict (uIoc (0 : Real) L)) := by
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : Real) < 0)
    (by norm_num : (0 : Real) < 1)] with c hc
  have hAc : ContinuousOn
      (fun r ↦ B r (u.toFun r + c • v.toFun r)) (Icc (0 : Real) L) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun r hr ↦ ⟨hc, hr⟩)
  have hAcMeas : AEStronglyMeasurable
      (fun r ↦ B r (u.toFun r + c • v.toFun r)) (Parabolic.TimeSobolev.timeMeasure L) := by
    simpa only [Parabolic.TimeSobolev.timeMeasure] using
      hAc.aestronglyMeasurable measurableSet_Icc
  have hpMeas : AEStronglyMeasurable
      (fun r ↦ u.deriv r + c • v.deriv r) (Parabolic.TimeSobolev.timeMeasure L) :=
    (Lp.aestronglyMeasurable u.deriv).add
      ((Lp.aestronglyMeasurable v.deriv).const_smul c)
  have heval : Continuous (fun q : (Y →L[Real] Y) × Y ↦ q.1 q.2) := by
    fun_prop
  have hinner : Continuous (fun q : Y × Y ↦ inner Real q.1 q.2) := by
    fun_prop
  have hm := hinner.comp_aestronglyMeasurable
    (AEStronglyMeasurable.prodMk
      (heval.comp_aestronglyMeasurable
        (AEStronglyMeasurable.prodMk hAcMeas hpMeas)) hpMeas)
  simp only [Parabolic.TimeSobolev.timeMeasure] at hm
  rw [uIoc_of_le hL, restrict_Ioc_eq_restrict_Icc]
  refine hm.congr (Eventually.of_forall fun r ↦ ?_)
  rfl

end CoeffLineIntegrability

end DifferentialGeometry.Analysis.Calculus.Variation.EulerLagrange

namespace DifferentialGeometry.Analysis.Calculus.Variation

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace Real X] [CompleteSpace X]
variable {T : Real}

theorem hasDerivAt_integral_of_continuousOn
    {L : Real} (hL : 0 ≤ L) (lag dLag : Real → Real → Real)
    (hlagJoint : ContinuousOn (fun q : Real × Real ↦ lag q.1 q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L))
    (hdJoint : ContinuousOn (fun q : Real × Real ↦ dLag q.1 q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L))
    (hslice : ∀ c r, c ∈ Icc (-1 : Real) 1 → r ∈ Icc (0 : Real) L →
      HasDerivAt (fun z : Real ↦ lag z r) (dLag c r) c) :
    (∀ c ∈ Icc (-1 : Real) 1,
      IntervalIntegrable (lag c) volume 0 L) ∧
      IntervalIntegrable (dLag 0) volume 0 L ∧
        HasDerivAt (fun c : Real ↦ ∫ r in (0 : Real)..L, lag c r)
          (∫ r in (0 : Real)..L, dLag 0 r) 0 := by
  let K : Set (Real × Real) :=
    Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L
  have hlagInt : ∀ c ∈ Icc (-1 : Real) 1,
      IntervalIntegrable (lag c) volume 0 L := by
    intro c hc
    have hs : ContinuousOn (lag c) (Icc (0 : Real) L) := by
      with_unfolding_all
        exact hlagJoint.comp (continuousOn_const.prodMk continuousOn_id)
          (fun r hr ↦ ⟨hc, hr⟩)
    exact ContinuousOn.intervalIntegrable_of_Icc hL hs
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hKcompact.bddAbove_image hdJoint.norm
  let C : Real := max C₀ 0
  have hC : ∀ q ∈ K, ‖dLag q.1 q.2‖ ≤ C := by
    intro q hq
    exact (hC₀ ⟨q, hq, rfl⟩).trans (le_max_left C₀ 0)
  refine ⟨hlagInt, ?_⟩
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := lag) (F' := dLag) (x₀ := (0 : Real)) (μ := volume)
      (s := Icc (-1 : Real) 1) (a := (0 : Real)) (b := L)
      (bound := fun _ : Real ↦ C)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (by
        filter_upwards [Icc_mem_nhds (by norm_num : (-1 : Real) < 0)
          (by norm_num : (0 : Real) < 1)] with c hc
        exact (hlagInt c hc).def'.aestronglyMeasurable)
      (hlagInt 0 (by norm_num))
      (by
        have hs : ContinuousOn (dLag 0) (Icc (0 : Real) L) := by
          with_unfolding_all
            exact hdJoint.comp (continuousOn_const.prodMk continuousOn_id)
              (fun r hr ↦ ⟨by norm_num, hr⟩)
        exact (hs.mono (by
          simpa only [uIcc_of_le hL] using
            (uIoc_subset_uIcc : uIoc (0 : Real) L ⊆ uIcc (0 : Real) L)))
          |>.aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun r hr c hc ↦
        hC (c, r) ⟨hc, by
          simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr⟩)
      continuousOn_const.intervalIntegrable
      (Eventually.of_forall fun r hr c hc ↦
        hslice c r hc (by
          simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hr))

theorem continuousOn_zero_slice
    {Y : Type*} [TopologicalSpace Y] {L : Real}
    {f : Real × Real → Y}
    (hf : ContinuousOn f
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)) :
    ContinuousOn (fun r : Real ↦ f (0, r)) (Icc (0 : Real) L) := by
  exact hf.comp' (continuousOn_const.prodMk continuousOn_id)
    (fun _ hr ↦ ⟨by norm_num, hr⟩)

theorem weak_eulerLagrange_of_isLocalMin_of_hasDerivAt
    (hT : 0 ≤ T)
    (A : Real → X →L[Real] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : Real))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (P : timeH1 X T → Real) (u : timeH1 X T) (F : timeL2 X T)
    (hP : ∀ v : timeH1 X T,
      HasDerivAt (fun c : Real ↦ P (u + c • v)) (inner Real F v.toFunL2) 0)
    (hmin : IsLocalMinOn (fun w => timeQuad A hA C hC w.deriv + P w)
      (EulerLagrange.sameTimeEnds u) u)
    (v : timeH1 X T) (hv0 : v.initial = 0) (hvT : v.toFun T = 0) :
    2 * inner Real (timeOp A hA C hC u.deriv) v.deriv +
      inner Real F v.toFunL2 = 0 := by
  let line : Real → timeH1 X T := fun c ↦ u + c • v
  have hline0 : line 0 = u := by simp only [line, zero_smul, add_zero]
  have hmaps : univ ⊆ line ⁻¹' EulerLagrange.sameTimeEnds u := by
    intro c _
    constructor
    · simp only [line, timeH1.initial_add, timeH1.initial_smul, hv0, smul_zero,
        add_zero]
    · change (u + c • v).toFun T = u.toFun T
      rw [timeH1.toFun_add u (c • v) ⟨hT, le_rfl⟩,
        timeH1.toFun_smul c v ⟨hT, le_rfl⟩, hvT, smul_zero, add_zero]
  have hscalar : IsLocalMin
      (fun c : Real => timeQuad A hA C hC ((u + c • v).deriv) + P (u + c • v)) 0 := by
    rw [← isLocalMinOn_univ_iff]
    have hmin' : IsLocalMinOn
        (fun w => timeQuad A hA C hC w.deriv + P w)
        (EulerLagrange.sameTimeEnds u) (line 0) := by
      simpa only [hline0] using hmin
    exact hmin'.comp_continuousOn hmaps
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (mem_univ (0 : Real))
  have hkin : HasDerivAt
      (fun c : Real => timeQuad A hA C hC ((u + c • v).deriv))
      (2 * inner Real (timeOp A hA C hC u.deriv) v.deriv) 0 := by
    simpa only [timeH1.deriv_add, timeH1.deriv_smul] using
      EulerLagrange.timeQuad_line A hA C hC hself u.deriv v.deriv
  have hpot := hP v
  have henergy : HasDerivAt
      (fun c : Real => timeQuad A hA C hC ((u + c • v).deriv) + P (u + c • v))
      (2 * inner Real (timeOp A hA C hC u.deriv) v.deriv +
        inner Real F v.toFunL2) 0 :=
    hkin.add hpot
  have hzero := hscalar.deriv_eq_zero
  rw [henergy.deriv] at hzero
  exact hzero

theorem weak_eulerLagrange_of_isLocalMin
    (hT : 0 ≤ T)
    (A : Real → X →L[Real] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : Real))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (P : timeH1 X T → Real) (u : timeH1 X T) (F : timeL2 X T)
    (hP : HasFDerivAt P ((innerSL Real F).comp (timeH1.toTimeL2 X T)) u)
    (hmin : IsLocalMinOn (fun w => timeQuad A hA C hC w.deriv + P w)
      (EulerLagrange.sameTimeEnds u) u)
    (v : timeH1 X T) (hv0 : v.initial = 0) (hvT : v.toFun T = 0) :
    2 * inner Real (timeOp A hA C hC u.deriv) v.deriv +
      inner Real F v.toFunL2 = 0 := by
  refine weak_eulerLagrange_of_isLocalMin_of_hasDerivAt hT A hA C hC hself P u F ?_ hmin v hv0 hvT
  intro v
  let line : Real → timeH1 X T := fun c ↦ u + c • v
  have hline0 : line 0 = u := by simp only [line, zero_smul, add_zero]
  have hline : HasDerivAt line v 0 := by
    simpa only [line, id_eq, one_smul, zero_smul, add_zero] using
      ((hasDerivAt_id (0 : Real)).smul_const v).const_add u
  have hP' : HasFDerivAt P ((innerSL Real F).comp (timeH1.toTimeL2 X T)) (line 0) := by
    simpa only [hline0] using hP
  have hcomp := hP'.comp_hasDerivAt 0 hline
  change HasDerivAt (P ∘ line) (inner Real F v.toFunL2) 0
  simpa only [ContinuousLinearMap.comp_apply, timeH1.toTimeL2_apply,
    innerSL_apply_apply] using hcomp

theorem weak_eulerLagrange_of_isLocalMin_of_hasDerivAt_integral
    (hT : 0 ≤ T)
    (A : Real → X →L[Real] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : Real))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (P : timeH1 X T → Real) (u : timeH1 X T) (f : Real → X)
    (hP : ∀ v : timeH1 X T,
      HasDerivAt (fun c : Real ↦ P (u + c • v))
        (∫ t in (0 : Real)..T, inner Real (f t) (v.toFun t)) 0)
    (hmin : IsLocalMinOn (fun w => timeQuad A hA C hC w.deriv + P w)
      (EulerLagrange.sameTimeEnds u) u)
    (v : timeH1 X T) (hv0 : v.initial = 0) (hvT : v.toFun T = 0) :
    2 * inner Real (timeOp A hA C hC u.deriv) v.deriv +
      ∫ t in Icc (0 : Real) T, inner Real (f t) (v.toFun t) = 0 := by
  let line : Real → timeH1 X T := fun c ↦ u + c • v
  have hline0 : line 0 = u := by simp only [line, zero_smul, add_zero]
  have hmaps : univ ⊆ line ⁻¹' EulerLagrange.sameTimeEnds u := by
    intro c _
    constructor
    · simp only [line, timeH1.initial_add, timeH1.initial_smul, hv0, smul_zero,
        add_zero]
    · change (u + c • v).toFun T = u.toFun T
      rw [timeH1.toFun_add u (c • v) ⟨hT, le_rfl⟩,
        timeH1.toFun_smul c v ⟨hT, le_rfl⟩, hvT, smul_zero, add_zero]
  have hscalar : IsLocalMin
      (fun c : Real => timeQuad A hA C hC ((u + c • v).deriv) + P (u + c • v)) 0 := by
    rw [← isLocalMinOn_univ_iff]
    have hmin' : IsLocalMinOn
        (fun w => timeQuad A hA C hC w.deriv + P w)
        (EulerLagrange.sameTimeEnds u) (line 0) := by
      simpa only [hline0] using hmin
    exact hmin'.comp_continuousOn hmaps
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (mem_univ (0 : Real))
  have hkin : HasDerivAt
      (fun c : Real => timeQuad A hA C hC ((u + c • v).deriv))
      (2 * inner Real (timeOp A hA C hC u.deriv) v.deriv) 0 := by
    simpa only [timeH1.deriv_add, timeH1.deriv_smul] using
      EulerLagrange.timeQuad_line A hA C hC hself u.deriv v.deriv
  have hpot := hP v
  have henergy : HasDerivAt
      (fun c : Real => timeQuad A hA C hC ((u + c • v).deriv) + P (u + c • v))
      (2 * inner Real (timeOp A hA C hC u.deriv) v.deriv +
        ∫ t in (0 : Real)..T, inner Real (f t) (v.toFun t)) 0 :=
    hkin.add hpot
  have hzero := hscalar.deriv_eq_zero
  rw [henergy.deriv] at hzero
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  exact hzero

theorem weak_eulerLagrange_of_isLocalMin_coefficientPotential
    (hT : 0 < T)
    (B : Real → X → X →L[Real] X)
    (DB : Real → X → X →L[Real] (X →L[Real] X))
    (V : Real → X → Real) (G : Real → X → X) (u : timeH1 X T)
    (hA : AEStronglyMeasurable (fun t ↦ B t (u.toFun t)) (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖B t (u.toFun t)‖ ≤ (C : Real))
    (hDBm : AEStronglyMeasurable (fun t ↦ DB t (u.toFun t)) (timeMeasure T))
    (D : NNReal)
    (hD : ∀ᵐ t ∂timeMeasure T, ‖DB t (u.toFun t)‖ ≤ (D : Real))
    (hGcont : Continuous (fun p : Real × X ↦ G p.1 p.2))
    (v : timeH1 X T) (hv0 : v.initial = 0) (hvT : v.toFun T = 0)
    (r : Real) (hr : 0 < r)
    (hcoeff : HasDerivAt (fun c : Real ↦ EulerLagrange.timeCoeffAction B (u + c • (r • v)))
      (∫ t in (0 : Real)..T, EulerLagrange.coeffLineDeriv B DB u (r • v) 0 t) 0)
    (hcoeffInt : IntervalIntegrable
      (fun t : Real ↦ EulerLagrange.coeffLineDeriv B DB u (r • v) 0 t) volume 0 T)
    (hpot : HasDerivAt
      (fun c : Real ↦ ∫ t in (0 : Real)..T, V t ((u + c • (r • v)).toFun t))
      (∫ t in (0 : Real)..T, inner Real (G t (u.toFun t)) ((r • v).toFun t)) 0)
    (hmin : IsLocalMinOn
      (fun w => EulerLagrange.timeCoeffAction B w + ∫ t in (0 : Real)..T, V t (w.toFun t))
      (EulerLagrange.sameTimeEnds u) u) :
    let F : Real → X := fun t ↦
      EulerLagrange.coeffForce (DB t (u.toFun t)) (u.deriv t) + G t (u.toFun t)
    IntegrableOn F (Icc (0 : Real) T) volume ∧
      2 * inner Real (timeOp (fun t ↦ B t (u.toFun t)) hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) T, inner Real (F t) (v.toFun t) = 0 := by
  dsimp only
  let A : Real → X →L[Real] X := fun t ↦ B t (u.toFun t)
  let Fc : Real → X := fun t ↦ EulerLagrange.coeffForce (DB t (u.toFun t)) (u.deriv t)
  let Fp : Real → X := fun t ↦ G t (u.toFun t)
  let F : Real → X := fun t ↦ Fc t + Fp t
  have hFcMeas : AEStronglyMeasurable Fc (timeMeasure T) := by
    have hp : AEStronglyMeasurable
        (fun t ↦ (DB t (u.toFun t), u.deriv t)) (timeMeasure T) :=
      hDBm.prodMk (Lp.aestronglyMeasurable u.deriv)
    have hc : Continuous (fun q : (X →L[Real] (X →L[Real] X)) × X ↦
        EulerLagrange.coeffForce q.1 q.2) := by
      unfold EulerLagrange.coeffForce
      fun_prop
    simpa only [Fc] using hc.comp_aestronglyMeasurable hp
  have hsq : Integrable (fun t ↦ ‖u.deriv t‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.deriv)).mp
      (Lp.memLp u.deriv)
  have hcoeffForce_norm : ∀ (DB : X →L[Real] (X →L[Real] X)) (p : X),
      ‖EulerLagrange.coeffForce DB p‖ ≤ ‖DB‖ * ‖p‖ ^ 2 := by
    intro DB p
    rw [← (InnerProductSpace.toDual Real X).norm_map]
    simp only [EulerLagrange.coeffForce, (InnerProductSpace.toDual Real X).apply_symm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg DB) (sq_nonneg ‖p‖)) ?_
    intro w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply]
    calc
      ‖inner Real p ((DB w) p)‖ ≤ ‖p‖ * ‖(DB w) p‖ := norm_inner_le_norm _ _
      _ ≤ ‖p‖ * (‖DB w‖ * ‖p‖) := by
        gcongr
        exact (DB w).le_opNorm p
      _ ≤ ‖p‖ * ((‖DB‖ * ‖w‖) * ‖p‖) := by
        gcongr
        exact DB.le_opNorm w
      _ = (‖DB‖ * ‖p‖ ^ 2) * ‖w‖ := by ring
  have hFc : Integrable Fc (timeMeasure T) := by
    refine Integrable.mono' (hsq.const_mul (D : Real)) hFcMeas ?_
    filter_upwards [hD] with t ht
    calc
      ‖Fc t‖ ≤ ‖DB t (u.toFun t)‖ * ‖u.deriv t‖ ^ 2 :=
        hcoeffForce_norm _ _
      _ ≤ (D : Real) * ‖u.deriv t‖ ^ 2 := by gcongr
  have huCont := u.continuousOn_toFun
  have hFpCont : ContinuousOn Fp (Icc (0 : Real) T) := by
    apply hGcont.continuousOn.comp (continuousOn_id.prodMk huCont)
    exact Set.mapsTo_univ _ _
  have hFp : Integrable Fp (timeMeasure T) := by
    change IntegrableOn Fp (Icc (0 : Real) T)
    exact hFpCont.integrableOn_Icc
  have hF : Integrable F (timeMeasure T) := hFc.add hFp
  change IntegrableOn F (Icc (0 : Real) T) at hF
  refine ⟨by simpa only [F, Fc, Fp] using hF, ?_⟩
  let w : timeH1 X T := r • v
  have hw0 : w.initial = 0 := by
    simp only [w, timeH1.initial_smul, hv0, smul_zero]
  have hwT : w.toFun T = 0 := by
    simp only [w]
    rw [timeH1.toFun_smul r v ⟨hT.le, le_rfl⟩, hvT, smul_zero]
  let line : Real → timeH1 X T := fun c ↦ u + c • w
  have hline0 : line 0 = u := by simp only [line, zero_smul, add_zero]
  have hmaps : univ ⊆ line ⁻¹' EulerLagrange.sameTimeEnds u := by
    intro c _
    constructor
    · simp only [line, timeH1.initial_add, timeH1.initial_smul, hw0, smul_zero,
        add_zero]
    · change (u + c • w).toFun T = u.toFun T
      rw [timeH1.toFun_add u (c • w) ⟨hT.le, le_rfl⟩,
        timeH1.toFun_smul c w ⟨hT.le, le_rfl⟩, hwT, smul_zero, add_zero]
  have hscalar : IsLocalMin
      (fun c : Real => EulerLagrange.timeCoeffAction B (u + c • w) +
        ∫ t in (0 : Real)..T, V t ((u + c • w).toFun t)) 0 := by
    rw [← isLocalMinOn_univ_iff]
    have hmin' : IsLocalMinOn
        (fun w => EulerLagrange.timeCoeffAction B w + ∫ t in (0 : Real)..T, V t (w.toFun t))
        (EulerLagrange.sameTimeEnds u) (line 0) := by
      simpa only [hline0] using hmin
    exact hmin'.comp_continuousOn hmaps
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (mem_univ (0 : Real))
  have hcoeff0 := hcoeff
  have hpot0 := hpot
  have henergy : HasDerivAt
      (fun c : Real => EulerLagrange.timeCoeffAction B (u + c • w) +
        ∫ t in (0 : Real)..T, V t ((u + c • w).toFun t))
      ((∫ t in (0 : Real)..T, EulerLagrange.coeffLineDeriv B DB u w 0 t) +
        ∫ t in (0 : Real)..T, inner Real (Fp t) (w.toFun t)) 0 := by
    have h := hcoeff0.add hpot0
    convert h using 1
  have hzero := hscalar.deriv_eq_zero
  rw [henergy.deriv] at hzero
  have hFpPair : IntervalIntegrable (fun t ↦ inner Real (Fp t) (w.toFun t))
      volume 0 T := by
    have hc : ContinuousOn (fun t ↦ inner Real (Fp t) (w.toFun t))
        (uIcc (0 : Real) T) := by
      simpa only [uIcc_of_le hT.le] using hFpCont.inner w.continuousOn_toFun
    exact hc.intervalIntegrable
  have hmomPair : IntervalIntegrable
      (fun t ↦ 2 * inner Real (A t (u.deriv t)) (w.deriv t)) volume 0 T := by
    have hmomTime : Integrable
        (fun t ↦ 2 * inner Real (A t (u.deriv t)) (w.deriv t))
        (timeMeasure T) := by
      refine ((L2.integrable_inner (timeOp A hA C hC u.deriv) w.deriv).const_mul 2).congr ?_
      filter_upwards [timeOp_apply_ae A hA C hC u.deriv] with t ht
      rw [ht]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    change IntegrableOn
      (fun t ↦ 2 * inner Real (A t (u.deriv t)) (w.deriv t)) (Icc (0 : Real) T)
      at hmomTime
    exact hmomTime
  have hFcPair : IntervalIntegrable (fun t ↦ inner Real (Fc t) (w.toFun t))
      volume 0 T := by
    have hd := hcoeffInt
    have hsum : IntervalIntegrable
        (fun t ↦ inner Real (Fc t) (w.toFun t) +
          2 * inner Real (A t (u.deriv t)) (w.deriv t)) volume 0 T := by
      refine hd.congr ?_
      intro t _
      simp only [EulerLagrange.coeffLineDeriv, Fc, A, w, zero_smul, add_zero]
    simpa only [add_sub_cancel_right] using hsum.sub hmomPair
  have hsplit :
      (∫ t in (0 : Real)..T, EulerLagrange.coeffLineDeriv B DB u w 0 t) =
        (∫ t in (0 : Real)..T, inner Real (Fc t) (w.toFun t)) +
          ∫ t in (0 : Real)..T,
            2 * inner Real (A t (u.deriv t)) (w.deriv t) := by
    rw [← intervalIntegral.integral_add hFcPair hmomPair]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [EulerLagrange.coeffLineDeriv, Fc, A, zero_smul, add_zero]
  rw [hsplit] at hzero
  have hmom :
      2 * inner Real (timeOp A hA C hC u.deriv) w.deriv =
        ∫ t in (0 : Real)..T,
          2 * inner Real (A t (u.deriv t)) (w.deriv t) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [timeOp_apply_ae A hA C hC u.deriv] with t ht
    rw [ht]
  have hforceSplit :
      (∫ t in (0 : Real)..T, inner Real (F t) (w.toFun t)) =
        (∫ t in (0 : Real)..T, inner Real (Fc t) (w.toFun t)) +
          ∫ t in (0 : Real)..T, inner Real (Fp t) (w.toFun t) := by
    rw [← intervalIntegral.integral_add hFcPair hFpPair]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [F, inner_add_left]
  have hscaled :
      2 * inner Real (timeOp A hA C hC u.deriv) w.deriv +
        ∫ t in Icc (0 : Real) T, inner Real (F t) (w.toFun t) = 0 := by
    rw [hmom, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT.le, hforceSplit]
    linarith
  have hw : w = r • v := rfl
  rw [hw, timeH1.deriv_smul, real_inner_smul_right] at hscaled
  have hforceScale :
      (∫ t in Icc (0 : Real) T, inner Real (F t) ((r • v).toFun t)) =
        r * ∫ t in Icc (0 : Real) T, inner Real (F t) (v.toFun t) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [timeH1.toFun_smul r v ht]
    simp only [real_inner_smul_right]
  rw [hforceScale] at hscaled
  nlinarith [hr]

end DifferentialGeometry.Analysis.Calculus.Variation

end
