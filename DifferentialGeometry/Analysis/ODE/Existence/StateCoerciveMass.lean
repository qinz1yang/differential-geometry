module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.ODE.Existence.GlobalLipschitzAffine
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.PicardIntegral

@[expose] public section

noncomputable section

open Set Metric
open DifferentialGeometry.Analysis.Calculus
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis.ODE

theorem coerciveMassODE_exists
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    {mass : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {resid : ℝ → V → (V →L[ℝ] ℝ)} {T c A : ℝ} {L : ℝ≥0}
    (hT : 0 < T) (hc : 0 < c) (hA : 0 ≤ A)
    (hmass : ContinuousOn mass (Icc (0 : ℝ) T))
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      c * ‖v‖ * ‖v‖ ≤ mass t v v)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (resid t))
    (hcont : ∀ v : V, ContinuousOn (fun t => resid t v) (Icc (0 : ℝ) T))
    (haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖resid t v‖ ≤ A + (L : ℝ) * ‖v‖)
    (v₀ : V) :
    let hco : ∀ t ∈ Icc (0 : ℝ) T, IsCoercive (mass t) := fun t ht =>
      ⟨c, hc, hcoer t ht⟩
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
        HasDerivWithinAt γ
          ((hco t ⟨ht.1, le_of_lt ht.2⟩).sharpCLM (resid t (γ t)))
          (Ici (0 : ℝ)) t := by
  classical
  dsimp only
  let hco : ∀ t ∈ Icc (0 : ℝ) T, IsCoercive (mass t) := fun t ht =>
    ⟨c, hc, hcoer t ht⟩
  let cinv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let K : ℝ≥0 := cinv * L
  let f : ℝ → V → V := fun t v =>
    if ht : t ∈ Icc (0 : ℝ) T then
      (hco t ht).sharpCLM (resid t v)
    else 0
  have hsharp_norm : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(hco t ht).sharpCLM‖ ≤ c⁻¹ := by
    intro t ht
    exact (hco t ht).sharpCLM_norm_le hc (hcoer t ht)
  have hlip_f : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (f t) := by
    intro t ht
    have hsharp : LipschitzWith ‖(hco t ht).sharpCLM‖₊
        (hco t ht).sharpCLM := (hco t ht).sharpCLM.lipschitzWith
    have hcomp := hsharp.comp (hlip t ht)
    have hnorm_nn : ‖(hco t ht).sharpCLM‖₊ ≤ cinv := by
      exact_mod_cast hsharp_norm t ht
    have hKL : ‖(hco t ht).sharpCLM‖₊ * L ≤ K := by
      simpa only [K, mul_comm] using mul_le_mul_left hnorm_nn L
    rw [show f t = (hco t ht).sharpCLM ∘ resid t by
      funext v
      simp only [f, dite_eq_left ht, Function.comp_apply]]
    exact hcomp.weaken hKL
  have hsharp_cont : Continuous
      (fun t : Icc (0 : ℝ) T => (hco t t.2).sharpCLM) := by
    exact IsCoercive.sharpCLM_cont_sub mass hmass hco
  have hcont_f : ∀ v : V, ContinuousOn (fun t => f t v) (Icc (0 : ℝ) T) := by
    intro v
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : Continuous (fun t : Icc (0 : ℝ) T => resid t v) :=
      (hcont v).domRestrict
    have happ := hsharp_cont.clm_apply hres
    convert happ using 1
    ext t
    simp only [f, Set.domRestrict_apply, dite_eq_left t.property]
  have haff_f : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖f t v‖ ≤ c⁻¹ * A + (K : ℝ) * ‖v‖ := by
    intro t ht v
    have hop := ContinuousLinearMap.le_opNorm
      (hco t ht).sharpCLM (resid t v)
    have hcnn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    calc
      ‖f t v‖ = ‖(hco t ht).sharpCLM (resid t v)‖ := by
        simp only [f, dite_eq_left ht]
      _ ≤ ‖(hco t ht).sharpCLM‖ * ‖resid t v‖ := hop
      _ ≤ c⁻¹ * (A + (L : ℝ) * ‖v‖) :=
        mul_le_mul (hsharp_norm t ht) (haff t ht v) (norm_nonneg _) hcnn
      _ = c⁻¹ * A + (K : ℝ) * ‖v‖ := by
        simp only [K, NNReal.coe_mul]
        rw [show (cinv : ℝ) = c⁻¹ from rfl, mul_add, mul_assoc]
  have hA' : 0 ≤ c⁻¹ * A := mul_nonneg (inv_nonneg.mpr hc.le) hA
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound
      (E := V) (f := f) hT hA' hlip_f hcont_f haff_f v₀
  refine ⟨γ, hγ0, hγcont, ?_⟩
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1, le_of_lt ht.2⟩
  simpa only [f, dite_eq_left ht'] using hγderiv t ht

theorem coerOn_of_lip
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V → V →L[ℝ] V →L[ℝ] ℝ) {c R : ℝ} {K : ℝ≥0}
    (hR : 0 ≤ R)
    (hB_lip : LipschitzOnWith K B (closedBall (0 : V) R))
    (hB_zero : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ B 0 v v)
    (hKR : (K : ℝ) * R ≤ c / 2) :
    ∀ u ∈ closedBall (0 : V) R, ∀ v : V,
      (c / 2) * ‖v‖ * ‖v‖ ≤ B u v v := by
  intro u hu v
  have hzero : (0 : V) ∈ closedBall (0 : V) R :=
    mem_closedBall_self hR
  have huR : ‖u‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hu
  have hdiff : ‖B u - B 0‖ ≤ (K : ℝ) * R := by
    calc
      ‖B u - B 0‖ ≤ (K : ℝ) * ‖u‖ := by
        simpa only [dist_eq_norm, sub_zero] using
          hB_lip.dist_le_mul u hu 0 hzero
      _ ≤ (K : ℝ) * R :=
        mul_le_mul_of_nonneg_left huR K.coe_nonneg
  let D : V →L[ℝ] V →L[ℝ] ℝ := B u - B 0
  have habs : |D v v| ≤ (c / 2) * ‖v‖ * ‖v‖ := by
    calc
      |D v v| = ‖D v v‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖D v‖ * ‖v‖ := (D v).le_opNorm v
      _ ≤ (‖D‖ * ‖v‖) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right (D.le_opNorm v) (norm_nonneg v)
      _ ≤ (((K : ℝ) * R) * ‖v‖) * ‖v‖ := by
        gcongr
      _ ≤ ((c / 2) * ‖v‖) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKR (norm_nonneg v)) (norm_nonneg v)
      _ = (c / 2) * ‖v‖ * ‖v‖ := rfl
  have hDlow : -((c / 2) * ‖v‖ * ‖v‖) ≤ D v v :=
    neg_le_of_abs_le habs
  have heval : B u v v = B 0 v v + D v v := by
    simp only [D, sub_apply]
    ring
  rw [heval]
  calc
    (c / 2) * ‖v‖ * ‖v‖ =
        c * ‖v‖ * ‖v‖ - (c / 2) * ‖v‖ * ‖v‖ := by ring
    _ ≤ B 0 v v + D v v := add_le_add (hB_zero v) hDlow

theorem exists_state_mass_solution
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    {mass : ℝ → V → V →L[ℝ] V →L[ℝ] ℝ}
    {resid : ℝ → V → (V →L[ℝ] ℝ)}
    {T R c A : ℝ} {Km Kr : ℝ≥0}
    (hT : 0 < T) (hR : 0 < R) (hc : 0 < c) (hA : 0 ≤ A)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ closedBall (0 : V) R, ∀ v : V,
        c * ‖v‖ * ‖v‖ ≤ mass t u v v)
    (hmass_lip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzOnWith Km (mass t) (closedBall (0 : V) R))
    (hmass_time : ∀ u ∈ closedBall (0 : V) R,
      ContinuousOn (fun t ↦ mass t u) (Icc (0 : ℝ) T))
    (hres_lip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzOnWith Kr (resid t) (closedBall (0 : V) R))
    (hres_time : ∀ u ∈ closedBall (0 : V) R,
      ContinuousOn (fun t ↦ resid t u) (Icc (0 : ℝ) T))
    (hres_bound : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ closedBall (0 : V) R, ‖resid t u‖ ≤ A) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      ∃ γ : ℝ → V, γ 0 = 0 ∧ ContinuousOn γ (Icc (0 : ℝ) τ) ∧
        (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ closedBall (0 : V) R) ∧
        ∃ velocity : ℝ → V,
          (∀ t, t ∈ Icc (0 : ℝ) τ →
            HasDerivWithinAt γ (velocity t) (Icc (0 : ℝ) τ) t) ∧
          ∀ t, t ∈ Icc (0 : ℝ) τ →
            mass t (γ t) (velocity t) = resid t (γ t) := by
  classical
  let cinv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let An : ℝ≥0 := ⟨A, hA⟩
  let Lf : ℝ≥0 := cinv * An
  let Kf : ℝ≥0 := cinv * Kr + cinv * (Km * (cinv * An))
  have hKfcoe : (Kf : ℝ) =
      c⁻¹ * (Kr : ℝ) + c⁻¹ * ((Km : ℝ) * (c⁻¹ * A)) := by
    with_unfolding_all rfl
  let τ : ℝ := min T (R / ((Lf : ℝ) + 1))
  have hden : 0 < (Lf : ℝ) + 1 := by positivity
  have hτ : 0 < τ := lt_min hT (div_pos hR hden)
  have hτT : τ ≤ T := min_le_left _ _
  have hτR : τ ≤ R / ((Lf : ℝ) + 1) := min_le_right _ _
  have hLfR : (Lf : ℝ) * τ ≤ R := by
    calc
      (Lf : ℝ) * τ ≤ (Lf : ℝ) * (R / ((Lf : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_left hτR Lf.coe_nonneg
      _ = ((Lf : ℝ) / ((Lf : ℝ) + 1)) * R := by ring
      _ ≤ 1 * R := by
        apply mul_le_mul_of_nonneg_right _ hR.le
        exact (div_le_one hden).2 (by linarith)
      _ = R := one_mul R
  let hco : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ closedBall (0 : V) R, IsCoercive (mass t u) :=
    fun t ht u hu ↦ ⟨c, hc, hcoer t ht u hu⟩
  let r : V → V := ballRetraction (X := V) R
  have hrmem : ∀ u : V, r u ∈ closedBall (0 : V) R :=
    fun u => by simpa only [mem_closedBall, dist_zero_right, r] using
      ballRetraction_mem_closedBall hR.le u
  have hrlip : LipschitzWith 1 r := by
    simpa only [r] using lipschitzWith_one_ballRetraction (X := V) hR.le
  let f : ℝ → V → V := fun t u ↦
    if ht : t ∈ Icc (0 : ℝ) T then
      (hco t ht (r u) (hrmem u)).sharpCLM (resid t (r u))
    else 0
  have htime_sub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) T := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hτT⟩
  have hfnorm : ∀ t u, ‖f t u‖ ≤ (Lf : ℝ) := by
    intro t u
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · have hu : r u ∈ closedBall (0 : V) R := hrmem u
      have hsharp : ‖(hco t ht (r u) hu).sharpCLM‖ ≤ c⁻¹ :=
        (hco t ht (r u) hu).sharpCLM_norm_le hc (hcoer t ht (r u) hu)
      calc
        ‖f t u‖ = ‖(hco t ht (r u) hu).sharpCLM (resid t (r u))‖ := by
          simp only [f, dite_eq_left ht]
        _ ≤ ‖(hco t ht (r u) hu).sharpCLM‖ * ‖resid t (r u)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ c⁻¹ * A := by
          exact mul_le_mul hsharp (hres_bound t ht (r u) hu)
            (norm_nonneg _) (inv_nonneg.mpr hc.le)
        _ = (Lf : ℝ) := by rfl
    · simp only [f, dite_eq_right ht, norm_zero]
      exact Lf.coe_nonneg
  have hflip : ∀ t ∈ Icc (0 : ℝ) τ, LipschitzWith Kf (f t) := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := htime_sub ht
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    have hu : r u ∈ closedBall (0 : V) R := hrmem u
    have hv : r v ∈ closedBall (0 : V) R := hrmem v
    have hruv : ‖r u - r v‖ ≤ ‖u - v‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hrlip.dist_le_mul u v
    have hm : ‖mass t (r v) - mass t (r u)‖ ≤ (Km : ℝ) * ‖u - v‖ := by
      have h := (hmass_lip t htT).dist_le_mul (r v) hv (r u) hu
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (r v) (r u)] at h
      exact h.trans (mul_le_mul_of_nonneg_left hruv Km.coe_nonneg)
    have hr : ‖resid t (r u) - resid t (r v)‖ ≤ (Kr : ℝ) * ‖u - v‖ := by
      have h := (hres_lip t htT).dist_le_mul (r u) hu (r v) hv
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hruv Kr.coe_nonneg)
    have hs := (hco t htT (r u) hu).sharp_var_le (hco t htT (r v) hv)
      hc hc (hcoer t htT (r u) hu) (hcoer t htT (r v) hv)
      (resid t (r u)) (resid t (r v))
    rw [dist_eq_norm]
    simp only [f, dite_eq_left htT]
    calc
      ‖(hco t htT (r u) hu).sharpCLM (resid t (r u)) -
          (hco t htT (r v) hv).sharpCLM (resid t (r v))‖
          ≤ c⁻¹ * ‖resid t (r u) - resid t (r v)‖ +
            c⁻¹ * (‖mass t (r v) - mass t (r u)‖ *
              (c⁻¹ * ‖resid t (r v)‖)) := by
            simpa only [IsCoercive.sharpCLM_apply] using hs
      _ ≤ c⁻¹ * ((Kr : ℝ) * ‖u - v‖) +
            c⁻¹ * (((Km : ℝ) * ‖u - v‖) * (c⁻¹ * A)) := by
            gcongr
            exact hres_bound t htT (r v) hv
      _ = (Kf : ℝ) * dist u v := by
            rw [dist_eq_norm]
            rw [hKfcoe]
            ring
  have hftime : ∀ u : V, ContinuousOn (fun t ↦ f t u) (Icc (0 : ℝ) τ) := by
    intro u
    have hu : r u ∈ closedBall (0 : V) R := hrmem u
    have hm : ContinuousOn (fun t ↦ mass t (r u)) (Icc (0 : ℝ) τ) :=
      (hmass_time (r u) hu).mono htime_sub
    let hcsub : ∀ t ∈ Icc (0 : ℝ) τ, IsCoercive (mass t (r u)) :=
      fun t ht ↦ hco t (htime_sub ht) (r u) hu
    have hsharp : Continuous
        (fun t : Icc (0 : ℝ) τ ↦ (hcsub t t.2).sharpCLM) :=
      IsCoercive.sharpCLM_cont_sub (fun t ↦ mass t (r u)) hm hcsub
    have hr : Continuous (fun t : Icc (0 : ℝ) τ ↦ resid t (r u)) :=
      ((hres_time (r u) hu).mono htime_sub).domRestrict
    rw [continuousOn_iff_continuous_domRestrict]
    have happ := hsharp.clm_apply hr
    convert happ using 1
    funext t
    simp only [f, Set.domRestrict_apply, dite_eq_left (htime_sub t.2)]
  have haff : ∀ t ∈ Icc (0 : ℝ) τ, ∀ u : V,
      ‖f t u‖ ≤ (Lf : ℝ) + (Kf : ℝ) * ‖u‖ := by
    intro t ht u
    have h := hfnorm t u
    have hK : 0 ≤ (Kf : ℝ) * ‖u‖ :=
      mul_nonneg Kf.coe_nonneg (norm_nonneg u)
    linarith
  obtain ⟨γ, hγ0, hγcont, hγderivIci⟩ :=
    forward_solution_of_lipschitzWith_affine_bound (E := V) (f := f) (K := Kf)
      (C := (Lf : ℝ)) hτ Lf.coe_nonneg hflip hftime haff 0
  have hfjoint : ContinuousOn (fun q : ℝ × V ↦ f q.1 q.2)
      (Icc (0 : ℝ) τ ×ˢ univ) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ Kf
    · intro t ht
      exact (hflip t ht).lipschitzOnWith (s := univ)
    · intro u _
      exact hftime u
  have hfγcont : ContinuousOn (fun r ↦ f r (γ r)) (Icc (0 : ℝ) τ) := by
    have hpair : ContinuousOn (fun r : ℝ ↦ (r, γ r)) (Icc (0 : ℝ) τ) :=
      continuous_id.continuousOn.prodMk hγcont
    exact hfjoint.comp hpair (fun r hr => ⟨hr, mem_univ _⟩)
  have hftc := ode_field_ftc_integral (f := f) (γ := γ) (T := τ)
    hγcont hγderivIci hfγcont
  have hγderivIcc : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt γ (f t (γ t)) (Icc (0 : ℝ) τ) t := by
    intro t ht
    have : Fact (t ∈ Icc (0 : ℝ) τ) := ⟨ht⟩
    have hsub : uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) τ := by
      rw [uIcc_of_le ht.1]
      exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hInt : HasDerivWithinAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, f r (γ r))
        (f t (γ t)) (Icc (0 : ℝ) τ) t := by
      apply intervalIntegral.integral_hasDerivWithinAt_right
      · exact (hfγcont.mono hsub).intervalIntegrable
      · exact hfγcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
      · exact hfγcont.continuousWithinAt ht
    have heq : γ =ᶠ[𝓝[Icc (0 : ℝ) τ] t]
        (fun s : ℝ ↦ γ 0 + ∫ r in (0 : ℝ)..s, f r (γ r)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hftc s hs
    exact (hInt.const_add (γ 0)).congr_of_eventuallyEq heq (hftc t ht)
  have hγball : ∀ t ∈ Icc (0 : ℝ) τ,
      γ t ∈ closedBall (0 : V) R := by
    have hmove := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := γ) (a := (0 : ℝ)) (b := τ) hγderivIcc (fun t ht ↦ hfnorm t (γ t))
    intro t ht
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖γ t‖ = ‖γ t - γ 0‖ := by rw [hγ0, sub_zero]
      _ ≤ (Lf : ℝ) * (t - 0) := hmove t ht
      _ ≤ (Lf : ℝ) * τ := by
        apply mul_le_mul_of_nonneg_left _ Lf.coe_nonneg
        simpa only [sub_zero] using ht.2
      _ ≤ R := hLfR
  let velocity : ℝ → V := fun t ↦ f t (γ t)
  refine ⟨τ, hτ, hτT, γ, hγ0, hγcont, hγball, velocity, ?_, ?_⟩
  · intro t ht
    exact hγderivIcc t ht
  · intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := htime_sub ht
    have hu : γ t ∈ closedBall (0 : V) R := hγball t ht
    have hrt : r (γ t) = γ t :=
      ballRetraction_eq_self_of_mem (by simpa only [mem_closedBall, dist_zero_right] using hu)
    change mass t (γ t) (f t (γ t)) = resid t (γ t)
    rw [show f t (γ t) =
        (hco t htT (γ t) hu).sharpCLM (resid t (γ t)) by
      simp only [f, dite_eq_left htT, hrt]]
    simpa only [IsCoercive.sharpCLM_apply] using
      (hco t htT (γ t) hu).apply_sharp (resid t (γ t))

end DifferentialGeometry.Analysis.ODE

end
