module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Covering.OneDim
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

section VectorLebesgueDifferentiation

open IsUnifLocDoublingMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem average_Icc_eq {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    (⨍ t in Icc a b, f t) = (b - a)⁻¹ • ∫ t in Icc a b, f t := by
  rw [setAverage_eq, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]

omit [CompleteSpace E] in
private theorem slope_integral_eq_average_right {f : ℝ → E}
    (hg : ∀ a b : ℝ, IntervalIntegrable f volume a b) (c x y : ℝ) (hxy : x ≤ y) :
    slope (fun u => ∫ t in c..u, f t) x y = ⨍ t in Icc x y, f t := by
  rw [average_Icc_eq hxy, slope_def_module, integral_interval_sub_left (hg c y) (hg c x),
    integral_of_le hxy, integral_Icc_eq_integral_Ioc]

omit [CompleteSpace E] in
private theorem slope_integral_eq_average_left {f : ℝ → E}
    (hg : ∀ a b : ℝ, IntervalIntegrable f volume a b) (c x y : ℝ) (hyx : y ≤ x) :
    slope (fun u => ∫ t in c..u, f t) x y = ⨍ t in Icc y x, f t := by
  rw [average_Icc_eq hyx, slope_def_module, integral_Icc_eq_integral_Ioc,
    ← integral_of_le hyx, ← integral_interval_sub_left (hg c x) (hg c y),
    ← neg_sub x y, inv_neg, neg_smul, ← smul_neg, neg_sub]

end VectorLebesgueDifferentiation

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
variable {T : ℝ}

def timeH1 (X : Type*) [NormedAddCommGroup X] (T : ℝ) : Type _ :=
  WithLp 2 (X × timeL2 X T)

namespace timeH1

section NormedInstances

variable [NormedSpace ℝ X]

instance : NormedAddCommGroup (timeH1 X T) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (X × timeL2 X T)))

instance : NormedSpace ℝ (timeH1 X T) :=
  inferInstanceAs (NormedSpace ℝ (WithLp 2 (X × timeL2 X T)))

instance : CompleteSpace (timeH1 X T) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (X × timeL2 X T)))

end NormedInstances

noncomputable instance [InnerProductSpace ℝ X] :
    InnerProductSpace ℝ (timeH1 X T) :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (X × timeL2 X T)))

section Normed

variable [NormedSpace ℝ X]

def mk (u₀ : X) (v : timeL2 X T) : timeH1 X T :=
  WithLp.toLp 2 (u₀, v)

def initial (u : timeH1 X T) : X :=
  (WithLp.ofLp u).1

protected def deriv (u : timeH1 X T) : timeL2 X T :=
  (WithLp.ofLp u).2

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[simp]
theorem initial_mk (u₀ : X) (v : timeL2 X T) : (mk u₀ v).initial = u₀ := rfl

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[simp]
theorem deriv_mk (u₀ : X) (v : timeL2 X T) : (mk u₀ v).deriv = v := rfl

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[simp]
theorem mk_initial_deriv (u : timeH1 X T) : mk u.initial u.deriv = u := rfl

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[ext]
theorem ext {u w : timeH1 X T} (hinit : u.initial = w.initial) (hderiv : u.deriv = w.deriv) :
    u = w := by
  rw [← mk_initial_deriv u, ← mk_initial_deriv w, hinit, hderiv]

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[simp]
theorem initial_add (u w : timeH1 X T) : (u + w).initial = u.initial + w.initial := rfl

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[simp]
protected theorem deriv_add (u w : timeH1 X T) : (u + w).deriv = u.deriv + w.deriv := rfl

omit [CompleteSpace X] in
@[simp]
theorem initial_smul (c : ℝ) (u : timeH1 X T) : (c • u).initial = c • u.initial := rfl

omit [CompleteSpace X] in
@[simp]
protected theorem deriv_smul (c : ℝ) (u : timeH1 X T) : (c • u).deriv = c • u.deriv := rfl

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[simp]
theorem initial_zero : (0 : timeH1 X T).initial = 0 := rfl

omit [CompleteSpace X] [NormedSpace ℝ X] in
@[simp]
protected theorem deriv_zero : (0 : timeH1 X T).deriv = 0 := rfl

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem norm_sq_eq (u : timeH1 X T) :
    ‖u‖ ^ 2 = ‖u.initial‖ ^ 2 + ‖u.deriv‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem norm_initial_le (u : timeH1 X T) : ‖u.initial‖ ≤ ‖u‖ := by
  have h := norm_sq_eq u
  nlinarith [norm_nonneg u.initial, norm_nonneg u.deriv, norm_nonneg u, sq_nonneg ‖u.deriv‖]

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem norm_deriv_le (u : timeH1 X T) : ‖u.deriv‖ ≤ ‖u‖ := by
  have h := norm_sq_eq u
  nlinarith [norm_nonneg u.initial, norm_nonneg u.deriv, norm_nonneg u, sq_nonneg ‖u.initial‖]

def trace0 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) : timeH1 X T →L[ℝ] X :=
  WithLp.fstL 2 ℝ X (timeL2 X T)

def timeDeriv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) : timeH1 X T →L[ℝ] timeL2 X T :=
  WithLp.sndL 2 ℝ X (timeL2 X T)

omit [CompleteSpace X] in
@[simp] theorem trace0_apply (u : timeH1 X T) : trace0 X T u = u.initial := rfl

omit [CompleteSpace X] in
@[simp] theorem timeDeriv_apply (u : timeH1 X T) : timeDeriv X T u = u.deriv := rfl

omit [CompleteSpace X] in
@[simp] theorem trace0_mk (u₀ : X) (v : timeL2 X T) : trace0 X T (mk u₀ v) = u₀ := rfl

omit [CompleteSpace X] in
@[simp] theorem timeDeriv_mk (u₀ : X) (v : timeL2 X T) : timeDeriv X T (mk u₀ v) = v := rfl

def toFun (u : timeH1 X T) : ℝ → X :=
  fun t => u.initial + ∫ s in (0 : ℝ)..t, u.deriv s

omit [CompleteSpace X] in
@[simp]
theorem toFun_apply (u : timeH1 X T) (t : ℝ) :
    u.toFun t = u.initial + ∫ s in (0 : ℝ)..t, u.deriv s :=
  rfl

omit [CompleteSpace X] in
theorem toFun_zero (u : timeH1 X T) : u.toFun 0 = u.initial := by
  simp [toFun]

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem intervalIntegrable_deriv {a b : ℝ} (u : timeH1 X T)
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => u.deriv s) volume a b := by
  have hsub : uIcc a b ⊆ Icc (0 : ℝ) T :=
    uIcc_subset_Icc ha hb
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  exact (TimeSobolev.integrableOn u.deriv).mono_set hsub

omit [CompleteSpace X] in
theorem continuousOn_toFun (u : timeH1 X T) :
    ContinuousOn u.toFun (Icc (0 : ℝ) T) := by
  rcases le_or_gt 0 T with hT | hT
  · have hcont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, u.deriv s) (Icc (0 : ℝ) T) := by
      have h := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
        (f := fun s => u.deriv s) (μ := volume)
        (by
          rw [uIcc_of_le hT]
          exact TimeSobolev.integrableOn u.deriv)
      rwa [uIcc_of_le hT] at h
    exact continuousOn_const.add hcont
  · rw [Icc_eq_empty (by linarith)]
    exact continuousOn_empty _

omit [CompleteSpace X] in
theorem continuousWithinAt_toFun (u : timeH1 X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousWithinAt u.toFun (Icc (0 : ℝ) T) t :=
  u.continuousOn_toFun t ht

omit [CompleteSpace X] in
theorem deriv_memLp (hT : 0 ≤ T) (f : ℝ → X)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) T)) :
    MemLp (_root_.deriv f) 2 (timeMeasure T) := by
  rcases hT.eq_or_lt with hT0 | hTpos
  · subst T
    rw [timeMeasure_eq_zero_of_nonpos le_rfl]
    exact memLp_measure_zero
  · let v : ℝ → X := derivWithin f (Icc (0 : ℝ) T)
    have hv : ContinuousOn v (Icc (0 : ℝ) T) := by
      simpa only [v] using
        hf.continuousOn_derivWithin (uniqueDiffOn_Icc hTpos) le_rfl
    have hmem : MemLp v 2 (timeMeasure T) :=
      TimeSobolev.memLp_of_continuousOn hv
    have hae : v =ᵐ[timeMeasure T] _root_.deriv f := by
      unfold timeMeasure
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      simpa only [v] using
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    exact MemLp.ae_eq hae hmem

noncomputable def ofContDiffOn (hT : 0 ≤ T) (f : ℝ → X)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) T)) : timeH1 X T :=
  mk (f 0) ((deriv_memLp hT f hf).toLp (_root_.deriv f))

omit [CompleteSpace X] in
theorem deriv_ofContDiffOn (hT : 0 ≤ T) (f : ℝ → X)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) T)) :
    (ofContDiffOn hT f hf).deriv =ᵐ[timeMeasure T] _root_.deriv f := by
  simpa only [ofContDiffOn, deriv_mk] using
    (deriv_memLp hT f hf).coeFn_toLp

theorem toFun_ofContDiffOn (hT : 0 ≤ T) (f : ℝ → X)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) T)) :
    EqOn (ofContDiffOn hT f hf).toFun f (Icc (0 : ℝ) T) := by
  intro t ht
  rw [toFun_apply, show (ofContDiffOn hT f hf).initial = f 0 by
    simp only [ofContDiffOn, initial_mk]]
  have hae := deriv_ofContDiffOn hT f hf
  have hae' : (fun s ↦ (ofContDiffOn hT f hf).deriv s)
      =ᵐ[volume.restrict (Icc (0 : ℝ) T)] _root_.deriv f := by
    simpa only [timeMeasure] using hae
  have hsub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
  have hrestr : (fun s ↦ (ofContDiffOn hT f hf).deriv s)
      =ᵐ[volume.restrict (uIoc (0 : ℝ) t)] _root_.deriv f :=
    hae'.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hint : (∫ s in (0 : ℝ)..t, (ofContDiffOn hT f hf).deriv s)
      = ∫ s in (0 : ℝ)..t, _root_.deriv f s :=
    intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hrestr)
  rw [hint, intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (hf.mono (Icc_subset_Icc le_rfl ht.2)) ht.1]
  abel

omit [CompleteSpace X] in
theorem toFun_eq_trace0_add_integral (u : timeH1 X T) (t : ℝ) :
    u.toFun t = trace0 X T u + ∫ s in (0 : ℝ)..t, (timeDeriv X T u) s :=
  rfl

omit [CompleteSpace X] in
theorem toFun_sub_toFun (u : timeH1 X T) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (ht₁ : t₁ ∈ Icc (0 : ℝ) T) :
    u.toFun t₁ - u.toFun t₀ = ∫ s in t₀..t₁, u.deriv s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := by
    refine ⟨le_rfl, ?_⟩
    rcases ht₀ with ⟨h0t₀, ht₀T⟩
    linarith
  simp only [toFun_apply]
  rw [add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left
    (u.intervalIntegrable_deriv h0 ht₁) (u.intervalIntegrable_deriv h0 ht₀)

theorem hasDerivWithinAt_toFun_of_continuousOn (u : timeH1 X T) {g : ℝ → X}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) (hrep : u.deriv =ᵐ[timeMeasure T] g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt u.toFun (g t) (Icc (0 : ℝ) T) t := by
  rcases le_or_gt 0 T with hT | hT
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    have hgIcc : IntegrableOn g (Icc (0 : ℝ) T) volume :=
      (TimeSobolev.memLp_of_continuousOn hg).integrable (by norm_num)
    have hrepvol : (fun r => u.deriv r) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] g := hrep
    have hae : ∀ s ∈ Icc (0 : ℝ) T, (∫ r in (0 : ℝ)..s, u.deriv r)
        = ∫ r in (0 : ℝ)..s, g r := by
      intro s hs
      refine intervalIntegral.integral_congr_ae ?_
      have hsub : Set.uIoc (0 : ℝ) s ⊆ Icc (0 : ℝ) T := by
        intro r hr
        rw [Set.uIoc, min_eq_left hs.1, max_eq_right hs.1] at hr
        exact ⟨le_of_lt hr.1, le_trans hr.2 hs.2⟩
      have hrestr : (fun r => u.deriv r) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) s)] g :=
        hrepvol.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
      exact ae_imp_of_ae_restrict hrestr
    have hderiv : HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, g r) (g t)
        (Icc (0 : ℝ) T) t := by
      have hfact : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
      have hint : IntervalIntegrable g volume 0 t :=
        MeasureTheory.IntegrableOn.intervalIntegrable (by
          rw [uIcc_of_le ht.1]
          exact hgIcc.mono_set (Icc_subset_Icc le_rfl ht.2))
      have hmeas : StronglyMeasurableAtFilter g (𝓝[Icc (0 : ℝ) T] t) volume :=
        ⟨Icc (0 : ℝ) T, self_mem_nhdsWithin,
          (hg.aestronglyMeasurable measurableSet_Icc)⟩
      have hcont : ContinuousWithinAt g (Icc (0 : ℝ) T) t := hg t ht
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
    have hderiv' : HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, u.deriv r) (g t)
        (Icc (0 : ℝ) T) t :=
      hderiv.congr (fun s hs => hae s hs) (hae t ht)
    have := hderiv'.const_add u.initial
    simpa only [toFun] using! this
  · rw [Icc_eq_empty (by linarith)] at ht
    exact absurd ht (notMem_empty t)

theorem ae_hasDerivWithinAt_toFun (u : timeH1 X T) :
    ∀ᵐ t ∂(timeMeasure T), HasDerivWithinAt u.toFun (u.deriv t) (Icc (0 : ℝ) T) t := by
  rcases le_or_gt 0 T with hT | hT
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    have hac : timeMeasure T ≪ volume :=
      Measure.absolutelyContinuous_of_le (Measure.restrict_le_self)
    set v : ℝ → X := fun s => if s ∈ Ioc (0 : ℝ) T then u.deriv s else 0 with hv_def
    have hvint : IntegrableOn v (Ioc (0 : ℝ) T) volume := by
      have hcongr : IntegrableOn (fun s => u.deriv s) (Ioc (0 : ℝ) T) volume :=
        (TimeSobolev.integrableOn u.deriv).mono_set Ioc_subset_Icc_self
      refine hcongr.congr_fun ?_ measurableSet_Ioc
      intro s hs
      simp only [hv_def, ite_eq_left hs]
    have hvloc : LocallyIntegrable v volume := by
      refine Integrable.locallyIntegrable ?_
      refine (integrableOn_iff_integrable_of_support_subset (s := Ioc (0 : ℝ) T) ?_).1 hvint
      intro s hs
      by_contra hmem
      apply hs
      simp only [hv_def, ite_eq_right hmem]
    have hLDT := LocallyIntegrable.ae_hasDerivAt_integral hvloc
    have hLDT' : ∀ᵐ t ∂(timeMeasure T), ∀ c, HasDerivAt
        (fun x => ∫ r in c..x, v r) (v t) t := hac hLDT
    have hne0 : ∀ᵐ t ∂(timeMeasure T), t ≠ 0 :=
      hac (ae_iff.mpr (by simp))
    have hneT : ∀ᵐ t ∂(timeMeasure T), t ≠ T :=
      hac (ae_iff.mpr (by simp))
    have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hLDT', hne0, hneT, hmem] with t ht htne0 htneT htmem
    have htIoo : t ∈ Ioo (0 : ℝ) T :=
      ⟨lt_of_le_of_ne htmem.1 (Ne.symm htne0), lt_of_le_of_ne htmem.2 htneT⟩
    have hae : ∀ s ∈ Ioo (0 : ℝ) T,
        (∫ r in (0 : ℝ)..s, v r) = ∫ r in (0 : ℝ)..s, u.deriv r := by
      intro s hs
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with r hr
      rw [Set.uIoc, min_eq_left (le_of_lt hs.1), max_eq_right (le_of_lt hs.1)] at hr
      have hrIoc : r ∈ Ioc (0 : ℝ) T :=
        ⟨hr.1, le_trans hr.2 (le_of_lt hs.2)⟩
      simp only [hv_def, ite_eq_left hrIoc]
    have htIoc : t ∈ Ioc (0 : ℝ) T := ⟨htIoo.1, le_of_lt htIoo.2⟩
    have hvt : v t = u.deriv t := by simp only [hv_def, ite_eq_left htIoc]
    have hderiv_v : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, v r) (v t) t := ht 0
    have hderiv_u : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, u.deriv r)
        (u.deriv t) t := by
      have heq : (fun s => ∫ r in (0 : ℝ)..s, u.deriv r)
          =ᶠ[𝓝 t] fun s => ∫ r in (0 : ℝ)..s, v r := by
        filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs using (hae s hs).symm
      exact hvt ▸ (hderiv_v.congr_of_eventuallyEq heq)
    exact (hderiv_u.const_add u.initial).hasDerivWithinAt
  · have hbot : ae (timeMeasure T) = ⊥ :=
      MeasureTheory.ae_eq_bot.mpr (timeMeasure_eq_zero_of_nonpos (le_of_lt hT))
    rw [Filter.eventually_iff, hbot]
    exact Filter.mem_bot

theorem chain_ae
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (u : timeH1 X T) (v : timeH1 Y T) {f : X → Y} {s : Set X}
    (A : ℝ → X →L[ℝ] Y)
    (hf : ∀ t ∈ Icc (0 : ℝ) T,
      HasFDerivWithinAt f (A t) s (u.toFun t))
    (hu : MapsTo u.toFun (Icc (0 : ℝ) T) s)
    (hval : EqOn v.toFun (f ∘ u.toFun) (Icc (0 : ℝ) T)) :
    v.deriv =ᵐ[timeMeasure T]
      fun t ↦ A t (u.deriv t) := by
  have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Ioo (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [u.ae_hasDerivWithinAt_toFun,
    v.ae_hasDerivWithinAt_toFun, hmem] with t hut hvt ht
  have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hIcc : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hut' : HasDerivAt u.toFun (u.deriv t) t := hut.hasDerivAt hIcc
  have hvt' : HasDerivAt v.toFun (v.deriv t) t := hvt.hasDerivAt hIcc
  have hmaps : ∀ᶠ r in 𝓝 t, u.toFun r ∈ s := by
    filter_upwards [hIcc] with r hr
    exact hu hr
  have hcomp : HasDerivAt (f ∘ u.toFun) (A t (u.deriv t)) t :=
    (hf t htIcc).comp_hasDerivAt t hut' hmaps
  have heq : v.toFun =ᶠ[𝓝 t] f ∘ u.toFun := by
    filter_upwards [hIcc] with r hr
    exact hval hr
  exact hvt'.unique (hcomp.congr_of_eventuallyEq heq)

omit [CompleteSpace X] in
theorem norm_toFun_le (u : timeH1 X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u.toFun t‖ ≤ ‖trace0 X T u‖ + Real.sqrt T * ‖timeDeriv X T u‖ := by
  rcases ht with ⟨ht0, htT⟩
  have hTnn : (0 : ℝ) ≤ T := le_trans ht0 htT
  have hint_eq : (∫ s in (0 : ℝ)..t, u.deriv s) = ∫ s in Ioc (0 : ℝ) t, u.deriv s :=
    intervalIntegral.integral_of_le ht0
  have hnorm_int : ‖∫ s in (0 : ℝ)..t, u.deriv s‖ ≤ ∫ s in Ioc (0 : ℝ) t, ‖u.deriv s‖ := by
    rw [hint_eq]
    exact norm_integral_le_integral_norm _
  have hmono : (∫ s in Ioc (0 : ℝ) t, ‖u.deriv s‖) ≤ ∫ s in Icc (0 : ℝ) T, ‖u.deriv s‖ := by
    have hintT : IntegrableOn (fun s => ‖u.deriv s‖) (Icc (0 : ℝ) T) volume :=
      (TimeSobolev.integrableOn u.deriv).norm
    refine setIntegral_mono_set hintT ?_ ?_
    · filter_upwards with s using norm_nonneg _
    · refine LE.le.eventuallySubset ?_
      intro s hs
      exact ⟨le_of_lt hs.1, le_trans hs.2 htT⟩
  have hCS : (∫ s in Icc (0 : ℝ) T, ‖u.deriv s‖) ≤ Real.sqrt T * ‖u.deriv‖ :=
    TimeSobolev.integral_norm_le u.deriv
  calc ‖u.toFun t‖ = ‖u.initial + ∫ s in (0 : ℝ)..t, u.deriv s‖ := rfl
    _ ≤ ‖u.initial‖ + ‖∫ s in (0 : ℝ)..t, u.deriv s‖ := norm_add_le _ _
    _ ≤ ‖u.initial‖ + ∫ s in Ioc (0 : ℝ) t, ‖u.deriv s‖ := by gcongr
    _ ≤ ‖u.initial‖ + ∫ s in Icc (0 : ℝ) T, ‖u.deriv s‖ := by gcongr
    _ ≤ ‖u.initial‖ + Real.sqrt T * ‖u.deriv‖ := by gcongr
    _ = ‖trace0 X T u‖ + Real.sqrt T * ‖timeDeriv X T u‖ := rfl

omit [CompleteSpace X] in
theorem norm_toFun_le_norm (u : timeH1 X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u.toFun t‖ ≤ (1 + Real.sqrt T) * ‖u‖ := by
  have hbase := u.norm_toFun_le ht
  have hinit : ‖trace0 X T u‖ ≤ ‖u‖ := by
    rw [trace0_apply]; exact u.norm_initial_le
  have hderiv : ‖timeDeriv X T u‖ ≤ ‖u‖ := by
    rw [timeDeriv_apply]; exact u.norm_deriv_le
  have hsqrt : (0 : ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg T
  calc ‖u.toFun t‖ ≤ ‖trace0 X T u‖ + Real.sqrt T * ‖timeDeriv X T u‖ := hbase
    _ ≤ ‖u‖ + Real.sqrt T * ‖u‖ := by
        refine add_le_add hinit ?_
        exact mul_le_mul_of_nonneg_left hderiv hsqrt
    _ = (1 + Real.sqrt T) * ‖u‖ := by ring

def toFunL2 (u : timeH1 X T) : timeL2 X T :=
  TimeSobolev.ofContinuousOn u.continuousOn_toFun

omit [CompleteSpace X] in
theorem norm_toFunL2_le (u : timeH1 X T) :
    ‖u.toFunL2‖ ≤ Real.sqrt T * ((1 + Real.sqrt T) * ‖u‖) := by
  rw [toFunL2]
  refine TimeSobolev.norm_ofContinuousOn_le_of_bound u.continuousOn_toFun ?_
  intro t ht
  exact u.norm_toFun_le_norm ht

omit [CompleteSpace X] in
theorem norm_toFunL2_le_of_initial_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ} (hT : 0 ≤ T)
    (u : timeH1 X T) (hu : u.initial = 0) :
    ‖u.toFunL2‖ ≤ T * ‖u.deriv‖ := by
  have hb : ∀ t ∈ Icc (0 : ℝ) T, ‖u.toFun t‖ ≤ Real.sqrt T * ‖u.deriv‖ := by
    intro t ht
    simpa only [timeH1.trace0_apply, timeH1.timeDeriv_apply, hu, norm_zero, zero_add] using
      u.norm_toFun_le ht
  simpa only [timeH1.toFunL2, ← mul_assoc, Real.mul_self_sqrt hT] using
    norm_ofContinuousOn_le_of_bound u.continuousOn_toFun hb

omit [CompleteSpace X] in
theorem toFun_add (u w : timeH1 X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (u + w).toFun t = u.toFun t + w.toFun t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hsplit : ∫ s in (0 : ℝ)..t, ((u + w).deriv) s
      = (∫ s in (0 : ℝ)..t, u.deriv s) + ∫ s in (0 : ℝ)..t, w.deriv s := by
    have hcongr : ∫ s in (0 : ℝ)..t, ((u + w).deriv) s
        = ∫ s in (0 : ℝ)..t, (u.deriv s + w.deriv s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ⇑((u + w).deriv) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
          (fun s => u.deriv s + w.deriv s) := by
        have hd : ((u + w).deriv : timeL2 X T) = u.deriv + w.deriv := timeH1.deriv_add u w
        have := Lp.coeFn_add (u.deriv) (w.deriv)
        rw [hd]
        filter_upwards [this] with s hs using hs
      have hsub : Set.uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := by
        intro r hr
        rw [Set.uIoc, min_eq_left ht.1, max_eq_right ht.1] at hr
        exact ⟨le_of_lt hr.1, le_trans hr.2 ht.2⟩
      exact ae_imp_of_ae_restrict
        (hae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
    rw [hcongr]
    exact intervalIntegral.integral_add
      (u.intervalIntegrable_deriv h0 ht) (w.intervalIntegrable_deriv h0 ht)
  simp only [toFun_apply, initial_add, hsplit]
  abel

omit [CompleteSpace X] in
theorem toFun_smul (c : ℝ) (u : timeH1 X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (c • u).toFun t = c • u.toFun t := by
  have hsmul : ∫ s in (0 : ℝ)..t, ((c • u).deriv) s
      = c • ∫ s in (0 : ℝ)..t, u.deriv s := by
    have hcongr : ∫ s in (0 : ℝ)..t, ((c • u).deriv) s
        = ∫ s in (0 : ℝ)..t, (c • u.deriv s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ⇑((c • u).deriv) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
          (fun s => c • u.deriv s) := by
        have hd : ((c • u).deriv : timeL2 X T) = c • u.deriv := timeH1.deriv_smul c u
        have := Lp.coeFn_smul c (u.deriv)
        rw [hd]
        filter_upwards [this] with s hs using hs
      have hsub : Set.uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := by
        intro r hr
        rw [Set.uIoc, min_eq_left ht.1, max_eq_right ht.1] at hr
        exact ⟨le_of_lt hr.1, le_trans hr.2 ht.2⟩
      exact ae_imp_of_ae_restrict
        (hae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
    rw [hcongr, intervalIntegral.integral_smul]
  simp only [toFun_apply, initial_smul, hsmul, smul_add]

def toTimeL2ₗ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) : timeH1 X T →ₗ[ℝ] timeL2 X T where
  toFun u := u.toFunL2
  map_add' u w := by
    refine Lp.ext ?_
    have huw : ⇑((u + w).toFunL2) =ᵐ[timeMeasure T] (u + w).toFun :=
      TimeSobolev.coeFn_ofContinuousOn (u + w).continuousOn_toFun
    have hu : ⇑(u.toFunL2) =ᵐ[timeMeasure T] u.toFun :=
      TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun
    have hw : ⇑(w.toFunL2) =ᵐ[timeMeasure T] w.toFun :=
      TimeSobolev.coeFn_ofContinuousOn w.continuousOn_toFun
    have hadd := Lp.coeFn_add (u.toFunL2) (w.toFunL2)
    have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [huw, hu, hw, hadd, hmem] with t htuw htu htw htadd htmem
    rw [htuw, htadd, Pi.add_apply, htu, htw, toFun_add u w htmem]
  map_smul' c u := by
    refine Lp.ext ?_
    have hcu : ⇑((c • u).toFunL2) =ᵐ[timeMeasure T] (c • u).toFun :=
      TimeSobolev.coeFn_ofContinuousOn (c • u).continuousOn_toFun
    have hu : ⇑(u.toFunL2) =ᵐ[timeMeasure T] u.toFun :=
      TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun
    have hsmul := Lp.coeFn_smul c (u.toFunL2)
    have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hcu, hu, hsmul, hmem] with t htcu htu htsmul htmem
    rw [htcu, RingHom.id_apply, htsmul, Pi.smul_apply, htu, toFun_smul c u htmem]

def toTimeL2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [hComplete : CompleteSpace X] (T : ℝ) : timeH1 X T →L[ℝ] timeL2 X T :=
  LinearMap.mkContinuous (toTimeL2ₗ X T) (Real.sqrt T * (1 + Real.sqrt T)) (fun u => by
    let _ := hComplete
    have h := u.norm_toFunL2_le
    rwa [← mul_assoc] at h)

@[simp]
theorem toTimeL2_apply (u : timeH1 X T) : toTimeL2 X T u = u.toFunL2 := rfl

theorem norm_toTimeL2_le (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (T : ℝ) :
    ‖toTimeL2 X T‖ ≤ Real.sqrt T * (1 + Real.sqrt T) :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Real.sqrt_nonneg T) (by positivity)) _

end Normed

omit [CompleteSpace X] in
theorem inner_def [InnerProductSpace ℝ X] (u w : timeH1 X T) :
    (inner ℝ u w : ℝ) = inner ℝ u.initial w.initial + inner ℝ u.deriv w.deriv :=
  rfl

end timeH1

omit [CompleteSpace X] in
theorem timeH1_tendsto_cast {a b : Real} (h : a = b)
    (v : Nat → timeH1 X b) (u : timeH1 X b)
    (hv : Tendsto v atTop (nhds u)) :
    Tendsto (fun n ↦ h.symm ▸ v n) atTop (nhds (h.symm ▸ u)) := by
  subst b
  exact hv

section TendstoUniformly

variable [NormedSpace ℝ X]

omit [CompleteSpace X] in
theorem timeH1_tendstoUniformly {L : ℝ}
    (v : ℕ → timeH1 X L) (u : timeH1 X L)
    (hv : Tendsto v atTop (𝓝 u)) :
    TendstoUniformly
      (fun n (r : Icc (0 : ℝ) L) ↦ (v n).toFun r.1)
      (fun r ↦ u.toFun r.1) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  let C : ℝ := 1 + Real.sqrt L
  have hC : 0 < C := by dsimp only [C]; positivity
  have hnorm : Tendsto (fun n ↦ ‖u - v n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (tendsto_const_nhds.sub hv :
        Tendsto (fun n ↦ u - v n) atTop (𝓝 (u - u))).norm
  filter_upwards [hnorm.eventually (Iio_mem_nhds (div_pos hepsilon hC))] with n hn
  intro r
  have hfun : (u - v n).toFun r.1 = u.toFun r.1 - (v n).toFun r.1 := by
    rw [sub_eq_add_neg, timeH1.toFun_add u (-v n) r.2]
    have hneg := timeH1.toFun_smul (-1 : ℝ) (v n) r.2
    simpa only [neg_one_smul, sub_eq_add_neg] using
      congrArg (u.toFun r.1 + ·) hneg
  rw [dist_eq_norm, ← hfun]
  calc
    ‖(u - v n).toFun r.1‖ ≤ C * ‖u - v n‖ :=
      (u - v n).norm_toFun_le_norm r.2
    _ < C * (epsilon / C) := mul_lt_mul_of_pos_left hn hC
    _ = epsilon := by field_simp

end TendstoUniformly

theorem exists_timeH1_of_scalar_representatives
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℝ} {p q : ℝ → X} (hq : MemLp q 2 (timeMeasure T)) (p₀ : X)
    (hscalar : ∀ x : X, ∃ v : timeH1 ℝ T,
      v.initial = inner ℝ x p₀ ∧
      (fun t => inner ℝ x (p t)) =ᵐ[timeMeasure T] v.toFun ∧
      v.deriv =ᵐ[timeMeasure T] fun t => inner ℝ x (q t)) :
    ∃ w : timeH1 X T,
      w.initial = p₀ ∧ p =ᵐ[timeMeasure T] w.toFun ∧
        w.deriv =ᵐ[timeMeasure T] q := by
  let qL2 : timeL2 X T := hq.toLp q
  let w : timeH1 X T := timeH1.mk p₀ qL2
  have hqrep : qL2 =ᵐ[timeMeasure T] q := hq.coeFn_toLp
  let e : ℕ → X := TopologicalSpace.denseSeq X
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq X
  choose v hvinit hvrep hvderiv using fun i => hscalar (e i)
  have hvw (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (v i).toFun t = inner ℝ (e i) (w.toFun t) := by
    have hsub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := by
      intro r hr
      rw [uIoc_of_le ht.1] at hr
      exact ⟨le_of_lt hr.1, hr.2.trans ht.2⟩
    have hvderiv' : (v i).deriv =ᵐ[volume.restrict (uIoc (0 : ℝ) t)]
        fun r => inner ℝ (e i) (q r) := by
      have htime : (v i).deriv =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
          fun r => inner ℝ (e i) (q r) := by
        simpa only [timeMeasure] using hvderiv i
      exact htime.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hqrep' : qL2 =ᵐ[volume.restrict (uIoc (0 : ℝ) t)] q := by
      have htime : qL2 =ᵐ[volume.restrict (Icc (0 : ℝ) T)] q := by
        simpa only [timeMeasure] using hqrep
      exact htime.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hvint : (∫ r in (0 : ℝ)..t, (v i).deriv r) =
        ∫ r in (0 : ℝ)..t, inner ℝ (e i) (q r) :=
      intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hvderiv')
    have hqint :
        (∫ r in (0 : ℝ)..t, inner ℝ (e i) (qL2 r)) =
          ∫ r in (0 : ℝ)..t, inner ℝ (e i) (q r) :=
      intervalIntegral.integral_congr_ae <|
        (ae_imp_of_ae_restrict hqrep').mono fun r hr hrmem => by rw [hr hrmem]
    have hqii : IntervalIntegrable (fun r => qL2 r) volume 0 t := by
      apply MeasureTheory.IntegrableOn.intervalIntegrable
      exact (TimeSobolev.integrableOn qL2).mono_set
        (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)
    have hmap := (innerSL ℝ (e i)).intervalIntegral_comp_comm hqii
    change (∫ r in (0 : ℝ)..t, inner ℝ (e i) (qL2 r)) =
      inner ℝ (e i) (∫ r in (0 : ℝ)..t, qL2 r) at hmap
    rw [timeH1.toFun_apply, timeH1.toFun_apply, hvinit i, hvint]
    change inner ℝ (e i) p₀ + _ =
      inner ℝ (e i) (p₀ + ∫ r in (0 : ℝ)..t, qL2 r)
    rw [inner_add_right, ← hmap, hqint]
  have hpair : ∀ᵐ t ∂(timeMeasure T), ∀ i,
      inner ℝ (e i) (p t) = inner ℝ (e i) (w.toFun t) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hvrep i, ae_restrict_mem measurableSet_Icc] with t ht htIcc
    exact ht.trans (hvw i t htIcc)
  refine ⟨w, rfl, ?_, ?_⟩
  · filter_upwards [hpair] with t ht
    exact he.eq_of_inner_right ℝ ht
  · simpa only [w, timeH1.deriv_mk] using hqrep

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry
end

section

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open Set MeasureTheory

theorem lions_magenes_intermediate_trace
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ι : X →L[ℝ] Y) {T : ℝ} (u : timeH1 X T) :
    ContinuousOn (fun t => ι (u.toFun t)) (Set.Icc (0 : ℝ) T) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖ι (u.toFun t)‖ ≤ ‖ι‖ * ((1 + Real.sqrt T) * ‖u‖) := by
  let _ := (inferInstance : (CompleteSpace X))
  refine ⟨?_, ?_⟩
  · exact ι.continuous.comp_continuousOn u.continuousOn_toFun
  · intro t ht
    have h1 : ‖ι (u.toFun t)‖ ≤ ‖ι‖ * ‖u.toFun t‖ := ι.le_opNorm _
    have h2 : ‖u.toFun t‖ ≤ (1 + Real.sqrt T) * ‖u‖ := u.norm_toFun_le_norm ht
    have hι : 0 ≤ ‖ι‖ := norm_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hι)

end DifferentialGeometry.Analysis.Parabolic
end

section

namespace DifferentialGeometry.Analysis.Parabolic

open Bundle
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem maxreg_l2deriv_to_pointwise_hasderivwithinat
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} (u : timeH1 X T) {g : ℝ → X}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) T))
    (hrep : u.deriv =ᵐ[timeMeasure T] g) :
    ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt u.toFun (g t) (Set.Ici (0 : ℝ)) t := by
  intro t ht
  have ht_icc : t ∈ Set.Icc (0 : ℝ) T :=
    ⟨ht.1, le_of_lt ht.2⟩
  have hderivIcc : HasDerivWithinAt u.toFun (g t) (Set.Icc (0 : ℝ) T) t :=
    u.hasDerivWithinAt_toFun_of_continuousOn hg hrep ht_icc
  have hIic : Set.Iic T ∈ nhds t := Iic_mem_nhds ht.2
  have hmem : Set.Icc (0 : ℝ) T ∈ nhdsWithin t (Set.Ici (0 : ℝ)) := by
    have : Set.Ici (0 : ℝ) ∩ Set.Iic T ∈ nhdsWithin t (Set.Ici (0 : ℝ)) :=
      inter_mem_nhdsWithin _ hIic
    simpa [Set.Ici_inter_Iic] using this
  exact hderivIcc.mono_of_mem_nhdsWithin hmem

end DifferentialGeometry.Analysis.Parabolic
end
