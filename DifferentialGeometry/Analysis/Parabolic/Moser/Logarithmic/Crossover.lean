module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Estimates.LevelSetDecay
public import DifferentialGeometry.Analysis.Parabolic.Moser.Spacetime.Measure
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.ExponentialRescaling
public import DifferentialGeometry.Analysis.Integration.Measure.Estimates.MomentCrossover

@[expose] public section

section

noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.Moser.Logarithmic

variable {X : Type*} [MeasurableSpace X]

private theorem integral_rpow_root_le_const_mul_of_pointwise
    {mu : Measure X} {u v : X → ℝ} {p C : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hiu : Integrable (fun x => u x ^ p) mu)
    (hiv : Integrable (fun x => v x ^ p) mu)
    (hle : ∀ᵐ x ∂mu, u x ≤ C * v x) :
    (∫ x, u x ^ p ∂mu) ^ (1 / p) ≤
      C * (∫ x, v x ^ p ∂mu) ^ (1 / p) := by
  have hpoint : ∀ᵐ x ∂mu, u x ^ p ≤ (C * v x) ^ p := by
    filter_upwards [hle] with x hx
    exact Real.rpow_le_rpow (hu x) hx hp.le
  have hCv : Integrable (fun x => (C * v x) ^ p) mu := by
    refine (hiv.const_mul (C ^ p)).congr (ae_of_all mu fun x => ?_)
    exact (Real.mul_rpow hC (hv x)).symm
  have hmoment : (∫ x, u x ^ p ∂mu) ≤ ∫ x, (C * v x) ^ p ∂mu :=
    integral_mono_ae hiu hCv hpoint
  have hmoment' : (∫ x, u x ^ p ∂mu) ≤ C ^ p * ∫ x, v x ^ p ∂mu := by
    calc
      (∫ x, u x ^ p ∂mu) ≤ ∫ x, (C * v x) ^ p ∂mu := hmoment
      _ = ∫ x, C ^ p * v x ^ p ∂mu := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact Real.mul_rpow hC (hv x)
      _ = C ^ p * ∫ x, v x ^ p ∂mu := integral_const_mul _ _
  have hP : 0 ≤ ∫ x, u x ^ p ∂mu :=
    integral_nonneg fun x => Real.rpow_nonneg (hu x) p
  have hV : 0 ≤ ∫ x, v x ^ p ∂mu :=
    integral_nonneg fun x => Real.rpow_nonneg (hv x) p
  have hroot := Real.rpow_le_rpow hP hmoment' (div_nonneg zero_le_one hp.le)
  calc
    (∫ x, u x ^ p ∂mu) ^ (1 / p) ≤
        (C ^ p * ∫ x, v x ^ p ∂mu) ^ (1 / p) := hroot
    _ = C * (∫ x, v x ^ p ∂mu) ^ (1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hC p) hV,
        ← Real.rpow_mul hC]
      rw [show p * (1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]

theorem integral_rpow_le_exp_mul_integral_rpow_comp
    (mu : Measure (ℝ × X)) {a b center rate p : ℝ}
    (hrate : 0 ≤ rate) (hmu : ∀ᵐ z ∂mu, z.1 ∈ Ioc a b)
    (u : ℝ × X → ℝ) (hpos : ∀ z, 0 < u z) (hp : 0 < p)
    (hint : Integrable (fun z => u z ^ p) mu)
    (hint_comp : Integrable
      (fun z => (Real.exp (rate * z.1 - center) * u z) ^ p) mu) :
    (∫ z, u z ^ p ∂mu) ^ (1 / p) ≤
      Real.exp (center - rate * a) *
        (∫ z, (Real.exp (rate * z.1 - center) * u z) ^ p ∂mu) ^ (1 / p) := by
  have hC : 0 ≤ Real.exp (center - rate * a) := (Real.exp_pos _).le
  have hle : ∀ᵐ z ∂mu, u z ≤
      Real.exp (center - rate * a) * (Real.exp (rate * z.1 - center) * u z) := by
    filter_upwards [hmu] with z hz
    have hfactor : 0 ≤ rate * (z.1 - a) :=
      mul_nonneg hrate (sub_nonneg.mpr hz.1.le)
    have hone : 1 ≤ Real.exp (center - rate * a) *
        Real.exp (rate * z.1 - center) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      linarith
    calc
      u z = 1 * u z := (one_mul _).symm
      _ ≤ (Real.exp (center - rate * a) *
            Real.exp (rate * z.1 - center)) * u z :=
          mul_le_mul_of_nonneg_right hone (hpos z).le
      _ = Real.exp (center - rate * a) *
          (Real.exp (rate * z.1 - center) * u z) := by ring
  exact integral_rpow_root_le_const_mul_of_pointwise hp hC
    (fun z => (hpos z).le)
    (fun z => mul_nonneg (Real.exp_pos _).le (hpos z).le)
    hint hint_comp hle

theorem integral_rpow_root_inv_le_exp_mul_integral_rpow_root_comp
    (mu : Measure (ℝ × X)) {a b center rate p : ℝ}
    (hrate : 0 ≤ rate) (hmu : ∀ᵐ z ∂mu, z.1 ∈ Ioc a b)
    (u : ℝ × X → ℝ) (hpos : ∀ z, 0 < u z) (hp : 0 < p)
    (hint : Integrable (fun z => u z ^ (-p)) mu)
    (hint_comp : Integrable
      (fun z => (Real.exp (center - rate * z.1) * (u z)⁻¹) ^ p) mu) :
    (∫ z, u z ^ (-p) ∂mu) ^ (1 / p) ≤
      Real.exp (-center + rate * b) *
        (∫ z, (Real.exp (center - rate * z.1) * (u z)⁻¹) ^ p ∂mu) ^
          (1 / p) := by
  let uinv : ℝ × X → ℝ := fun z => (u z)⁻¹
  have hC : 0 ≤ Real.exp (-center + rate * b) := (Real.exp_pos _).le
  have hiu : Integrable (fun z => uinv z ^ p) mu := by
    refine hint.congr (ae_of_all mu fun z => ?_)
    exact Real.rpow_neg_eq_inv_rpow (u z) p
  have hle : ∀ᵐ z ∂mu, uinv z ≤
      Real.exp (-center + rate * b) *
        (Real.exp (center - rate * z.1) * uinv z) := by
    filter_upwards [hmu] with z hz
    have hfactor : 0 ≤ rate * (b - z.1) :=
      mul_nonneg hrate (sub_nonneg.mpr hz.2)
    have hone : 1 ≤ Real.exp (-center + rate * b) *
        Real.exp (center - rate * z.1) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      linarith
    calc
      uinv z = 1 * uinv z := (one_mul _).symm
      _ ≤ (Real.exp (-center + rate * b) *
            Real.exp (center - rate * z.1)) * uinv z :=
          mul_le_mul_of_nonneg_right hone (inv_nonneg.mpr (hpos z).le)
      _ = Real.exp (-center + rate * b) *
          (Real.exp (center - rate * z.1) * uinv z) := by ring
  have hmain := integral_rpow_root_le_const_mul_of_pointwise hp hC
    (fun z => inv_nonneg.mpr (hpos z).le)
    (fun z => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (hpos z).le))
    hiu hint_comp hle
  have hcongr : (∫ z, uinv z ^ p ∂mu) = ∫ z, u z ^ (-p) ∂mu := by
    apply integral_congr_ae
    filter_upwards [] with z
    exact (Real.rpow_neg_eq_inv_rpow (u z) p).symm
  rw [hcongr] at hmain
  simpa only [uinv] using hmain

end DifferentialGeometry.Analysis.Parabolic.Moser.Logarithmic

end

end

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Parabolic.Moser

theorem exp_centered_log_eq_rpow
    {r : ℝ} (hr : 0 < r) (p c : ℝ) :
    Real.exp (p * (Real.log r - c)) =
      Real.exp (-p * c) * r ^ p := by
  rw [mul_sub, Real.exp_sub]
  have hrpow : Real.exp (p * Real.log r) = r ^ p := by
    rw [Real.rpow_def_of_pos hr]
    congr 1
    ring
  rw [hrpow, div_eq_mul_inv, ← Real.exp_neg]
  have harg : -(p * c) = -p * c := by ring
  rw [harg]
  ring

theorem exp_neg_centered_log_eq_rpow
    {r : ℝ} (hr : 0 < r) (p c : ℝ) :
    Real.exp (-p * (Real.log r - c)) =
      Real.exp (p * c) * r ^ (-p) := by
  simpa only [neg_mul, neg_neg] using exp_centered_log_eq_rpow hr (-p) c

variable {α : Type*} [MeasurableSpace α]

theorem integral_exp_centered_log_eq_rpow
    (μ : Measure α) (u : α → ℝ)
    (hpos : ∀ x, 0 < u x) (p c : ℝ) :
    (∫ x, Real.exp (p * (Real.log (u x) - c)) ∂μ) =
      Real.exp (-p * c) * ∫ x, u x ^ p ∂μ := by
  calc
    (∫ x, Real.exp (p * (Real.log (u x) - c)) ∂μ) =
        ∫ x, Real.exp (-p * c) * u x ^ p ∂μ := by
          exact integral_congr_ae (ae_of_all μ fun x =>
            exp_centered_log_eq_rpow (hpos x) p c)
    _ = Real.exp (-p * c) * ∫ x, u x ^ p ∂μ := integral_const_mul _ _

theorem integral_exp_neg_centered_log_eq_rpow
    (μ : Measure α) (u : α → ℝ)
    (hpos : ∀ x, 0 < u x) (p c : ℝ) :
    (∫ x, Real.exp (-p * (Real.log (u x) - c)) ∂μ) =
      Real.exp (p * c) * ∫ x, u x ^ (-p) ∂μ := by
  calc
    (∫ x, Real.exp (-p * (Real.log (u x) - c)) ∂μ) =
        ∫ x, Real.exp (p * c) * u x ^ (-p) ∂μ := by
          exact integral_congr_ae (ae_of_all μ fun x =>
            exp_neg_centered_log_eq_rpow (hpos x) p c)
    _ = Real.exp (p * c) * ∫ x, u x ^ (-p) ∂μ := integral_const_mul _ _

theorem crossover_of_centered_exponential_bounds
    (μplus μminus : Measure α) (u : α → ℝ)
    (hpos : ∀ x, 0 < u x) {p c Aplus Aminus : ℝ}
    (hAplus : 0 ≤ Aplus)
    (hplus : (∫ x, Real.exp (p * (Real.log (u x) - c)) ∂μplus) ≤ Aplus)
    (hminus : (∫ x, Real.exp (-p * (Real.log (u x) - c)) ∂μminus) ≤ Aminus) :
    (∫ x, u x ^ p ∂μplus) * (∫ x, u x ^ (-p) ∂μminus) ≤
      Aplus * Aminus := by
  have hplus' :
      Real.exp (-p * c) * (∫ x, u x ^ p ∂μplus) ≤ Aplus := by
    rw [← integral_exp_centered_log_eq_rpow μplus u hpos p c]
    exact hplus
  have hminus' :
      Real.exp (p * c) * (∫ x, u x ^ (-p) ∂μminus) ≤ Aminus := by
    rw [← integral_exp_neg_centered_log_eq_rpow μminus u hpos p c]
    exact hminus
  have hmoment_minus : 0 ≤ ∫ x, u x ^ (-p) ∂μminus :=
    integral_nonneg fun x => Real.rpow_nonneg (hpos x).le _
  have hleft_minus :
      0 ≤ Real.exp (p * c) * (∫ x, u x ^ (-p) ∂μminus) :=
    mul_nonneg (Real.exp_pos _).le hmoment_minus
  have hmul := mul_le_mul hplus' hminus' hleft_minus hAplus
  have hexp : Real.exp (-p * c) * Real.exp (p * c) = 1 := by
    rw [← Real.exp_add]
    have : -p * c + p * c = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    (∫ x, u x ^ p ∂μplus) * (∫ x, u x ^ (-p) ∂μminus) =
        (Real.exp (-p * c) * Real.exp (p * c)) *
          ((∫ x, u x ^ p ∂μplus) * (∫ x, u x ^ (-p) ∂μminus)) := by
            rw [hexp, one_mul]
    _ = (Real.exp (-p * c) * (∫ x, u x ^ p ∂μplus)) *
          (Real.exp (p * c) * (∫ x, u x ^ (-p) ∂μminus)) := by ring
    _ ≤ Aplus * Aminus := hmul

theorem crossover_of_centered_level_set_decay
    (μplus μminus : Measure α)
    [IsFiniteMeasure μplus] [IsFiniteMeasure μminus]
    (u : α → ℝ) (hpos : ∀ x, 0 < u x)
    {basePlus baseMinus : Set α}
    {p c step ratio : ℝ}
    (hstep : 0 < step) (hratio_pos : 0 < ratio) (hratio_lt : ratio < 1)
    (hp : 0 < p) (hpdecay : p < -Real.log ratio / step)
    (hmeasPlus : AEMeasurable (fun x => Real.log (u x) - c) μplus)
    (hmeasMinus : AEMeasurable (fun x => Real.log (u x) - c) μminus)
    (hsubPlus : ∀ level,
      {x | level < Real.log (u x) - c} ⊆ basePlus)
    (hsubMinus : ∀ level,
      {x | level < -(Real.log (u x) - c)} ⊆ baseMinus)
    (hdecayPlus : ∀ level : ℝ, step ≤ level →
      μplus {x | level + step < Real.log (u x) - c} ≤
        ENNReal.ofReal ratio * μplus {x | level < Real.log (u x) - c})
    (hdecayMinus : ∀ level : ℝ, step ≤ level →
      μminus {x | level + step < -(Real.log (u x) - c)} ≤
        ENNReal.ofReal ratio * μminus {x | level < -(Real.log (u x) - c)}) :
    (∫ x, u x ^ p ∂μplus) * (∫ x, u x ^ (-p) ∂μminus) ≤
      (μplus.real Set.univ +
          (1 / ratio ^ 2 * μplus.real basePlus) * p /
            (-Real.log ratio / step - p)) *
        (μminus.real Set.univ +
          (1 / ratio ^ 2 * μminus.real baseMinus) * p /
            (-Real.log ratio / step - p)) := by
  have htailPlus : ∀ level : ℝ, 0 < level →
      μplus {x | level < Real.log (u x) - c} ≤
        ENNReal.ofReal
          ((1 / ratio ^ 2 * μplus.real basePlus) *
            Real.exp (-(-Real.log ratio / step) * level)) := by
    intro level hlevel
    have h :=
      DifferentialGeometry.Analysis.Integration.Measure.Estimates.level_set_exponential_decay_from_base_real
        μplus hsubPlus hstep hratio_pos hratio_lt hdecayPlus level
    have harg :
        -level * (-Real.log ratio / step) =
          -(-Real.log ratio / step) * level := by
      ring
    rw [harg] at h
    exact h
  have htailMinus : ∀ level : ℝ, 0 < level →
      μminus {x | level < -(Real.log (u x) - c)} ≤
        ENNReal.ofReal
          ((1 / ratio ^ 2 * μminus.real baseMinus) *
            Real.exp (-(-Real.log ratio / step) * level)) := by
    intro level hlevel
    have h :=
      DifferentialGeometry.Analysis.Integration.Measure.Estimates.level_set_exponential_decay_from_base_real
        μminus hsubMinus hstep hratio_pos hratio_lt hdecayMinus level
    have harg :
        -level * (-Real.log ratio / step) =
          -(-Real.log ratio / step) * level := by
      ring
    rw [harg] at h
    exact h
  exact MeasureTheory.integral_rpow_mul_integral_rpow_neg_le_of_exponential_tails
    μplus μminus u hpos hp hpdecay
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    hmeasPlus hmeasMinus htailPlus htailMinus

open Bundle Manifold Set
open scoped ContDiff Manifold _root_.Topology

open DifferentialGeometry.Analysis.Elliptic.Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
theorem localizedSpacetimeRpowNorm_le_exponentialTimeRescale
    {g : SmoothRiemannianMetric I M} (cutoff : SmoothScalar g)
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p a b : ℝ} (hp : 0 < p) (hrate : 0 ≤ rate) :
    localizedSpacetimeRpowNorm (I := I) (M := M) cutoff u p a b ≤
      Real.exp (center - rate * a) *
        localizedSpacetimeRpowNorm (I := I) (M := M) cutoff
          (exponentialTimeRescale rate center u) p a b := by
  let v := exponentialTimeRescale rate center u
  have hv := contMDiff_exponentialTimeRescale rate center u hu
  have hvpos := exponentialTimeRescale_pos rate center u hpos
  have hint := integrable_localizedSpacetimeRpow_of_continuous_pos
    (I := I) (M := M) cutoff u hu.continuous hpos p a b
  have hintv : Integrable (fun z : ℝ × M =>
      (Real.exp (rate * z.1 - center) * u z.1 z.2) ^ p)
      (localizedSpacetimeMeasure (I := I) (M := M) cutoff a b) := by
    simpa only [v, exponentialTimeRescale] using
      (integrable_localizedSpacetimeRpow_of_continuous_pos
        (I := I) (M := M) cutoff v hv.continuous hvpos p a b)
  have hmain :=
    DifferentialGeometry.Analysis.Parabolic.Moser.Logarithmic.integral_rpow_le_exp_mul_integral_rpow_comp
      (localizedSpacetimeMeasure (I := I) (M := M) cutoff a b)
      (a := a) (b := b) (center := center) (rate := rate) (p := p)
      hrate (ae_localizedSpacetimeMeasure_fst_mem_Ioc
        (I := I) (M := M) cutoff a b)
      (fun z : ℝ × M => u z.1 z.2) (fun z => hpos z.1 z.2) hp hint hintv
  simpa only [localizedSpacetimeRpowNorm, localizedSpacetimeRpowMoment,
    v, exponentialTimeRescale] using hmain

omit [I.Boundaryless] in
theorem localizedSpacetimeRpowNorm_inv_le_exponentialTimeRescale_inv
    {g : SmoothRiemannianMetric I M} (cutoff : SmoothScalar g)
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p a b : ℝ} (hp : 0 < p) (hrate : 0 ≤ rate) :
    localizedSpacetimeRpowNorm (I := I) (M := M) cutoff
        (fun t x => (u t x)⁻¹) p a b ≤
      Real.exp (-center + rate * b) *
        localizedSpacetimeRpowNorm (I := I) (M := M) cutoff
          (fun t x => (exponentialTimeRescale rate center u t x)⁻¹) p a b := by
  let uinv : ℝ → M → ℝ := fun t x => (u t x)⁻¹
  let vinv : ℝ → M → ℝ := fun t x =>
    Real.exp (center - rate * t) * (u t x)⁻¹
  have huinv : Continuous (fun z : ℝ × M => uinv z.1 z.2) :=
    hu.continuous.inv₀ fun z => (hpos z.1 z.2).ne'
  have hvinv : Continuous (fun z : ℝ × M => vinv z.1 z.2) := by
    dsimp only [vinv]
    have hexp : Continuous (fun z : ℝ × M =>
        Real.exp (center - rate * z.1)) :=
      Real.continuous_exp.comp
        (continuous_const.sub (continuous_const.mul continuous_fst))
    exact hexp.mul (hu.continuous.inv₀ fun z => (hpos z.1 z.2).ne')
  have hposinv : ∀ t x, 0 < uinv t x := fun t x => inv_pos.mpr (hpos t x)
  have hposvinv : ∀ t x, 0 < vinv t x := fun t x =>
    mul_pos (Real.exp_pos _) (hposinv t x)
  have hint : Integrable (fun z : ℝ × M => u z.1 z.2 ^ (-p))
      (localizedSpacetimeMeasure (I := I) (M := M) cutoff a b) := by
    simpa only [uinv, Real.rpow_neg_eq_inv_rpow] using
      (integrable_localizedSpacetimeRpow_of_continuous_pos
        (I := I) (M := M) cutoff uinv huinv hposinv p a b)
  have hintv : Integrable (fun z : ℝ × M =>
      (Real.exp (center - rate * z.1) * (u z.1 z.2)⁻¹) ^ p)
      (localizedSpacetimeMeasure (I := I) (M := M) cutoff a b) := by
    simpa only [vinv] using
      (integrable_localizedSpacetimeRpow_of_continuous_pos
        (I := I) (M := M) cutoff vinv hvinv hposvinv p a b)
  have hmain :=
    DifferentialGeometry.Analysis.Parabolic.Moser.Logarithmic.integral_rpow_root_inv_le_exp_mul_integral_rpow_root_comp
      (localizedSpacetimeMeasure (I := I) (M := M) cutoff a b)
      (a := a) (b := b) (center := center) (rate := rate) (p := p)
      hrate (ae_localizedSpacetimeMeasure_fst_mem_Ioc
        (I := I) (M := M) cutoff a b)
      (fun z : ℝ × M => u z.1 z.2) (fun z => hpos z.1 z.2) hp hint hintv
  have hlhs : localizedSpacetimeRpowNorm (I := I) (M := M) cutoff
      (fun t x => (u t x)⁻¹) p a b =
      (∫ z, u z.1 z.2 ^ (-p) ∂
        localizedSpacetimeMeasure (I := I) (M := M) cutoff a b) ^ (1 / p) := by
    rw [localizedSpacetimeRpowNorm_inv]
    rfl
  have hnorm_rhs : localizedSpacetimeRpowNorm (I := I) (M := M) cutoff
      (fun t x => (exponentialTimeRescale rate center u t x)⁻¹) p a b =
      (∫ z, vinv z.1 z.2 ^ p ∂
        localizedSpacetimeMeasure (I := I) (M := M) cutoff a b) ^ (1 / p) := by
    unfold localizedSpacetimeRpowNorm localizedSpacetimeRpowMoment
    apply congrArg (fun y : ℝ => y ^ (1 / p))
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp only [vinv, exponentialTimeRescale]
    rw [mul_inv_rev, ← Real.exp_neg,
      show -(rate * z.1 - center) = center - rate * z.1 by ring]
    rw [mul_comm]
  rw [hlhs, hnorm_rhs]
  exact hmain

omit [I.Boundaryless] in
theorem localizedSpacetimeRpowNorm_le_of_exponentialTimeRescale_bound_of_inv_bound
    {g : SmoothRiemannianMetric I M} (cutoff : SmoothScalar g)
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    (x : M) {p a b t D A B : ℝ}
    (hp : 0 < p) (hrate : 0 ≤ rate) (htD : t ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnorm : localizedSpacetimeRpowNorm (I := I) (M := M) cutoff
      (exponentialTimeRescale rate center u) p a b ≤ A)
    (hinv : (exponentialTimeRescale rate center u t x)⁻¹ ≤ B) :
    localizedSpacetimeRpowNorm (I := I) (M := M) cutoff u p a b ≤
      Real.exp (rate * (D - a)) * (A * B) * u t x := by
  let v := exponentialTimeRescale rate center u
  have hvpos : 0 < v t x := exponentialTimeRescale_pos rate center u hpos t x
  have hrescale := localizedSpacetimeRpowNorm_le_exponentialTimeRescale
    (I := I) (M := M) cutoff rate center u hu hpos
      (a := a) (b := b) hp hrate
  have hnorm' : localizedSpacetimeRpowNorm (I := I) (M := M) cutoff u p a b ≤
      Real.exp (center - rate * a) * A :=
    hrescale.trans (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le)
  have hone : 1 ≤ B * v t x := by
    calc
      1 = (v t x)⁻¹ * v t x := (inv_mul_cancel₀ hvpos.ne').symm
      _ ≤ B * v t x := mul_le_mul_of_nonneg_right hinv hvpos.le
  have hfirst : Real.exp (center - rate * a) * A ≤
      Real.exp (center - rate * a) * A * (B * v t x) := by
    calc
      Real.exp (center - rate * a) * A =
          Real.exp (center - rate * a) * A * 1 := (mul_one _).symm
      _ ≤ Real.exp (center - rate * a) * A * (B * v t x) :=
        mul_le_mul_of_nonneg_left hone
          (mul_nonneg (Real.exp_pos _).le hA)
  have hexp : Real.exp (center - rate * a) * A * (B * v t x) =
      Real.exp (rate * (t - a)) * (A * B) * u t x := by
    dsimp only [v, exponentialTimeRescale]
    calc
      Real.exp (center - rate * a) * A *
          (B * (Real.exp (rate * t - center) * u t x)) =
        (Real.exp (center - rate * a) * Real.exp (rate * t - center)) *
          (A * B) * u t x := by ring
      _ = Real.exp ((center - rate * a) + (rate * t - center)) *
          (A * B) * u t x := by rw [Real.exp_add]
      _ = Real.exp (rate * (t - a)) * (A * B) * u t x := by
        congr 1
        ring_nf
  have htime : Real.exp (rate * (t - a)) ≤ Real.exp (rate * (D - a)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right htD a) hrate)
  calc
    localizedSpacetimeRpowNorm (I := I) (M := M) cutoff u p a b ≤
        Real.exp (center - rate * a) * A := hnorm'
    _ ≤ Real.exp (center - rate * a) * A * (B * v t x) := hfirst
    _ = Real.exp (rate * (t - a)) * (A * B) * u t x := hexp
    _ ≤ Real.exp (rate * (D - a)) * (A * B) * u t x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htime (mul_nonneg hA hB)) (hpos t x).le

omit [I.Boundaryless] in
theorem localizedSpacetimeRpowNorm_mul_inv_le_of_exponentialTimeRescale
    {g : SmoothRiemannianMetric I M}
    (earlyCutoff lateCutoff : SmoothScalar g)
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p a b c d A : ℝ} (hp : 0 < p) (hrate : 0 ≤ rate)
    (hrescaled :
      localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff
          (exponentialTimeRescale rate center u) p a b *
        localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
          (fun t x => (exponentialTimeRescale rate center u t x)⁻¹) p c d ≤ A) :
    localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff u p a b *
        localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
          (fun t x => (u t x)⁻¹) p c d ≤
      Real.exp (rate * (d - a)) * A := by
  have hearly := localizedSpacetimeRpowNorm_le_exponentialTimeRescale
    (I := I) (M := M) earlyCutoff rate center u hu hpos
      (a := a) (b := b) hp hrate
  have hlate := localizedSpacetimeRpowNorm_inv_le_exponentialTimeRescale_inv
    (I := I) (M := M) lateCutoff rate center u hu hpos
      (a := c) (b := d) hp hrate
  have hrescaledEarlyNonneg := localizedSpacetimeRpowNorm_nonneg
    (I := I) (M := M) earlyCutoff (exponentialTimeRescale rate center u)
      (fun t x => (exponentialTimeRescale_pos rate center u hpos t x).le) p a b
  have hproduct := mul_le_mul hearly hlate
    (localizedSpacetimeRpowNorm_nonneg (I := I) (M := M) lateCutoff
      (fun t x => (u t x)⁻¹) (fun t x => (inv_pos.mpr (hpos t x)).le) p c d)
    (mul_nonneg (Real.exp_pos _).le hrescaledEarlyNonneg)
  have hexp : Real.exp (center - rate * a) * Real.exp (-center + rate * d) =
      Real.exp (rate * (d - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff u p a b *
          localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
            (fun t x => (u t x)⁻¹) p c d ≤
        (Real.exp (center - rate * a) *
          localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff
            (exponentialTimeRescale rate center u) p a b) *
          (Real.exp (-center + rate * d) *
            localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
              (fun t x => (exponentialTimeRescale rate center u t x)⁻¹)
                p c d) := hproduct
    _ = (Real.exp (center - rate * a) * Real.exp (-center + rate * d)) *
        (localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff
            (exponentialTimeRescale rate center u) p a b *
          localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
            (fun t x => (exponentialTimeRescale rate center u t x)⁻¹)
              p c d) := by ring
    _ = Real.exp (rate * (d - a)) *
        (localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff
            (exponentialTimeRescale rate center u) p a b *
          localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
            (fun t x => (exponentialTimeRescale rate center u t x)⁻¹)
              p c d) := by rw [hexp]
    _ ≤ Real.exp (rate * (d - a)) * A :=
      mul_le_mul_of_nonneg_left hrescaled (Real.exp_pos _).le

omit [I.Boundaryless] in
theorem localizedSpacetimeRpowNorm_mul_inv_le_of_exponentialTimeRescale_bounds
    {g : SmoothRiemannianMetric I M}
    (earlyCutoff lateCutoff : SmoothScalar g)
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2))
    (hpos : ∀ t x, 0 < u t x)
    {p a b c d Aplus Aminus : ℝ} (hp : 0 < p) (hrate : 0 ≤ rate)
    (hAplus : 0 ≤ Aplus)
    (hplus : localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff
      (exponentialTimeRescale rate center u) p a b ≤ Aplus)
    (hminus : localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
      (fun t x => (exponentialTimeRescale rate center u t x)⁻¹) p c d ≤ Aminus) :
    localizedSpacetimeRpowNorm (I := I) (M := M) earlyCutoff u p a b *
        localizedSpacetimeRpowNorm (I := I) (M := M) lateCutoff
          (fun t x => (u t x)⁻¹) p c d ≤
      Real.exp (rate * (d - a)) * (Aplus * Aminus) := by
  apply localizedSpacetimeRpowNorm_mul_inv_le_of_exponentialTimeRescale
    (I := I) (M := M) earlyCutoff lateCutoff rate center u hu hpos hp hrate
  exact mul_le_mul hplus hminus
    (localizedSpacetimeRpowNorm_nonneg (I := I) (M := M) lateCutoff
      (fun t x => (exponentialTimeRescale rate center u t x)⁻¹)
      (fun t x => (inv_pos.mpr
        (exponentialTimeRescale_pos rate center u hpos t x)).le) p c d)
    hAplus

theorem weak_harnack_power_of_crossover
    {u A D B C p : ℝ}
    (hu : 0 < u) (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B) (hp : 0 < p)
    (hcrossover : A * D ≤ C)
    (hreciprocal : u⁻¹ ≤ B * D ^ (1 / p)) :
    A ≤ C * B ^ p * u ^ p := by
  have hDne : D ≠ 0 := by
    intro hzero
    subst D
    rw [Real.zero_rpow (div_pos one_pos hp).ne', mul_zero] at hreciprocal
    exact (not_le_of_gt (inv_pos.mpr hu)) hreciprocal
  have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr hu.le) hreciprocal hp.le
  have hrpow' : (u ^ p)⁻¹ ≤ B ^ p * D := by
    rw [Real.inv_rpow hu.le, Real.mul_rpow hB (Real.rpow_nonneg hD _)] at hrpow
    have hpinv : 1 / p = p⁻¹ := one_div p
    rw [hpinv, Real.rpow_inv_rpow hD hp.ne'] at hrpow
    exact hrpow
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have hone : 1 ≤ B ^ p * D * u ^ p := by
    calc
      1 = (u ^ p)⁻¹ * u ^ p := (inv_mul_cancel₀ hup.ne').symm
      _ ≤ (B ^ p * D) * u ^ p :=
        mul_le_mul_of_nonneg_right hrpow' hup.le
      _ = B ^ p * D * u ^ p := rfl
  have hA_le : A ≤ A * (B ^ p * D * u ^ p) := by
    calc
      A = A * 1 := (mul_one A).symm
      _ ≤ A * (B ^ p * D * u ^ p) := mul_le_mul_of_nonneg_left hone hA
  have hfactor : 0 ≤ B ^ p * u ^ p :=
    mul_nonneg (Real.rpow_nonneg hB _) hup.le
  calc
    A ≤ A * (B ^ p * D * u ^ p) := hA_le
    _ = (A * D) * (B ^ p * u ^ p) := by ring
    _ ≤ C * (B ^ p * u ^ p) :=
      mul_le_mul_of_nonneg_right hcrossover hfactor
    _ = C * B ^ p * u ^ p := by ring

theorem weak_harnack_of_crossover
    {u A D B C p : ℝ}
    (hu : 0 < u) (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : 0 < p)
    (hcrossover : A * D ≤ C)
    (hreciprocal : u⁻¹ ≤ B * D ^ (1 / p)) :
    A ^ (1 / p) ≤ C ^ (1 / p) * B * u := by
  have hpower := weak_harnack_power_of_crossover
    hu hA hD hB hp hcrossover hreciprocal
  have hexponent : 0 ≤ 1 / p := (div_pos one_pos hp).le
  have hroot := Real.rpow_le_rpow hA hpower hexponent
  have hup : 0 ≤ u := hu.le
  have hright : 0 ≤ C * B ^ p :=
    mul_nonneg hC (Real.rpow_nonneg hB _)
  rw [show C * B ^ p * u ^ p = (C * B ^ p) * (u ^ p) by ring,
    Real.mul_rpow hright (Real.rpow_nonneg hup _),
    Real.mul_rpow hC (Real.rpow_nonneg hB _)] at hroot
  rw [← Real.rpow_mul hB, ← Real.rpow_mul hup] at hroot
  have hcancel : p * (1 / p) = 1 := by field_simp [hp.ne']
  rw [hcancel, Real.rpow_one, Real.rpow_one] at hroot
  simpa only [mul_assoc] using hroot

end DifferentialGeometry.Analysis.Parabolic.Moser

end
