module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.FirstDerivative.LpPower
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Flux.Kernel
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Tail

@[expose] public section

noncomputable section

section GaussianSplitSource

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def baseD1Half (x : V) : ℝ :=
  ((2 : ℝ)⁻¹ * ‖x‖) *
    ((baseHeatMass V)⁻¹ * Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseD1Half_nonneg (x : V) : 0 ≤ baseD1Half x := by
  unfold baseD1Half
  exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg x))
    (mul_nonneg (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le)
      (Real.exp_pos _).le)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem baseD1_split (x : V) :
    baseD1Maj x =
      baseD1Half x * Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2) := by
  have hexp : Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2) =
      Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2) *
        Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold baseD1Maj baseD1Half baseHeat
  rw [hexp]
  ring

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem baseD1Half_scale (x : V) :
    baseD1Half x = Real.sqrt 2 *
      baseD1Maj ((Real.sqrt 2)⁻¹ • x) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hnorm : ‖(Real.sqrt 2)⁻¹ • x‖ =
      (Real.sqrt 2)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  have hinv2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, hs2]
  have harg : -(4 : ℝ)⁻¹ * ((Real.sqrt 2)⁻¹ * ‖x‖) ^ 2 =
      -(8 : ℝ)⁻¹ * ‖x‖ ^ 2 := by
    rw [mul_pow, hinv2]
    ring
  have hcancel : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hs.ne'
  unfold baseD1Half baseD1Maj baseHeat
  rw [hnorm, harg]
  symm
  calc
    Real.sqrt 2 *
          (((2 : ℝ)⁻¹ * ((Real.sqrt 2)⁻¹ * ‖x‖)) *
            ((baseHeatMass V)⁻¹ *
              Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2))) =
        (Real.sqrt 2 * (Real.sqrt 2)⁻¹) *
          (((2 : ℝ)⁻¹ * ‖x‖) *
            ((baseHeatMass V)⁻¹ *
              Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2))) := by ring
    _ = ((2 : ℝ)⁻¹ * ‖x‖) *
        ((baseHeatMass V)⁻¹ *
          Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by rw [hcancel, one_mul]

theorem baseD1Half_rpow {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun x : V ↦ (baseD1Half x) ^ p) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hbase := (baseD1Maj_rpow (V := V) hp1 hp2).comp_smul
    (inv_ne_zero hs.ne')
  have hscaled := hbase.const_mul ((Real.sqrt 2) ^ p)
  convert hscaled using 1
  funext x
  rw [baseD1Half_scale (V := V) x,
    Real.mul_rpow hs.le (baseD1Maj_nonneg _)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseD1Half_le (x : V) :
    baseD1Half x ≤ 2 * (baseHeatMass V)⁻¹ := by
  let r : ℝ := ‖x‖
  let a : ℝ := (8 : ℝ)⁻¹ * r ^ 2
  have hr0 : 0 ≤ r := norm_nonneg x
  have hpoly : r / 4 ≤ 1 + a := by
    dsimp [a]
    nlinarith [sq_nonneg (r - 1)]
  have hrexp : r / 4 ≤ Real.exp a :=
    hpoly.trans (by simpa only [add_comm] using Real.add_one_le_exp a)
  have hmul := mul_le_mul_of_nonneg_right hrexp (Real.exp_pos (-a)).le
  have hrad : (2 : ℝ)⁻¹ * r * Real.exp (-a) ≤ 2 := by
    calc
      (2 : ℝ)⁻¹ * r * Real.exp (-a) =
          2 * ((r / 4) * Real.exp (-a)) := by ring
      _ ≤ 2 * (Real.exp a * Real.exp (-a)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 := by rw [← Real.exp_add]; norm_num
  dsimp only [r, a] at hrad
  have hrad' : (2 : ℝ)⁻¹ * ‖x‖ *
      Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2) ≤ 2 := by
    convert hrad using 1
    ring_nf
  unfold baseD1Half
  calc
    ((2 : ℝ)⁻¹ * ‖x‖) *
          ((baseHeatMass V)⁻¹ *
            Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2)) =
        (baseHeatMass V)⁻¹ *
          ((2 : ℝ)⁻¹ * ‖x‖ *
            Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by ring
    _ ≤ (baseHeatMass V)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hrad'
        (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le)
    _ = 2 * (baseHeatMass V)⁻¹ := by ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseD1Maj_gauss (x : V) :
    baseD1Maj x ≤
      2 * (baseHeatMass V)⁻¹ *
        Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2) := by
  rw [baseD1_split (V := V) x]
  exact mul_le_mul_of_nonneg_right (baseD1Half_le (V := V) x)
    (Real.exp_pos _).le

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseD1Tail_le {R : ℝ} (hR : 0 ≤ R) {x : V} (hx : R ≤ ‖x‖) :
    baseD1Maj x ≤
      Real.exp (-(8 : ℝ)⁻¹ * R ^ 2) * baseD1Half x := by
  have hsq : R ^ 2 ≤ ‖x‖ ^ 2 :=
    (sq_le_sq₀ hR (norm_nonneg x)).2 hx
  have hexp : Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2) ≤
      Real.exp (-(8 : ℝ)⁻¹ * R ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [baseD1_split (V := V) x]
  calc
    baseD1Half x * Real.exp (-(8 : ℝ)⁻¹ * ‖x‖ ^ 2) ≤
        baseD1Half x * Real.exp (-(8 : ℝ)⁻¹ * R ^ 2) :=
      mul_le_mul_of_nonneg_left hexp (baseD1Half_nonneg (V := V) x)
    _ = Real.exp (-(8 : ℝ)⁻¹ * R ^ 2) * baseD1Half x := mul_comm _ _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseD1Tail_pow {R p : ℝ} (hR : 0 ≤ R) (hp : 0 ≤ p)
    {x : V} (hx : R ≤ ‖x‖) :
    (baseD1Maj x) ^ p ≤
      (Real.exp (-(8 : ℝ)⁻¹ * R ^ 2)) ^ p *
        (baseD1Half x) ^ p := by
  have hpow := Real.rpow_le_rpow (baseD1Maj_nonneg x)
    (baseD1Tail_le (V := V) hR hx) hp
  rw [Real.mul_rpow (Real.exp_pos _).le
    (baseD1Half_nonneg (V := V) x)] at hpow
  exact hpow

def baseD1HalfMass (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (p : ℝ) : ℝ :=
  ∫ x : V, (baseD1Half x) ^ p

omit [Nontrivial V] in
theorem baseD1HalfMass_nn (p : ℝ) : 0 ≤ baseD1HalfMass V p := by
  unfold baseD1HalfMass
  exact integral_nonneg fun x ↦
    Real.rpow_nonneg (baseD1Half_nonneg (V := V) x) p

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end GaussianSplitSource

section TailSource

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def heatD1Half (t : ℝ) (x : V) : ℝ :=
  ((heatScale t) ^ Module.finrank ℝ V)⁻¹ * (heatScale t)⁻¹ *
    baseD1Half ((heatScale t)⁻¹ • x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem heatD1Half_nonneg (t : ℝ) (x : V) : 0 ≤ heatD1Half t x := by
  unfold heatD1Half
  exact mul_nonneg
    (mul_nonneg
      (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (baseD1Half_nonneg (V := V) _)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem heatD1Half_pow {t p : ℝ} (ht : 0 < t) (x : V) :
    (heatD1Half t x) ^ p =
      ((((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
          (heatScale t)⁻¹) ^ p) *
        (baseD1Half ((heatScale t)⁻¹ • x)) ^ p := by
  unfold heatD1Half
  rw [Real.mul_rpow
    (mul_nonneg
      (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
      (inv_nonneg.mpr (heatScale_pos ht).le))
    (baseD1Half_nonneg (V := V) _)]

theorem heatD1Half_rpow {t p : ℝ} (ht : 0 < t)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun x : V ↦ (heatD1Half t x) ^ p) := by
  simp_rw [heatD1Half_pow (V := V) ht]
  exact ((baseD1Half_rpow (V := V) hp1 hp2).comp_smul
    (inv_ne_zero (heatScale_pos ht).ne')).const_mul _

omit [Nontrivial V] in
theorem heatD1Half_shift {t p : ℝ} (ht : 0 < t) (x : V) :
    ∫ y : V, (heatD1Half t (x - y)) ^ p =
      t ^ (((Module.finrank ℝ V : ℝ) * (1 - p) - p) / 2) *
        baseD1HalfMass V p := by
  rw [integral_sub_left_eq_self
    (fun y : V ↦ (heatD1Half t y) ^ p) (volume : Measure V) x]
  simp_rw [heatD1Half_pow (V := V) ht]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
      (fun y : V ↦ (baseD1Half y) ^ p) (heatScale_pos ht).le]
  simp only [smul_eq_mul, baseD1HalfMass]
  calc
    ((((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
          (heatScale t)⁻¹) ^ p) *
          ((heatScale t) ^ Module.finrank ℝ V * baseD1HalfMass V p) =
        (((((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
          (heatScale t)⁻¹) ^ p) *
          (heatScale t) ^ Module.finrank ℝ V) * baseD1HalfMass V p := by ring
    _ = t ^ (((Module.finrank ℝ V : ℝ) * (1 - p) - p) / 2) *
        baseD1HalfMass V p := by rw [heatD1Pow_scale (V := V) ht]

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD1Tail_pow {t k p : ℝ} (ht : 0 < t) (hk : 0 ≤ k)
    (hp : 0 ≤ p) {x : V}
    (hx : k ≤ ‖(heatScale t)⁻¹ • x‖) :
    (heatD1Maj t x) ^ p ≤
      (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p *
        (heatD1Half t x) ^ p := by
  have hbase := baseD1Tail_pow (V := V) hk hp hx
  rw [heatD1Maj_pow (V := V) ht, heatD1Half_pow (V := V) ht]
  have hfront : 0 ≤
      ((((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
        (heatScale t)⁻¹) ^ p) :=
    Real.rpow_nonneg
      (mul_nonneg
        (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
        (inv_nonneg.mpr (heatScale_pos ht).le)) p
  calc
    ((((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
          (heatScale t)⁻¹) ^ p) *
          (baseD1Maj ((heatScale t)⁻¹ • x)) ^ p ≤
        ((((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
          (heatScale t)⁻¹) ^ p) *
          ((Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p *
            (baseD1Half ((heatScale t)⁻¹ • x)) ^ p) :=
      mul_le_mul_of_nonneg_left hbase hfront
    _ = (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p *
        (((((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
          (heatScale t)⁻¹) ^ p) *
            (baseD1Half ((heatScale t)⁻¹ • x)) ^ p) := by ring

theorem kochLammFluxSlice_pow {R k s p : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hs : s ∈ Ioc (R ^ 2 / 2) (R ^ 2)) (hst : s ≠ R ^ 2)
    (x : V) {S : Set V} (hSm : MeasurableSet S)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    (∫ y : V, (heatD1Maj (R ^ 2 - s) (x - y)) ^ p
      ∂(volume : Measure V).restrict S) ≤
      (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p *
        ((R ^ 2 - s) ^
          (((Module.finrank ℝ V : ℝ) * (1 - p) - p) / 2) *
            baseD1HalfMass V p) := by
  let u : ℝ := R ^ 2 - s
  let D : ℝ := (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p
  have hu : 0 < u := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hmajor : Integrable
      (fun y : V ↦ (heatD1Maj u (x - y)) ^ p)
      ((volume : Measure V).restrict S) := by
    have hfull : Integrable (fun y : V ↦ (heatD1Maj u y) ^ p) := by
      simp_rw [heatD1Maj_pow (V := V) hu]
      exact ((baseD1Maj_rpow (V := V) hp1 hp2).comp_smul
        (inv_ne_zero (heatScale_pos hu).ne')).const_mul _
    exact (hfull.comp_sub_left x).mono_measure Measure.restrict_le_self
  have hhalf : Integrable
      (fun y : V ↦ D * (heatD1Half u (x - y)) ^ p) :=
    ((heatD1Half_rpow (V := V) hu hp1 hp2).comp_sub_left x).const_mul _
  have hpoint :
      (fun y : V ↦ (heatD1Maj u (x - y)) ^ p) ≤ᵐ[
        (volume : Measure V).restrict S]
      (fun y : V ↦ D * (heatD1Half u (x - y)) ^ p) := by
    filter_upwards [ae_restrict_mem hSm] with y hy
    have hstrong := kochLammTerm_scaled (V := V) hR hk hs hst (hfar y hy)
    have hkroot : k ≤ Real.sqrt 2 * k := by
      calc
        k = 1 * k := by ring
        _ ≤ Real.sqrt 2 * k :=
          mul_le_mul_of_nonneg_right Real.one_lt_sqrt_two.le hk
    have hscaled : k ≤ ‖(heatScale u)⁻¹ • (x - y)‖ :=
      hkroot.trans hstrong
    simpa only [D, u] using
      (heatD1Tail_pow (V := V) hu hk hp0 hscaled)
  calc
    (∫ y : V, (heatD1Maj (R ^ 2 - s) (x - y)) ^ p
        ∂(volume : Measure V).restrict S) =
        ∫ y : V, (heatD1Maj u (x - y)) ^ p
          ∂(volume : Measure V).restrict S := by rfl
    _ ≤ ∫ y : V, D * (heatD1Half u (x - y)) ^ p
          ∂(volume : Measure V).restrict S :=
      integral_mono_ae hmajor
        (hhalf.mono_measure Measure.restrict_le_self) hpoint
    _ ≤ ∫ y : V, D * (heatD1Half u (x - y)) ^ p :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun y ↦
          mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le p)
            (Real.rpow_nonneg (heatD1Half_nonneg (V := V) u (x - y)) p))
        hhalf
    _ = D * (u ^
          (((Module.finrank ℝ V : ℝ) * (1 - p) - p) / 2) *
            baseD1HalfMass V p) := by
      rw [integral_const_mul, heatD1Half_shift (V := V) hu x]
    _ = (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p *
        ((R ^ 2 - s) ^
          (((Module.finrank ℝ V : ℝ) * (1 - p) - p) / 2) *
            baseD1HalfMass V p) := rfl

def kochLammFluxTailPow (R : ℝ) (x : V) (S : Set V) : ℝ :=
  ∫ z : ℝ × V, ‖kochLammFluxMajor (R ^ 2) x z‖ ^ kochLammPDual V
    ∂kochLammTailMeasure (V := V) R S

theorem kochLammFluxTail_pow {R k : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (x : V) {S : Set V} (hSm : MeasurableSet S)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    kochLammFluxTailPow (V := V) R x S ≤
      (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ kochLammPDual V *
        (((R ^ 2 / 2) ^ (kochLammD1Exp V + 1) /
          (kochLammD1Exp V + 1)) * baseD1HalfMass V (kochLammPDual V)) := by
  let p : ℝ := kochLammPDual V
  let D : ℝ := (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p
  have hp : 0 < p := (kochLammPDual_holder (V := V)).pos
  have hμ : kochLammTailMeasure (V := V) R S ≤
      kochLammTermMeasure (V := V) (R ^ 2) := by
    unfold kochLammTailMeasure kochLammTermMeasure
    rw [Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono
      (Set.prod_mono (subset_refl _) (Set.subset_univ _)) le_rfl
  have hi : Integrable
      (fun z : ℝ × V ↦ ‖kochLammFluxMajor (R ^ 2) x z‖ ^ p)
      (kochLammTailMeasure (V := V) R S) := by
    have hg := (kochLammFluxMajor_memLp (V := V) (t := R ^ 2) x).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    have hg' : Integrable
        (fun z : ℝ × V ↦ ‖kochLammFluxMajor (R ^ 2) x z‖ ^ p)
        (kochLammTermMeasure (V := V) (R ^ 2)) := by
      simpa only [ENNReal.toReal_ofReal hp.le, p] using hg
    exact hg'.mono_measure hμ
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ R ^ 2 := by
    simp [ae_iff, measure_singleton]
  have hslice : ∀ᵐ s ∂volume.restrict (Ioc (R ^ 2 / 2) (R ^ 2)),
      (∫ y : V, ‖kochLammFluxMajor (R ^ 2) x (s, y)‖ ^ p
          ∂(volume : Measure V).restrict S) ≤
        D * ((R ^ 2 - s) ^ kochLammD1Exp V * baseD1HalfMass V p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hne] with s hs hst
    have hu : 0 < R ^ 2 - s :=
      sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hslice' := kochLammFluxSlice_pow (V := V) hR hk
      (kochLammPDual_one (V := V)) (kochLammPDual_two (V := V)) hs hst x hSm hfar
    calc
      (∫ y : V, ‖kochLammFluxMajor (R ^ 2) x (s, y)‖ ^ p
          ∂(volume : Measure V).restrict S) =
          ∫ y : V, (heatD1Maj (R ^ 2 - s) (x - y)) ^ p
            ∂(volume : Measure V).restrict S := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_of_nonneg
          (kochLammFluxMajor_nonneg (V := V) (R ^ 2) x (s, y))]
        rfl
      _ ≤ (Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)) ^ p *
          ((R ^ 2 - s) ^
            (((Module.finrank ℝ V : ℝ) * (1 - p) - p) / 2) *
              baseD1HalfMass V p) := hslice'
      _ = D * ((R ^ 2 - s) ^ kochLammD1Exp V *
          baseD1HalfMass V p) := by
        simp only [D, p, kochLammD1Exp]
  have hright : Integrable
      (fun s : ℝ ↦ D *
        ((R ^ 2 - s) ^ kochLammD1Exp V * baseD1HalfMass V p))
      (volume.restrict (Ioc (R ^ 2 / 2) (R ^ 2))) :=
    (((kochLammD1Time_intble (V := V)).1.mul_const _).const_mul _)
  have hi' : Integrable
      (fun z : ℝ × V ↦ ‖kochLammFluxMajor (R ^ 2) x z‖ ^ p)
      ((volume.restrict (Ioc (R ^ 2 / 2) (R ^ 2))).prod
        ((volume : Measure V).restrict S)) := by
    simpa only [kochLammTailMeasure] using hi
  change
    (∫ z : ℝ × V, ‖kochLammFluxMajor (R ^ 2) x z‖ ^ p
      ∂((volume.restrict (Ioc (R ^ 2 / 2) (R ^ 2))).prod
        ((volume : Measure V).restrict S))) ≤
      D * (((R ^ 2 / 2) ^ (kochLammD1Exp V + 1) /
        (kochLammD1Exp V + 1)) * baseD1HalfMass V p)
  rw [integral_prod _ hi']
  calc
    (∫ s : ℝ, ∫ y : V, ‖kochLammFluxMajor (R ^ 2) x (s, y)‖ ^ p
          ∂(volume : Measure V).restrict S
        ∂volume.restrict (Ioc (R ^ 2 / 2) (R ^ 2))) ≤
        ∫ s : ℝ, D *
          ((R ^ 2 - s) ^ kochLammD1Exp V * baseD1HalfMass V p)
          ∂volume.restrict (Ioc (R ^ 2 / 2) (R ^ 2)) :=
      integral_mono_ae hi'.integral_prod_left hright hslice
    _ = D * (((R ^ 2 / 2) ^ (kochLammD1Exp V + 1) /
          (kochLammD1Exp V + 1)) * baseD1HalfMass V p) := by
      rw [integral_const_mul, integral_mul_const,
        kochLammD1Time_set (V := V) (sq_pos_of_pos hR)]

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end TailSource

section TailScaleHostSource

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def kochLammFluxHalfCore (t : ℝ) : ℝ :=
  ((t / 2) ^ (kochLammD1Exp V + 1) / (kochLammD1Exp V + 1)) *
    baseD1HalfMass V (kochLammPDual V)

def kochLammFluxHalfRoot (t : ℝ) : ℝ :=
  (kochLammFluxHalfCore (V := V) t) ^ (1 / kochLammPDual V)

def kochLammFluxTailC (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : ℝ :=
  kochLammFluxHalfRoot (V := V) 1

omit [Nontrivial V] in
theorem kochLammFluxHalf_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ kochLammFluxHalfCore (V := V) t := by
  have ha : 0 ≤ kochLammD1Exp V + 1 := by
    linarith [kochLammD1Exp_gt (V := V)]
  unfold kochLammFluxHalfCore
  exact mul_nonneg
    (div_nonneg (Real.rpow_nonneg (half_pos ht).le _) ha)
    (baseD1HalfMass_nn (V := V) (kochLammPDual V))

omit [Nontrivial V] in
theorem kochLammFluxHalf_scale {R : ℝ} (hR : 0 < R) :
    kochLammFluxHalfCore (V := V) (R ^ 2) =
      (kochLammLpScaleR (V := V) R) ^ kochLammPDual V *
        kochLammFluxHalfCore (V := V) 1 := by
  have hp : 0 < kochLammPDual V := (kochLammPDual_holder (V := V)).pos
  have hexp :
      2 * (kochLammD1Exp V + 1) =
        (2 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammPDual V := by
    have hdiv := kochLammD1Scale_exp (V := V)
    have hmul : kochLammD1Exp V + 1 =
        (1 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammPDual V :=
      (div_eq_iff hp.ne').mp hdiv
    rw [hmul]
    ring
  have hscalePow :
      (kochLammLpScaleR (V := V) R) ^ kochLammPDual V =
        R ^ ((2 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammPDual V) := by
    simpa only [kochLammLpScaleR, kochLammDim] using
      (Real.rpow_mul hR.le
        (2 / (Module.finrank ℝ V + 4 : ℝ)) (kochLammPDual V)).symm
  have hpow :
      (R ^ 2 / 2) ^ (kochLammD1Exp V + 1) =
        (kochLammLpScaleR (V := V) R) ^ kochLammPDual V *
          ((1 : ℝ) / 2) ^ (kochLammD1Exp V + 1) := by
    rw [show R ^ 2 / 2 = R ^ 2 * ((1 : ℝ) / 2) by ring]
    rw [Real.mul_rpow (sq_nonneg R) (by positivity)]
    rw [← Real.rpow_natCast_mul hR.le 2 (kochLammD1Exp V + 1)]
    rw [hscalePow]
    norm_num only [Nat.cast_ofNat]
    rw [hexp]
  unfold kochLammFluxHalfCore
  rw [hpow]
  norm_num only [one_div, one_pow]
  ring

omit [Nontrivial V] in
theorem kochLammFluxHRoot_scale {R : ℝ} (hR : 0 < R) :
    kochLammFluxHalfRoot (V := V) (R ^ 2) =
      kochLammFluxTailC V * kochLammLpScaleR (V := V) R := by
  have hp : 0 < kochLammPDual V := (kochLammPDual_holder (V := V)).pos
  have hs : 0 < kochLammLpScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hc : 0 ≤ kochLammFluxHalfCore (V := V) 1 :=
    kochLammFluxHalf_nonneg (V := V) one_pos
  have hpinv : kochLammPDual V * (1 / kochLammPDual V) = 1 := by
    field_simp [hp.ne']
  unfold kochLammFluxTailC kochLammFluxHalfRoot
  rw [kochLammFluxHalf_scale (V := V) hR]
  rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hc]
  rw [← Real.rpow_mul hs.le, hpinv, Real.rpow_one]
  ring

omit [Nontrivial V] in
theorem kochLammFluxTailPow_nn (R : ℝ) (x : V) (S : Set V) :
    0 ≤ kochLammFluxTailPow (V := V) R x S := by
  unfold kochLammFluxTailPow
  exact integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _

theorem kochLammFluxTail_integral_rpow_le {R k : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (x : V) {S : Set V} (hSm : MeasurableSet S)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    (kochLammFluxTailPow (V := V) R x S) ^ (1 / kochLammPDual V) ≤
      Real.exp (-(8 : ℝ)⁻¹ * k ^ 2) *
        (kochLammFluxTailC V * kochLammLpScaleR (V := V) R) := by
  let p : ℝ := kochLammPDual V
  let E : ℝ := Real.exp (-(8 : ℝ)⁻¹ * k ^ 2)
  have hp : 0 < p := (kochLammPDual_holder (V := V)).pos
  have hE : 0 < E := Real.exp_pos _
  have hcore : 0 ≤ kochLammFluxHalfCore (V := V) (R ^ 2) :=
    kochLammFluxHalf_nonneg (V := V) (sq_pos_of_pos hR)
  have htail : kochLammFluxTailPow (V := V) R x S ≤
      E ^ p * kochLammFluxHalfCore (V := V) (R ^ 2) := by
    simpa only [E, p, kochLammFluxHalfCore] using
      (kochLammFluxTail_pow (V := V) hR hk x hSm hfar)
  have hroot := Real.rpow_le_rpow
    (kochLammFluxTailPow_nn (V := V) R x S) htail
    (by positivity : 0 ≤ 1 / p)
  have hpinv : p * (1 / p) = 1 := by
    field_simp [hp.ne']
  calc
    (kochLammFluxTailPow (V := V) R x S) ^ (1 / kochLammPDual V) =
        (kochLammFluxTailPow (V := V) R x S) ^ (1 / p) := rfl
    _ ≤ (E ^ p * kochLammFluxHalfCore (V := V) (R ^ 2)) ^ (1 / p) := hroot
    _ = E * (kochLammFluxHalfCore (V := V) (R ^ 2)) ^ (1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hE.le p) hcore]
      rw [← Real.rpow_mul hE.le, hpinv, Real.rpow_one]
    _ = E * (kochLammFluxTailC V * kochLammLpScaleR (V := V) R) := by
      rw [show (kochLammFluxHalfCore (V := V) (R ^ 2)) ^ (1 / p) =
          kochLammFluxTailC V * kochLammLpScaleR (V := V) R by
        simpa only [kochLammFluxHalfRoot, p] using
          (kochLammFluxHRoot_scale (V := V) hR)]
    _ = Real.exp (-(8 : ℝ)⁻¹ * k ^ 2) *
        (kochLammFluxTailC V * kochLammLpScaleR (V := V) R) := rfl

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end TailScaleHostSource

end
