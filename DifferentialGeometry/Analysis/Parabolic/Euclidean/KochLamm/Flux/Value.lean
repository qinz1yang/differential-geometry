module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Covering.Quantitative
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.EarlyTime.Flux
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Carleson
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Flux.Summation
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Potential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open Real
open scoped ENNReal

def fluxShellWeight (d k : ℕ) : ℝ :=
  (5 * ((k + 1 : ℕ) : ℝ)) ^ d * ((k + 1 : ℕ) : ℝ) *
    Real.exp (-(4 : ℝ)⁻¹ * (k : ℝ))

theorem fluxShellWeight_sum (d : ℕ) : Summable (fluxShellWeight d) := by
  have hbase := Real.summable_pow_mul_exp_neg_nat_mul (d + 1)
    (by norm_num : 0 < (4 : ℝ)⁻¹)
  have hsucc := hbase.comp_injective Nat.succ_injective
  have hmul := hsucc.mul_left
    ((5 : ℝ) ^ d * Real.exp (4 : ℝ)⁻¹)
  have heq : fluxShellWeight d = fun k : ℕ =>
      (5 : ℝ) ^ d * Real.exp (4 : ℝ)⁻¹ *
        (((k + 1 : ℕ) : ℝ) ^ (d + 1) *
          Real.exp (-(4 : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ)))) := by
    funext k
    unfold fluxShellWeight
    rw [mul_pow]
    calc
      (5 ^ d * (((k + 1 : ℕ) : ℝ)) ^ d) * (((k + 1 : ℕ) : ℝ)) *
            Real.exp (-(4 : ℝ)⁻¹ * (k : ℝ)) =
          (5 ^ d * Real.exp (4 : ℝ)⁻¹) *
            ((((k + 1 : ℕ) : ℝ)) ^ (d + 1) *
              Real.exp (-(4 : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ)))) := by
        have hexp : Real.exp (-(4 : ℝ)⁻¹ * (k : ℝ)) =
            Real.exp (4 : ℝ)⁻¹ *
              Real.exp (-(4 : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          norm_num
          ring
        rw [pow_succ, hexp]
        ring
      _ = _ := rfl
  rw [heq]
  simpa only [Function.comp_apply] using hmul

def fluxShellSeries (d : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (fluxShellWeight d k)

theorem fluxShellSeries_ne_top (d : ℕ) : fluxShellSeries d ≠ ∞ :=
  (fluxShellWeight_sum d).tsum_ofReal_ne_top

omit [MeasurableSpace V]
  [BorelSpace V] in
theorem fluxShell_cover {t : ℝ} (ht : 0 < t) (x : V) (k : ℕ) :
    ∃ s : Finset V,
      s.card ≤ (5 * (k + 1)) ^ Module.finrank ℝ V ∧
        fluxShell t x k ⊆ ⋃ c ∈ s, Metric.ball c (heatScale t) := by
  obtain ⟨s, hcard, hcover⟩ :=
    exists_shell_cover x (heatScale_pos ht) k
  refine ⟨s, hcard, fun y hy ↦ hcover ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact hy.2.le

omit [CompleteSpace F] in
theorem KochLammSourceOne.earlyFlux_norm {T t : ℝ} {A₂ Aₚ : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (w : V) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceOne T A₂ Aₚ f) :
    ‖heatEarly1 t w f x‖ₑ ≤
      ENNReal.ofReal ‖w‖ * earlyFluxC V * (A₂ : ℝ≥0∞) *
        fluxShellSeries (Module.finrank ℝ V) := by
  have hsum :
      (∑' k : ℕ, ENNReal.ofReal
        ((5 * ((k + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ V *
          ((k + 1 : ℕ) : ℝ) *
            Real.exp (-(4 : ℝ)⁻¹ * (k : ℝ)))) ≤
        fluxShellSeries (Module.finrank ℝ V) := by
    rfl
  have hb := heatEarly1_norm ht htT w f x
    (fluxShell_cover ht x) hsum (kochLammSourceOne_gradientCarlesonBound h)
  have hsqrt :
      (((A₂ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2)) = (A₂ : ℝ≥0∞) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsqrt] at hb
  exact hb

def kochLammHeat1 (t : ℝ) (w : V) (f : ℝ × V → F) (x : V) : F :=
  heatEarly1 t w f x + kochLammFluxPotential (Real.sqrt t) w f x

omit [CompleteSpace F] in
theorem kochLammEarly1_int {T t : ℝ} {A₂ Aₚ : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (w : V) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceOne T A₂ Aₚ f) :
    IntegrableOn
      (fun z : ℝ × V ↦ heatD1 (t - z.1) w (x - z.2) • f z)
      (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V))
      (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
  have : SecondCountableTopology V := inferInstance
  have : MeasurableSub V := inferInstance
  have : ContinuousSMul ℝ F := inferInstance
  let n : ℕ := Module.finrank ℝ V
  let q : ℝ × V → ℝ≥0∞ := fun z ↦
    ‖heatD1 (t - z.1) w (x - z.2) • f z‖ₑ
  have hsrc := kochLammSourceOne_gradientCarlesonBound (V := V) h
  have hsqrt :
      (((A₂ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2)) = (A₂ : ℝ≥0∞) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hmass :
      (∫⁻ z in (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)), q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) ≤
        ENNReal.ofReal ‖w‖ * earlyFluxC V * (A₂ : ℝ≥0∞) *
          fluxShellSeries n := by
    calc
      (∫⁻ z in (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)), q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) ≤
          ∫⁻ z in (⋃ k : ℕ, fluxShellCylinder t x k), q z
            ∂(Euclidean.kochLammVolume : Measure (ℝ × V)) :=
        lintegral_mono_set (earlyFluxSlab_sub ht x)
      _ ≤ ∑' k : ℕ, ∫⁻ z in fluxShellCylinder t x k, q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V)) :=
        lintegral_iUnion_le _ _
      _ = ∑' k : ℕ, fluxShellMass t w f x k := by rfl
      _ ≤ ∑' k : ℕ,
          (ENNReal.ofReal ‖w‖ * earlyFluxC V *
            ((A₂ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2)) *
            ENNReal.ofReal (fluxShellWeight n k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        obtain ⟨s, hcard, hcover⟩ := fluxShell_cover (V := V) ht x k
        exact fluxShellMass_le ht htT w f x k s hcard hcover hsrc
      _ = (ENNReal.ofReal ‖w‖ * earlyFluxC V *
            ((A₂ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2)) *
          fluxShellSeries n := by
        rw [ENNReal.tsum_mul_left]
        rfl
      _ = ENNReal.ofReal ‖w‖ * earlyFluxC V * (A₂ : ℝ≥0∞) *
          fluxShellSeries n := by
        rw [hsqrt]
  have hEC : earlyFluxC V ≠ ∞ := by
    unfold earlyFluxC heatBallVol
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hbound_ne :
      ENNReal.ofReal ‖w‖ * earlyFluxC V * (A₂ : ℝ≥0∞) *
          fluxShellSeries n ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEC)
        ENNReal.coe_ne_top)
      (fluxShellSeries_ne_top n)
  have hfinite :
      (∫⁻ z in (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)), q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) < ∞ :=
    hmass.trans_lt (lt_top_iff_ne_top.2 hbound_ne)
  have hk : Measurable
      (fun z : ℝ × V ↦ heatD1 (t - z.1) w (x - z.2)) := by
    unfold heatD1 heatScale baseD1 baseHeat baseHeatMass
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × V ↦ heatD1 (t - z.1) w (x - z.2) • f z)
      ((Euclidean.kochLammVolume : Measure (ℝ × V)).restrict
        (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V))) :=
    (hk.aestronglyMeasurable.mono_measure Measure.restrict_le_self).smul
      (h.ae.mono_measure Measure.restrict_le_self)
  refine ⟨hmeas, hasFiniteIntegral_iff_enorm.2 ?_⟩
  simpa only [q] using hfinite

omit [CompleteSpace F] in
theorem kochLammLate1_int {T t : ℝ} {A₂ Aₚ : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (w : V) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceOne T A₂ Aₚ f) :
    Integrable (fun z : ℝ × V ↦ kochLammFluxKernel t w x z • f z)
      (kochLammTermMeasure (V := V) t) := by
  classical
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  choose s hcard hcover using
    fun k : ℕ ↦ exists_shell_cover (V := V) x hsqrt k
  have hi := kochLammFluxKernel_smul_integrable (V := V) h w x hsqrt (by
    simpa only [Real.sq_sqrt ht.le] using htT) s hcard hcover
  simpa only [Real.sq_sqrt ht.le] using hi

omit [CompleteSpace F] in
theorem kochLammHeat1_eq_heatPot {T t : ℝ} {A₂ Aₚ : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (w : V) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceOne T A₂ Aₚ f) :
    kochLammHeat1 t w f x = heatPot1 t w f x := by
  have : SFinite (volume : Measure V) := inferInstance
  let g : ℝ × V → F := fun z ↦
    heatD1 (t - z.1) w (x - z.2) • f z
  let E : Set (ℝ × V) := Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)
  let L : Set (ℝ × V) := Ioc (t / 2) t ×ˢ (Set.univ : Set V)
  have hearly : IntegrableOn g E (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
    simpa only [g, E] using kochLammEarly1_int (V := V) ht htT w f x h
  have hlateM := kochLammLate1_int (V := V) ht htT w f x h
  have hlate : IntegrableOn g L (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
    simpa only [IntegrableOn, g, L, kochLammFluxKernel, kochLammTermMeasure, Euclidean.kochLammVolume,
      Measure.restrict_prod_eq_prod_univ] using hlateM
  have hdisj : Disjoint E L := by
    exact (Ioc_disjoint_Ioc_of_le (a := 0) (d := t) le_rfl).set_prod_left
      Set.univ Set.univ
  have hLm : MeasurableSet L := by
    exact measurableSet_Ioc.prod MeasurableSet.univ
  have hsplit := setIntegral_union hdisj hLm hearly hlate
  have hEL : E ∪ L = Ioc 0 t ×ˢ (Set.univ : Set V) := by
    unfold E L
    rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc]
    · linarith only [ht.le]
    · linarith only [ht.le]
  rw [hEL] at hsplit
  have hfull : IntegrableOn g
      (Ioc 0 t ×ˢ (Set.univ : Set V))
      (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
    rw [← hEL]
    exact hearly.union hlate
  have hprod :
      (∫ z in Ioc 0 t ×ˢ (Set.univ : Set V), g z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) =
        ∫ s in Ioc 0 t, ∫ y : V, g (s, y) := by
    unfold Euclidean.kochLammVolume at hfull ⊢
    simpa only [setIntegral_univ] using
      (setIntegral_prod (f := g) hfull)
  have hlateEq :
      (∫ z in L, g z ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) =
        kochLammFluxPotential (V := V) (Real.sqrt t) w f x := by
    unfold L g kochLammFluxPotential kochLammFluxKernel kochLammTermMeasure Euclidean.kochLammVolume
    rw [Real.sq_sqrt ht.le, Measure.restrict_prod_eq_prod_univ]
  change
    (∫ z in E, g z ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) +
        kochLammFluxPotential (V := V) (Real.sqrt t) w f x =
      ∫ s in 0..t, ∫ y : V, g (s, y)
  rw [intervalIntegral.integral_of_le ht.le, ← hprod, hsplit, hlateEq]

omit [CompleteSpace F] in
theorem kochLammHeat1_norm {T t : ℝ} {A₂ Aₚ : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (w : V) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceOne T A₂ Aₚ f) :
    (↑‖kochLammHeat1 t w f x‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal ‖w‖ * earlyFluxC V * (A₂ : ℝ≥0∞) *
          fluxShellSeries (Module.finrank ℝ V) +
        ENNReal.ofReal
          (kochLammFluxSeries (Module.finrank ℝ V) *
            (‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ)))) := by
  let n : ℕ := Module.finrank ℝ V
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hlate := norm_klFluxPotential_le (V := V) h w x hsqrt (by
    simpa only [Real.sq_sqrt ht.le] using htT)
  have hlateE :
      (↑‖kochLammFluxPotential (V := V) (Real.sqrt t) w f x‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal
          (kochLammFluxSeries n *
            (‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ)))) := by
    simpa only [ofReal_norm, enorm_eq_nnnorm] using
      ENNReal.ofReal_le_ofReal hlate
  have hearly := KochLammSourceOne.earlyFlux_norm (V := V) ht htT w f x h
  unfold kochLammHeat1
  calc
    (↑‖heatEarly1 t w f x +
        kochLammFluxPotential (V := V) (Real.sqrt t) w f x‖₊ : ℝ≥0∞) ≤
        (↑‖heatEarly1 t w f x‖₊ : ℝ≥0∞) +
          (↑‖kochLammFluxPotential (V := V) (Real.sqrt t) w f x‖₊ : ℝ≥0∞) := by
      simpa only [enorm_eq_nnnorm] using
        enorm_add_le (heatEarly1 t w f x)
          (kochLammFluxPotential (V := V) (Real.sqrt t) w f x)
    _ ≤ ENNReal.ofReal ‖w‖ * earlyFluxC V * (A₂ : ℝ≥0∞) *
          fluxShellSeries n +
        ENNReal.ofReal
          (kochLammFluxSeries n *
            (‖w‖ * (kochLammFluxTailC V * (Aₚ : ℝ)))) :=
      add_le_add hearly hlateE

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
