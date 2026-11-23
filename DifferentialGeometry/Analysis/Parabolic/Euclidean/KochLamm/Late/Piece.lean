module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Bounds
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Mass
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Tail

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def kochLammTailCore (t : ℝ) : ℝ :=
  ((t / 2) ^ (kochLammHeatExp V + 1) / (kochLammHeatExp V + 1)) *
    kochLammTailMass V (kochLammQDual V)

def kochLammTailRoot (t : ℝ) : ℝ :=
  (kochLammTailCore (V := V) t) ^ (1 / kochLammQDual V)

def kochLammLateTailC (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [hFinite : FiniteDimensional ℝ V] : ℝ := by
  let _ := hFinite
  exact kochLammTailRoot (V := V) 1

omit [FiniteDimensional ℝ V] in
theorem kochLammTailMass_pos {p : ℝ} (hp : 0 < p) :
    0 < kochLammTailMass V p := by
  unfold kochLammTailMass
  exact mul_pos
    (Real.rpow_pos_of_pos (inv_pos.mpr (baseHeatMass_pos (V := V))) _)
    (kochLammBasePow_pos (V := V) (half_pos hp))

omit [FiniteDimensional ℝ V] in
theorem kochLammTailCore_pos {t : ℝ} (ht : 0 < t) :
    0 < kochLammTailCore (V := V) t := by
  have ha : 0 < kochLammHeatExp V + 1 := by
    linarith [kochLammHeatExp_gt (V := V)]
  unfold kochLammTailCore
  exact mul_pos
    (div_pos (Real.rpow_pos_of_pos (half_pos ht) _) ha)
    (kochLammTailMass_pos (V := V) (kochLammQ_holder (V := V)).pos)

omit [FiniteDimensional ℝ V] in
theorem kochLammTailCore_scale {R : ℝ} (hR : 0 < R) :
    kochLammTailCore (V := V) (R ^ 2) =
      (kochLammLqScaleR (V := V) R) ^ kochLammQDual V *
        kochLammTailCore (V := V) 1 := by
  have hp : 0 < kochLammQDual V := (kochLammQ_holder (V := V)).pos
  have hexp :
      2 * (kochLammHeatExp V + 1) =
        (4 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammQDual V := by
    have hdiv := kochLammTermScale_exp (V := V)
    have hmul : kochLammHeatExp V + 1 =
        (2 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammQDual V :=
      (div_eq_iff hp.ne').mp hdiv
    rw [hmul]
    ring
  have hscalePow :
      (kochLammLqScaleR (V := V) R) ^ kochLammQDual V =
        R ^ ((4 / (Module.finrank ℝ V + 4 : ℝ)) * kochLammQDual V) := by
    simpa only [kochLammLqScaleR, kochLammDim] using
      (Real.rpow_mul hR.le
        (4 / (Module.finrank ℝ V + 4 : ℝ)) (kochLammQDual V)).symm
  have hpow :
      (R ^ 2 / 2) ^ (kochLammHeatExp V + 1) =
        (kochLammLqScaleR (V := V) R) ^ kochLammQDual V *
          ((1 : ℝ) / 2) ^ (kochLammHeatExp V + 1) := by
    rw [show R ^ 2 / 2 = R ^ 2 * ((1 : ℝ) / 2) by ring]
    rw [Real.mul_rpow (sq_nonneg R) (by positivity)]
    rw [← Real.rpow_natCast_mul hR.le 2 (kochLammHeatExp V + 1)]
    rw [hscalePow]
    norm_num only [Nat.cast_ofNat]
    rw [hexp]
  unfold kochLammTailCore
  rw [hpow]
  norm_num only [one_div, one_pow]
  ring

theorem kochLammTailRoot_scale {R : ℝ} (hR : 0 < R) :
    kochLammTailRoot (V := V) (R ^ 2) =
      kochLammLateTailC V * kochLammLqScaleR (V := V) R := by
  have hp : 0 < kochLammQDual V := (kochLammQ_holder (V := V)).pos
  have hs : 0 < kochLammLqScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hc : 0 < kochLammTailCore (V := V) 1 :=
    kochLammTailCore_pos (V := V) one_pos
  have hpinv : kochLammQDual V * (1 / kochLammQDual V) = 1 := by
    field_simp [hp.ne']
  unfold kochLammLateTailC kochLammTailRoot
  rw [kochLammTailCore_scale (V := V) hR]
  rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hc.le]
  rw [← Real.rpow_mul hs.le, hpinv, Real.rpow_one]
  ring

section Measured

variable [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem kochLammTailKernel_integral_rpow_le {R k : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (x : V) {S : Set V} (hSm : MeasurableSet S)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    (kochLammTermTailPow (V := V) R x S) ^ (1 / kochLammQDual V) ≤
      Real.exp (-(k ^ 2) / 4) *
        (kochLammLateTailC V * kochLammLqScaleR (V := V) R) := by
  have hp : 0 < kochLammQDual V := (kochLammQ_holder (V := V)).pos
  have hmass : 0 < kochLammTailCore (V := V) (R ^ 2) :=
    kochLammTailCore_pos (V := V) (sq_pos_of_pos hR)
  have hpow := kochLammTermTail_pow (V := V) hR hk x hSm hfar
  change kochLammTermTailPow (V := V) R x S ≤
    Real.exp (-(kochLammQDual V * k ^ 2) / 4) *
      kochLammTailCore (V := V) (R ^ 2) at hpow
  have hnonneg : 0 ≤ kochLammTermTailPow (V := V) R x S := by
    unfold kochLammTermTailPow
    exact integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc
    (kochLammTermTailPow (V := V) R x S) ^ (1 / kochLammQDual V) ≤
        (Real.exp (-(kochLammQDual V * k ^ 2) / 4) *
          kochLammTailCore (V := V) (R ^ 2)) ^ (1 / kochLammQDual V) := by
      exact Real.rpow_le_rpow hnonneg hpow (by positivity)
    _ = Real.exp (-(k ^ 2) / 4) *
        kochLammTailRoot (V := V) (R ^ 2) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hmass.le]
      unfold kochLammTailRoot
      congr 1
      rw [← Real.exp_mul]
      congr 1
      field_simp [hp.ne']
    _ = Real.exp (-(k ^ 2) / 4) *
        (kochLammLateTailC V * kochLammLqScaleR (V := V) R) := by
      rw [kochLammTailRoot_scale (V := V) hR]

end Measured

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end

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

omit [Nontrivial V] in
theorem kochLammTailCylinder_le {R : ℝ} {S : Set V} (c : V)
    (hS : S ⊆ Metric.ball c R) :
    kochLammTailMeasure (V := V) R S ≤
      (kochLammVolume : Measure (ℝ × V)).restrict (kochLammLateCylinder c R) := by
  unfold kochLammTailMeasure kochLammVolume kochLammLateCylinder
  rw [Measure.prod_restrict]
  exact Measure.restrict_mono
    (Set.prod_mono (subset_refl _) hS) le_rfl

omit [Nontrivial V] in
theorem kochLammTailTerm_le (R : ℝ) (S : Set V) :
    kochLammTailMeasure (V := V) R S ≤ kochLammTermMeasure (V := V) (R ^ 2) := by
  unfold kochLammTailMeasure kochLammTermMeasure
  rw [Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono
    (Set.prod_mono (subset_refl _) (Set.subset_univ _)) le_rfl

omit [Nontrivial V] [NormedSpace ℝ F] [CompleteSpace F] in
theorem kochLammPieceSource_memLp {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (c : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) {S : Set V}
    (hS : S ⊆ Metric.ball c R) :
    MemLp f (kochLammQ V) (kochLammTailMeasure (V := V) R S) :=
  (kochLammLateSource_memLp (V := V) h c hR hRT).mono_measure
    (kochLammTailCylinder_le (V := V) c hS)

omit [Nontrivial V] [NormedSpace ℝ F] [CompleteSpace F] in
theorem kochLammPieceSource_integral_rpow_le {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (c : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) {S : Set V}
    (hS : S ⊆ Metric.ball c R) :
    (∫ z : ℝ × V, ‖f z‖ ^ kochLammQReal V
        ∂kochLammTailMeasure (V := V) R S) ^ (1 / kochLammQReal V) ≤
      (kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ) := by
  let μ := kochLammTailMeasure (V := V) R S
  have hq : 0 < kochLammQReal V := (kochLammQ_holder (V := V)).symm.pos
  have hf : MemLp f (ENNReal.ofReal (kochLammQReal V)) μ := by
    simpa only [kochLammQReal_ofReal] using
      (kochLammPieceSource_memLp (V := V) h c hR hRT hS)
  have hfactor := realLpFactor_eq hq hf
  have hnorm : eLpNorm f (kochLammQ V) μ ≤
      (kochLammLqScale (V := V) R)⁻¹ * (A_q : ℝ≥0∞) :=
    (eLpNorm_mono_measure f (kochLammTailCylinder_le (V := V) c hS)).trans
      (kochLammLateSource_norm (V := V) h c hR hRT)
  have hs : 0 < kochLammLqScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hs0 : kochLammLqScale (V := V) R ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hs).ne'
  have htop :
      (kochLammLqScale (V := V) R)⁻¹ * (A_q : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0) ENNReal.coe_ne_top
  have hreal := ENNReal.toReal_mono htop hnorm
  rw [kochLammQReal_ofReal] at hfactor
  rw [hfactor]
  simpa only [kochLammLqScale, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hs.le, ENNReal.coe_toReal] using hreal

def kochLammLatePiece0 (R : ℝ) (f : ℝ × V → F) (x : V) (S : Set V) : F :=
  ∫ z : ℝ × V, kochLammTermKernel (R ^ 2) x z • f z
    ∂kochLammTailMeasure (V := V) R S

omit [CompleteSpace F] in
theorem kochLammLatePiece_holder {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x c : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) {S : Set V}
    (hS : S ⊆ Metric.ball c R) :
    ‖kochLammLatePiece0 R f x S‖ ≤
      (kochLammTermTailPow (V := V) R x S) ^ (1 / kochLammQDual V) *
        (∫ z : ℝ × V, ‖f z‖ ^ kochLammQReal V
          ∂kochLammTailMeasure (V := V) R S) ^ (1 / kochLammQReal V) := by
  let μ := kochLammTailMeasure (V := V) R S
  have hk : MemLp (kochLammTermKernel (R ^ 2) x)
      (ENNReal.ofReal (kochLammQDual V)) μ :=
    (kochLammTermKernel_memLp (V := V) (t := R ^ 2) x).mono_measure
      (kochLammTailTerm_le (V := V) R S)
  have hf : MemLp f (ENNReal.ofReal (kochLammQReal V)) μ := by
    simpa only [kochLammQReal_ofReal] using
      (kochLammPieceSource_memLp (V := V) h c hR hRT hS)
  simpa only [kochLammLatePiece0, kochLammTermTailPow, μ] using
    (integral_holder (kochLammQ_holder (V := V))
      (kochLammTermKernel (R ^ 2) x) f hk hf)

omit [CompleteSpace F] in
theorem kochLammLatePiece_norm {T R k : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x c : V)
    (hR : 0 < R) (hk : 0 ≤ k) (hRT : R ^ 2 ≤ T)
    {S : Set V} (hSm : MeasurableSet S)
    (hS : S ⊆ Metric.ball c R)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    ‖kochLammLatePiece0 R f x S‖ ≤
      Real.exp (-(k ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ)) := by
  have hkern := kochLammTailKernel_integral_rpow_le (V := V) hR hk x hSm hfar
  have hsrc := kochLammPieceSource_integral_rpow_le (V := V) h c hR hRT hS
  have hhold := kochLammLatePiece_holder (V := V) h x c hR hRT hS
  have hs : 0 < kochLammLqScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hc : 0 < kochLammLateTailC V := by
    unfold kochLammLateTailC kochLammTailRoot
    exact Real.rpow_pos_of_pos (kochLammTailCore_pos (V := V) one_pos) _
  calc
    ‖kochLammLatePiece0 R f x S‖ ≤
        (kochLammTermTailPow (V := V) R x S) ^ (1 / kochLammQDual V) *
          (∫ z : ℝ × V, ‖f z‖ ^ kochLammQReal V
            ∂kochLammTailMeasure (V := V) R S) ^ (1 / kochLammQReal V) := hhold
    _ ≤ (Real.exp (-(k ^ 2) / 4) *
          (kochLammLateTailC V * kochLammLqScaleR (V := V) R)) *
        ((kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ)) :=
      mul_le_mul hkern hsrc
        (Real.rpow_nonneg
          (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg hc.le hs.le))
    _ = Real.exp (-(k ^ 2) / 4) *
        (kochLammLateTailC V * (A_q : ℝ)) := by
      calc
        Real.exp (-(k ^ 2) / 4) *
              (kochLammLateTailC V * kochLammLqScaleR (V := V) R) *
              ((kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ)) =
            Real.exp (-(k ^ 2) / 4) * kochLammLateTailC V *
              (kochLammLqScaleR (V := V) R *
                (kochLammLqScaleR (V := V) R)⁻¹) * (A_q : ℝ) := by ring
        _ = Real.exp (-(k ^ 2) / 4) *
            (kochLammLateTailC V * (A_q : ℝ)) := by
          rw [mul_inv_cancel₀ hs.ne']
          ring

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
