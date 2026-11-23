module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.EarlyTime.Global
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Summation
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Potential
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Spaces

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

omit [MeasurableSpace V]
  [BorelSpace V]
  [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem kochLammL1Scale_inv {R : ℝ} (hR : 0 < R) :
    (kochLammL1Scale (V := V) R)⁻¹ =
      ENNReal.ofReal (R ^ Module.finrank ℝ V) := by
  simp [kochLammL1Scale, kochLammL1ScaleR, kochLammDim, Real.rpow_neg hR.le,
    Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hR _)]

omit [NormedSpace ℝ F]
  [CompleteSpace F]
  [Nontrivial V] in
theorem kochLammSourceZero_sourceCarlesonBound {T : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) :
    SourceCarlesonBound T (A₁ : ℝ≥0∞) f := by
  refine ⟨?_, ?_⟩
  · simpa [kochLammVolume, Euclidean.kochLammVolume] using h.ae
  · intro x R hR hRT
    have hb := h.local_l1 x R hR hRT
    have hs0 : kochLammL1Scale (V := V) R ≠ 0 := by
      exact (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hR (-kochLammDim V))).ne'
    have hsT : kochLammL1Scale (V := V) R ≠ ∞ := ENNReal.ofReal_ne_top
    have hi := (ENNReal.mul_le_iff_le_inv hs0 hsT).mp hb
    rw [kochLammL1Scale_inv (V := V) hR] at hi
    rw [eLpNorm_one_eq_lintegral_enorm h.ae.restrict] at hi
    simpa [sourceCarlesonMass, Euclidean.kochLammCylinder, kochLammCylinder, Euclidean.kochLammVolume, kochLammVolume, mul_comm,
      ofReal_norm] using hi

omit [CompleteSpace F] in
theorem KochLammSourceZero.earlyHeat_norm {T t : ℝ} {A₁ A_q : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceZero T A₁ A_q f) :
    ‖heatEarly0 t f x‖ₑ ≤ earlyHeatC V * (A₁ : ℝ≥0∞) :=
  heatEarly0_norm ht htT f x (kochLammSourceZero_sourceCarlesonBound h)

def kochLammHeat0 (t : ℝ) (f : ℝ × V → F) (x : V) : F :=
  heatEarly0 t f x + kochLammLatePotential (Real.sqrt t) f x

omit [CompleteSpace F] in
theorem kochLammEarly0_int {T t : ℝ} {A₁ A_q : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceZero T A₁ A_q f) :
    IntegrableOn
      (fun z : ℝ × V ↦ heatKernel (t - z.1) (x - z.2) • f z)
      (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V))
      (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
  let q : ℝ × V → ℝ≥0∞ := fun z ↦
    ‖heatKernel (t - z.1) (x - z.2) • f z‖₊
  have hsrc := kochLammSourceZero_sourceCarlesonBound (V := V) h
  have hmass :
      (∫⁻ z in (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)), q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) ≤
        earlyHeatC V * (A₁ : ℝ≥0∞) := by
    calc
      (∫⁻ z in (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)), q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) ≤
          ∫⁻ z in (⋃ k : ℕ, shellCylinder t x k), q z
            ∂(Euclidean.kochLammVolume : Measure (ℝ × V)) :=
        lintegral_mono_set (earlySlab_sub ht x)
      _ ≤ ∑' k : ℕ, ∫⁻ z in shellCylinder t x k, q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V)) :=
        lintegral_iUnion_le _ _
      _ = ∑' k : ℕ, shellMass t f x k := by rfl
      _ ≤ ∑' k : ℕ,
          nearHeatC V * (A₁ : ℝ≥0∞) *
            ENNReal.ofReal (kochLammLateLinWt (Module.finrank ℝ V) k) := by
        exact ENNReal.tsum_le_tsum (shellMass_le ht htT f x hsrc)
      _ = earlyHeatC V * (A₁ : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        unfold earlyHeatC shellSeries
        ac_rfl
  have hfinite :
      (∫⁻ z in (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)), q z
          ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) < ∞ :=
    hmass.trans_lt (lt_top_iff_ne_top.2
      (ENNReal.mul_ne_top (earlyHeatC_ne_top V) ENNReal.coe_ne_top))
  have hk : Measurable
      (fun z : ℝ × V ↦ heatKernel (t - z.1) (x - z.2)) := by
    unfold heatKernel heatScale baseHeat baseHeatMass
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × V ↦ heatKernel (t - z.1) (x - z.2) • f z)
      ((Euclidean.kochLammVolume : Measure (ℝ × V)).restrict
        (Ioc 0 (t / 2) ×ˢ (Set.univ : Set V))) :=
    (hk.aestronglyMeasurable.mono_measure Measure.restrict_le_self).smul
      (h.ae.mono_measure Measure.restrict_le_self)
  refine ⟨hmeas, hasFiniteIntegral_iff_enorm.2 ?_⟩
  simpa only [q, enorm_eq_nnnorm] using hfinite

omit [CompleteSpace F] in
theorem kochLammLate0_int {T t : ℝ} {A₁ A_q : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceZero T A₁ A_q f) :
    Integrable (fun z : ℝ × V ↦ kochLammTermKernel t x z • f z)
      (kochLammTermMeasure (V := V) t) := by
  classical
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  choose s hcard hcover using
    fun k : ℕ ↦ exists_shell_cover (V := V) x hsqrt k
  have hi := kochLammTermKernel_smul_integrable (V := V) h x hsqrt (by
    simpa only [Real.sq_sqrt ht.le] using htT) s hcard hcover
  simpa only [Real.sq_sqrt ht.le] using hi

omit [CompleteSpace F] in
theorem kochLammHeat0_eq_heatPot {T t : ℝ} {A₁ A_q : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceZero T A₁ A_q f) :
    kochLammHeat0 t f x = heatPot0 t f x := by
  let g : ℝ × V → F := fun z ↦
    heatKernel (t - z.1) (x - z.2) • f z
  let E : Set (ℝ × V) := Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)
  let L : Set (ℝ × V) := Ioc (t / 2) t ×ˢ (Set.univ : Set V)
  have hearly : IntegrableOn g E (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
    simpa only [g, E] using kochLammEarly0_int (V := V) ht htT f x h
  have hlateM := kochLammLate0_int (V := V) ht htT f x h
  have hlate : IntegrableOn g L (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
    simpa only [IntegrableOn, g, L, kochLammTermKernel, kochLammTermMeasure, Euclidean.kochLammVolume,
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
    all_goals linarith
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
        kochLammLatePotential (V := V) (Real.sqrt t) f x := by
    unfold L g kochLammLatePotential kochLammTermKernel kochLammTermMeasure Euclidean.kochLammVolume
    rw [Real.sq_sqrt ht.le, Measure.restrict_prod_eq_prod_univ]
  change
    (∫ z in E, g z ∂(Euclidean.kochLammVolume : Measure (ℝ × V))) +
        kochLammLatePotential (V := V) (Real.sqrt t) f x =
      ∫ s in 0..t, ∫ y : V, g (s, y)
  rw [intervalIntegral.integral_of_le ht.le, ← hprod, hsplit, hlateEq]

omit [CompleteSpace F] in
theorem kochLammHeat0_norm {T t : ℝ} {A₁ A_q : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ × V → F) (x : V)
    (h : KochLammSourceZero T A₁ A_q f) :
    (↑‖kochLammHeat0 t f x‖₊ : ℝ≥0∞) ≤
      earlyHeatC V * (A₁ : ℝ≥0∞) +
        ENNReal.ofReal
          (kochLammLateSeries (Module.finrank ℝ V) *
            (kochLammLateTailC V * (A_q : ℝ))) := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hlate := norm_klLatePotential_le (V := V) h x hsqrt (by
    simpa only [Real.sq_sqrt ht.le] using htT)
  have hlateE :
      (↑‖kochLammLatePotential (V := V) (Real.sqrt t) f x‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal
          (kochLammLateSeries (Module.finrank ℝ V) *
            (kochLammLateTailC V * (A_q : ℝ))) := by
    simpa only [ofReal_norm, enorm_eq_nnnorm] using
      ENNReal.ofReal_le_ofReal hlate
  have hearly := KochLammSourceZero.earlyHeat_norm (V := V) ht htT f x h
  unfold kochLammHeat0
  calc
    (↑‖heatEarly0 t f x + kochLammLatePotential (V := V) (Real.sqrt t) f x‖₊ :
        ℝ≥0∞) ≤
        (↑‖heatEarly0 t f x‖₊ : ℝ≥0∞) +
          (↑‖kochLammLatePotential (V := V) (Real.sqrt t) f x‖₊ : ℝ≥0∞) := by
      simpa only [enorm_eq_nnnorm] using
        enorm_add_le (heatEarly0 t f x)
          (kochLammLatePotential (V := V) (Real.sqrt t) f x)
    _ ≤ earlyHeatC V * (A₁ : ℝ≥0∞) +
        ENNReal.ofReal
          (kochLammLateSeries (Module.finrank ℝ V) *
            (kochLammLateTailC V * (A_q : ℝ))) :=
      add_le_add hearly hlateE

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
