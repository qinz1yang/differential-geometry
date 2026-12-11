module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity
import all DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularity.Defs
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Geometry.Curvature.ArcLengthEnergy

open DifferentialGeometry.Geometry.Flow.CurveShortening

public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

end CurveMap

variable [SigmaCompactSpace M] [t2M : T2Space M]

private theorem intervalIntegral_le_integral_zero_one {f : ℝ → ℝ} {p q : ℝ}
    (hper : Function.Periodic f 1) (hint : IntervalIntegrable f volume 0 1)
    (hnn : ∀ x, 0 ≤ f x) (hqp : q ≤ p + 1) :
    (∫ x in p..q, f x) ≤ ∫ x in 0..1, f x := by
  simpa only [zero_add] using hper.intervalIntegral_le_period
    (a := 0) (by simpa only [zero_add] using hint) hnn hqp

private theorem volume_lt_le_of_integral_le {f : ℝ → ℝ} {s t B C : ℝ}
    (hst : s ≤ t) (hB : 0 < B)
    (hint : IntegrableOn f (Icc s t)) (hnn : 0 ≤ᵐ[volume.restrict (Icc s t)] f)
    (hE : (∫ v in s..t, f v) ≤ C) :
    volume {v : ℝ | v ∈ Icc s t ∧ B < f v} ≤ ENNReal.ofReal (C / B) := by
  have hmeas : AEMeasurable f (volume.restrict (Icc s t)) := hint.aestronglyMeasurable.aemeasurable
  have hmeas' : AEMeasurable (fun v => ENNReal.ofReal (f v)) (volume.restrict (Icc s t)) :=
    hmeas.ennreal_ofReal
  have hmark := MeasureTheory.meas_ge_le_lintegral_div (μ := volume.restrict (Icc s t)) hmeas'
    (ε := ENNReal.ofReal B) (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hB) ENNReal.ofReal_ne_top
  have hsub : {v : ℝ | v ∈ Icc s t ∧ B < f v} ⊆
      Icc s t ∩ {v : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (f v)} := fun v hv =>
    ⟨hv.1, ENNReal.ofReal_le_ofReal hv.2.le⟩
  have hnull : NullMeasurableSet {v : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (f v)}
      (volume.restrict (Icc s t)) := hmeas'.nullMeasurableSet_preimage measurableSet_Ici
  have hres : (volume.restrict (Icc s t)) {v : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (f v)} =
      volume (Icc s t ∩ {v : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (f v)}) := by
    rw [Measure.restrict_apply₀ hnull, Set.inter_comm]
  have hIcc : (∫ x, f x ∂(volume.restrict (Icc s t))) = ∫ v in s..t, f v :=
    integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hst).symm
  have hlint : (∫⁻ v, ENNReal.ofReal (f v) ∂(volume.restrict (Icc s t))) =
      ENNReal.ofReal (∫ v in s..t, f v) := by
    rw [← hIcc, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  calc volume {v : ℝ | v ∈ Icc s t ∧ B < f v}
      ≤ volume (Icc s t ∩ {v : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (f v)}) :=
        measure_mono hsub
    _ = (volume.restrict (Icc s t)) {v : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (f v)} := hres.symm
    _ ≤ (∫⁻ v, ENNReal.ofReal (f v) ∂(volume.restrict (Icc s t))) / ENNReal.ofReal B := hmark
    _ = ENNReal.ofReal (∫ v in s..t, f v) / ENNReal.ofReal B := by rw [hlint]
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal B := ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hE) _
    _ = ENNReal.ofReal (C / B) := (ENNReal.ofReal_div_of_pos hB).symm

omit [CompleteSpace E] [SigmaCompactSpace M] t2M in
private theorem productCurve_curvature_sq (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ) :
    c.curvature g lambda x t ^ 2 = c.curvatureSq g lambda x t :=
  Real.sq_sqrt (productCurve_normSq_nonneg c g lambda (c.curvatureVector g lambda) x t)

omit [CompleteSpace E] [SigmaCompactSpace M] t2M in
private theorem curveMap_energy_nonneg (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) : 0 ≤ c.energy g t :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    mul_nonneg (c.normSq_nonneg g (c.curvatureVector g) x t) (c.speed_nonneg g x t)

variable [compactM : CompactSpace M] [nonemptyM : Nonempty M] [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}


omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem rfs_csf_local_regularity (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀)
    (K : CurveShorteningRegularityInput B L₀ Θ₀) :
    ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
      0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
      (∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ,
        (J = Ico a T ∨ J = Icc a T) →
        ∀ c : CurveMap M, c.IsSolutionOn B.family.metric J →
          c.length B.family.metric a ≤ L₀ → c.totalCurvature B.family.metric a ≤ Θ₀ →
          ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ →
            r ≤ c.length B.family.metric tstar →
            (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
              c.arcLength B.family.metric p q tstar = r →
              c.arcTotalCurvature B.family.metric p q tstar ≤ δ) →
            ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + δ * r ^ 2 →
              c.normSq B.family.metric
                (c.iteratedDs B.family.metric m (c.curvatureVector B.family.metric)) x t ≤
                  A m * (t - tstar) ^ (-((m : ℤ) + 1))) ∧
      (∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
        ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ,
        (J = Ico a T ∨ J = Icc a T) →
        ∀ c : ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
          c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
          ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ →
            r ≤ c.length B.family.metric lambda tstar →
            (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
              c.arcLength B.family.metric lambda p q tstar = r →
              c.arcTotalCurvature B.family.metric lambda p q tstar ≤ δ) →
            ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + δ * r ^ 2 →
              c.normSq B.family.metric lambda
                (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x t ≤
                  A m * (t - tstar) ^ (-((m : ℤ) + 1))) := by
  have hL₀' : 0 ≤ L₀ := hL₀
  have hΘ₀' : 0 ≤ Θ₀ := hΘ₀
  exact ⟨K.delta, K.radius, K.coefficient, K.delta_pos, K.delta_lt_one, K.radius_pos, K.radius_le_one,
    K.coefficient_pos, K.curve, K.product⟩

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem local_regularity_base (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀)
    (K : CurveShorteningRegularityInput B L₀ Θ₀) :
    ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
      0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
      ∀ (T : ℝ) (_hT : a < T) (_hTb : T ≤ b) (J : Set ℝ),
        (J = Ico a T ∨ J = Icc a T) →
        ∀ c : CurveMap M, c.IsSolutionOn B.family.metric J →
          c.length B.family.metric a ≤ L₀ → c.totalCurvature B.family.metric a ≤ Θ₀ →
          ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ →
            r ≤ c.length B.family.metric tstar →
            (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
              c.arcLength B.family.metric p q tstar = r →
              c.arcTotalCurvature B.family.metric p q tstar ≤ δ) →
            ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + δ * r ^ 2 →
              c.normSq B.family.metric
                (c.iteratedDs B.family.metric m (c.curvatureVector B.family.metric)) x t ≤
                  A m * (t - tstar) ^ (-((m : ℤ) + 1)) := by
  have hL₀' : 0 ≤ L₀ := hL₀
  have hΘ₀' : 0 ≤ Θ₀ := hΘ₀
  exact ⟨K.delta, K.radius, K.coefficient, K.delta_pos, K.delta_lt_one, K.radius_pos, K.radius_le_one,
    K.coefficient_pos, K.curve⟩

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem bad_energy_times_measure (B : RicciBackground (I := I) (M := M) D a b)
    {u : ℝ} (hau : a < u) (hub : u ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc a u))
    {L₀ threshold : ℝ} (hL₀ : c.length B.family.metric a ≤ L₀) (hB : 0 < threshold)
    (s t : ℝ) (has : a ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    (hinput : a < u → u ≤ b → c.IsSolutionOn B.family.metric (Icc a u) →
      c.length B.family.metric a ≤ L₀ → a ≤ s → s ≤ t → t ≤ u →
      IntegrableOn (c.energy B.family.metric) (Icc s t) ∧
        (∫ v in s..t, c.energy B.family.metric v) ≤ Real.exp (B.B₀ * (b - a)) * L₀) :
    volume {v : ℝ | v ∈ Icc s t ∧ threshold < c.energy B.family.metric v} ≤
      ENNReal.ofReal (Real.exp (B.B₀ * (b - a)) * L₀ / threshold) := by
  obtain ⟨hint, hE⟩ := hinput hau hub hc hL₀ has hst htu
  exact volume_lt_le_of_integral_le hst hB hint
    (Filter.Eventually.of_forall fun v => curveMap_energy_nonneg c B.family.metric v) hE


omit [SigmaCompactSpace M] compactM nonemptyM in
theorem rfs_csf_good_times (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀)
    (K : CurveShorteningRegularityInput B L₀ Θ₀)
    (E : CurveShorteningEnergyInput B L₀) :
    ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
      0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
      ∀ threshold : ℝ, 0 < threshold →
        let r := min r₀ (δ ^ 2 / threshold)
        let d := δ * r ^ 2
        let C_E := Real.exp (B.B₀ * (b - a)) * L₀
        (∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ,
          (J = Ico a T ∨ J = Icc a T) →
          ∀ c : CurveMap M, c.IsSolutionOn B.family.metric J →
            c.length B.family.metric a ≤ L₀ → c.totalCurvature B.family.metric a ≤ Θ₀ →
            (∀ s u : ℝ, a ≤ s → s ≤ u → u ∈ J →
              volume {v : ℝ | v ∈ Icc s u ∧ threshold < c.energy B.family.metric v} ≤
                ENNReal.ofReal (C_E / threshold)) ∧
            (∀ tstar ∈ Ico a T, c.energy B.family.metric tstar ≤ threshold →
              r ≤ c.length B.family.metric tstar →
              (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
                c.arcLength B.family.metric p q tstar = r →
                c.arcTotalCurvature B.family.metric p q tstar ≤ δ) ∧
              ∀ m x t, t ∈ J → t ∈ Icc (tstar + d / 2) (tstar + d) →
                c.normSq B.family.metric
                  (c.iteratedDs B.family.metric m (c.curvatureVector B.family.metric)) x t ≤
                    A m * (d / 2) ^ (-((m : ℤ) + 1)))) ∧
        (∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
          ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ,
          (J = Ico a T ∨ J = Icc a T) →
          ∀ c : ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
            c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
            (∀ s u : ℝ, a ≤ s → s ≤ u → u ∈ J →
              volume {v : ℝ | v ∈ Icc s u ∧ threshold < c.energy B.family.metric lambda v} ≤
                ENNReal.ofReal (C_E / threshold)) ∧
            (∀ tstar ∈ Ico a T, c.energy B.family.metric lambda tstar ≤ threshold →
              r ≤ c.length B.family.metric lambda tstar →
              (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
                c.arcLength B.family.metric lambda p q tstar = r →
                c.arcTotalCurvature B.family.metric lambda p q tstar ≤ δ) ∧
              ∀ m x t, t ∈ J → t ∈ Icc (tstar + d / 2) (tstar + d) →
                c.normSq B.family.metric lambda
                  (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x t ≤
                    A m * (d / 2) ^ (-((m : ℤ) + 1)))) := by
  have hL₀' : 0 ≤ L₀ := hL₀
  have hΘ₀' : 0 ≤ Θ₀ := hΘ₀
  refine ⟨K.delta, K.radius, K.coefficient, K.delta_pos, K.delta_lt_one, K.radius_pos, K.radius_le_one,
    K.coefficient_pos, ?_⟩
  intro threshold hthreshold
  dsimp only
  constructor
  · intro T hT hTb J hJ c hc hlen hcurvature
    have htstarJ : ∀ tstar ∈ Ico a T, tstar ∈ J := by
      intro tstar htstar
      rcases hJ with h | h
      · rw [h]; exact htstar
      · rw [h]; exact ⟨htstar.1, htstar.2.le⟩
    constructor
    · intro s u has hst htu
      have hEu := E.energy T hT hTb J hJ c hc hlen s u has hst htu
      exact volume_lt_le_of_integral_le hst hthreshold hEu.1
        (Filter.Eventually.of_forall fun v => curveMap_energy_nonneg c B.family.metric v) hEu.2
    · intro tstar htstar henergy hlength
      have hrpos : 0 < min K.radius (K.delta ^ 2 / threshold) :=
        lt_min K.radius_pos (div_pos (pow_pos K.delta_pos 2) hthreshold)
      have hrle : min K.radius (K.delta ^ 2 / threshold) ≤ K.radius := min_le_left _ _
      have hrδ : min K.radius (K.delta ^ 2 / threshold) * threshold ≤ K.delta ^ 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hthreshold.le).trans
          (div_mul_cancel₀ (K.delta ^ 2) hthreshold.ne').le
      have harc : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
          c.arcLength B.family.metric p q tstar = min K.radius (K.delta ^ 2 / threshold) →
          c.arcTotalCurvature B.family.metric p q tstar ≤ K.delta := by
        intro p q hpq hqp hlen_eq
        have h1 := (arc_totalCurvature_le_sqrt B.family.metric c hc.smooth hc.immersed p q tstar
          hpq hqp (htstarJ tstar htstar)).1
        have h2 := (arc_totalCurvature_le_sqrt B.family.metric c hc.smooth hc.immersed p q tstar
          hpq hqp (htstarJ tstar htstar)).2
        calc c.arcTotalCurvature B.family.metric p q tstar
            ≤ Real.sqrt (c.arcLength B.family.metric p q tstar *
                c.arcEnergy B.family.metric p q tstar) := h1
          _ = Real.sqrt (min K.radius (K.delta ^ 2 / threshold) *
                c.arcEnergy B.family.metric p q tstar) := by rw [hlen_eq]
          _ ≤ Real.sqrt (min K.radius (K.delta ^ 2 / threshold) * threshold) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h2.trans henergy) hrpos.le)
          _ ≤ K.delta := Real.sqrt_le_iff.2 ⟨K.delta_pos.le, hrδ⟩
      refine ⟨harc, ?_⟩
      intro m x t htJ hm
      have htstarJ' : tstar ∈ J := htstarJ tstar htstar
      have hd : 0 < K.delta * (min K.radius (K.delta ^ 2 / threshold)) ^ 2 :=
        mul_pos K.delta_pos (pow_pos hrpos 2)
      have htd : tstar < t := by
        have hd2 : 0 < K.delta * (min K.radius (K.delta ^ 2 / threshold)) ^ 2 / 2 := half_pos hd
        linarith [hm.1]
      have hle' : t ≤ tstar + K.delta * (min K.radius (K.delta ^ 2 / threshold)) ^ 2 := hm.2
      have hK := K.curve T hT hTb J hJ c hc hlen hcurvature tstar htstar
        (min K.radius (K.delta ^ 2 / threshold)) hrpos hrle hlength harc m x t htJ htd hle'
      refine hK.trans (mul_le_mul_of_nonneg_left ?_ (K.coefficient_pos m).le)
      have hpow := zpow_neg_le_of_le (half_pos hd) (by linarith [hm.1] : K.delta *
        (min K.radius (K.delta ^ 2 / threshold)) ^ 2 / 2 ≤ t - tstar) (m + 1)
      simpa only [Nat.cast_add, Nat.cast_one] using hpow
  · intro lambda hlambda hlambda_one T hT hTb J hJ c hc hlen hcurvature
    have htstarJ : ∀ tstar ∈ Ico a T, tstar ∈ J := by
      intro tstar htstar
      rcases hJ with h | h
      · rw [h]; exact htstar
      · rw [h]; exact ⟨htstar.1, htstar.2.le⟩
    constructor
    · intro s u has hst htu
      have hEu := E.energy_product lambda hlambda hlambda_one T hT hTb J hJ c hc hlen s u has hst htu
      exact volume_lt_le_of_integral_le hst hthreshold hEu.1
        (Filter.Eventually.of_forall fun v => productCurve_energy_nonneg c B.family.metric lambda v) hEu.2
    · intro tstar htstar henergy hlength
      have hrslice := E.slice_product lambda hlambda hlambda_one T hT hTb J hJ c hc hlen tstar
        (htstarJ tstar htstar)
      have hrpos : 0 < min K.radius (K.delta ^ 2 / threshold) :=
        lt_min K.radius_pos (div_pos (pow_pos K.delta_pos 2) hthreshold)
      have hrle : min K.radius (K.delta ^ 2 / threshold) ≤ K.radius := min_le_left _ _
      have hrδ : min K.radius (K.delta ^ 2 / threshold) * threshold ≤ K.delta ^ 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hthreshold.le).trans
          (div_mul_cancel₀ (K.delta ^ 2) hthreshold.ne').le
      have harc : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
          c.arcLength B.family.metric lambda p q tstar = min K.radius (K.delta ^ 2 / threshold) →
          c.arcTotalCurvature B.family.metric lambda p q tstar ≤ K.delta := by
        intro p q hpq hqp hlen_eq
        have h1 := (productCurve_arcTotalCurvature_le_sqrt B.family.metric lambda c hc.smooth hc.immersed
          p q tstar hpq hqp (htstarJ tstar htstar) fun _ _ _ => hrslice).1
        have h2 := (productCurve_arcTotalCurvature_le_sqrt B.family.metric lambda c hc.smooth hc.immersed
          p q tstar hpq hqp (htstarJ tstar htstar) fun _ _ _ => hrslice).2
        calc c.arcTotalCurvature B.family.metric lambda p q tstar
            ≤ Real.sqrt (c.arcLength B.family.metric lambda p q tstar *
                c.arcEnergy B.family.metric lambda p q tstar) := h1
          _ = Real.sqrt (min K.radius (K.delta ^ 2 / threshold) *
                c.arcEnergy B.family.metric lambda p q tstar) := by rw [hlen_eq]
          _ ≤ Real.sqrt (min K.radius (K.delta ^ 2 / threshold) * threshold) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h2.trans henergy) hrpos.le)
          _ ≤ K.delta := Real.sqrt_le_iff.2 ⟨K.delta_pos.le, hrδ⟩
      refine ⟨harc, ?_⟩
      intro m x t htJ hm
      have htstarJ' : tstar ∈ J := htstarJ tstar htstar
      have hd : 0 < K.delta * (min K.radius (K.delta ^ 2 / threshold)) ^ 2 :=
        mul_pos K.delta_pos (pow_pos hrpos 2)
      have htd : tstar < t := by
        have hd2 : 0 < K.delta * (min K.radius (K.delta ^ 2 / threshold)) ^ 2 / 2 := half_pos hd
        linarith [hm.1]
      have hle' : t ≤ tstar + K.delta * (min K.radius (K.delta ^ 2 / threshold)) ^ 2 := hm.2
      have hK := K.product lambda hlambda hlambda_one T hT hTb J hJ c hc hlen hcurvature tstar htstar
        (min K.radius (K.delta ^ 2 / threshold)) hrpos hrle hlength harc m x t htJ htd hle'
      refine hK.trans (mul_le_mul_of_nonneg_left ?_ (K.coefficient_pos m).le)
      have hpow := zpow_neg_le_of_le (half_pos hd) (by linarith [hm.1] : K.delta *
        (min K.radius (K.delta ^ 2 / threshold)) ^ 2 / 2 ≤ t - tstar) (m + 1)
      simpa only [Nat.cast_add, Nat.cast_one] using hpow

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
