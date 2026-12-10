module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialDistanceCutoff
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.SelfCoupled

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Analysis.Parabolic
open scoped _root_.Manifold ContDiff _root_.Topology _root_.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

variable [IsManifold I 1 M]

structure ShiSelfCoupledCutoff
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (T A B Dcoef : Real) (Theta : Real → M → Real) where
  chi : M → Real
  support : Set M
  chi_continuous : Continuous chi
  chi_mem_Icc : ∀ x : M, chi x ∈ Set.Icc (0 : Real) 1
  support_compact : IsCompact support
  support_zero : ∀ x : M, x ∉ support → chi x = 0
  lower_support :
    ∀ t ∈ Set.Ioc (0 : Real) T, ∀ x : M, 0 < chi x →
      Nonempty
        (ShiSelfCoupledLowerSupportAt (I := I) G T A
          (fun s y => B + Dcoef * Real.sqrt (chi y) * Theta s y)
          (fun _ y => chi y) t x)

def ShiInitialDistanceCutoff.toSelfCoupledCutoff
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T r₁ r₂ A B Dcoef : Real} {p : M} {Theta : Real → M → Real}
    (cut : ShiInitialDistanceCutoff (I := I) S T p r₁ r₂ A B Dcoef Theta) :
    ShiSelfCoupledCutoff (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T A B Dcoef Theta where
  chi := cut.chi
  support := cut.support
  chi_continuous := cut.chi_continuous
  chi_mem_Icc := cut.chi_mem_Icc
  support_compact := cut.support_compact
  support_zero := cut.support_zero
  lower_support := cut.lower_support

def _root_.DifferentialGeometry.Analysis.Parabolic.ParabolicCutoffLowerSupportAt.toSelfCoupled
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {T eps : Real} {χ : Real → M → Real} {t : Real} {x : M}
    (h : ParabolicCutoffLowerSupportAt (I := I) G T eps χ t x) :
    ShiSelfCoupledLowerSupportAt (I := I) G T eps (fun _ _ => eps) χ t x where
  phi := h.phi
  eq_at := h.eq_at
  lower_nhds := h.lower_nhds
  time_diff := h.time_diff
  space_diff_nhds := h.space_diff_nhds
  grad_diff := h.grad_diff
  grad_sq_le := h.grad_sq_le
  parabolic_le := h.parabolic_le

def bernsteinSelfCoupledBound (c C A B Dcoef kappa T : Real) : Real :=
  Analysis.polynomialAbsorptionBound (T * Dcoef * kappa) (T * (B + 2 * A)) c C

variable [I.Boundaryless]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]

private def ShiSelfCoupledLowerSupportAt.toParabolicSelfCoupled
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {T A : Real} {Λ χ : Real → M → Real} {t : Real} {x : M}
    (h : ShiSelfCoupledLowerSupportAt (I := I) G T A Λ χ t x) :
    ParabolicSelfCoupledLowerSupportAt (I := I) G T A Λ χ t x where
  phi := h.phi
  eq_at := h.eq_at
  lower_nhds := h.lower_nhds
  time_diff := h.time_diff
  space_diff_nhds := h.space_diff_nhds
  grad_diff := h.grad_diff
  grad_sq_le := h.grad_sq_le
  parabolic_le := h.parabolic_le

theorem bernstein_quadratic_le_at_max_of_selfCoupled_lowerSupport
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {T A c C t₀ : Real} {Λ χ F : Real → M → Real} {x₀ : M}
    (low : ShiSelfCoupledLowerSupportAt (I := I) G T A Λ χ t₀ x₀)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₀pos : 0 < t₀) (hC : 0 ≤ C)
    (hchi0 : 0 ≤ χ t₀ x₀) (hchi1 : χ t₀ x₀ ≤ 1)
    (hF_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ F t x)
    (hF_time : DifferentiableWithinAt Real
      (fun s : Real => F s x₀) (Set.Icc 0 T) t₀)
    (hF_space : ∀ᶠ y in 𝓝 x₀, MDifferentiableAt I 𝓘(Real, Real) (F t₀) y)
    (hF_grad : MDifferentiableAt I (I.prod 𝓘(Real, E)) (T% fun y : M =>
      gradientFun (I := I) (G.metric t₀) (F t₀) y) x₀)
    (hmax : ∀ q : Real × M, q ∈ spacetimeSlab (M := M) T →
      χ q.1 q.2 * F q.1 q.2 ≤ χ t₀ x₀ * F t₀ x₀)
    (hF_evol : parabolicOperatorWithDrift (I := I) G T
        (fun _ y => (0 : TangentSpace I y)) F t₀ x₀ ≤
      -(c / t₀) * F t₀ x₀ ^ 2 + C / t₀) :
    c * (χ t₀ x₀ * F t₀ x₀) ^ 2 ≤
      C + t₀ * (χ t₀ x₀ * F t₀ x₀) * Λ t₀ x₀ +
        2 * A * t₀ * (χ t₀ x₀ * F t₀ x₀) := by
  simpa only [ShiSelfCoupledLowerSupportAt.toParabolicSelfCoupled] using
    DifferentialGeometry.Analysis.Parabolic.quadratic_le_at_spacetime_max_of_selfCoupled_cutoff
      (low := low.toParabolicSelfCoupled) ht₀ ht₀pos hC hchi0 hchi1 hF_nonneg hF_time
      hF_space hF_grad hmax hF_evol

theorem bernstein_maximum_of_selfCoupled_cutoff
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {T A B Dcoef kappa c C : Real} {Theta : Real → M → Real}
    (cut : ShiSelfCoupledCutoff (I := I) G T A B Dcoef Theta)
    (F : Real → M → Real)
    (hT : 0 < T) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ Dcoef) (hkappa : 0 ≤ kappa)
    (hF_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ F t x)
    (hF_init : ∀ x : M, F 0 x = 0)
    (hF_cont : ContinuousOn (fun q : Real × M => F q.1 q.2)
      (spacetimeSlab (M := M) T))
    (hF_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s : Real => F s x) (Set.Icc 0 T) t)
    (hF_space : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (F t) x)
    (hF_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I (I.prod 𝓘(Real, E)) (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (F t) y) x)
    (hF_evol : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M, 0 < cut.chi x →
      parabolicOperatorWithDrift (I := I) G T
          (fun _ y => (0 : TangentSpace I y)) F t x ≤
        -(c / t) * F t x ^ 2 + C / t)
    (hTheta : ∀ t ∈ Set.Ioc (0 : Real) T, ∀ x : M, 0 < cut.chi x →
      ∃ s ∈ Set.Icc (0 : Real) t, Theta t x ≤ kappa * Real.sqrt (F s x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      cut.chi x * F t x ≤ bernsteinSelfCoupledBound c C A B Dcoef kappa T := by
  classical
  have hZ1 : (1 : Real) ≤ bernsteinSelfCoupledBound c C A B Dcoef kappa T :=
    Analysis.one_le_polynomialAbsorptionBound _ _ _ _
  have hZ0 : (0 : Real) ≤ bernsteinSelfCoupledBound c C A B Dcoef kappa T :=
    le_trans zero_le_one hZ1
  by_cases hsupp : (cut.support).Nonempty
  · obtain ⟨x1, hx1⟩ := hsupp
    have hcompact : IsCompact (Set.Icc 0 T ×ˢ cut.support) :=
      isCompact_Icc.prod cut.support_compact
    have hne : (Set.Icc 0 T ×ˢ cut.support).Nonempty :=
      ⟨(0, x1), ⟨⟨le_rfl, hT.le⟩, hx1⟩⟩
    have hcont : ContinuousOn (fun q : Real × M => cut.chi q.2 * F q.1 q.2)
        (Set.Icc 0 T ×ˢ cut.support) :=
      ((cut.chi_continuous.comp continuous_snd).continuousOn).mul
        (hF_cont.mono (fun q hq => ⟨hq.1, Set.mem_univ _⟩))
    obtain ⟨⟨t0, x0⟩, hp0mem, hp0max⟩ := hcompact.exists_isMaxOn hne hcont
    have ht0 : t0 ∈ Set.Icc 0 T := hp0mem.1
    have hx0 : x0 ∈ cut.support := hp0mem.2
    have hmaxset : ∀ q ∈ Set.Icc 0 T ×ˢ cut.support,
        cut.chi q.2 * F q.1 q.2 ≤ cut.chi x0 * F t0 x0 :=
      fun q hq => hp0max hq
    have hkey : cut.chi x0 * F t0 x0 ≤
        bernsteinSelfCoupledBound c C A B Dcoef kappa T := by
      by_contra hbad
      push Not at hbad
      have hupos : 0 < cut.chi x0 * F t0 x0 := lt_of_lt_of_le
        (lt_of_lt_of_le zero_lt_one hZ1) hbad.le
      have hchi_range := cut.chi_mem_Icc x0
      have hfnn : 0 ≤ F t0 x0 := hF_nonneg t0 ht0 x0
      have hchipos : 0 < cut.chi x0 := by
        rcases lt_or_eq_of_le hchi_range.1 with h | h
        · exact h
        · exfalso
          rw [← h, zero_mul] at hupos
          exact lt_irrefl 0 hupos
      have ht0pos : 0 < t0 := by
        rcases lt_or_eq_of_le ht0.1 with h | h
        · exact h
        · exfalso
          rw [← h, hF_init x0, mul_zero] at hupos
          exact lt_irrefl 0 hupos
      have ht0Ioc : t0 ∈ Set.Ioc (0 : Real) T := ⟨ht0pos, ht0.2⟩
      have hmax_slab : ∀ q : Real × M, q ∈ spacetimeSlab (M := M) T →
          cut.chi q.2 * F q.1 q.2 ≤ cut.chi x0 * F t0 x0 := by
        intro q hq
        by_cases hqs : q.2 ∈ cut.support
        · exact hmaxset q ⟨hq.1, hqs⟩
        · rw [cut.support_zero q.2 hqs, zero_mul]
          exact hupos.le
      obtain ⟨low⟩ := cut.lower_support t0 ht0Ioc x0 hchipos
      have hcore : c * (cut.chi x0 * F t0 x0) ^ 2 ≤
          C + t0 * (cut.chi x0 * F t0 x0) *
              (B + Dcoef * Real.sqrt (cut.chi x0) * Theta t0 x0) +
            2 * A * t0 * (cut.chi x0 * F t0 x0) :=
        bernstein_quadratic_le_at_max_of_selfCoupled_lowerSupport low ht0 ht0pos
          hC hchi_range.1 hchi_range.2 hF_nonneg (hF_time t0 ht0 ht0pos x0)
          (Filter.Eventually.of_forall fun y => hF_space t0 ht0 ht0pos y)
          (hF_grad t0 ht0 ht0pos x0) hmax_slab
          (hF_evol t0 ht0 ht0pos x0 hchipos)
      have hz0 : 0 ≤ cut.chi x0 * F t0 x0 := hupos.le
      have hzpos : 0 < cut.chi x0 * F t0 x0 := hupos
      have hsc : Real.sqrt (cut.chi x0) * Theta t0 x0 ≤
          kappa * Real.sqrt (cut.chi x0 * F t0 x0) := by
        obtain ⟨s, hs, hsle⟩ := hTheta t0 ht0Ioc x0 hchipos
        have hsslab : s ∈ Set.Icc (0 : Real) T := ⟨hs.1, hs.2.trans ht0.2⟩
        have hZs : cut.chi x0 * F s x0 ≤ cut.chi x0 * F t0 x0 :=
          hmaxset (s, x0) ⟨hsslab, hx0⟩
        have hq0 : 0 ≤ Real.sqrt (cut.chi x0) := Real.sqrt_nonneg _
        have hstep1 : Real.sqrt (cut.chi x0) * Theta t0 x0 ≤
            Real.sqrt (cut.chi x0) * (kappa * Real.sqrt (F s x0)) :=
          mul_le_mul_of_nonneg_left hsle hq0
        have hstep2 : Real.sqrt (cut.chi x0) * (kappa * Real.sqrt (F s x0)) =
            kappa * Real.sqrt (cut.chi x0 * F s x0) := by
          rw [Real.sqrt_mul hchi_range.1]
          ring
        have hstep3 : kappa * Real.sqrt (cut.chi x0 * F s x0) ≤
            kappa * Real.sqrt (cut.chi x0 * F t0 x0) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZs) hkappa
        rw [hstep2] at hstep1
        linarith
      have hpow : (cut.chi x0 * F t0 x0) ^ ((3 : Real) / 2) =
          (cut.chi x0 * F t0 x0) * Real.sqrt (cut.chi x0 * F t0 x0) := by
        have h1 : ((3 : Real) / 2) = 1 + 1 / 2 := by norm_num
        rw [h1, Real.rpow_add hzpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hsq0 : 0 ≤ Real.sqrt (cut.chi x0 * F t0 x0) := Real.sqrt_nonneg _
      have hA1 : (t0 * (cut.chi x0 * F t0 x0) * Dcoef) *
            (Real.sqrt (cut.chi x0) * Theta t0 x0) ≤
          (t0 * (cut.chi x0 * F t0 x0) * Dcoef) *
            (kappa * Real.sqrt (cut.chi x0 * F t0 x0)) :=
        mul_le_mul_of_nonneg_left hsc (by positivity)
      have hA2 : t0 * (cut.chi x0 * F t0 x0) * B ≤
          T * B * (cut.chi x0 * F t0 x0) := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht0.2) hB) hz0]
      have hA3 : (t0 * (cut.chi x0 * F t0 x0) * Dcoef) *
            (kappa * Real.sqrt (cut.chi x0 * F t0 x0)) ≤
          (T * Dcoef * kappa) *
            ((cut.chi x0 * F t0 x0) * Real.sqrt (cut.chi x0 * F t0 x0)) := by
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (sub_nonneg.mpr ht0.2) hD) hkappa) hz0) hsq0]
      have hB1 : 2 * A * t0 * (cut.chi x0 * F t0 x0) ≤
          2 * A * T * (cut.chi x0 * F t0 x0) := by
        nlinarith [mul_nonneg (mul_nonneg hA (sub_nonneg.mpr ht0.2)) hz0]
      have hquad : c * (cut.chi x0 * F t0 x0) ^ 2 ≤
          (T * Dcoef * kappa) * (cut.chi x0 * F t0 x0) ^ ((3 : Real) / 2) +
            (T * (B + 2 * A)) * (cut.chi x0 * F t0 x0) + C := by
        rw [hpow]
        nlinarith [hcore, hA1, hA2, hA3, hB1]
      have habsorb := Analysis.le_polynomialAbsorptionBound_of_quadratic_le (a := T * Dcoef * kappa)
        (b := T * (B + 2 * A)) (c := c) (d := C)
        (z := cut.chi x0 * F t0 x0) hz0 hc hquad
      rw [bernsteinSelfCoupledBound] at hbad
      exact absurd habsorb (not_le.mpr hbad)
    intro t ht x
    by_cases hx : x ∈ cut.support
    · exact le_trans (hmaxset (t, x) ⟨ht, hx⟩) hkey
    · rw [cut.support_zero x hx, zero_mul]
      exact hZ0
  · intro t ht x
    have hx : x ∉ cut.support := by
      rw [Set.not_nonempty_iff_eq_empty] at hsupp
      simp [hsupp]
    rw [cut.support_zero x hx, zero_mul]
    exact hZ0

theorem bernstein_maximum_sq_of_selfCoupled_cutoff
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {T A B Dcoef kappa c C : Real} {Theta : Real → M → Real}
    (cut : ShiSelfCoupledCutoff (I := I) G T A B Dcoef Theta)
    (F : Real → M → Real)
    (hT : 0 < T) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ Dcoef) (hkappa : 0 ≤ kappa)
    (hF_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ F t x)
    (hF_init : ∀ x : M, F 0 x = 0)
    (hF_cont : ContinuousOn (fun q : Real × M => F q.1 q.2)
      (spacetimeSlab (M := M) T))
    (hF_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s : Real => F s x) (Set.Icc 0 T) t)
    (hF_space : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (F t) x)
    (hF_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I (I.prod 𝓘(Real, E)) (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (F t) y) x)
    (hF_evol : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M, 0 < cut.chi x →
      parabolicOperatorWithDrift (I := I) G T
          (fun _ y => (0 : TangentSpace I y)) F t x ≤
        -(c / t) * F t x ^ 2 + C / t)
    (hTheta : ∀ t ∈ Set.Ioc (0 : Real) T, ∀ x : M, 0 < cut.chi x →
      ∃ s ∈ Set.Icc (0 : Real) t, Theta t x ≤ kappa * Real.sqrt (F s x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      cut.chi x ^ 2 * F t x ≤
        bernsteinSelfCoupledBound c C A B Dcoef kappa T := by
  intro t ht x
  have hbase := bernstein_maximum_of_selfCoupled_cutoff (I := I) cut F hT hc hC
    hA hB hD hkappa hF_nonneg hF_init hF_cont hF_time hF_space hF_grad hF_evol
    hTheta t ht x
  have hrange := cut.chi_mem_Icc x
  have hFnn := hF_nonneg t ht x
  have hstep : cut.chi x ^ 2 * F t x ≤ cut.chi x * F t x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrange.2) (mul_nonneg hrange.1 hFnn)]
  linarith

end DifferentialGeometry.RicciFlow

end
