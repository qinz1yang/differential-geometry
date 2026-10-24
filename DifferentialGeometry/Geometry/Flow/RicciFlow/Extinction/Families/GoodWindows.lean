import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
import DifferentialGeometry.Analysis.Integration.GoodWindowCovering
import DifferentialGeometry.Analysis.Integration.LipschitzIntegralBound
import DifferentialGeometry.Geometry.Flow.CurveShortening.RampAngle

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [SigmaCompactSpace Q] hT2 hCompact hConnected hBoundary in
theorem le_of_arclength_lipschitz_integral_bound {u v : ℝ → ℝ} {x₀ K ell lam : ℝ}
    (hK : 0 < K) (hell : 0 < ell)
    (hucont : ContinuousOn u (Icc x₀ (x₀ + 1)))
    (hvcont : ContinuousOn v (Icc x₀ (x₀ + 1)))
    (hvnn : ∀ x ∈ Icc x₀ (x₀ + 1), 0 ≤ v x)
    (hunonneg : ∀ x ∈ Icc x₀ (x₀ + 1), 0 ≤ u x)
    (hslope : ∀ x, x₀ ≤ x → x ≤ x₀ + 1 →
      |u x - u x₀| ≤ K * ∫ z in x₀..x, v z)
    (hmass : (∫ z in x₀..(x₀ + 1), u z * v z) = lam)
    (hL : ell ≤ ∫ z in x₀..(x₀ + 1), v z) :
    u x₀ ≤ 2 * lam / ell + 2 * Real.sqrt (K * lam) := by
  have hslope' : ∀ x ∈ Icc x₀ (x₀ + 1),
      u x₀ - K * ∫ z in x₀..x, v z ≤ u x := by
    intro x hx
    have h := hslope x hx.1 hx.2
    have hneg := neg_le_abs (u x - u x₀)
    linarith
  exact DifferentialGeometry.Analysis.le_of_sub_le_integral_mul
    (u := u) (v := v) (a := x₀) (b := x₀ + 1) (K := K) (ell := ell) (lam := lam)
    (by linarith) hK hell hucont hvcont hvnn hunonneg hslope' hmass hL

omit [CompleteSpace E] [SigmaCompactSpace Q] hT2 hCompact hConnected hBoundary in
theorem rfs_ramp_small_angle (g : SmoothRiemannianMetric I Q)
    (c : ProductCurve Q) (lambda t ell K : ℝ) (hlambda : 0 < lambda)
    (hell : 0 < ell) (hK : 0 < K) (hdegree : c.degree = 1)
    (hsmooth : c.SmoothOn (I := I) {t})
    (hramp : c.IsRampOn (fun _ => g) lambda {t})
    (hlength : ell ≤ c.length (fun _ => g) lambda t)
    (hcurvature : ∀ x, c.curvature (fun _ => g) lambda x t ≤ K) :
    ∀ x, c.angle (fun _ => g) lambda x t ≤ 2 * lambda / ell + 2 * Real.sqrt (K * lambda) := by
  exact DifferentialGeometry.Geometry.CurveShortening.angle_le_of_curvature_le
    (g := g) (c := c) (lam := lambda) (t := t) (ell := ell) (K := K)
    hlambda hell hK hdegree hsmooth hramp hlength hcurvature

def localRegularityDelta (B : RicciBackground (I := I) (M := Q) D a b) (L₀ Theta₀ : ℝ)
    (K : CurveShorteningRegularityInput B L₀ Theta₀) : ℝ :=
  K.delta

def localRegularityRadius (B : RicciBackground (I := I) (M := Q) D a b) (L₀ Theta₀ : ℝ)
    (K : CurveShorteningRegularityInput B L₀ Theta₀) : ℝ :=
  K.radius

def localRegularityCoefficient (B : RicciBackground (I := I) (M := Q) D a b) (L₀ Theta₀ : ℝ)
    (K : CurveShorteningRegularityInput B L₀ Theta₀) : ℕ → ℝ :=
  K.coefficient

def goodWindowUnion (starts : Finset ℝ) (d : ℝ) : Set ℝ :=
  {t | ∃ w ∈ starts, t ∈ Icc (w + 5 * d / 8) (w + 7 * d / 8)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  hT2 hCompact hConnected hBoundary in
theorem exists_goodWindow_finset_of_energy_bound {a b d C threshold : ℝ} (hd : 0 < d) (hab : a ≤ b)
    {f : ℝ → ℝ} (hfint : IntervalIntegrable f volume a b)
    (hfnn : ∀ t ∈ Icc a b, 0 ≤ f t) (hfb : (∫ t in a..b, f t) ≤ C)
    (hth : 0 < threshold) :
    ∃ starts : Finset ℝ,
      (∀ w ∈ starts, w ∈ Icc a (b - d) ∧ f w ≤ threshold) ∧
      goodWindowUnion starts d ⊆ Ioo a b ∧
      volume (Icc a b \ goodWindowUnion starts d) ≤ ENNReal.ofReal (d + C / threshold) ∧
      ∀ w ∈ starts, Icc (w + 5 * d / 8) (w + 7 * d / 8) ⊆ Ioo (w + d / 2) (w + d) := by
  obtain ⟨starts, hmem, hsub, hvol⟩ :=
    DifferentialGeometry.Analysis.exists_finset_window_cover_compl_volume_le
      (a := a) (b := b) (d := d) (C := C) (θ := threshold) hd hab hfint hfnn hfb hth
  have hU : DifferentialGeometry.Analysis.windowUnion starts d = goodWindowUnion starts d := by
    ext t
    simp only [DifferentialGeometry.Analysis.windowUnion, goodWindowUnion,
      Set.mem_ofPred_eq]
  rw [hU] at hsub hvol
  refine ⟨starts, hmem, hsub, hvol, ?_⟩
  intro w hw t ht
  exact ⟨by linarith [hd, ht.1], by linarith [hd, ht.2]⟩

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem rfs_finite_good_windows_of_energy_input (B : RicciBackground (I := I) (M := Q) D a b)
    (L₀ Theta₀ : ℝ) (K : CurveShorteningRegularityInput B L₀ Theta₀)
    (E : CurveShorteningEnergyInput (I := I) (M := Q) (D := D) (a := a) (b := b) B L₀) :
    let delta := localRegularityDelta B L₀ Theta₀ K
    let r₀ := localRegularityRadius B L₀ Theta₀ K
    let areg := localRegularityCoefficient B L₀ Theta₀ K 0
    let C_E := Real.exp (B.B₀ * (b - a)) * L₀
    ∀ ell threshold : ℝ, 0 < ell → 0 < threshold →
      let r := min r₀ (min (ell / 2) (delta ^ 2 / threshold))
      let d := delta * r ^ 2
      d < b - a →
      ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
        c.IsSolutionOn B.family.metric lambda (Icc a b) →
        c.IsRampOn B.family.metric lambda (Icc a b) → c.degree = 1 →
        c.length B.family.metric lambda a ≤ L₀ →
        c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
        (∀ t ∈ Icc a b, ell ≤ c.length B.family.metric lambda t) →
        ∃ starts : Finset ℝ,
          (∀ w ∈ starts, w ∈ Icc a (b - d) ∧ c.energy B.family.metric lambda w ≤ threshold) ∧
          goodWindowUnion starts d ⊆ Ioo a b ∧
          volume (Icc a b \ goodWindowUnion starts d) ≤ ENNReal.ofReal (d + C_E / threshold) ∧
          (∀ x t, t ∈ goodWindowUnion starts d →
            c.curvature B.family.metric lambda x t ≤ Real.sqrt (2 * areg / d)) ∧
          ∀ w ∈ starts, Icc (w + 5 * d / 8) (w + 7 * d / 8) ⊆ Ioo (w + d / 2) (w + d) := by
  dsimp only [localRegularityDelta, localRegularityRadius, localRegularityCoefficient]
  intro ell threshold hell hth _hdlt lambda hlambda hlambda_one c hsol hramp hdeg hlen hcurv hlenlower
  set r : ℝ := min K.radius (min (ell / 2) (K.delta ^ 2 / threshold)) with hrdef
  set d : ℝ := K.delta * r ^ 2 with hddef
  have hdpos : 0 < d := by
    rw [hddef]
    exact mul_pos K.delta_pos (pow_pos (lt_min K.radius_pos
      (lt_min (half_pos hell) (div_pos (pow_pos K.delta_pos 2) hth))) 2)
  obtain ⟨hintE, hboundE⟩ := E.energy_product lambda hlambda hlambda_one b B.lt le_rfl
    (Icc a b) (Or.inr rfl) c hsol hlen a b le_rfl B.lt.le ⟨B.lt.le, le_rfl⟩
  have hEint : IntervalIntegrable (c.energy B.family.metric lambda) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le B.lt.le).mpr hintE
  have hEnn : ∀ t ∈ Icc a b, 0 ≤ c.energy B.family.metric lambda t :=
    fun t _ => productCurve_energy_nonneg c B.family.metric lambda t
  obtain ⟨starts, hmem, hsub, hvol, hwin⟩ :=
    exists_goodWindow_finset_of_energy_bound hdpos B.lt.le hEint hEnn hboundE hth
  refine ⟨starts, hmem, hsub, hvol, ?_, hwin⟩
  intro x t ht
  obtain ⟨w, hw, htw⟩ := ht
  obtain ⟨hwIcc, hwenergy⟩ := hmem w hw
  have hwIccab : w ∈ Icc a b := ⟨hwIcc.1, le_trans hwIcc.2 (by linarith [hdpos])⟩
  have hslice := E.slice_product lambda hlambda hlambda_one b B.lt le_rfl (Icc a b) (Or.inr rfl)
    c hsol hlen w hwIccab
  have hrpos : 0 < r := by
    rw [hrdef]
    exact lt_min K.radius_pos (lt_min (half_pos hell) (div_pos (pow_pos K.delta_pos 2) hth))
  have hrle : r ≤ K.radius := by rw [hrdef]; exact min_le_left _ _
  have hreth : r * threshold ≤ K.delta ^ 2 := by
    have h1 : r ≤ K.delta ^ 2 / threshold := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    calc r * threshold ≤ (K.delta ^ 2 / threshold) * threshold :=
          mul_le_mul_of_nonneg_right h1 hth.le
      _ = K.delta ^ 2 := div_mul_cancel₀ _ hth.ne'
  have hwlen : r ≤ c.length B.family.metric lambda w := by
    have h1 : r ≤ ell / 2 := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    exact le_trans (le_trans h1 (by linarith)) (hlenlower w hwIccab)
  have harc : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
      c.arcLength B.family.metric lambda p q w = r →
      c.arcTotalCurvature B.family.metric lambda p q w ≤ K.delta := by
    intro p q hpq hqp hlen_eq
    obtain ⟨h1, h2⟩ := productCurve_arcTotalCurvature_le_sqrt B.family.metric lambda c
      hsol.smooth hsol.immersed p q w hpq hqp hwIccab (fun _ _ _ => hslice)
    calc c.arcTotalCurvature B.family.metric lambda p q w
        ≤ Real.sqrt (c.arcLength B.family.metric lambda p q w *
            c.arcEnergy B.family.metric lambda p q w) := h1
      _ = Real.sqrt (r * c.arcEnergy B.family.metric lambda p q w) := by rw [hlen_eq]
      _ ≤ Real.sqrt (r * threshold) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h2.trans hwenergy) hrpos.le)
      _ ≤ K.delta := Real.sqrt_le_iff.2 ⟨K.delta_pos.le, hreth⟩
  have hwtmem : w ∈ Ico a b := ⟨hwIccab.1, lt_of_le_of_lt hwIcc.2 (by linarith [hdpos])⟩
  have htmem : t ∈ Icc a b :=
    ⟨by linarith [htw.1, hdpos, hwIcc.1], by linarith [htw.2, hdpos, hwIcc.2]⟩
  have hwt : w < t := by linarith [htw.1, hdpos]
  have htle : t ≤ w + K.delta * r ^ 2 := by
    rw [← hddef]
    linarith [htw.2, hdpos]
  have hkey := K.product lambda hlambda hlambda_one b B.lt le_rfl (Icc a b) (Or.inr rfl) c hsol
    hlen hcurv w hwtmem r hrpos hrle hwlen harc 0 x t htmem hwt htle
  have hbound : c.normSq B.family.metric lambda (c.curvatureVector B.family.metric lambda) x t ≤
      K.coefficient 0 * (t - w) ^ (-(1 : ℤ)) := by
    rw [productCurve_iteratedDs_zero] at hkey
    exact hkey
  exact productCurve_curvature_le_of_window B.family.metric lambda x t w (K.coefficient 0) d
    hdpos (K.coefficient_pos 0).le (by linarith [htw.1, hdpos]) hbound

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem rfs_finite_good_windows_of_energy_bound (B : RicciBackground (I := I) (M := Q) D a b)
    (L₀ Theta₀ : ℝ) (K : CurveShorteningRegularityInput B L₀ Theta₀)
    (henergy : ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L₀ →
      IntegrableOn (c.energy B.family.metric lambda) (Icc a b) ∧
        (∫ v in a..b, c.energy B.family.metric lambda v) ≤ Real.exp (B.B₀ * (b - a)) * L₀)
    (hslice : ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L₀ →
      ∀ t ∈ Icc a b, c.SliceRegularity B.family.metric lambda t) :
    let delta := localRegularityDelta B L₀ Theta₀ K
    let r₀ := localRegularityRadius B L₀ Theta₀ K
    let areg := localRegularityCoefficient B L₀ Theta₀ K 0
    let C_E := Real.exp (B.B₀ * (b - a)) * L₀
    ∀ ell threshold : ℝ, 0 < ell → 0 < threshold →
      let r := min r₀ (min (ell / 2) (delta ^ 2 / threshold))
      let d := delta * r ^ 2
      d < b - a →
      ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 → ∀ c : ProductCurve Q,
        c.IsSolutionOn B.family.metric lambda (Icc a b) →
        c.IsRampOn B.family.metric lambda (Icc a b) → c.degree = 1 →
        c.length B.family.metric lambda a ≤ L₀ →
        c.totalCurvature B.family.metric lambda a ≤ Theta₀ →
        (∀ t ∈ Icc a b, ell ≤ c.length B.family.metric lambda t) →
        ∃ starts : Finset ℝ,
          (∀ w ∈ starts, w ∈ Icc a (b - d) ∧ c.energy B.family.metric lambda w ≤ threshold) ∧
          goodWindowUnion starts d ⊆ Ioo a b ∧
          volume (Icc a b \ goodWindowUnion starts d) ≤ ENNReal.ofReal (d + C_E / threshold) ∧
          (∀ x t, t ∈ goodWindowUnion starts d →
            c.curvature B.family.metric lambda x t ≤ Real.sqrt (2 * areg / d)) ∧
          ∀ w ∈ starts, Icc (w + 5 * d / 8) (w + 7 * d / 8) ⊆ Ioo (w + d / 2) (w + d) := by
  dsimp only [localRegularityDelta, localRegularityRadius, localRegularityCoefficient]
  intro ell threshold hell hth _hdlt lambda hlambda hlambda_one c hsol hramp hdeg hlen hcurv hlenlower
  set r : ℝ := min K.radius (min (ell / 2) (K.delta ^ 2 / threshold)) with hrdef
  set d : ℝ := K.delta * r ^ 2 with hddef
  have hdpos : 0 < d := by
    rw [hddef]
    exact mul_pos K.delta_pos (pow_pos (lt_min K.radius_pos
      (lt_min (half_pos hell) (div_pos (pow_pos K.delta_pos 2) hth))) 2)
  obtain ⟨hintE, hboundE⟩ := henergy lambda hlambda hlambda_one c hsol hlen
  have hEint : IntervalIntegrable (c.energy B.family.metric lambda) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le B.lt.le).mpr hintE
  have hEnn : ∀ t ∈ Icc a b, 0 ≤ c.energy B.family.metric lambda t :=
    fun t _ => productCurve_energy_nonneg c B.family.metric lambda t
  obtain ⟨starts, hmem, hsub, hvol, hwin⟩ :=
    exists_goodWindow_finset_of_energy_bound hdpos B.lt.le hEint hEnn hboundE hth
  refine ⟨starts, hmem, hsub, hvol, ?_, hwin⟩
  intro x t ht
  obtain ⟨w, hw, htw⟩ := ht
  obtain ⟨hwIcc, hwenergy⟩ := hmem w hw
  have hwIccab : w ∈ Icc a b := ⟨hwIcc.1, le_trans hwIcc.2 (by linarith [hdpos])⟩
  have hslice_w := hslice lambda hlambda hlambda_one c hsol hlen w hwIccab
  have hrpos : 0 < r := by
    rw [hrdef]
    exact lt_min K.radius_pos (lt_min (half_pos hell) (div_pos (pow_pos K.delta_pos 2) hth))
  have hrle : r ≤ K.radius := by rw [hrdef]; exact min_le_left _ _
  have hreth : r * threshold ≤ K.delta ^ 2 := by
    have h1 : r ≤ K.delta ^ 2 / threshold := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    calc r * threshold ≤ (K.delta ^ 2 / threshold) * threshold :=
          mul_le_mul_of_nonneg_right h1 hth.le
      _ = K.delta ^ 2 := div_mul_cancel₀ _ hth.ne'
  have hwlen : r ≤ c.length B.family.metric lambda w := by
    have h1 : r ≤ ell / 2 := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    exact le_trans (le_trans h1 (by linarith)) (hlenlower w hwIccab)
  have harc : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
      c.arcLength B.family.metric lambda p q w = r →
      c.arcTotalCurvature B.family.metric lambda p q w ≤ K.delta := by
    intro p q hpq hqp hlen_eq
    obtain ⟨h1, h2⟩ := productCurve_arcTotalCurvature_le_sqrt B.family.metric lambda c
      hsol.smooth hsol.immersed p q w hpq hqp hwIccab (fun _ _ _ => hslice_w)
    calc c.arcTotalCurvature B.family.metric lambda p q w
        ≤ Real.sqrt (c.arcLength B.family.metric lambda p q w *
            c.arcEnergy B.family.metric lambda p q w) := h1
      _ = Real.sqrt (r * c.arcEnergy B.family.metric lambda p q w) := by rw [hlen_eq]
      _ ≤ Real.sqrt (r * threshold) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h2.trans hwenergy) hrpos.le)
      _ ≤ K.delta := Real.sqrt_le_iff.2 ⟨K.delta_pos.le, hreth⟩
  have hwtmem : w ∈ Ico a b := ⟨hwIccab.1, lt_of_le_of_lt hwIcc.2 (by linarith [hdpos])⟩
  have htmem : t ∈ Icc a b :=
    ⟨by linarith [htw.1, hdpos, hwIcc.1], by linarith [htw.2, hdpos, hwIcc.2]⟩
  have hwt : w < t := by linarith [htw.1, hdpos]
  have htle : t ≤ w + K.delta * r ^ 2 := by
    rw [← hddef]
    linarith [htw.2, hdpos]
  have hkey := K.product lambda hlambda hlambda_one b B.lt le_rfl (Icc a b) (Or.inr rfl) c hsol
    hlen hcurv w hwtmem r hrpos hrle hwlen harc 0 x t htmem hwt htle
  have hbound : c.normSq B.family.metric lambda (c.curvatureVector B.family.metric lambda) x t ≤
      K.coefficient 0 * (t - w) ^ (-(1 : ℤ)) := by
    rw [productCurve_iteratedDs_zero] at hkey
    exact hkey
  exact productCurve_curvature_le_of_window B.family.metric lambda x t w (K.coefficient 0) d
    hdpos (K.coefficient_pos 0).le (by linarith [htw.1, hdpos]) hbound

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  hT2 hCompact hConnected hBoundary in
theorem le_of_lipschitz_integral_bound {u : ℝ → ℝ} {L K lam : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hcont : ContinuousOn u (Icc (0 : ℝ) L))
    (hnonneg : ∀ s ∈ Icc (0 : ℝ) L, 0 ≤ u s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) L, u 0 - K * s ≤ u s)
    (hint : (∫ s in (0 : ℝ)..L, u s) = lam) :
    u 0 ≤ 2 * lam / L + 2 * Real.sqrt (K * lam) := by
  have hslope : ∀ x ∈ Icc (0 : ℝ) L, u 0 - K * ∫ z in (0 : ℝ)..x, (1 : ℝ) ≤ u x := by
    intro x hx
    have hInt : (∫ z in (0 : ℝ)..x, (1 : ℝ)) = x := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [hInt]
    exact hlip x hx
  have hmass : (∫ z in (0 : ℝ)..L, u z * (1 : ℝ)) = lam := by
    simpa only [mul_one] using hint
  have hlen : L ≤ ∫ z in (0 : ℝ)..L, (1 : ℝ) := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    nlinarith
  exact DifferentialGeometry.Analysis.le_of_sub_le_integral_mul
    (u := u) (v := fun _ => (1 : ℝ)) (a := 0) (b := L) (K := K) (ell := L) (lam := lam)
    hL hK hL hcont continuousOn_const (fun _ _ => zero_le_one) hnonneg hslope hmass hlen

end DifferentialGeometry.RicciFlow.Extinction.Families
