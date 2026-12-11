module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCloseComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowBallCapture
public import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence

universe u

theorem scalar_le_of_rebase_capWindow_dichotomy {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (CWP : M → Prop) (z : M)
    {Rn A D QB AB D₁ D₂ r η₃ Cup Lc : ℝ} (hRn : 0 < Rn) (hA : 1 ≤ A) (hD : 0 < D)
    (hQB : 0 ≤ QB) (hCup : 0 < Cup) (hLc : 0 < Lc) (hAB : 2 * D * Real.sqrt A ≤ AB)
    (hr : 2 * D * Lc * Real.sqrt (2 * A) < r) (hD₂ : D₁ + 1 + r ≤ D₂)
    (hB3e : ∀ w, riemannianEDistOf g z w < ENNReal.ofReal (D / Real.sqrt Rn) → ¬ CWP w →
      Rn ≤ metricScalarAt g w → ∀ x,
      riemannianEDistOf g w x < ENNReal.ofReal (AB / Real.sqrt (metricScalarAt g w)) →
        metricScalarAt g x ≤ QB * metricScalarAt g w)
    (hP1 : ∀ w, riemannianEDistOf g z w < ENNReal.ofReal (D / Real.sqrt Rn) → CWP w →
      ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → M) (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
        (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂), Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < D₁ + 1 ∧
        ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
          τw ∈ Icc (0 : ℝ) (1 / 2) ∧
          ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
            metricDerivNorm m (localPullMetric (scaleMetric lam hlam g) Ξ hΞ)
              ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
              (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < η₃)
    (hP3 : ∀ (Q : StandardSolution) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
        (g : SmoothRiemannianMetric (𝓡 3) U), ∀ τ ∈ Icc (0 : ℝ) (1 / 2), ∀ x : U,
        (∀ j : ℕ, j ≤ 2 → metricDerivNorm j g ((Q.val.metric τ).restrictOpen U)
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) x ≤ η₃) →
        1 / 2 ≤ metricScalarAt g x ∧ metricScalarAt g x ≤ Cup ∧
        ∀ v : TangentSpace (𝓡 3) x,
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U).inner x v v ≤ Lc ^ 2 * g.inner x v v)
    (x : M) (hz : metricScalarAt g z ≤ A * Rn)
    (hzx : riemannianEDistOf g z x < ENNReal.ofReal (D / Real.sqrt Rn)) :
    metricScalarAt g x ≤ A * (QB + 2 * Cup + 1) * Rn := by
  set R := metricScalarAt g with hRdef
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hbound : A * Rn ≤ A * (QB + 2 * Cup + 1) * Rn := by
    have : A * 1 * Rn ≤ A * (QB + 2 * Cup + 1) * Rn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA0.le) hRn.le
    simpa using this
  by_cases hx : R x ≤ A * Rn
  · exact hx.trans hbound
  push Not at hx
  have hsRn : 0 < Real.sqrt Rn := Real.sqrt_pos.mpr hRn
  obtain ⟨w, hRw, hzw⟩ : ∃ w, R w = max Rn (R z) ∧
      riemannianEDistOf g z w ≤ riemannianEDistOf g z x := by
    by_cases hzR : Rn ≤ R z
    · refine ⟨z, by rw [max_eq_right hzR], ?_⟩
      rw [riemannianEDistOf_self]
      exact bot_le
    · push Not at hzR
      have hcont : Continuous R := (metricScalar_smooth g).continuous
      have hK : IsCompact {w | R w ≤ Rn} := (isClosed_le hcont continuous_const).isCompact
      have hRxn : Rn ≤ R x := by
        calc
          Rn = 1 * Rn := (one_mul Rn).symm
          _ ≤ A * Rn := mul_le_mul_of_nonneg_right hA hRn.le
          _ ≤ R x := hx.le
      obtain ⟨w, -, hw, -, hwz, -⟩ :=
        Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel g R hcont hK z x hzR
          hRxn (ne_top_of_lt hzx)
      exact ⟨w, by rw [hw, max_eq_left hzR.le], hwz⟩
  have hzwD : riemannianEDistOf g z w < ENNReal.ofReal (D / Real.sqrt Rn) := hzw.trans_lt hzx
  set L := R w with hLdef
  have hLn : Rn ≤ L := by rw [hRw]; exact le_max_left _ _
  have hLA : L ≤ A * Rn := by
    rw [hRw]
    exact max_le (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hA hRn.le) hz
  have hL : 0 < L := hRn.trans_le hLn
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hwx : riemannianEDistOf g w x < ENNReal.ofReal (2 * D / Real.sqrt Rn) := by
    have h1 := riemannianEDistOf_triangle g w z x
    rw [riemannianEDistOf_comm g w z] at h1
    have h2 : riemannianEDistOf g z w + riemannianEDistOf g z x <
        ENNReal.ofReal (D / Real.sqrt Rn) + ENNReal.ofReal (D / Real.sqrt Rn) :=
      ENNReal.add_lt_add (hzw.trans_lt hzx) hzx
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
    refine h1.trans_lt (h2.trans_le (le_of_eq ?_))
    congr 1
    ring
  have hsqL : Real.sqrt L ≤ Real.sqrt A * Real.sqrt Rn := by
    rw [← Real.sqrt_mul hA0.le]
    exact Real.sqrt_le_sqrt hLA
  by_cases hcw : CWP w
  · obtain ⟨Ξ, hΞ, z₀, hinj, hz₀, hnorm, lam, hlam, Q, τw, hτw, hclose⟩ := hP1 w hzwD hcw
    set gt := localPullMetric (scaleMetric lam hlam g) Ξ hΞ with hgt
    have hP3u := fun u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ =>
      hP3 Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) gt τw hτw u fun m hm => (hclose u m hm).le
    have hRz₀ : metricScalarAt gt z₀ = lam⁻¹ * L := by
      rw [hgt, metricScalarAt_localPullMetric_scaleMetric, hz₀]
    have hlamL : lam ≤ 2 * L := by
      have h := (hP3u z₀).1
      rw [hRz₀] at h
      have h' : lam * (1 / 2) ≤ lam * (lam⁻¹ * L) := mul_le_mul_of_nonneg_left h hlam.le
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h'
      linarith
    have hroom : ‖z₀.val‖ + r < D₂ + 1 := by linarith
    have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
    have hcap := Surgery.Topology.ball_subset_image_capWindow_of_scaled_lower g Ξ hΞ hinj z₀ hr0 hlam hLc hroom
      fun u v => (hP3u u).2.2 v
    have hslam : Real.sqrt lam ≤ Real.sqrt (2 * A) * Real.sqrt Rn := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hlamL.trans (by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hLA (by norm_num : (0 : ℝ) ≤ 2)))
    have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hxball : x ∈ riemannianBallOf g (Ξ z₀) (r / (Lc * Real.sqrt lam)) := by
      change riemannianEDistOf g (Ξ z₀) x < ENNReal.ofReal (r / (Lc * Real.sqrt lam))
      rw [hz₀]
      refine hwx.trans_le (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_div_iff₀ hsRn (mul_pos hLc hsl)]
      have h1 : 2 * D * (Lc * Real.sqrt lam) ≤ 2 * D * Lc * Real.sqrt (2 * A) * Real.sqrt Rn := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hslam (by positivity : (0 : ℝ) ≤ 2 * D * Lc)
      exact h1.trans (mul_le_mul_of_nonneg_right hr.le hsRn.le)
    obtain ⟨u, -, rfl⟩ := hcap hxball
    have hRu : metricScalarAt gt u = lam⁻¹ * R (Ξ u) := by
      rw [hgt, metricScalarAt_localPullMetric_scaleMetric]
    have hup := (hP3u u).2.1
    rw [hRu] at hup
    have hRx : R (Ξ u) ≤ lam * Cup := by
      have h' := mul_le_mul_of_nonneg_left hup hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h'
    have hcoeff : 2 * Cup ≤ QB + 2 * Cup + 1 := by linarith
    calc
      R (Ξ u) ≤ lam * Cup := hRx
      _ ≤ (2 * L) * Cup := mul_le_mul_of_nonneg_right hlamL hCup.le
      _ ≤ (2 * (A * Rn)) * Cup := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLA (by norm_num : (0 : ℝ) ≤ 2)) hCup.le
      _ = A * (2 * Cup) * Rn := by ring
      _ ≤ A * (QB + 2 * Cup + 1) * Rn := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff hA0.le) hRn.le
  · have hxw : riemannianEDistOf g w x < ENNReal.ofReal (AB / Real.sqrt L) := by
      refine hwx.trans_le (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_div_iff₀ hsRn hsL]
      have h1 := mul_le_mul_of_nonneg_left hsqL (by positivity : (0 : ℝ) ≤ 2 * D)
      have h2 := mul_le_mul_of_nonneg_right hAB hsRn.le
      calc
        2 * D * Real.sqrt L ≤ 2 * D * (Real.sqrt A * Real.sqrt Rn) := h1
        _ = (2 * D * Real.sqrt A) * Real.sqrt Rn := (mul_assoc _ _ _).symm
        _ ≤ AB * Real.sqrt Rn := h2
    have h := hB3e w hzwD hcw hLn x hxw
    have hcoeff : QB ≤ QB + 2 * Cup + 1 := by linarith
    calc
      R x ≤ QB * L := h
      _ ≤ QB * (A * Rn) := mul_le_mul_of_nonneg_left hLA hQB
      _ = A * QB * Rn := by ring
      _ ≤ A * (QB + 2 * Cup + 1) * Rn := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff hA0.le) hRn.le

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hbcad_of_slice_dichotomy :
    ∃ η₃ Cup Lc : ℝ, 0 < η₃ ∧ 0 < Cup ∧ 0 < Lc ∧
    ∀ (Kh : ℕ → EventData.ObservedHistory.{u}) (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
      (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R : ℕ → ℝ), (∀ n, 0 < R n) →
    (∀ A Dd : ℝ, 1 ≤ A → 0 < Dd → ∃ QB Dcap D₂ : ℝ, 0 ≤ QB ∧
      Dcap + 1 + (2 * Dd * Lc * Real.sqrt (2 * A) + 1) ≤ D₂ ∧
      ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw → ∀ᶠ n in atTop,
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (v : ℝ) = σ n + σ' / R n →
      ∀ tr₁ : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x₁,
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤ A * R n →
        ∃ CWP : ((Kh n).stage ((Kh n).activeStage v)).Carrier → Prop,
          (∀ w, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → ¬ CWP w →
            R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) w → ∀ x,
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v) w x <
              ENNReal.ofReal ((2 * Dd * Real.sqrt A + 1) /
                Real.sqrt (metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) w)) →
            metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) x ≤
              QB * metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) w) ∧
          (∀ w, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → CWP w →
            ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → ((Kh n).stage ((Kh n).activeStage v)).Carrier)
              (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂),
              Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dcap + 1 ∧
              ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
                τw ∈ Icc (0 : ℝ) (1 / 2) ∧
                ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
                  metricDerivNorm m (localPullMetric (scaleMetric lam hlam
                      ((Kh n).stageMetric ((Kh n).activeStage v) v)) Ξ hΞ)
                    ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
                    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < η₃)) →
    ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw →
      ∀ᶠ n in atTop,
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ x₂ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (v : ℝ) = σ n + σ' / R n →
      ∀ (tr₁ : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x₁)
        (tr₂ : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x₂),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤ A * R n →
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt))
            (tr₂.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) <
          ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr₂.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤
          C * R n := by
  obtain ⟨η₃, Cup, Lc, hη₃, hCup, hLc, hP3⟩ :=
    exists_scalar_metric_comparison_of_standard_close (1 / 2) (by norm_num) (by norm_num)
  refine ⟨η₃, Cup, Lc, hη₃, hCup, hLc, ?_⟩
  intro Kh σ y R hR hslice A Dd hA hDd
  have hA' : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  obtain ⟨QB, Dcap, D₂, hQB, hD₂, hsl⟩ := hslice (max A 1) Dd hA' hDd
  refine ⟨max A 1 * (QB + 2 * Cup + 1), fun σ' hσ' Dw hDw => ?_⟩
  filter_upwards [hsl σ' hσ' Dw hDw] with n hn
  intro x₁ hx₁ x₂ _ v hvt hv tr₁ tr₂ hA1 hD
  have hA1' : metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
      (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤ max A 1 * R n :=
    hA1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hR n).le)
  have hcwp := hn x₁ hx₁ v hvt hv tr₁ hA1'
  obtain ⟨CWP, hB3e, hP1⟩ := hcwp
  have hsA : 0 ≤ 2 * Dd * Real.sqrt (max A 1) := by positivity
  have hsL : 0 ≤ 2 * Dd * Lc * Real.sqrt (2 * max A 1) := by positivity
  exact scalar_le_of_rebase_capWindow_dichotomy _ CWP _ (hR n) hA' hDd hQB hCup hLc
    (by linarith) (by linarith) hD₂ hB3e hP1 hP3 _ hA1' hD

end DifferentialGeometry.RicciFlow.LongTime.Local
