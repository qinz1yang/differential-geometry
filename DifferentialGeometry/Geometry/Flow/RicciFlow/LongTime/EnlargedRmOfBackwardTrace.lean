module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnlargedRmOfTracedTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParabolicSeedFromQuarterBall

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem enlarged_rm_bound_of_analytic_surgery_profile
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) (A : ℝ) (hA : 0 < A) {w : ℝ} (hw : 0 < w) :
    ∃ τ₀ c T ρ B : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ c ≤ τ₀ ∧ 0 < T ∧ 0 < ρ ∧ 0 < B ∧
      ∀ (s : RegularSlice F.observation) (top : Icc (0 : ℝ) (sliceTowerHistory s).horizon),
        (top : ℝ) ≤ s.time →
        ∀ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hat : a ≤ top)
          (x0 : ((sliceTowerHistory s).stageAt top).Carrier)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage top)
            ((sliceTowerHistory s).activeStage_mono hat) x0)
          (r0 K : ℝ), 0 < r0 → (a : ℝ) = top - τ₀ * r0 ^ 2 →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvt : v ≤ top),
          ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
              ((sliceTowerHistory s).activeStage v) v)
              (X.point ((sliceTowerHistory s).activeStage v)
                ((sliceTowerHistory s).activeStage_mono hav)
                ((sliceTowerHistory s).activeStage_mono hvt)) r0,
            ∃ A' : BackwardPointTrace (sliceTowerHistory s)
                ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
                ((sliceTowerHistory s).activeStage_mono hav) q,
              A'.isRmBoundedBy (hat := hav) K) →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvt : v ≤ top),
          ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
              ((sliceTowerHistory s).activeStage v) v)
              (X.point ((sliceTowerHistory s).activeStage v)
                ((sliceTowerHistory s).activeStage_mono hav)
                ((sliceTowerHistory s).activeStage_mono hvt)) r0,
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
              ((sliceTowerHistory s).activeStage v) v) q (-(r0 ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r0 ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage top) top) x0 r0 →
        ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvt : v ≤ top),
          (top : ℝ) - c * r0 ^ 2 ≤ v → T ≤ v → r0 ≤ ρ * Real.sqrt v →
          ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
              ((sliceTowerHistory s).activeStage v) v)
            (X.point ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hav)
              ((sliceTowerHistory s).activeStage_mono hvt)) (20 * (A * r0)),
            Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage v) v) q 4
              (metricRm04At ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage v) v) q)) ≤ B / r0 ^ 2 := by
  obtain ⟨τ₀, α, c, c₁, hτ₀, hτ₀1, hα, hc, hcτ, hc₁, hseed⟩ := exists_parabolic_seed_of_traced_family.{u} hw
  obtain ⟨T, ρ, B, hT, hρ, hB, henlarge⟩ :=
    enlarged_rm_bound_of_seed Hp (div_pos hα hA) hc₁
  obtain ⟨Phi, hPhi, hpinch⟩ := pinching_prefix Hp
  refine ⟨τ₀, c, T, ρ / A, B / A ^ 2, hτ₀, hτ₀1, hc, hcτ, hT, by positivity, by positivity, ?_⟩
  intro s top hts a hat x0 X r0 K hr0 ha hSF hsec hvol v hav hvt hv hTv hrv q hq
  obtain ⟨hsmall, hvolume⟩ := hseed (sliceTowerHistory s) top x0 r0 K a hat X
    hPhi (fun v' hv' => hpinch s v' ((Subtype.coe_le_coe.mpr hv').trans hts)) hr0 ha hSF hsec
    hvol v hav hvt hv
  have hAr : A * r0 ≤ ρ * Real.sqrt v := by
    calc A * r0 ≤ A * (ρ / A * Real.sqrt v) := mul_le_mul_of_nonneg_left hrv hA.le
      _ = ρ * Real.sqrt v := by field_simp
  have he : α / A * (A * r0) = α * r0 := by field_simp
  have hsmall' : hasSmallParabolicCurvature (sliceTowerHistory s) v
      (X.point ((sliceTowerHistory s).activeStage v)
        ((sliceTowerHistory s).activeStage_mono hav)
        ((sliceTowerHistory s).activeStage_mono hvt)) (α / A * (A * r0)) := by
    rwa [he]
  have hvolume' : ENNReal.ofReal (c₁ * (α / A * (A * r0)) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v)
        (X.point ((sliceTowerHistory s).activeStage v)
          ((sliceTowerHistory s).activeStage_mono hav)
          ((sliceTowerHistory s).activeStage_mono hvt)) (α / A * (A * r0)) := by
    rwa [he]
  have h := henlarge (sliceTowerIndex s) v _ (A * r0) (mul_pos hA hr0) hTv hAr hsmall'
    hvolume' q hq
  have hnorm : B / (A * r0) ^ 2 = B / A ^ 2 / r0 ^ 2 := by rw [mul_pow, div_mul_eq_div_div]
  exact h.trans_eq hnorm

end DifferentialGeometry.RicciFlow.LongTime
