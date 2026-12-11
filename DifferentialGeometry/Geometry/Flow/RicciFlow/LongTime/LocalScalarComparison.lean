module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Analysis.Estimates.ScaleArithmetic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedConeConstruction

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem local_scalar_comparison_of_short_time_lower_bound :
    ∀ (ε : ℝ), ε ≤ Surgery.Topology.coneAccuracy → ∀ (κ C1 C2 : ℝ), 0 < κ → ∀ (Ctime Cgrad : ℝ≥0)
      (phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → ∀ (A : ℝ), 0 < A →
      ∀ (Cq θ : ℝ), 0 < θ →
      ∃ Q Λ Dcap Rrad ζ₀ Rad Bw c : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧ DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap ∧
      Dcap ≤ Rrad ∧ 0 < ζ₀ ∧ 0 < Bw ∧ 0 < c ∧
      ∀ (H : Surgery.Topology.RetainedCoreHistory.{u})
        (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        {t : ℝ} (_ : H.time (Fin.last H.eventCount) < t) (_ : t < s)
          (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
        0 < q → q ≤ Cq * G.flow.scalar t y → Λ ≤ G.flow.scalar t y →
        Λ ≤ G.flow.scalar t y * t →
        ∀ {p : Surgery.Topology.CutoffParameters} (T₀ : ℝ), T₀ ≤ t - Bw / G.flow.scalar t y →
        ∀ (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
          Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
        (∀ i hT b, ((records i hT).static b).hasCanonicalWindow) →
        Rrad ≤ p.modelRadius → 2 ≤ p.modelOrder → p.modelAccuracy ≤ ζ₀ →
        ∀ (U : Set (H.stage (Fin.last H.eventCount)).Carrier),
        (∀ w ∈ riemannianBallOf (G.flow.metric t) y (Rad / Real.sqrt (G.flow.scalar t y)),
          w ∈ U) →
        (∀ x ∈ U, q < G.flow.scalar t x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C1 C2 x,
            W.capTubeHasNeckChart ε) →
        (∀ j : Fin H.eventCount,
          ∀ (first : Fin (H.eventCount + 1)) (hf : first ≤ j.castSucc),
          ∀ z ∈ U, ∀ B : Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
            (Fin.le_last first) z,
          ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ), t - Bw / G.flow.scalar t y ≤ v →
          (t - v) * max q (G.flow.scalar t z) ≤ c →
          q < (H.toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) →
          |derivWithin (fun w => (H.toHistory.event j).incoming.flow.scalar w
            (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
            Ctime * (H.toHistory.event j).incoming.flow.scalar v
              (B.point j.castSucc hf (Fin.le_last _)) ^ 2) →
        (∀ x ∈ U, ∀ v ∈ Ioo (H.time (Fin.last H.eventCount)) t, t - Bw / G.flow.scalar t y ≤ v →
          q < G.flow.scalar v x →
          |derivWithin (fun w => G.flow.scalar w x) (Iic v) v| ≤ Ctime * G.flow.scalar v x ^ 2) →
        (∀ x ∈ U, ∀ v ∈ Ioo (H.time (Fin.last H.eventCount)) t, t - Bw / G.flow.scalar t y ≤ v →
          q < G.flow.scalar v x →
          ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            |Evolution.Curvature.scalarDifferential G.flow v x w| ≤
              Cgrad * G.flow.scalar v x * Real.sqrt (G.flow.scalar v x) *
                Real.sqrt ((G.flow.metric v).inner x w w)) →
        (∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative (H.toHistory.event j).incoming.flow
          (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici (t - Bw / G.flow.scalar t y)) phi) →
        Perelman.PhiAlmostNonnegative G.flow
          (Ico (H.time (Fin.last H.eventCount)) s ∩ Ici (t - Bw / G.flow.scalar t y)) phi →
        (∀ (T : ℝ) (hT : H.time (Fin.last H.eventCount) < T) (hTs : T < s), T ≤ t →
          t - Bw / G.flow.scalar t y ≤ T →
          let B := H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG
          let tm : Icc (0 : ℝ) B.horizon := ⟨T, H.horizon_nonneg.trans (hend ▸ hT.le), le_rfl⟩
          ∀ z ∈ U, ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
          ∀ (b : ℝ), 0 < b → b ≤ ρ →
            B.toHistory.isParabolicallyRmControlledBall tm yy b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                  (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                    yy b)) →
        Λ ≤ ρ * Real.sqrt (G.flow.scalar t y) →
        (¬ ∃ (j : Fin H.eventCount) (hT : T₀ ≤ H.time j.succ) (hl : j.succ ≤ Fin.last H.eventCount)
          (B : Surgery.Topology.BackwardPointTrace H.toHistory j.succ (Fin.last H.eventCount) hl y)
          (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
          B.point j.succ le_rfl hl = ((records j hT).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
            t - H.time j.succ ≤ θ * (((records j hT).static b).neck.scale)⁻¹) →
        ∀ z ∈ riemannianBallOf (G.flow.metric t) y (A / Real.sqrt (G.flow.scalar t y)),
          G.flow.scalar t z ≤ Q * G.flow.scalar t y := by
  intro ε hεle κ C1 C2 hκ Ctime Cgrad phi hphi A hA Cq θ hθ
  have hC1 : (1 : ℝ) ≤ ((max Ctime 1 : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right Ctime 1
  have hC0 : (0 : ℝ) < ((max Ctime 1 : ℝ≥0) : ℝ) := zero_lt_one.trans_le hC1
  have hS : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedShortTimeScalarBound.{u} θ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.guardedShortTimeScalarBound_of_pos hθ
  obtain ⟨Q, Λ, Dcap, Rrad, ζ₀, Rad, hQ, hΛ, hD, hDR, hζ, hmain⟩ :=
    hS hεle κ C1 C2 hκ (max Ctime 1) Cgrad hphi A hA Cq
  refine ⟨Q, Λ, Dcap, Rrad, ζ₀, Rad, θ, 1 / (2 * ((max Ctime 1 : ℝ≥0) : ℝ)), hQ, hΛ, hD, hDR, hζ,
    hθ, by positivity, ?_⟩
  intro H hend s G hG t ht hts y q ρ hq hqy hΛ1 hΛ2 p T₀ hT₀ records hcan hRrad hord hζ' U hUy hW
    hslabs hder hgrad hpinch hpinchG hnc hρ hnot
  refine hmain H hend G hG ht hts y q ρ hq hqy hΛ1 hΛ2 T₀ hT₀ records hcan hRrad hord hζ' U hUy hW
    ?_ ?_ ?_ hpinch hpinchG ?_ hρ hnot
  · intro j first hf z hz B v hv hvw hqv hg
    exact DifferentialGeometry.Analysis.Estimates.abs_le_max_one_coe_mul_sq
      (hslabs j first hf z hz B v hv hvw (DifferentialGeometry.Analysis.mul_max_le_inv_two_mul_of_le_one hC0 hg) hqv)
  · intro x hx v hv hvw hqv _
    exact DifferentialGeometry.Analysis.Estimates.abs_le_max_one_coe_mul_sq (hder x hx v hv hvw hqv)
  · intro x hx v hv hvw hqv _
    exact hgrad x hx v hv hvw hqv
  · intro T hT hTs hTt hTw _ _ z hz _
    exact hnc T hT hTs hTt hTw z hz

end DifferentialGeometry.RicciFlow.LongTime
