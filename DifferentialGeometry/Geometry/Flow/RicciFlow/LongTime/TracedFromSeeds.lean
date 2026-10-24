import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroWholeBallShi
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedWindowSeed
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroLowPoint
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem traced_of_seeds {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {a c₁ : ℝ} (ha : 0 < a) (hc₁ : 0 < c₁) :
    ∃ T₀ ρ₀ K₀ : ℝ, 0 < T₀ ∧ 0 < ρ₀ ∧ 0 < K₀ ∧
      ∀ (s : RegularSlice F.observation) (l : Icc (0 : ℝ) s.history.horizon)
        (_ : l ≤ sliceTop s) (y : (s.history.stageAt (sliceTop s)).Carrier)
        (r τ Λ : ℝ), 0 < r → 0 < τ → 1 ≤ Λ → 2 * (9 * K₀) < Λ ^ 2 →
        Real.exp (9 * K₀ * τ) < 2 → l.val = s.time - τ * r ^ 2 →
      (∀ v : Icc (0 : ℝ) s.history.horizon, l ≤ v →
        T₀ ≤ (v : ℝ) ∧ r ≤ ρ₀ * Real.sqrt v) →
      (∀ (v : Icc (0 : ℝ) s.history.horizon) (_ : l ≤ v),
        ∃ yv : (s.history.stageAt v).Carrier,
          hasSmallParabolicCurvature s.history v yv (a * r) ∧
          ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
            ballVolume (s.history.stageMetric (s.history.activeStage v) v) yv (a * r) ∧
          ∃ A : BackwardPointTrace s.history (s.history.activeStage v)
              (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono
                (show v ≤ sliceTop s from v.property.2)) y,
            A.point (s.history.activeStage v) le_rfl
              (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) = yv) →
      (∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Ioc (s.time - τ * r ^ 2) s.time →
        ∀ j, (Hp.records n i).delta j ≤ 1 / 8646) →
      (∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Ioc (s.time - τ * r ^ 2) s.time →
        ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
      s.history.isTracedRegion (sliceTop s) y (2 * r) (τ * r ^ 2) (K₀ / r ^ 2) := by
  obtain ⟨T₀, ρ₀, K₀, hT, hρ, hK, henl⟩ := enlarged_rm_bound_along_seed_trace Hp ha hc₁
  refine ⟨T₀, ρ₀, K₀, hT, hρ, hK, ?_⟩
  intro s l hlt y r τ Λ hr hτ hΛ hKΛ hexp hl hsize hseed hδ hnom
  obtain ⟨A, hA⟩ := henl s l hlt y r hr hsize hseed
  exact slice_seed_tracedRegion_window Hp s hτ hr hK hΛ hKΛ hexp hl hlt
    (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ y hr) A (fun v hav _ q hq => hA v hav q hq) hδ hnom

end DifferentialGeometry.RicciFlow.LongTime
