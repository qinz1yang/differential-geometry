module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem normSq_endpoint_of_stage_eq_P6L2 {H : ObservedHistory.{u}}
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {x : (H.stage last).Carrier}
    (A : Surgery.Topology.BackwardPointTrace H first last hle x) {m : Fin (H.eventCount + 1)} (hm : m = last)
    (h1 : first ≤ m) (h2 : m ≤ last) (v C : ℝ)
    (h : normSq0S (H.stageMetric m v) (A.point m h1 h2) 4
      (metricRm04At (H.stageMetric m v) (A.point m h1 h2)) ≤ C) :
    normSq0S (H.stageMetric last v) x 4 (metricRm04At (H.stageMetric last v) x) ≤ C := by
  subst hm
  rwa [A.endpoint_eq] at h

private theorem scalar_le_of_normSq_le_P6L2 {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (x : M) {C : ℝ}
    (h : normSq0S g x 4 (metricRm04At g x) ≤ C ^ 2) : metricScalarAt g x ≤ 9 * |C| := by
  have hfin : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  have h1 := scalar_abs_le_rm g x
  rw [hfin] at h1
  have h2 : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ |C| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have h3 := le_abs_self (metricScalarAt g x)
  push_cast at h1
  nlinarith

theorem scalar_le_on_ball_of_isTracedRegion_sameSlab (H : ObservedHistory.{u})
    (s : Icc (0 : ℝ) H.horizon) (y : (H.stageAt s).Carrier) {ρ θ K r ℓ : ℝ}
    (htr : H.isTracedRegion s y ρ θ K) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (hrad : r + Real.exp (9 * K * θ) * ℓ ≤ ρ)
    (x : (H.stageAt s).Carrier)
    (hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y r)
    (τ : ℝ) (hτ1 : (s : ℝ) - θ < τ) (hτ2 : H.time (H.activeStage s) < τ) (hτ3 : τ < s)
    (z : (H.stageAt s).Carrier)
    (hz : riemannianEDistOf (H.stageMetric (H.activeStage s) τ) x z < ENNReal.ofReal ℓ) :
    metricScalarAt (H.stageMetric (H.activeStage s) τ) z ≤ 9 * K := by
  obtain ⟨-, -, a, hat, ha, htrace⟩ := htr
  have hbound : ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y ρ,
      ∀ r' ∈ Icc τ (s : ℝ), normSq0S (H.stageMetric (H.activeStage s) r') q 4
        (metricRm04At (H.stageMetric (H.activeStage s) r') q) ≤ K ^ 2 := by
    intro q hq r' hr'
    obtain ⟨A, hA⟩ := htrace q hq
    let r'' : Icc (0 : ℝ) H.horizon :=
      ⟨r', (H.time_nonneg _).trans (hτ2.le.trans hr'.1), hr'.2.trans s.2.2⟩
    have har : a ≤ r'' := show (a : ℝ) ≤ r' by rw [ha]; linarith [hr'.1]
    have hrs : r'' ≤ s := hr'.2
    have hact : H.activeStage r'' = H.activeStage s :=
      le_antisymm (H.activeStage_mono hrs) (H.le_activeStage r'' _ (hτ2.le.trans hr'.1))
    exact normSq_endpoint_of_stage_eq_P6L2 A hact _ _ r' _ (hA.1 r'' har hrs)
  have hnext : ∀ i : Fin H.eventCount, H.activeStage s = i.castSucc → (s : ℝ) < H.time i.succ := by
    intro e he
    have hlt : (H.activeStage s : ℕ) < H.eventCount := by
      rw [he]
      exact e.isLt
    have h := H.activeStage_before_next s hlt
    have heq : (⟨(H.activeStage s : ℕ) + 1, by omega⟩ : Fin (H.eventCount + 1)) = e.succ := by
      apply Fin.ext
      simp only [he, Fin.val_castSucc, Fin.val_succ]
    rwa [heq] at h
  have hexp : Real.exp (9 * K * θ) ^ 2 = Real.exp (18 * K * θ) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hQ : ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y ρ,
      ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
        (H.stageMetric (H.activeStage s) s).inner q ξ ξ ≤
          Real.exp (9 * K * θ) ^ 2 * (H.stageMetric (H.activeStage s) τ).inner q ξ ξ := by
    intro q hq ξ
    have h := H.stageMetric_inner_le_exp_of_normSq_le (H.activeStage s) q hτ2.le hnext s.2.2
      (C := K ^ 2) (fun r' hr' => hbound q hq r' hr') ⟨hτ3.le, le_rfl⟩ ⟨le_rfl, hτ3.le⟩ ξ
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (metric_inner_self_nonneg _ _ _))
    rw [hexp, Real.sqrt_sq hK, abs_of_nonneg (by linarith)]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (zero_le (α := ENNReal)) hx)
  have hsq : Real.sqrt (Real.exp (9 * K * θ) ^ 2) = Real.exp (9 * K * θ) :=
    Real.sqrt_sq (Real.exp_pos _).le
  have hΩ : riemannianBallOf (H.stageMetric (H.activeStage s) s) x
      (Real.sqrt (Real.exp (9 * K * θ) ^ 2) * ℓ) ⊆
      riemannianBallOf (H.stageMetric (H.activeStage s) s) y ρ := by
    intro w hw
    rw [hsq] at hw
    have hw' : riemannianEDistOf (H.stageMetric (H.activeStage s) s) x w <
        ENNReal.ofReal (Real.exp (9 * K * θ) * ℓ) := hw
    have hx' : riemannianEDistOf (H.stageMetric (H.activeStage s) s) y x <
        ENNReal.ofReal r := hx
    change riemannianEDistOf (H.stageMetric (H.activeStage s) s) y w < ENNReal.ofReal ρ
    calc riemannianEDistOf (H.stageMetric (H.activeStage s) s) y w
        ≤ riemannianEDistOf (H.stageMetric (H.activeStage s) s) y x +
          riemannianEDistOf (H.stageMetric (H.activeStage s) s) x w :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal (Real.exp (9 * K * θ) * ℓ) :=
          ENNReal.add_lt_add hx' hw'
      _ = ENNReal.ofReal (r + Real.exp (9 * K * θ) * ℓ) :=
          (ENNReal.ofReal_add hr0.le (by positivity)).symm
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hrad
  have hzΩ := hΩ (DifferentialGeometry.riemannianBallOf_subset_of_inner_le_mul_on
    (H.stageMetric (H.activeStage s) τ) (H.stageMetric (H.activeStage s) s) x (by positivity) hℓ
    _ hΩ hQ hz)
  have h := scalar_le_of_normSq_le_P6L2 (H.stageMetric (H.activeStage s) τ) z
    (hbound z hzΩ τ ⟨le_rfl, hτ3.le⟩)
  rwa [abs_of_nonneg hK] at h



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
