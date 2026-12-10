module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.HalfWindowTerminalBallApplications
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionCompatibleFlows
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.CurvatureDerivativeLimitBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionSeedVolumeLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalPointedFlowLimit
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (isScaledSurvivorData exists_isScaledSurvivorData_of_isTracedRegion)

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (scaleMetric_restrictOpenOfSubset mem_Icc_of_mem_window riemannianBallOf_scaleMetric_eq)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_fixed_scale_local_flow_limit_of_traced_region_and_seed_volume
    (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (τ K : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (htraced : ∀ k : ℕ, ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k / lam n)
        (K k * lam n))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (lam n)) ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (r₀ / Real.sqrt (lam n)))) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (lam n) (hlam n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    ∃ (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
      (h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W k n)),
      (∀ k : ℕ, ∀ᶠ n in atTop,
        (W k n : Set (X.obj n).M) =
          riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) ∧
        IsSolutionOn ({ metric := h k n } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le)) ∧
        h k n 0 = (X.obj n).metric.restrictOpen (W k n) ∧
        (∀ s ∈ Icc (-τ k) 0, ∀ x : W k n, CurvatureOperator.Derivatives.curvDerivNormSq 0 (h k n s) x ≤ K k ^ 2) ∧
        (∀ s ∈ Icc (-τ k) 0,
          (t n : ℝ) + s / lam n ∈ (H n).stageDomain ((H n).activeStage (t n)) →
          h k n s = scaleMetric (lam n) (hlam n)
            (((H n).stageMetric ((H n).activeStage (t n)) ((t n : ℝ) + s / lam n)).restrictOpen
              (W k n))) ∧
        (∃ (a : Icc (0 : ℝ) (H n).horizon) (hat : a ≤ t n),
          (a : ℝ) = t n - τ k / lam n ∧
          ∃ f : (j : (H n).StageInterval ((H n).activeStage a) ((H n).activeStage (t n))) →
              W k n → ((H n).stage j.val).Carrier,
            ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
              (∀ j, Function.Injective (f j)) ∧
              (∀ (i : Fin (H n).eventCount) (hi : (H n).activeStage a ≤ i.castSucc)
                  (hl : i.succ ≤ (H n).activeStage (t n)), ∀ x : W k n,
                ((H n).event i).RegularCrossing
                  (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                  (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
              (∀ x : W k n,
                f ⟨(H n).activeStage (t n), (H n).activeStage_mono hat, le_rfl⟩ x = x.val) ∧
              ∀ s ∈ Icc (-τ k) 0,
                ∀ j : (H n).StageInterval ((H n).activeStage a) ((H n).activeStage (t n)),
                  (t n : ℝ) + s / lam n ∈ (H n).stageDomain j.val →
                    h k n s = scaleMetric (lam n) (hlam n)
                      (localPullMetric ((H n).stageMetric j.val ((t n : ℝ) + s / lam n)) (f j)
                        (hf j)))) ∧
      (∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
        ∀ s ∈ Icc (-(τ k / 2)) 0, ∀ x : W k n,
          (x : (X.obj n).M) ∈
            riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
          CurvatureOperator.Derivatives.curvDerivNorm m (h k n s) x ≤ B) ∧
      (∀ k l : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-τ k) 0, s ∈ Icc (-τ l) 0 →
        (h k n s).restrictOpenOfSubset (inf_le_left : W k n ⊓ W l n ≤ W k n) =
          (h l n s).restrictOpenOfSubset (inf_le_right : W k n ⊓ W l n ≤ W l n)) ∧
      ∃ (f : ℕ → ℕ), StrictMono f ∧
        ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (F : Convergence.PointedRiemannianConvergenceMaps X P f),
          (∃ C : Convergence.MetricConvergenceData F,
            ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
          MetricComplete P ∧ ConnectedSpace P.M ∧
          (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
            riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆
              F.target n) ∧
          ∃ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
            (∀ k, (V k : Set P.M) =
              riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
            (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) ∧
            ∃ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
              (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k j hj)),
              (∀ k j (hj : N k ≤ j) (z : V k), ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) =
                F.map j z) ∧
              ∃ Gloc : ∀ k : ℕ, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V k),
                (∀ k, Gloc k 0 = P.metric.restrictOpen (V k)) ∧
                (∀ k, IsSolutionOn ({ metric := Gloc k } :
                  DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V k)) (Analysis.TimeInterval.RealTimeInterval.closed (-(τ k / 2)) 0
                      (neg_nonpos.mpr (half_pos (hτ k)).le))) ∧
                (∀ k l, ∀ s ∈ Icc (-(τ k / 2)) 0, s ∈ Icc (-(τ l / 2)) 0 →
                  (Gloc k s).restrictOpenOfSubset (inf_le_left : V k ⊓ V l ≤ V k) =
                    (Gloc l s).restrictOpenOfSubset (inf_le_right : V k ⊓ V l ≤ V l)) ∧
                ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
                  ∀ k (Kc : Set (V k)), IsCompact Kc → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-(τ k / 2)) 0,
                      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn Kc p
                        (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
                        (Gloc k s) (P.metric.restrictOpen (V k)) < η := by
  intro X
  have hc (k : ℕ) : 0 < τ k / 2 := half_pos (hτ k)
  have hcτ (k : ℕ) : τ k / 2 < τ k := half_lt_self (hτ k)
  have hex : ∀ k n, ∃ (Wk : Opens (X.obj n).M) (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Wk),
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k / lam n)
          (K k * lam n) →
        EventData.ObservedHistory.isScaledSurvivorData (H n) (t n) (y n) (lam n)
          (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k) (K k) (hlam n) Wk g := by
    intro k n
    by_cases htr : (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n))
        (τ k / lam n) (K k * lam n)
    · exact Exists.imp (fun _ hWk => Exists.imp (fun _ hg _ => hg) hWk)
        (EventData.ObservedHistory.exists_isScaledSurvivorData_of_isTracedRegion (H n) (t n) (y n)
          (hlam n) htr)
    · exact ⟨⊤, fun _ => (X.obj n).metric.restrictOpen ⊤, fun hh => absurd hh htr⟩
  choose W h hWh using hex
  have hsurv (k : ℕ) : ∀ᶠ n in atTop,
      EventData.ObservedHistory.isScaledSurvivorData (H n) (t n) (y n) (lam n)
        (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k) (K k) (hlam n) (W k n) (h k n) :=
    (htraced k).mono fun n hn => hWh k n hn
  have hWset (k n : ℕ) (hn : EventData.ObservedHistory.isScaledSurvivorData (H n) (t n) (y n) (lam n)
      (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k) (K k) (hlam n) (W k n) (h k n)) :
      (W k n : Set (X.obj n).M) =
        riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) := by
    rw [hn.1]
    exact (EventData.ObservedHistory.riemannianBallOf_scaleMetric_eq _ (hlam n) _ _).symm
  have hsubW (k n : ℕ) (hn : EventData.ObservedHistory.isScaledSurvivorData (H n) (t n) (y n) (lam n)
      (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k) (K k) (hlam n) (W k n) (h k n)) {r : ℝ}
      (hr : r < ((k + 3 : ℕ) : ℝ)) :
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r ⊆ W k n := by
    intro z hz
    rw [hWset k n hn]
    exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr)
  have hcompact : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r) :=
    fun r _ => Eventually.of_forall fun n =>
      (Geometry.Metric.isClosed_riemannianClosedBallOf (X.obj n).metric _ r).isCompact
  have hvolX : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a) :=
    hvol_of_traced_seed H t y lam hlam τ K htraced hr₀ hw hseed
  have hball : ∀ k : ℕ, ∀ᶠ n in atTop,
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) ⊆
        W k n := by
    intro k
    exact (hsurv k).mono fun n hn => hsubW k n hn (by push_cast; linarith only [])
  have hsolτ : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le)) := by
    intro k
    exact (hsurv k).mono fun n hn => hn.2.1 (τ k) (hτ k).le le_rfl
  have hzero : ∀ k : ℕ, ∀ᶠ n in atTop, h k n 0 = (X.obj n).metric.restrictOpen (W k n) := by
    intro k
    exact (hsurv k).mono fun n hn => hn.2.2.1
  have hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-(τ k / 2)) 0, ∀ x : W k n,
        (x : (X.obj n).M) ∈
          riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        CurvatureOperator.Derivatives.curvDerivNorm m (h k n s) x ≤ B := by
    intro k m
    obtain ⟨B, hB0, hB⟩ := exists_half_window_curvDerivNorm_bound_on_ball.{u} (K := K k) (hτ k)
      (Nat.cast_nonneg (k + 1))
    refine ⟨B m, hB0 m, (hsurv k).mono ?_⟩
    intro n hn s hs x hx
    exact hB (X.obj n).metric (W k n) (h k n) (X.obj n).basepoint (hn.2.1 (τ k) (hτ k).le le_rfl)
      hn.2.2.1 hn.2.2.2.1 (hsubW k n hn (by push_cast; linarith only [])) m s hs x hx
  have hcompatτ : ∀ k l : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-τ k) 0, s ∈ Icc (-τ l) 0 →
      (h k n s).restrictOpenOfSubset (inf_le_left : W k n ⊓ W l n ≤ W k n) =
        (h l n s).restrictOpenOfSubset (inf_le_right : W k n ⊓ W l n ≤ W l n) := by
    intro k l
    refine ((hsurv k).and (hsurv l)).mono ?_
    rintro n ⟨hk, hl⟩ s hsk hsl
    obtain ⟨a₁, hat₁, ha₁, f₁, hf₁, -, hc₁, hl₁, hp₁⟩ := hk.2.2.2.2.2
    obtain ⟨a₂, hat₂, ha₂, f₂, hf₂, -, hc₂, hl₂, hp₂⟩ := hl.2.2.2.2.2
    have hv₁ := EventData.ObservedHistory.mem_Icc_of_mem_window (hlam n) ha₁ hsk
    have hv₂ := EventData.ObservedHistory.mem_Icc_of_mem_window (hlam n) ha₂ hsl
    let v : Icc (0 : ℝ) (H n).horizon :=
      ⟨(t n : ℝ) + s / lam n, a₁.2.1.trans hv₁.1, hv₁.2.trans (t n).2.2⟩
    have hja₁ : (H n).activeStage a₁ ≤ (H n).activeStage v :=
      (H n).activeStage_mono (show a₁ ≤ v from hv₁.1)
    have hja₂ : (H n).activeStage a₂ ≤ (H n).activeStage v :=
      (H n).activeStage_mono (show a₂ ≤ v from hv₂.1)
    have hjt : (H n).activeStage v ≤ (H n).activeStage (t n) :=
      (H n).activeStage_mono (show v ≤ t n from hv₁.2)
    have hdom := (H n).activeStage_mem v
    rw [hp₁ s hsk ⟨_, hja₁, hjt⟩ hdom, hp₂ s hsl ⟨_, hja₂, hjt⟩ hdom,
      EventData.ObservedHistory.scaleMetric_restrictOpenOfSubset,
      EventData.ObservedHistory.scaleMetric_restrictOpenOfSubset]
    congr 1
    exact localPullMetric_restrictOpenOfSubset_eq_of_comp_eq _ _ _ _ _ _ _
      (EventData.ObservedHistory.backwardMaps_comp_inclusion_eq (H n) hat₁ hat₂ f₁ hc₁ hl₁ f₂ hc₂ hl₂ _
        hja₁ hja₂ hjt)
  have hcompat : ∀ k l : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-(τ k / 2)) 0, s ∈ Icc (-(τ l / 2)) 0 →
      (h k n s).restrictOpenOfSubset (inf_le_left : W k n ⊓ W l n ≤ W k n) =
        (h l n s).restrictOpenOfSubset (inf_le_right : W k n ⊓ W l n ≤ W l n) := by
    intro k l
    exact (hcompatτ k l).mono fun n hn s hsk hsl =>
      hn s ⟨(neg_le_neg (hcτ k).le).trans hsk.1, hsk.2⟩
        ⟨(neg_le_neg (hcτ l).le).trans hsl.1, hsl.2⟩
  refine ⟨W, h, fun k => (hsurv k).mono ?_, hjets, hcompatτ,
    exists_pointed_local_flow_limits_of_local_solutions X hcompact hvolX τ (fun k => τ k / 2) hc
      hcτ W h hball hsolτ hzero hjets hcompat⟩
  intro n hn
  exact ⟨hWset k n hn, hn.2.1 (τ k) (hτ k).le le_rfl, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
    hn.2.2.2.2.2⟩

theorem exists_local_flows_on_limit_balls
    (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (τ K : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (htraced : ∀ k : ℕ, ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k / lam n)
        (K k * lam n))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (lam n)) ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (r₀ / Real.sqrt (lam n)))) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (lam n) (hlam n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (_ : Convergence.PointedRiemannianConvergenceMaps X P f),
        MetricComplete P ∧ ConnectedSpace P.M ∧
        ∀ k : ℕ, ∃ (V : Opens P.M) (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V),
          (V : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) ∧
          G 0 = P.metric.restrictOpen V ∧
          IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed (-(τ k / 2)) 0 (neg_nonpos.mpr (half_pos (hτ k)).le)) := by
  intro X
  obtain ⟨-, -, -, -, -, f, hf, P, F, -, hPc, hconn, -, V, -, hV, -, -, -, -, Gloc, hG0, hG, -⟩ :=
    EventData.ObservedHistory.exists_fixed_scale_local_flow_limit_of_traced_region_and_seed_volume H t y lam hlam τ K hτ htraced hr₀ hw hseed
  exact ⟨f, hf, P, F, hPc, hconn, fun k => ⟨V k, Gloc k, hV k, hG0 k, hG k⟩⟩

theorem exists_local_flows_on_limit_balls_with_curvature_derivative_bound
    (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (τ K : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (htraced : ∀ k : ℕ, ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k / lam n)
        (K k * lam n))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (lam n)) ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (r₀ / Real.sqrt (lam n)))) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (lam n) (hlam n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (_ : Convergence.PointedRiemannianConvergenceMaps X P f),
        MetricComplete P ∧ ConnectedSpace P.M ∧
        ∃ (V : ℕ → Opens P.M) (Gloc : ∀ k : ℕ, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V k)),
          (∀ k, (V k : Set P.M) =
            riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
          (∀ k, Gloc k 0 = P.metric.restrictOpen (V k)) ∧
          (∀ k, IsSolutionOn ({ metric := Gloc k } :
            DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V k)) (Analysis.TimeInterval.RealTimeInterval.closed (-(τ k / 2)) 0 (neg_nonpos.mpr (half_pos (hτ k)).le))) ∧
          (∀ k l, ∀ s ∈ Icc (-(τ k / 2)) 0, s ∈ Icc (-(τ l / 2)) 0 →
            (Gloc k s).restrictOpenOfSubset (inf_le_left : V k ⊓ V l ≤ V k) =
              (Gloc l s).restrictOpenOfSubset (inf_le_right : V k ⊓ V l ≤ V l)) ∧
          ∀ k, ∀ s ∈ Icc (-(τ k / 2)) 0, ∀ z : V k,
            CurvatureOperator.Derivatives.curvDerivNormSq 0 (Gloc k s) z ≤ K k ^ 2 := by
  intro X
  obtain ⟨W, h, hdata, -, -, f, hf, P, F, -, hPc, hconn, -, V, N, hV, -, φ, hφ, -, Gloc, hG0, hG,
    hGcompat, ψ, hψ, hconv⟩ :=
    EventData.ObservedHistory.exists_fixed_scale_local_flow_limit_of_traced_region_and_seed_volume H t y lam hlam τ K hτ htraced hr₀ hw hseed
  refine ⟨f, hf, P, F, hPc, hconn, V, Gloc, hV, hG0, hG, hGcompat, ?_⟩
  refine curvDerivNormSq_zero_le_of_local_flow_limit (X := X) (W := W) (h := h) (N := N) (φ := φ)
    (hφ := hφ) (c := fun k => τ k / 2) hf hψ hconv fun k => ?_
  filter_upwards [hdata k] with n hn s hs x
  exact hn.2.2.2.1 s ⟨(neg_le_neg (half_lt_self (hτ k)).le).trans hs.1, hs.2⟩ x

end FILL910
