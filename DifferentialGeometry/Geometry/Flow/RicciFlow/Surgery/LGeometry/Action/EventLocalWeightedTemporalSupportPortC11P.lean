import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedTemporalSupport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.RecentNodePhysicalSupport

/-!
# S-CH11-FIX12 port of astra `EventLocalWeightedTemporalSupport`（`PortC11P`）

来源：donor `EventLocalWeightedTemporalSupport.lean`（Jui-Hui `chapter11-astra` @ `a73e4bdbfd`）。
donor 文本在本树 elaboration 失败。本 port 只有 elaboration 层面修补（no statement / definition /
proof idea altered；不加 `set_option`）：
* 陈述里的 `ℝ≥0` 需要 `open scoped NNReal`（donor 漏开；否则 `(Cderiv : ℝ≥0)` 被当成 `ℝ ≥ 0`，
  "failed to synthesize `LE Type` / `OfNat Type 0`"，statement 级 5 处）→ 在 `open scoped` 行补上
  `NNReal`；
* `open private exists_nonpositive_clock_upper_support from …DistinctPoleWeightedTemporalSupport`：
  原路径已是 S-CH11-FIX9 的 port + shim（private 声明在 `…PortC11P`）→ 改指 `…PortC11P`；
* 以下全部与同作者的 `DistinctPoleWeightedTemporalSupport`（FIX9 G12/G13 的 port）里的同一段代码
  同类、同修法：
  - `hshifted` 的 `linarith`：`-2 * v ^ 3 / r ^ 2` 与 `2 * v ^ 3 / r ^ 2` 被当成不同原子 → 先给
    `hneg : -2 * v ^ 3 / r ^ 2 = -(2 * v ^ 3 / r ^ 2)`；`hLfloor` 里的 `simpa only [neg_div]` →
    `exact (le_of_eq (by ring)).trans (WithTop.coe_le_coe.mp hh)`；
  - 主证明里 `hstart` / `hend`（来自 `hSupport` 的 `let last := …`，已被 zeta 归约）与后文 let 变量
    `last` / `first` 在 `simp only` / `simpa only` 里不匹配 → 先 `have hstart' : gamma ⟨last, hle,
    le_rfl⟩ 0 = x := hstart`、`hend'`（defeq），`hlocalMin` / `hWcontact …` 的 simp 改用
    `hstart'` / `hend'`；`hjetTransport` 末尾的 `simpa only [hLoriginal] using hlap` →
    `rw [hLoriginal] at h; exact h`；
  - `hnonnegative` 的 `unfold physicalWeightedCost; split_ifs`：unfold 之后是 `let …; if …`，
    `split_ifs` 看不见 → 先 `dsimp only`；同处 `simpa only [WithTop.map_coe] using …`（`LE`
    实例 `instLE` vs `instPreorder.toLE` 对不上）→ `rw [WithTop.map_coe]; exact …`；
  - 未限定的 `continuousAt_riemannianEDistOf`（donor 没开 `Geometry.Riemannian`）→ 全名；
    `hdistCont` 的 `simpa only [hGmetric] using hmetricCont.comp (…)`（`comp` 的 `f` 一阶近似统一
    错）→ 显式 `ContinuousAt.comp (g := …) (f := …) (x := v)` 的 `hcomp` 再 `simpa`；
    `hthresholdCont` 的 `fun_prop`（对 `ENNReal.ofReal` 无定理）→ 先证实值部分
    `hreal` 再 `ENNReal.continuous_ofReal.continuousAt.comp hreal`；
  - `harg` 的 `nlinarith only [hd]`（与目标只差 `ring`）→ `hd.trans_eq (by ring)`；
  - `Iio_mem_nhds hE` 的 `.filter_mono nhdsWithin_le_nhds`（成员关系的点记号找不到）→
    `nhdsWithin_le_nhds (Iio_mem_nhds hE)`；
  - `hmv` 的 `dsimp only [m]` 之后目标里是 let 变量 `M`，`rw [hMvalue]` 找不到 → `dsimp only [m, M]`；
* 陈述里只出现、证明不引用的 binder（`hf` / `hl`，共 4 个 theorem 各 2 处）加 `_` 前缀（unusedVariables）。

原路径 `EventLocalWeightedTemporalSupport` 是只 import 本文件的 re-export shim。
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology BigOperators NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u

open private exists_nonpositive_clock_upper_support from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedTemporalSupportPortC11P

open private exists_physical_cost_support_with_event_local_cap_exclusion_requests from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.RecentNodePhysicalSupport

open DifferentialGeometry.Tensor0SBundle in
theorem exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : StandardCap.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact Ebound rTerm qDeriv ρ : ℝ),
    0 ≤ Ebound → 0 < rTerm → 0 < qDeriv → 0 < ρ →
  let req := request Aact Ebound rTerm qDeriv ρ
  ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} (event : MetricCutCapEvent P Q a s)
    {fixed : StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ},
    req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 →
    ∀ {b : event.RetainedBoundaryIndex}
      (raw : event.PresentedStaticCap fixed Dbig m ζ b), raw.hasCanonicalWindow →
      ∀ x : standardCapWindow Dbig, ‖x.val‖ < Dbig → ∀ ell : ℝ,
        ell ^ 4 * normSq0S event.outputMetric (raw.window x) 4
          (metricRm04At event.outputMetric (raw.window x)) ≤ 1 →
        raw.neck.scale * ell ^ 2 ≤ 18) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace ThreeModel q :=
        Eq.mp (congrArg (TangentSpace ThreeModel) hEnd)
          (lVelocity (I := ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (LeviCivita g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  classical
  obtain ⟨request, hRequests⟩ :=
    exists_physical_cost_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound a₀ c Rbirth Cderiv ha₀ hc hRbirth
  have hrequest := hRequests.1
  have hwindowScale := hRequests.2.1
  have hwindow := hRequests.2.2.1
  have hSupport := hRequests.2.2.2
  refine ⟨request, hrequest, hwindowScale, hwindow, ?_⟩
  clear hrequest hwindowScale hwindow
  intro H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
    aSeed hSeedTime hSeedClock seedTrace C D a has hat v hv hhalf hclock hpast
    first last hle O nodeA nodeE nodeR nodeQ nodeRho hnode hfit q hminimum hbootstrap
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hvr : v < 3 * r / 4 := by
    apply (sq_lt_sq₀ hv.le (by positivity : 0 ≤ 3 * r / 4)).mp
    nlinarith only [hhalf, hr2]
  have hcube : 2 * v ^ 3 / r ^ 2 ≤ v := by
    apply (div_le_iff₀ hr2).mpr
    have hh := mul_le_mul_of_nonneg_right hhalf hv.le
    nlinarith only [hh]
  have hshifted (L : ℝ)
      (hL : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ)) :
      0 < L + r := by
    have hlow := H.regularizedCost_ge_recent_half_time_of_cutoff_records records ha₀
      hfixed hscalar first last hle hr hv.le hhalf hT x q
    rw [hL] at hlow
    have hh := WithTop.coe_le_coe.mp hlow
    have hneg : -2 * v ^ 3 / r ^ 2 = -(2 * v ^ 3 / r ^ 2) := by ring
    linarith only [hh, hcube, hvr, hr, hneg]
  obtain ⟨hinside, L, hcost, hLbound, hcostD⟩ :=
    H.regularizedCost_lt_action_budget_of_weighted_bootstrap first last hle
      t.val (3 / a₀) r A v D x O q hr hv hshifted hbootstrap
  have hfiniteCost : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q ≠ ⊤ := by
    rw [hcost]
    exact WithTop.coe_ne_top
  have hcostNode (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) :
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q < (nodeA i : WithTop ℝ) :=
    hcostD.trans_le (WithTop.coe_le_coe.mpr (hfit i hf hl))
  have hLact (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) :
      L < nodeA i := by
    have hh := hcostNode i hf hl
    rw [hcost] at hh
    exact WithTop.coe_lt_coe.mp hh
  refine ⟨L, hcost, hLbound, hLact, hinside, ?_⟩
  obtain ⟨gamma, hCurve⟩ :=
    hSupport H parameters records hrecenter hfixed hscalar t first hle v hv hpast
      x nodeA nodeE nodeR nodeQ nodeRho hnode q hfiniteCost hcostNode
  have hgamma := hCurve.1
  have hgammaAC := hCurve.2.1
  have hgammaInt := hCurve.2.2.1
  have hstart := hCurve.2.2.2.1
  obtain ⟨hend, hCurveEnd⟩ := hCurve.2.2.2.2
  have hnodes := hCurveEnd.1
  have hattain := hCurveEnd.2.1
  have hcross := hCurveEnd.2.2.1
  have hSupports := hCurveEnd.2.2.2
  clear hSupport hnode
  refine ⟨gamma, hgamma, hgammaAC, hgammaInt, hstart, hend, hnodes,
    hattain.trans hcost, hcross, ?_⟩
  clear hgamma hgammaAC hgammaInt hnodes hattain hcross
  have hstart' : gamma ⟨last, hle, le_rfl⟩ 0 = x := hstart
  have hend' : gamma ⟨first, le_rfl, hle⟩ v = q := hend
  obtain ⟨U, F, hFData⟩ := hSupports 1 (by norm_num)
  have hU := hFData.1
  have hqU := hFData.2.1
  have hFC2 := hFData.2.2.1
  have hFvalue := hFData.2.2.2.1
  have hcontact := hFData.2.2.2.2.1
  have hupper := hFData.2.2.2.2.2.1
  have hgradient := hFData.2.2.2.2.2.2.1
  have hclockJet := hFData.2.2.2.2.2.2.2.1
  have hlap := hFData.2.2.2.2.2.2.2.2.1
  have _hphysical := hFData.2.2.2.2.2.2.2.2.2
  clear hSupports _hphysical
  have hqU' : (q, v) ∈ U := by
    have h := hqU
    rw [hend] at h
    exact h
  have hupper' : ∀ z ∈ U,
      H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤ (F z : WithTop ℝ) := by
    have h := hupper
    rw [hstart] at h
    exact h
  have hcontact' : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q =
      (F (q, v) : WithTop ℝ) := by
    have h := hcontact
    rw [hstart, hend] at h
    exact h
  have hFcontact : F (q, v) = L :=
    WithTop.coe_injective (hcontact'.symm.trans hcost)
  have hLoriginal : (∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val t.val (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) = L := by
    have hh : F (gamma ⟨first, le_rfl, hle⟩ v, v) = L := by
      rw [hend]
      exact hFcontact
    exact hFvalue.symm.trans hh
  let g := H.stageMetric first (t.val - v ^ 2)
  have hjetTransport (y : (H.stage first).Carrier)
      (hy : gamma ⟨first, le_rfl, hle⟩ v = y) :
      let Vy : TangentSpace ThreeModel y :=
        Eq.mp (congrArg (TangentSpace ThreeModel) hy)
          (lVelocity (I := ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      gradientFun g (fun z => F (z, v)) y = Vy ∧
      HasDerivAt (fun w => F (y, w))
        (2 * v ^ 2 * metricScalarAt g y - (1 / 2 : ℝ) * g.inner y Vy Vy) v ∧
      laplacian (LeviCivita g) g (fun z => F (z, v)) y <
        3 / v - v * metricScalarAt g y - L / (2 * v ^ 2) +
          g.inner y Vy Vy / (4 * v) + 1 / (2 * v) := by
    subst y
    dsimp only
    refine ⟨hgradient, hclockJet, ?_⟩
    have h := hlap
    rw [hLoriginal] at h
    exact h
  obtain ⟨hgradient', hclockJet', hlap'⟩ := hjetTransport q hend
  obtain ⟨hfinite, hlocalMin⟩ :=
    H.isLocalMin_physical_weighted_of_extended_minimum_and_same_support
      first last hle t.val (3 / a₀) r A hv x O q U F hU hqU' hupper' hinside hminimum
  refine ⟨U, F, hU, hqU', hFC2, hFcontact, hupper', hgradient', hclockJet', hlap', hfinite, ?_⟩
  let trace : BackwardPointTrace H first last hle p :=
    seedTrace.restrictFirst (H.activeStage_mono has) hle
  have hSeedRicci := hseed.ricci_le_on_past_seed_core_on_half_clock H t a hat p r v
    hv hhalf hclock trace
  have hcostCurve := hcontact.trans (congrArg (fun ell : ℝ => (ell : WithTop ℝ)) hFvalue)
  have hroomCurve : 0 < (∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val t.val (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) + r := by
    rw [hLoriginal]
    exact hshifted L hcost
  have hinsideCurve : riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O
      (gamma ⟨first, le_rfl, hle⟩ v) <
      ENNReal.ofReal (r * (A * (1 - 2 * ((t.val - (t.val - v ^ 2)) / r ^ 2)) + 1 / 10)) := by
    simpa only [hend, show t.val - (t.val - v ^ 2) = v ^ 2 by ring, mul_div_assoc]
      using hinside
  obtain ⟨W, hWRest⟩ :=
    H.exists_weighted_physical_history_support_on_half_seed_clock A 3 hA (by norm_num)
      first last hle t.val (3 / a₀) hv hpast gamma U F hU hqU hFC2 hFvalue hcostCurve
      hupper hgradient hclockJet (1 / (2 * v)) hlap r hr hhalf hroomCurve O hSeedRicci
      hinsideCurve (by simpa only [hstart', hend'] using hlocalMin)
  have hWcontact := hWRest.2.1
  have hWspace := hWRest.2.2.1
  have hWtime := hWRest.2.2.2.1
  have hWmin := hWRest.2.2.2.2.1
  have hWdiff := hWRest.2.2.2.2.2.1
  have hWlap := hWRest.2.2.2.2.2.2.1
  have hWheat := hWRest.2.2.2.2.2.2.2
  have herror : 2 * v * (1 / (2 * v)) = 1 := by field_simp [hv.ne']
  simp only [hstart', hend', herror, show (6 : ℝ) + 1 = 7 by norm_num]
    at hWcontact hWspace hWtime hWmin hWdiff hWlap hWheat
  let t0 := t.val - v ^ 2
  let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
    (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
      A * (1 - 2 * ((t.val - s) / r ^ 2))
  let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
    DifferentialGeometry.Analysis.SingularBarrier.value (actualArg s y) *
      (2 * Real.sqrt (t.val - s) *
        (H.regularizedCost first last hle t.val (3 / a₀) 0
          (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
  have hWheat' : -(C / r ^ 2) * actualWeighted t0 q -
      (7 + r / v) * DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q) ≤
      deriv (fun s => W (q, s)) t0 -
        laplacian (LeviCivita g) g (fun y => W (y, t0)) q := by
    simpa only [C, add_assoc] using hWheat
  refine ⟨hlocalMin, W, hWcontact, hWspace, hWtime, hWmin, hWdiff, hWlap, hWheat', ?_⟩
  let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
  let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
    (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
  let m : ℝ → ℝ := fun w => (M w).untopD 0
  have hclockCont : ContinuousAt (fun w : ℝ => t.val - w ^ 2) v :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  have hpastNear : ∀ᶠ w in 𝓝 v,
      t.val - w ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) :=
    hclockCont.eventually (Ioo_mem_nhds hpast.1 hpast.2)
  have hseedMargin : (aSeed : ℝ) < t.val - v ^ 2 := by
    rw [hSeedClock]
    nlinarith only [hhalf, hr2]
  have hseedNear : ∀ᶠ w in 𝓝 v, (aSeed : ℝ) < t.val - w ^ 2 :=
    hclockCont.eventually (Ioi_mem_nhds hseedMargin)
  have hMstage : ∀ᶠ w in 𝓝 v, M w = Mstage w := by
    filter_upwards [hpastNear, hseedNear] with w hpw hsw
    let aw : Icc (0 : ℝ) H.horizon :=
      ⟨t.val - w ^ 2, aSeed.property.1.trans hsw.le,
        (sub_le_self t.val (sq_nonneg w)).trans t.property.2⟩
    have hawt : aw ≤ t := sub_le_self t.val (sq_nonneg w)
    have hawseed : aSeed ≤ aw := hsw.le
    have hawDomain : (aw : ℝ) ∈ H.stageDomain first :=
      H.mem_stageDomain_of_mem_Ioo hpw
    have hstage : H.activeStage aw = first := (H.mem_stageDomain_iff aw first).mp hawDomain
    have hwhole (j : Fin (H.eventCount + 1))
        (hjs : H.activeStage aSeed ≤ j) (hjl : j ≤ last) (hj : j = first) :
        sInf (Set.range (H.physicalWeightedCost j last hjl t.val (3 / a₀) r A w x
          (seedTrace.point j hjs hjl))) = Mstage w := by
      subst j
      rfl
    dsimp only [M, tracedPhysicalWeightedMinimum]
    rw [dite_eq_left hsw.le]
    exact hwhole (H.activeStage aw) (H.activeStage_mono hawseed)
      (H.activeStage_mono hawt) hstage
  have h4v : 4 * v ^ 2 < t.val := by nlinarith only [hhalf, hT]
  have h4Cont : ContinuousAt (fun w : ℝ => 4 * w ^ 2) v :=
    continuousAt_const.mul (continuousAt_id.pow 2)
  have h4Near : ∀ᶠ w in 𝓝 v, 4 * w ^ 2 < t.val :=
    h4Cont.eventually (Iio_mem_nhds h4v)
  have hclockNear : ∀ᶠ w in 𝓝 v, 0 < w ∧ w < 3 * r / 4 := Ioo_mem_nhds hv hvr
  have hnonnegative (w : ℝ) (hw : 0 < w) (hwr : w < 3 * r / 4)
      (h4w : 4 * w ^ 2 < t.val) (y : (H.stage first).Carrier) :
      (0 : WithTop ℝ) ≤ H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O y := by
    unfold physicalWeightedCost
    dsimp only
    split_ifs with hins
    · have harg : (riemannianEDistOf (H.stageMetric first (t.val - w ^ 2)) O y).toReal / r -
          A * (1 - 2 * w ^ 2 / r ^ 2) < 1 / 10 := by
        have hd := ENNReal.toReal_lt_of_lt_ofReal hins
        apply (sub_lt_iff_lt_add).mpr
        apply (div_lt_iff₀ hr).mpr
        exact hd.trans_eq (by ring)
      have hphi := DifferentialGeometry.Analysis.SingularBarrier.pos harg
      generalize hc : H.regularizedCost first last hle t.val (3 / a₀) 0 w x y = cost
      cases cost using WithTop.recTopCoe with
      | top => simp only [WithTop.map_top]; exact le_top
      | coe ell =>
        have hlow := H.regularizedCost_ge_neg_clock_of_recent records ha₀ hfixed hscalar
          first last hle t.val w hw h4w x y
        rw [hc] at hlow
        have hlowReal : -w ≤ ell := WithTop.coe_le_coe.mp hlow
        have hroom : 0 ≤ ell + r := by linarith only [hlowReal, hwr, hr]
        have hz : 0 ≤ 2 * w * ell + 2 * r * w := by
          exact (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw.le)
            hroom).trans_eq (by ring)
        rw [WithTop.map_coe]
        exact WithTop.coe_le_coe.mpr (mul_nonneg hphi.le hz)
    · exact le_top
  have hBdd (w : ℝ) (hw : 0 < w) (hwr : w < 3 * r / 4) (h4w : 4 * w ^ 2 < t.val) :
      BddBelow (Set.range (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hnonnegative w hw hwr h4w y
  have hRange (w : ℝ) : (Set.range
      (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O)).Nonempty :=
    ⟨_, Set.mem_range_self q⟩
  have hValue (w : ℝ) (hw : 0 < w)
      (hinsidew : riemannianEDistOf (H.stageMetric first (t.val - w ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * w ^ 2 / r ^ 2) + 1 / 10)))
      (hcostw : H.regularizedCost first last hle t.val (3 / a₀) 0 w x q ≠ ⊤) :
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O q =
        (actualWeighted (t.val - w ^ 2) q : WithTop ℝ) := by
    obtain ⟨ell, hell⟩ := WithTop.ne_top_iff_exists.mp hcostw
    unfold physicalWeightedCost
    rw [ite_eq_left hinsidew, ← hell, WithTop.map_coe]
    apply congrArg (fun z : ℝ => (z : WithTop ℝ))
    simp only [actualWeighted, actualArg,
      show t.val - (t.val - w ^ 2) = w ^ 2 by ring, Real.sqrt_sq hw.le,
      ← hell, WithTop.untopD_coe, mul_div_assoc]
  have hcostne : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q ≠ ⊤ := hfiniteCost
  have hMstagev : Mstage v = (actualWeighted t0 q : WithTop ℝ) := by
    have hupperM : Mstage v ≤ H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q :=
      csInf_le (hBdd v hv hvr h4v) (Set.mem_range_self q)
    have hlowerM : H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤ Mstage v := by
      apply le_csInf (hRange v)
      rintro _ ⟨y, rfl⟩
      exact hminimum y
    exact (le_antisymm hupperM hlowerM).trans (hValue v hv hinside hcostne)
  have hMv : M v = (actualWeighted t0 q : WithTop ℝ) :=
    (Filter.EventuallyEq.eq_of_nhds hMstage).trans hMstagev
  have hmv : m v = actualWeighted t0 q := by
    dsimp only [m]
    rw [hMv]
    rfl
  obtain ⟨G, hGmetric⟩ := H.exists_stage_incomingSlab_metric first (hpast.1.trans hpast.2)
  have htG : t0 ∈ (RealTimeInterval.closedOpen (H.time first)
      (H.stageEndTime first) G.lt).regular := hpast
  have hcomplete : RiemannianMetricComplete (I := ThreeModel) (G.flow.base.metric t0) :=
    RiemannianMetricComplete.of_compact _
  have hmetricCont := DifferentialGeometry.Geometry.Riemannian.continuousAt_riemannianEDistOf
    G.flow.base.metric
    G.equation.smoothMetric.metricTensor_cont
    ((RealTimeInterval.closedOpen _ _ G.lt).regular_mem_nhds htG) hcomplete O q
  have hdistCont : ContinuousAt
      (fun w : ℝ => riemannianEDistOf (H.stageMetric first (t.val - w ^ 2)) O q) v := by
    have hcomp : ContinuousAt
        (fun w : ℝ => riemannianEDistOf (G.flow.base.metric (t.val - w ^ 2)) O q) v :=
      ContinuousAt.comp
        (g := fun p : ℝ × (H.stage first).Carrier =>
          riemannianEDistOf (G.flow.base.metric p.1) O p.2)
        (f := fun w : ℝ => (t.val - w ^ 2, q)) (x := v) hmetricCont
        (hclockCont.prodMk continuousAt_const)
    simpa only [hGmetric] using hcomp
  have hthresholdCont : ContinuousAt
      (fun w : ℝ => ENNReal.ofReal (r * (A * (1 - 2 * w ^ 2 / r ^ 2) + 1 / 10))) v := by
    have hreal : ContinuousAt (fun w : ℝ => r * (A * (1 - 2 * w ^ 2 / r ^ 2) + 1 / 10)) v := by
      exact continuousAt_const.mul
        ((continuousAt_const.mul
          (continuousAt_const.sub
            ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const (r ^ 2)))).add
          continuousAt_const)
    exact ENNReal.continuous_ofReal.continuousAt.comp hreal
  have hinsideNear := hdistCont.eventually_lt hthresholdCont hinside
  have hUNear : ∀ᶠ w in 𝓝 v, (q, w) ∈ U :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hU.mem_nhds hqU')
  have hWNear : ∀ᶠ w in 𝓝 v,
      actualWeighted (t.val - w ^ 2) q ≤ W (q, t.val - w ^ 2) :=
    hclockCont.eventually hWtime
  have hNear : ∀ᶠ w in 𝓝 v,
      M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2) := by
    filter_upwards [hinsideNear, hUNear, hclockNear, h4Near, hWNear, hMstage]
      with w hins hUw hw h4w hWw hStage
    have hcostw : H.regularizedCost first last hle t.val (3 / a₀) 0 w x q ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (hupper' (q, w) hUw)
    have hMupper : M w ≤ (actualWeighted (t.val - w ^ 2) q : WithTop ℝ) := by
      rw [hStage]
      exact (csInf_le (hBdd w hw.1 hw.2 h4w) (Set.mem_range_self q)).trans_eq
        (hValue w hw.1 hins hcostw)
    have hMfin : M w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hMupper
    have hMnonneg : (0 : WithTop ℝ) ≤ M w := by
      rw [hStage]
      apply le_csInf (hRange w)
      rintro _ ⟨y, rfl⟩
      exact hnonnegative w hw.1 hw.2 h4w y
    obtain ⟨value, hvalue⟩ := WithTop.ne_top_iff_exists.mp hMfin
    have hmw : m w = value := by
      dsimp only [m]
      rw [← hvalue]
      rfl
    rw [← hvalue] at hMnonneg hMupper
    refine ⟨hMfin, ?_, ?_⟩
    · rw [hmw]
      exact WithTop.coe_le_coe.mp hMnonneg
    · rw [hmw]
      exact (WithTop.coe_le_coe.mp hMupper).trans hWw
  have harg : actualArg t0 q < 1 / 10 := by
    have hd := ENNReal.toReal_lt_of_lt_ofReal hinside
    dsimp only [actualArg, t0]
    rw [show t.val - (t.val - v ^ 2) = v ^ 2 by ring]
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hr).mpr
    exact hd.trans_eq (by ring)
  have hphi := DifferentialGeometry.Analysis.SingularBarrier.pos harg
  have hmformula : m v = 2 * v *
      DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q) * (L + r) := by
    rw [hmv]
    dsimp only [actualWeighted]
    rw [show t.val - t0 = v ^ 2 by dsimp only [t0]; ring, Real.sqrt_sq hv.le, hcost]
    simp only [WithTop.untopD_coe]
    ring
  have hLfloor : -(2 * v ^ 3 / r ^ 2) ≤ L := by
    have hh := H.regularizedCost_ge_recent_half_time_of_cutoff_records records ha₀ hfixed hscalar
      first last hle hr hv.le hhalf hT x q
    rw [hcost] at hh
    exact (le_of_eq (by ring)).trans (WithTop.coe_le_coe.mp hh)
  have hContactW : W (q, t.val - v ^ 2) = m v := hWcontact.trans hmv.symm
  have hUpperW : ∀ᶠ w in 𝓝[>] v, m w ≤ W (q, t.val - w ^ 2) :=
    (hNear.mono fun _ hw => hw.2.2).filter_mono nhdsWithin_le_nhds
  have hHeat : -(C / r ^ 2) * m v -
      (7 + r / v) * DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q) ≤
      deriv (fun s => W (q, s)) (t.val - v ^ 2) := by
    rw [hmv]
    exact hWheat'.trans (sub_le_self _ hWlap)
  obtain ⟨psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩ :=
    exists_nonpositive_clock_upper_support t.val r C v L
      (DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q))
      m (fun s => W (q, s)) hr hv hhalf hphi hLfloor hmformula hContactW hUpperW hWdiff hHeat
  exact ⟨hMstage, hMv, hmv, hNear, psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩

theorem exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : StandardCap.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace ThreeModel q :=
        Eq.mp (congrArg (TangentSpace ThreeModel) hEnd)
          (lVelocity (I := ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (LeviCivita g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  obtain ⟨request, hrequest⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound.{u}
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  exact ⟨request, hrequest.1, hrequest.2.2.1, hrequest.2.2.2⟩

theorem exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : StandardCap.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      H.time (H.activeStage t) < t.val →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace ThreeModel q :=
        Eq.mp (congrArg (TangentSpace ThreeModel) hEnd)
          (lVelocity (I := ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (LeviCivita g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  obtain ⟨request, hRest⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  have hrequest := hRest.1
  have hwindow := hRest.2.1
  have hSupport := hRest.2.2
  refine ⟨request, hrequest, hwindow, ?_⟩
  intro H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
    aSeed hSeedTime hSeedClock seedTrace _C _D a has hat v hv hhalf hclock _hpole
  exact hSupport H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
    aSeed hSeedTime hSeedClock seedTrace a has hat v hv hhalf hclock

theorem exists_distinct_pole_half_clock_support_with_event_local_cap_requests
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : StandardCap.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        0 < (request Aact E rTerm qDeriv ρ).1 ∧
        0 < (request Aact E rTerm qDeriv ρ).2.1 ∧
        0 < (request Aact E rTerm qDeriv ρ).2.2.2) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      H.time (H.activeStage t) < t.val →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace ThreeModel q :=
        Eq.mp (congrArg (TangentSpace ThreeModel) hEnd)
          (lVelocity (I := ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (LeviCivita g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (LeviCivita g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  obtain ⟨request, hrequests⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests.{u}
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  refine ⟨request, ?_, hrequests.2.2⟩
  intro Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
  obtain ⟨hε, hReqRest⟩ :=
    hrequests.1 Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
  have hR := hReqRest.2.1
  have hδ := hReqRest.2.2.2.2
  exact ⟨hε, hR, hδ⟩

theorem distinct_pole_initializer_receives_event_local_half_clock_support
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : StandardCap.transitionEnd ≤ Rbirth)
    (H : ObservedHistory.{u}) (parameters : CutoffParameters)
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (hrecenter : parameters.recenterConstant ≤ c)
    (hfixed : ∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r rho A E : ℝ)
    (hr : 0 < r) (hA : 1 ≤ A) (hE : 0 < E) (hT : 2 * r ^ 2 < t.val)
    (hseed : H.isParabolicallyRmControlledBall t p r)
    (htest : H.isParabolicallyRmControlledBall t x rho)
    (hpole : H.time (H.activeStage t) < t.val)
    (hdist : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x <
      ENNReal.ofReal (A * r)) :
    let C := DifferentialGeometry.Analysis.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∃ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 ∧
      ∃ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono hSeedTime) p,
        seedTrace.isRmControlled (hat := hSeedTime) r ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        Tendsto (fun w : ℝ => m w / w) (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) ∧
        ∀ᶠ v in 𝓝[>] (0 : ℝ),
          0 < v ∧ v ≤ E ∧ v ^ 2 ≤ r ^ 2 / 2 ∧ M v ≠ ⊤ ∧
          ∃ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t),
            (a : ℝ) = t.val - v ^ 2 ∧ H.activeStage a = H.activeStage t ∧
            t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) ∧
            let first := H.activeStage a
            let last := H.activeStage t
            let hle := H.activeStage_mono hat
            let O := seedTrace.point first (H.activeStage_mono has) hle
            ∃ (q : (H.stage first).Carrier) (L : ℝ),
              H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
              (∀ y : (H.stage first).Carrier,
                H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
                  H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) ∧
              H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
                ((2 * r * v * D : ℝ) : WithTop ℝ) ∧
              ∃ psi : ℝ → ℝ, ∃ d : ℝ,
                psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  classical
  intro C D
  obtain ⟨request, _hrequest, hSupport⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_requests
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  obtain ⟨_hrSeed, aSeed, hSeedTime, hSeedClock, hTraces⟩ := hseed
  have hpball : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨seedTrace, htrace⟩ := hTraces p hpball
  have hseedAgain : H.isParabolicallyRmControlledBall t p r :=
    ⟨hr, aSeed, hSeedTime, hSeedClock, hTraces⟩
  let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
  let m : ℝ → ℝ := fun w => (M w).untopD 0
  let f : ℝ → ℝ := fun w =>
    Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
  obtain ⟨hInit, hfinite, hlimit⟩ :=
    H.exists_distinct_pole_initial_weighted_minimum_and_limit parameters records ha₀
      hfixed hscalar aSeed t hSeedTime p x r rho A hr hA hSeedClock seedTrace
      htest hT hpole hdist
  obtain ⟨e, he, her, hInitRest⟩ := hInit
  have heage := hInitRest.2.1
  have hminima := hInitRest.2.2.2
  have hD : 1 < D := by
    dsimp only [D]
    linarith only [Real.exp_pos (C / 2 + 32 / Real.sqrt 2)]
  have hgap : 2 * r < 2 * r * D := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left hD (mul_pos (by norm_num : (0 : ℝ) < 2) hr)
  have hbootstrapNear : ∀ᶠ v in 𝓝[>] (0 : ℝ), m v / v < 2 * r * D :=
    hlimit.eventually (Iio_mem_nhds hgap)
  have hENear : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < E :=
    nhdsWithin_le_nhds (Iio_mem_nhds hE)
  refine ⟨aSeed, hSeedTime, hSeedClock, seedTrace, htrace, hlimit, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT he, hbootstrapNear, hENear, hfinite]
    with v hv hbootstrapReal hvE hvFinite
  obtain ⟨a, has, hat, hclock, hstage, poleTrace, _hpTrace, _hplateau,
      action, _hC1, _hAC, _hcostSeed, _haction, q, L, value,
      hcost, _hinner, _hLaction, _hLroom, hWvalue, hMvalue, _hvaluePos,
      _hvalueLower, _hvalueUpper, hminimum⟩ := hminima v hv.1 hv.2
  let first := H.activeStage a
  let last := H.activeStage t
  let hle := H.activeStage_mono hat
  let O := seedTrace.point first (H.activeStage_mono has) hle
  have hhalf : v ^ 2 ≤ r ^ 2 / 2 := by
    have hvr : v ≤ r / 4 := hv.2.le.trans her
    have hh := pow_le_pow_left₀ hv.1.le hvr 2
    nlinarith only [hh, sq_nonneg r]
  have hpast : t.val - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) := by
    dsimp only [first]
    rw [hstage]
    constructor
    · have hve := (pow_le_pow_left₀ hv.1.le hv.2.le 2).trans_lt heage
      linarith only [hve]
    · have htEnd := H.le_stageEndTime_of_mem_stageDomain (H.activeStage_mem t)
      nlinarith only [htEnd, sq_pos_of_pos hv.1]
  have hNoNode (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) : False := by
    have hf' : last ≤ i.castSucc := by simpa only [first, last, hstage] using hf
    exact (not_lt_of_ge (hl.trans hf')) i.castSucc_lt_succ
  have hmv : m v = value := by
    dsimp only [m, M]
    rw [hMvalue]
    rfl
  have hbootstrap : H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
      ((2 * r * v * D : ℝ) : WithTop ℝ) := by
    rw [hWvalue]
    apply WithTop.coe_le_coe.mpr
    rw [hmv] at hbootstrapReal
    have hh := (div_lt_iff₀ hv.1).mp hbootstrapReal
    nlinarith only [hh]
  have hclockSupport :=
    hSupport H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseedAgain
      aSeed hSeedTime hSeedClock seedTrace a has hat v hv.1 hhalf hclock hpole hpast
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by intro i hf hl; exact (hNoNode i hf hl).elim)
      (by intro i hf hl; exact (hNoNode i hf hl).elim)
      q hminimum hbootstrap
  have hclockSupport := hclockSupport.choose_spec.2.2.2.2
  have hclockSupport := hclockSupport.choose_spec.2.2.2.2
  have hclockSupport := hclockSupport.choose_spec.2.2.2
  have hclockSupport := hclockSupport.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2
  have hclockSupport := hclockSupport.choose_spec.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩ := hclockSupport
  exact ⟨hv.1, hvE.le, hhalf, hvFinite,
    a, has, hat, hclock, hstage, hpast, q, L, hcost, hminimum, hbootstrap,
    psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
