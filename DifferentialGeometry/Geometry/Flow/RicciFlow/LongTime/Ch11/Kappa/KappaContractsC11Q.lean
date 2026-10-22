import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Pre841ConsumerC11K
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.RegularEndpointBlock
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalWeightedMinimumPortC11P
import DifferentialGeometry.Geometry.Operator.Laplacian.Barrier

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def ScalarFloor_C11Q (R : RetainedCoreHistory.{u}) (Bf : ℝ) : Prop :=
  ∀ j : Fin (R.eventCount + 1), ∀ s ∈ R.toHistory.stageDomain j,
    ∀ y : (R.stage j).Carrier, -Bf ≤ metricScalarAt (R.toHistory.stageMetric j s) y

def clockSlice_C11Q (R : RetainedCoreHistory.{u}) (t : Icc (0 : ℝ) R.toHistory.horizon)
    (v : ℝ) : Icc (0 : ℝ) R.toHistory.horizon :=
  projIcc 0 R.horizon R.horizon_nonneg ((t : ℝ) - v ^ 2)

def redVolTau_C11Q (R : RetainedCoreHistory.{u}) (t : Icc (0 : ℝ) R.toHistory.horizon)
    (x : (R.toHistory.stageAt t).Carrier) (τ : ℝ) : ℝ≥0∞ :=
  R.reducedVolume (R.toHistory.activeStage t) x t (Real.sqrt τ)

def sliceCost_C11Q (R : RetainedCoreHistory.{u}) (Bf : ℝ)
    (t s : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier)
    (q : (R.toHistory.stageAt s).Carrier) : WithTop ℝ :=
  if hle : R.toHistory.activeStage s ≤ R.toHistory.activeStage t then
    R.toHistory.regularizedCost (R.toHistory.activeStage s) (R.toHistory.activeStage t) hle t Bf
      0 (Real.sqrt ((t : ℝ) - s)) x q
  else ⊤

def IsRegularMinimizerEndpoint_C11Q (R : RetainedCoreHistory.{u}) (Bf : ℝ)
    (t s : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier)
    (q : (R.toHistory.stageAt s).Carrier) : Prop :=
  ∃ hle : R.toHistory.activeStage s ≤ R.toHistory.activeStage t,
    q ∈ R.toHistory.regularMinimizerEndpoints (R.toHistory.activeStage s)
      (R.toHistory.activeStage t) hle t Bf (Real.sqrt ((t : ℝ) - s)) x

def IsLowActionEndpoint_C11Q (R : RetainedCoreHistory.{u}) (Bf : ℝ)
    (t s : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier) (C : ℝ)
    (q : (R.toHistory.stageAt s).Carrier) : Prop :=
  IsRegularMinimizerEndpoint_C11Q R Bf t s x q ∧
    sliceCost_C11Q R Bf t s x q ≤ ((2 * C * Real.sqrt ((t : ℝ) - s) : ℝ) : WithTop ℝ)

def cutoffValue_C11Q (R : RetainedCoreHistory.{u}) (Bf r A : ℝ)
    {t b : Icc (0 : ℝ) R.toHistory.horizon} (hbt : b ≤ t) {p : (R.toHistory.stageAt t).Carrier}
    (seedTrace : BackwardPointTrace R.toHistory (R.toHistory.activeStage b)
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono hbt) p)
    (x : (R.toHistory.stageAt t).Carrier) (v : ℝ)
    (q : (R.toHistory.stageAt (clockSlice_C11Q R t v)).Carrier) : WithTop ℝ :=
  if h : b ≤ clockSlice_C11Q R t v ∧ clockSlice_C11Q R t v ≤ t then
    R.toHistory.physicalWeightedCost (R.toHistory.activeStage (clockSlice_C11Q R t v))
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono h.2) t Bf r A v x
      (seedTrace.point (R.toHistory.activeStage (clockSlice_C11Q R t v))
        (R.toHistory.activeStage_mono h.1) (R.toHistory.activeStage_mono h.2)) q
  else ⊤

def cutoffMin_C11Q (R : RetainedCoreHistory.{u}) (Bf r A : ℝ)
    {t b : Icc (0 : ℝ) R.toHistory.horizon} (hbt : b ≤ t) {p : (R.toHistory.stageAt t).Carrier}
    (seedTrace : BackwardPointTrace R.toHistory (R.toHistory.activeStage b)
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono hbt) p)
    (x : (R.toHistory.stageAt t).Carrier) (v : ℝ) : WithTop ℝ :=
  sInf (Set.range (cutoffValue_C11Q R Bf r A hbt seedTrace x v))

def cutoffMinNormalized_C11Q (R : RetainedCoreHistory.{u}) (Bf r A C : ℝ)
    {t b : Icc (0 : ℝ) R.toHistory.horizon} (hbt : b ≤ t) {p : (R.toHistory.stageAt t).Carrier}
    (seedTrace : BackwardPointTrace R.toHistory (R.toHistory.activeStage b)
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono hbt) p)
    (x : (R.toHistory.stageAt t).Carrier) (v : ℝ) : ℝ :=
  WithTop.untopD (0 : ℝ) (cutoffMin_C11Q R Bf r A hbt seedTrace x v) / (2 * r * v) *
    Real.exp (-(C * v ^ 2 / r ^ 2 + 32 * v / r))

def IsSeedPatch_C11Q (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) (r w : ℝ) (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t)
    (seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p)
    (s : Icc (0 : ℝ) H.horizon) (hbs : b ≤ s) (hst : s ≤ t) : Prop :=
  (∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s)
      (seedTrace.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst))
      (r / 20),
    ∃ x' ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (3 * r / 5),
    ∃ A : BackwardPointTrace H (H.activeStage b) (H.activeStage t) (H.activeStage_mono hbt) x',
      A.isRmControlled (hat := hbt) (Real.sqrt 3 * r) ∧
      A.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst) = y) ∧
  (∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ r / 2 →
    ENNReal.ofReal ((w * Real.exp (-57) / 512) * ϱ ^ 3) ≤
      ballVolume (H.stageMetric (H.activeStage s) s)
        (seedTrace.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst))
        ϱ) ∧
  (∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s)
      (seedTrace.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst))
      (3 * r / 40),
    ∃ B : BackwardPointTrace H (H.activeStage b) (H.activeStage s) (H.activeStage_mono hbs) y,
      B.isRmControlled (hat := hbs) r)

def SeedPatchTransport_C11Q : Prop :=
  ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r w : ℝ),
    2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ (s : Icc (0 : ℝ) H.horizon) (hbs : b ≤ s) (hst : s ≤ t),
      (s : ℝ) = (t : ℝ) - 3 * r ^ 2 / 4 →
      IsSeedPatch_C11Q H t p r w b hbt seedTrace s hbs hst

def AdmissibleLCalculus_C11Q (R : RetainedCoreHistory.{u}) : Prop :=
  (∀ Bf : ℝ, ScalarFloor_C11Q R Bf →
    ∀ (t s₁ s₂ : Icc (0 : ℝ) R.toHistory.horizon) (h₂₁ : s₂ ≤ s₁) (h₁t : s₁ ≤ t)
      (x : (R.toHistory.stageAt t).Carrier) (y : (R.toHistory.stageAt s₁).Carrier)
      (q : (R.toHistory.stageAt s₂).Carrier),
      R.toHistory.regularizedCost (R.toHistory.activeStage s₂) (R.toHistory.activeStage t)
          (R.toHistory.activeStage_mono (h₂₁.trans h₁t)) t Bf 0 (Real.sqrt ((t : ℝ) - s₂)) x q ≤
        R.toHistory.regularizedCost (R.toHistory.activeStage s₁) (R.toHistory.activeStage t)
            (R.toHistory.activeStage_mono h₁t) t Bf 0 (Real.sqrt ((t : ℝ) - s₁)) x y +
          R.toHistory.regularizedCost (R.toHistory.activeStage s₂) (R.toHistory.activeStage s₁)
            (R.toHistory.activeStage_mono h₂₁) t Bf (Real.sqrt ((t : ℝ) - s₁))
            (Real.sqrt ((t : ℝ) - s₂)) y q) ∧
  (∀ Bf : ℝ, ScalarFloor_C11Q R Bf →
    ∀ (t : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier)
      (first : Fin (R.eventCount + 1)) (hle : first ≤ R.toHistory.activeStage t) (v : ℝ),
      0 < v → (t : ℝ) - v ^ 2 ∈ Ioo (R.toHistory.time first) (R.toHistory.stageEndTime first) →
      ∀ q ∈ R.toHistory.regularMinimizerEndpoints first (R.toHistory.activeStage t) hle t Bf v x,
      let g := R.toHistory.stageMetric first ((t : ℝ) - v ^ 2)
      ∃ L : ℝ, R.toHistory.regularizedCost first (R.toHistory.activeStage t) hle t Bf 0 v x q =
          (L : WithTop ℝ) ∧
      ∃ V : TangentSpace ThreeModel q, ∀ ε : ℝ, 0 < ε →
      ∃ (U : Set ((R.stage first).Carrier × ℝ)) (F : (R.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧ ContMDiffOn (ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
        F (q, v) = L ∧
        (∀ z ∈ U, R.toHistory.regularizedCost first (R.toHistory.activeStage t) hle t Bf 0 z.2 x
          z.1 ≤ (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * metricScalarAt g q - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (LeviCivita g) g (fun y => F (y, v)) q <
          3 / v - v * metricScalarAt g q - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + ε)

def LocalizedLCutoffInequality_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (nr : ℝ → ℝ) (C₂ : ℝ → ℝ) : Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor_C11Q R Bf →
      (∀ v ∈ Ioc 0 (r / Real.sqrt 2), cutoffMin_C11Q R Bf r A hbt seedTrace x v < ⊤) ∧
      ContinuousOn (cutoffMinNormalized_C11Q R Bf r A (C₂ A) hbt seedTrace x)
        (Ioc 0 (r / Real.sqrt 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ v₀ ∈ Ioo 0 (r / Real.sqrt 2),
        cutoffMinNormalized_C11Q R Bf r A (C₂ A) hbt seedTrace x v₀ ≤ 1 + ε) ∧
      ∀ v ∈ Ioo 0 (r / Real.sqrt 2),
        (∃ q, cutoffValue_C11Q R Bf r A hbt seedTrace x v q =
            cutoffMin_C11Q R Bf r A hbt seedTrace x v ∧
          IsRegularMinimizerEndpoint_C11Q R Bf t (clockSlice_C11Q R t v) x q) →
        ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ → ℝ, ∃ d : ℝ,
          ψ v = cutoffMinNormalized_C11Q R Bf r A (C₂ A) hbt seedTrace x v ∧
          cutoffMinNormalized_C11Q R Bf r A (C₂ A) hbt seedTrace x ≤ᶠ[𝓝[>] v] ψ ∧
          HasDerivWithinAt ψ d (Ioi v) v ∧ d ≤ ε

def SurgeryActionBarrier_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) (Λ : ℝ → ℝ) :
    Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor_C11Q R Bf →
    ∀ v ∈ Ioc 0 (r / Real.sqrt 2),
      (∀ q : (H.stageAt (clockSlice_C11Q R t v)).Carrier,
        sliceCost_C11Q R Bf t (clockSlice_C11Q R t v) x q ≤ (((Λ A - 1) * r : ℝ) : WithTop ℝ) →
        IsRegularMinimizerEndpoint_C11Q R Bf t (clockSlice_C11Q R t v) x q) ∧
      (cutoffMin_C11Q R Bf r A hbt seedTrace x v < ((Λ A * (2 * r * v) : ℝ) : WithTop ℝ) →
        ∃ q, cutoffValue_C11Q R Bf r A hbt seedTrace x v q =
          cutoffMin_C11Q R Bf r A hbt seedTrace x v)

def BoundedReducedLengthNearSeed_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) (C₄ : ℝ → ℝ) :
    Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor_C11Q R Bf →
    ∀ (s₁ : Icc (0 : ℝ) H.horizon) (hbs₁ : b ≤ s₁) (hs₁t : s₁ ≤ t),
      (s₁ : ℝ) = (t : ℝ) - r ^ 2 / 2 →
      ∃ q ∈ riemannianBallOf (H.stageMetric (H.activeStage s₁) s₁)
          (seedTrace.point (H.activeStage s₁) (H.activeStage_mono hbs₁)
            (H.activeStage_mono hs₁t)) (r / 10),
        IsLowActionEndpoint_C11Q R Bf t s₁ x (C₄ A) q

def SeedPatchLowAction_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ)
    (C₄ C₅ : ℝ → ℝ) : Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor_C11Q R Bf →
    ∀ (s₁ : Icc (0 : ℝ) H.horizon) (hbs₁ : b ≤ s₁) (hs₁t : s₁ ≤ t),
      (s₁ : ℝ) = (t : ℝ) - r ^ 2 / 2 →
    ∀ (s : Icc (0 : ℝ) H.horizon) (hbs : b ≤ s) (hst : s ≤ t),
      (s : ℝ) = (t : ℝ) - 3 * r ^ 2 / 4 →
      IsSeedPatch_C11Q H t p r A⁻¹ b hbt seedTrace s hbs hst →
      (∃ q₁ ∈ riemannianBallOf (H.stageMetric (H.activeStage s₁) s₁)
          (seedTrace.point (H.activeStage s₁) (H.activeStage_mono hbs₁)
            (H.activeStage_mono hs₁t)) (r / 10),
        IsLowActionEndpoint_C11Q R Bf t s₁ x (C₄ A) q₁) →
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst))
          (r / 20),
        IsLowActionEndpoint_C11Q R Bf t s x (C₅ A) q

def SeedReducedVolumeLower_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) (v : ℝ → ℝ) :
    Prop :=
  ∀ A, 0 < A → 0 < v A ∧ ∀ n, let H := (F.tower.history n).toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
      ENNReal.ofReal (v A) ≤ redVolTau_C11Q (F.tower.history n) t x (3 / 4 * r ^ 2)

def ControlledBallVolumeFromReducedVolume_C11Q (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
    ∀ (R : RetainedCoreHistory.{u}) (t : Icc (0 : ℝ) R.toHistory.horizon)
      (x : (R.toHistory.stageAt t).Carrier) (ϱ r : ℝ), 0 < ϱ → ϱ ≤ r →
      R.toHistory.isParabolicallyRmControlledBall t x ϱ →
      redVolTau_C11Q R t x (σ * ϱ ^ 2) ≤
          ENNReal.ofReal (C / ϱ ^ 3) *
            ballVolume (R.toHistory.stageMetric (R.toHistory.activeStage t) t) x ϱ +
          ENNReal.ofReal η ∧
        σ * ϱ ^ 2 ≤ θ * r ^ 2

def LocalKappaWideAt_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ)
    (A L κ : ℝ) : Prop :=
  ∀ n, let H := (F.tower.history n).toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) →
    (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ρ' : ℝ, nr t / 100 ≤ ρ' → ρ' ≤ L * r → H.isParabolicallyRmControlledBall t x ρ' →
      ENNReal.ofReal (κ * ρ' ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) x ρ'

def LocalKappaWideSupply_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) : Prop :=
  ∀ A L, 0 < A → 0 < L → ∃ κ, 0 < κ ∧ LocalKappaWideAt_C11Q F δ α nr A L κ

theorem LocalKappaWideSupply_C11Q.toP6B {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (h : LocalKappaWideSupply_C11Q F δ α nr) : LocalKappaSupply_P6B F δ α nr := by
  intro A hA
  obtain ⟨κ, hκ, hW⟩ := h A 1 hA one_pos
  refine ⟨κ, hκ, ?_⟩
  intro n H t p r hr hacc hsmall hvol x hx ρ' hlow hup hball
  exact hW n t p r hr hacc hsmall hvol x hx ρ' hlow (by rwa [one_mul]) hball

theorem localKappaWide_of_reducedVolume_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr v : ℝ → ℝ}
    (hK5 : SeedReducedVolumeLower_C11Q F δ α nr v)
    (hK6 : ∀ θ : ℝ, 0 < θ → ControlledBallVolumeFromReducedVolume_C11Q.{u} θ) :
    LocalKappaWideSupply_C11Q F δ α nr := by
  intro A L hA hL
  obtain ⟨hvA, h5⟩ := hK5 A hA
  obtain ⟨σ, C, hσ, hC, h6⟩ := hK6 (3 / (4 * L ^ 2)) (by positivity) (v A / 2) (half_pos hvA)
  refine ⟨v A / 2 / C, div_pos (half_pos hvA) hC, ?_⟩
  intro n H t p r hr hacc hsmall hvol x hx ρ' hlow hup hball
  have hρ : 0 < ρ' := hball.1
  have hr0 : 0 < r := hsmall.1
  obtain ⟨hupper, hdepth⟩ := h6 (F.tower.history n) t x ρ' (L * r) hρ hup hball
  have hθ : 3 / (4 * L ^ 2) * (L * r) ^ 2 = 3 / 4 * r ^ 2 := by
    field_simp
  rw [hθ] at hdepth
  have hlowV := h5 n t p r hr hacc hsmall hvol x hx ρ' hlow hball
  have hτ : 0 < σ * ρ' ^ 2 := by positivity
  have hmono : redVolTau_C11Q (F.tower.history n) t x (3 / 4 * r ^ 2) ≤
      redVolTau_C11Q (F.tower.history n) t x (σ * ρ' ^ 2) := by
    unfold redVolTau_C11Q
    refine historyReducedVolumeMonotone_holds (F.tower.history n) _ x t _ _
      ((F.tower.history n).toHistory.activeStage_mem t) (Real.sqrt_pos.2 hτ)
      (Real.sqrt_le_sqrt hdepth) ?_
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hchain := (hlowV.trans hmono).trans hupper
  set V := ballVolume (H.stageMetric (H.activeStage t) t) x ρ' with hV
  have hsplit : ENNReal.ofReal (v A) =
      ENNReal.ofReal (v A / 2) + ENNReal.ofReal (v A / 2) := by
    rw [← ENNReal.ofReal_add (half_pos hvA).le (half_pos hvA).le]
    congr 1
    ring
  rw [hsplit] at hchain
  have hhalf : ENNReal.ofReal (v A / 2) ≤ ENNReal.ofReal (C / ρ' ^ 3) * V :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hchain
  have hρ3 : 0 < ρ' ^ 3 := pow_pos hρ 3
  have hreal : v A / 2 / C * ρ' ^ 3 = v A / 2 * (ρ' ^ 3 / C) := by
    field_simp
  have hone : C / ρ' ^ 3 * (ρ' ^ 3 / C) = 1 := by
    field_simp
  calc
    ENNReal.ofReal (v A / 2 / C * ρ' ^ 3) =
        ENNReal.ofReal (v A / 2) * ENNReal.ofReal (ρ' ^ 3 / C) := by
      rw [hreal, ENNReal.ofReal_mul (half_pos hvA).le]
    _ ≤ ENNReal.ofReal (C / ρ' ^ 3) * V * ENNReal.ofReal (ρ' ^ 3 / C) :=
      mul_le_mul_left hhalf _
    _ = V := by
      rw [mul_comm (ENNReal.ofReal (C / ρ' ^ 3)) V, mul_assoc,
        ← ENNReal.ofReal_mul (div_pos hC hρ3).le, hone, ENNReal.ofReal_one, mul_one]

theorem localKappa_of_reducedVolume_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr v : ℝ → ℝ}
    (hK5 : SeedReducedVolumeLower_C11Q F δ α nr v)
    (hK6 : ∀ θ : ℝ, 0 < θ → ControlledBallVolumeFromReducedVolume_C11Q.{u} θ) :
    LocalKappaSupply_P6B F δ α nr :=
  (localKappaWide_of_reducedVolume_C11Q hK5 hK6).toP6B

theorem localKappa_of_K0_to_K6_C11Q {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C₂ Λ C₄ v : ℝ → ℝ}
    (hK0 : SeedPatchTransport_C11Q.{u})
    (hK1 : ∀ n, AdmissibleLCalculus_C11Q (F.tower.history n))
    (hK2 : (∀ n, AdmissibleLCalculus_C11Q (F.tower.history n)) →
      LocalizedLCutoffInequality_C11Q F nr C₂)
    (hK3 : SurgeryActionBarrier_C11Q F δ α nr Λ)
    (hK4 : LocalizedLCutoffInequality_C11Q F nr C₂ → SurgeryActionBarrier_C11Q F δ α nr Λ →
      BoundedReducedLengthNearSeed_C11Q F δ α nr C₄)
    (hK5 : SeedPatchTransport_C11Q.{u} → (∀ n, AdmissibleLCalculus_C11Q (F.tower.history n)) →
      BoundedReducedLengthNearSeed_C11Q F δ α nr C₄ → SeedReducedVolumeLower_C11Q F δ α nr v)
    (hK6 : ∀ θ : ℝ, 0 < θ → ControlledBallVolumeFromReducedVolume_C11Q.{u} θ) :
    LocalKappaWideSupply_C11Q F δ α nr :=
  localKappaWide_of_reducedVolume_C11Q (hK5 hK0 hK1 (hK4 (hK2 hK1) hK3)) hK6

end DifferentialGeometry.RicciFlow.LongTime
