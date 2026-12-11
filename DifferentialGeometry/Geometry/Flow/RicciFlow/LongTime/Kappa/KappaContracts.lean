module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappa
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalWeightedMinimumPort
public import DifferentialGeometry.Analysis.Integration.Measure.MonotoneVolumeBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def ScalarFloor (R : RetainedCoreHistory.{u}) (Bf : ℝ) : Prop :=
  ∀ j : Fin (R.eventCount + 1), ∀ s ∈ R.toHistory.stageDomain j,
    ∀ y : (R.stage j).Carrier, -Bf ≤ metricScalarAt (R.toHistory.stageMetric j s) y

def clockSlice (R : RetainedCoreHistory.{u}) (t : Icc (0 : ℝ) R.toHistory.horizon)
    (v : ℝ) : Icc (0 : ℝ) R.toHistory.horizon :=
  projIcc 0 R.horizon R.horizon_nonneg ((t : ℝ) - v ^ 2)

def redVolTau (R : RetainedCoreHistory.{u}) (t : Icc (0 : ℝ) R.toHistory.horizon)
    (x : (R.toHistory.stageAt t).Carrier) (τ : ℝ) : ℝ≥0∞ :=
  R.reducedVolume (R.toHistory.activeStage t) x t (Real.sqrt τ)

def sliceCost (R : RetainedCoreHistory.{u}) (Bf : ℝ)
    (t s : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier)
    (q : (R.toHistory.stageAt s).Carrier) : WithTop ℝ :=
  if hle : R.toHistory.activeStage s ≤ R.toHistory.activeStage t then
    R.toHistory.regularizedCost (R.toHistory.activeStage s) (R.toHistory.activeStage t) hle t Bf
      0 (Real.sqrt ((t : ℝ) - s)) x q
  else ⊤

def IsRegularMinimizerEnd (R : RetainedCoreHistory.{u}) (Bf : ℝ)
    (t s : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier)
    (q : (R.toHistory.stageAt s).Carrier) : Prop :=
  ∃ hle : R.toHistory.activeStage s ≤ R.toHistory.activeStage t,
    q ∈ R.toHistory.regularMinimizerEndpoints (R.toHistory.activeStage s)
      (R.toHistory.activeStage t) hle t Bf (Real.sqrt ((t : ℝ) - s)) x

def IsLowActionRegularMinimizerEnd (R : RetainedCoreHistory.{u}) (Bf : ℝ)
    (t s : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier) (C : ℝ)
    (q : (R.toHistory.stageAt s).Carrier) : Prop :=
  IsRegularMinimizerEnd R Bf t s x q ∧
    sliceCost R Bf t s x q ≤ ((2 * C * Real.sqrt ((t : ℝ) - s) : ℝ) : WithTop ℝ)

def cutoffValue (R : RetainedCoreHistory.{u}) (Bf r A : ℝ)
    {t b : Icc (0 : ℝ) R.toHistory.horizon} (hbt : b ≤ t) {p : (R.toHistory.stageAt t).Carrier}
    (seedTrace : BackwardPointTrace R.toHistory (R.toHistory.activeStage b)
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono hbt) p)
    (x : (R.toHistory.stageAt t).Carrier) (v : ℝ)
    (q : (R.toHistory.stageAt (clockSlice R t v)).Carrier) : WithTop ℝ :=
  if h : b ≤ clockSlice R t v ∧ clockSlice R t v ≤ t then
    R.toHistory.physicalWeightedCost (R.toHistory.activeStage (clockSlice R t v))
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono h.2) t Bf r A v x
      (seedTrace.point (R.toHistory.activeStage (clockSlice R t v))
        (R.toHistory.activeStage_mono h.1) (R.toHistory.activeStage_mono h.2)) q
  else ⊤

def cutoffMin (R : RetainedCoreHistory.{u}) (Bf r A : ℝ)
    {t b : Icc (0 : ℝ) R.toHistory.horizon} (hbt : b ≤ t) {p : (R.toHistory.stageAt t).Carrier}
    (seedTrace : BackwardPointTrace R.toHistory (R.toHistory.activeStage b)
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono hbt) p)
    (x : (R.toHistory.stageAt t).Carrier) (v : ℝ) : WithTop ℝ :=
  sInf (Set.range (cutoffValue R Bf r A hbt seedTrace x v))

def cutoffMinNormalized (R : RetainedCoreHistory.{u}) (Bf r A C : ℝ)
    {t b : Icc (0 : ℝ) R.toHistory.horizon} (hbt : b ≤ t) {p : (R.toHistory.stageAt t).Carrier}
    (seedTrace : BackwardPointTrace R.toHistory (R.toHistory.activeStage b)
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono hbt) p)
    (x : (R.toHistory.stageAt t).Carrier) (v : ℝ) : ℝ :=
  WithTop.untopD (0 : ℝ) (cutoffMin R Bf r A hbt seedTrace x v) / (2 * r * v) *
    Real.exp (-(C * v ^ 2 / r ^ 2 + 32 * v / r))

def IsSeedPatch (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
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
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage s) s)
        (seedTrace.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst))
        ϱ) ∧
  (∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s)
      (seedTrace.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst))
      (3 * r / 40),
    ∃ B : BackwardPointTrace H (H.activeStage b) (H.activeStage s) (H.activeStage_mono hbs) y,
      B.isRmControlled (hat := hbs) r)

def SeedPatchTransport : Prop :=
  ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r w : ℝ),
    2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ (s : Icc (0 : ℝ) H.horizon) (hbs : b ≤ s) (hst : s ≤ t),
      (s : ℝ) = (t : ℝ) - 3 * r ^ 2 / 4 →
      IsSeedPatch H t p r w b hbt seedTrace s hbs hst

def AdmissibleLCalculus (R : RetainedCoreHistory.{u}) : Prop :=
  (∀ Bf : ℝ, ScalarFloor R Bf →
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
  (∀ Bf : ℝ, ScalarFloor R Bf →
    ∀ (t : Icc (0 : ℝ) R.toHistory.horizon) (x : (R.toHistory.stageAt t).Carrier)
      (first : Fin (R.eventCount + 1)) (hle : first ≤ R.toHistory.activeStage t) (v : ℝ),
      0 < v → (t : ℝ) - v ^ 2 ∈ Ioo (R.toHistory.time first) (R.toHistory.stageEndTime first) →
      ∀ q ∈ R.toHistory.regularMinimizerEndpoints first (R.toHistory.activeStage t) hle t Bf v x,
      let g := R.toHistory.stageMetric first ((t : ℝ) - v ^ 2)
      ∃ L : ℝ, R.toHistory.regularizedCost first (R.toHistory.activeStage t) hle t Bf 0 v x q =
          (L : WithTop ℝ) ∧
      ∃ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q, ∀ ε : ℝ, 0 < ε →
      ∃ (U : Set ((R.stage first).Carrier × ℝ)) (F : (R.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧ ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
        F (q, v) = L ∧
        (∀ z ∈ U, R.toHistory.regularizedCost first (R.toHistory.activeStage t) hle t Bf 0 z.2 x
          z.1 ≤ (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * metricScalarAt g q - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * metricScalarAt g q - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + ε)

def LocalizedLCutoffInequality {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (nr : ℝ → ℝ) (C₂ : ℝ → ℝ) : Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor R Bf →
      (∀ v ∈ Ioc 0 (r / Real.sqrt 2), cutoffMin R Bf r A hbt seedTrace x v < ⊤) ∧
      ContinuousOn (cutoffMinNormalized R Bf r A (C₂ A) hbt seedTrace x)
        (Ioc 0 (r / Real.sqrt 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ v₀ ∈ Ioo 0 (r / Real.sqrt 2),
        cutoffMinNormalized R Bf r A (C₂ A) hbt seedTrace x v₀ ≤ 1 + ε) ∧
      ∀ v ∈ Ioo 0 (r / Real.sqrt 2),
        (∃ q, cutoffValue R Bf r A hbt seedTrace x v q =
            cutoffMin R Bf r A hbt seedTrace x v ∧
          IsRegularMinimizerEnd R Bf t (clockSlice R t v) x q) →
        ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ → ℝ, ∃ d : ℝ,
          ψ v = cutoffMinNormalized R Bf r A (C₂ A) hbt seedTrace x v ∧
          cutoffMinNormalized R Bf r A (C₂ A) hbt seedTrace x ≤ᶠ[𝓝[>] v] ψ ∧
          HasDerivWithinAt ψ d (Ioi v) v ∧ d ≤ ε

def SurgeryActionBarrier {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) (Λ : ℝ → ℝ) :
    Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor R Bf →
    ∀ v ∈ Ioc 0 (r / Real.sqrt 2),
      (∀ q : (H.stageAt (clockSlice R t v)).Carrier,
        sliceCost R Bf t (clockSlice R t v) x q ≤ (((Λ A - 1) * r : ℝ) : WithTop ℝ) →
        IsRegularMinimizerEnd R Bf t (clockSlice R t v) x q) ∧
      (cutoffMin R Bf r A hbt seedTrace x v < ((Λ A * (2 * r * v) : ℝ) : WithTop ℝ) →
        ∃ q, cutoffValue R Bf r A hbt seedTrace x v q =
          cutoffMin R Bf r A hbt seedTrace x v)

def BoundedReducedLengthNearSeed {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) (C₄ : ℝ → ℝ) :
    Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor R Bf →
    ∀ (s₁ : Icc (0 : ℝ) H.horizon) (hbs₁ : b ≤ s₁) (hs₁t : s₁ ≤ t),
      (s₁ : ℝ) = (t : ℝ) - r ^ 2 / 2 →
      ∃ q ∈ riemannianBallOf (H.stageMetric (H.activeStage s₁) s₁)
          (seedTrace.point (H.activeStage s₁) (H.activeStage_mono hbs₁)
            (H.activeStage_mono hs₁t)) (r / 10),
        IsLowActionRegularMinimizerEnd R Bf t s₁ x (C₄ A) q

def SeedPatchLowAction {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ)
    (C₄ C₅ : ℝ → ℝ) : Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor R Bf →
    ∀ (s₁ : Icc (0 : ℝ) H.horizon) (hbs₁ : b ≤ s₁) (hs₁t : s₁ ≤ t),
      (s₁ : ℝ) = (t : ℝ) - r ^ 2 / 2 →
    ∀ (s : Icc (0 : ℝ) H.horizon) (hbs : b ≤ s) (hst : s ≤ t),
      (s : ℝ) = (t : ℝ) - 3 * r ^ 2 / 4 →
      IsSeedPatch H t p r A⁻¹ b hbt seedTrace s hbs hst →
      (∃ q₁ ∈ riemannianBallOf (H.stageMetric (H.activeStage s₁) s₁)
          (seedTrace.point (H.activeStage s₁) (H.activeStage_mono hbs₁)
            (H.activeStage_mono hs₁t)) (r / 10),
        IsLowActionRegularMinimizerEnd R Bf t s₁ x (C₄ A) q₁) →
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono hbs) (H.activeStage_mono hst))
          (r / 20),
        IsLowActionRegularMinimizerEnd R Bf t s x (C₅ A) q

def SeedReducedVolumeLower {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) (v : ℝ → ℝ) :
    Prop :=
  ∀ A, 0 < A → 0 < v A ∧ ∀ n, let H := (F.tower.history n).toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
      ENNReal.ofReal (v A) ≤ redVolTau (F.tower.history n) t x (3 / 4 * r ^ 2)

def ControlledBallVolumeFromReducedVolume (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
    ∀ (R : RetainedCoreHistory.{u}) (t : Icc (0 : ℝ) R.toHistory.horizon)
      (x : (R.toHistory.stageAt t).Carrier) (ϱ r : ℝ), 0 < ϱ → ϱ ≤ r →
      R.toHistory.isParabolicallyRmControlledBall t x ϱ →
      redVolTau R t x (σ * ϱ ^ 2) ≤
          ENNReal.ofReal (C / ϱ ^ 3) *
            DifferentialGeometry.Geometry.Measure.ballVolume (R.toHistory.stageMetric (R.toHistory.activeStage t) t) x ϱ +
          ENNReal.ofReal η ∧
        σ * ϱ ^ 2 ≤ θ * r ^ 2

def LocalKappaWideAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ)
    (A L κ : ℝ) : Prop :=
  ∀ n, let H := (F.tower.history n).toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) →
    (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ρ' : ℝ, nr t / 100 ≤ ρ' → ρ' ≤ L * r → H.isParabolicallyRmControlledBall t x ρ' →
      ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x ρ'

def LocalKappaWideSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) : Prop :=
  ∀ A L, 0 < A → 0 < L → ∃ κ, 0 < κ ∧ LocalKappaWideAt F δ α nr A L κ

theorem LocalKappaWideSupply.toLocalKappaSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (h : LocalKappaWideSupply F δ α nr) : LocalKappaSupply F δ α nr := by
  intro A hA
  obtain ⟨κ, hκ, hW⟩ := h A 1 hA one_pos
  refine ⟨κ, hκ, ?_⟩
  intro n H t p r hr hacc hsmall hvol x hx ρ' hlow hup hball
  exact hW n t p r hr hacc hsmall hvol x hx ρ' hlow (by rwa [one_mul]) hball

theorem localKappaWide_of_reducedVolume {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr v : ℝ → ℝ}
    (hK5 : SeedReducedVolumeLower F δ α nr v)
    (hK6 : ∀ θ : ℝ, 0 < θ → ControlledBallVolumeFromReducedVolume.{u} θ) :
    LocalKappaWideSupply F δ α nr := by
  intro A L hA hL
  obtain ⟨hvA, h5⟩ := hK5 A hA
  obtain ⟨σ, C, hσ, hC, h6⟩ := hK6 (3 / (4 * L ^ 2)) (by positivity) (v A / 2) (half_pos hvA)
  refine ⟨v A / 2 / C, div_pos (half_pos hvA) hC, ?_⟩
  intro n H t p r hr hacc hsmall hvol x hx ρ' hlow hup hball
  have hρ : 0 < ρ' := hball.1
  obtain ⟨hupper, hdepth⟩ := h6 (F.tower.history n) t x ρ' (L * r) hρ hup hball
  have hθ : 3 / (4 * L ^ 2) * (L * r) ^ 2 = 3 / 4 * r ^ 2 := by
    field_simp
  rw [hθ] at hdepth
  have hlowV := h5 n t p r hr hacc hsmall hvol x hx ρ' hlow hball
  have hτpos : 0 < σ * ρ' ^ 2 := by positivity
  have hτstar : 3 / 4 * r ^ 2 ≤ (t : ℝ) := by
    have h2r : 2 * r ^ 2 ≤ (t : ℝ) := le_of_lt hr
    nlinarith [sq_nonneg r]
  have hanti : ∀ ⦃s t' : ℝ⦄, σ * ρ' ^ 2 ≤ s → s ≤ t' → t' ≤ 3 / 4 * r ^ 2 →
      redVolTau (F.tower.history n) t x t' ≤
        redVolTau (F.tower.history n) t x s := by
    intro s t' hs hst ht'
    have hs0 : 0 < s := lt_of_lt_of_le hτpos hs
    have ht0 : 0 < t' := lt_of_lt_of_le hs0 hst
    unfold redVolTau
    exact Surgery.ReducedVolume.historyReducedVolumeMonotone_holds (F.tower.history n) _ x t
      (Real.sqrt s) (Real.sqrt t')
      ((F.tower.history n).toHistory.activeStage_mem t)
      (Real.sqrt_pos.2 hs0) (Real.sqrt_le_sqrt hst)
      (by
        rw [Real.sq_sqrt ht0.le]
        exact ht'.trans hτstar)
  have hmain := DifferentialGeometry.Analysis.ENNReal.ofReal_le_of_antitone_le_upper_bound
    (V := fun τ => redVolTau (F.tower.history n) t x τ)
    (μ := DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x ρ')
    (τ := σ * ρ' ^ 2) (τstar := 3 / 4 * r ^ 2)
    (v := v A) (C := C) (ρ := ρ') (η := v A / 2)
    hdepth hanti (by simpa using hlowV) hupper (half_pos hvA).le (by linarith) hC hρ
  have hhalf : v A - v A / 2 = v A / 2 := by ring
  simpa [hhalf] using hmain

theorem localKappa_of_reducedVolumeChain_of_controlledBallVolume {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C₂ Λ C₄ v : ℝ → ℝ}
    (hK0 : SeedPatchTransport.{u})
    (hK1 : ∀ n, AdmissibleLCalculus (F.tower.history n))
    (hK2 : (∀ n, AdmissibleLCalculus (F.tower.history n)) →
      LocalizedLCutoffInequality F nr C₂)
    (hK3 : SurgeryActionBarrier F δ α nr Λ)
    (hK4 : LocalizedLCutoffInequality F nr C₂ → SurgeryActionBarrier F δ α nr Λ →
      BoundedReducedLengthNearSeed F δ α nr C₄)
    (hK5 : SeedPatchTransport.{u} → (∀ n, AdmissibleLCalculus (F.tower.history n)) →
      BoundedReducedLengthNearSeed F δ α nr C₄ → SeedReducedVolumeLower F δ α nr v)
    (hK6 : ∀ θ : ℝ, 0 < θ → ControlledBallVolumeFromReducedVolume.{u} θ) :
    LocalKappaWideSupply F δ α nr :=
  localKappaWide_of_reducedVolume (hK5 hK0 hK1 (hK4 (hK2 hK1) hK3)) hK6

end DifferentialGeometry.RicciFlow.LongTime
