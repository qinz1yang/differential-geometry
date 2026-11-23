module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Convergence.Support
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.Map
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Smallness
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

def HasStageRootChartEquation
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (C0 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (Phi3 : Nat → Nat → Nat → E → E)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
    let Lphi := L.subseq hphi
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := chart (Lphi.φ l)
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    chiK.hom z ∈ Lphi.hatSourceBall inp.decay P r k →
      chiL.inv
          (stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart)) =
          Phi3 l k l z ∧
        Phi3 l k l z ∈ Metric.ball 0 chiL.radius ∧
        stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart) =
          chiL.hom (Phi3 l k l z) ∧
        stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart) ∈
          chiL.hom.target

def HasStageJetTail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (C0 : LiveSlot L inp.pack r → Set E)
    (R : Real) (p : Nat) (eps : Real)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
    ∀ alpha : LiveSlot L inp.pack r, ∀ z ∈ C0 alpha,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := chart (Lphi.φ l)
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      let Fkl := fun w =>
        chiL.inv
          (stageComparisonMap inp P Lphi r hr k l
            (chiK.hom w) (chart := chart))
      z ∈ interior (C0 alpha) →
      chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k →
        stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart) ∈ chiL.restrictBall.target ∧
          ContDiffAt Real ∞ Fkl z ∧
          ∀ j ≤ p, mapDerivNorm j Fkl id z ≤ eps

def HasStageBaseTail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  let Lphi := L.subseq hphi
  ∀ᶠ k in Filter.atTop, ∀ l,
    stageComparisonMap inp P Lphi r hr k l (chart := chart)
        (X.obj (Lphi.φ k)).basepoint =
      (X.obj (Lphi.φ l)).basepoint

def HasStageMetricOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real}
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (V C1 : LiveSlot L inp.pack r → Set E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real)) : Prop :=
  ∀ alpha,
    let Lphi := L.subseq hphi
    C1 alpha ⊆ V alpha ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) (V alpha) ∧
    MapCInfConvergenceOnCompacts (V alpha)
      (fun n => chart.metric (Lphi.φ n)
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat)))
      (gInf alpha) ∧
    ∀ z ∈ V alpha, ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
        gInf alpha z v v ≤ 2 * ‖v‖ ^ 2

def HasStageJetConvergenceOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (V U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real)) : Prop :=
  HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi chart U C0 C1
      aInf Jinf Jbarinf ∧
  HasStageMetricOn inp P L phi hphi chart V C1 gInf ∧
  (∀ R, R < r → ∀ p eps, 0 < eps →
    HasStageJetTail inp P L hr phi hphi C0 R p eps
      (chart := chart)) ∧
  HasStageBaseTail inp P L hr phi hphi (chart := chart)

def HasStageJetConvergence
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real)) : Prop :=
  HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf ∧
  (∀ alpha,
    let Lphi := L.subseq hphi
    let Ralpha := L.rInf (alpha.1 : Nat) + 1
    let Ualpha := Metric.ball (0 : E)
      (inp.normalRadius.phaseRadius Ralpha)
    C1 alpha ⊆ Ualpha ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
    MapCInfConvergenceOnCompacts Ualpha
      (fun n => normalCoordMetric (I := I)
        (X.obj (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat)))
      (gInf alpha) ∧
    ∀ z ∈ Ualpha, ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
        gInf alpha z v v ≤ 2 * ‖v‖ ^ 2) ∧
  (∀ R, R < r → ∀ p eps, 0 < eps →
    HasStageJetTail inp P L hr phi hphi C0 R p eps) ∧
  HasStageBaseTail inp P L hr phi hphi

end CheegerGromovCompactness
end DifferentialGeometry
