module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalCapChart
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Neck.NeckBoundaryChord
public import DifferentialGeometry.Topology.MetricSpace.TruncatedDistanceLevel
public import DifferentialGeometry.Geometry.Neck.NeckAnnulusControlPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapWitnessReparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
public import DifferentialGeometry.Topology.MetricSpace.BallPasting
public import DifferentialGeometry.Geometry.Neck.CapAnnulusCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowEllipticity

import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions
import all DifferentialGeometry.Geometry.Comparison.Soul.NormalBundle

open DifferentialGeometry.Topology.Manifold.LocalDiffeomorph

@[expose] public section

section

noncomputable section

open Bundle Manifold Set Function
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

def capBoundaryCoordinate (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := DifferentialGeometry.Geometry.Neck.standardCapL • y.val

theorem capBoundaryCoordinate_injective : Injective capBoundaryCoordinate := by
  intro y z h
  apply Subtype.ext
  have hc := congrArg (fun x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => DifferentialGeometry.Geometry.Neck.standardCapL⁻¹ • x) h
  simpa only [capBoundaryCoordinate, smul_smul,
    inv_mul_cancel₀ DifferentialGeometry.Geometry.Neck.standardCapL_pos.ne', one_smul]
    using hc

def capBoundaryCorePoint (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : Neck.StaticCap.standardCapClosedCore :=
  ⟨capBoundaryCoordinate y, by
    change dist (DifferentialGeometry.Geometry.Neck.standardCapL • y.val) 0 ≤ DifferentialGeometry.Geometry.Neck.standardCapL
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos DifferentialGeometry.Geometry.Neck.standardCapL_pos,
      norm_eq_of_mem_sphere y, mul_one]⟩

namespace MetricCutCapEvent.PresentedStaticCap

universe u
variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : Neck.StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
  (S : E.PresentedStaticCap fixed D m η b)

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.boundaryOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : E.old :=
  ⟨(S.retainedPoint ⟨(y, 0), le_rfl, inv_pos.mpr S.neck.delta_pos⟩).val,
    hOld.symm ▸ (S.retainedPoint
      ⟨(y, 0), le_rfl, inv_pos.mpr S.neck.delta_pos⟩).property⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.oldTerminal_boundaryOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    E.oldTerminal (S.boundaryOldPoint hOld y) = S.neck.boundaryPoint y := by
  apply Subtype.ext
  rw [E.oldTerminal_eq]
  exact S.retained_point_eq ⟨(y, 0), le_rfl, inv_pos.mpr S.neck.delta_pos⟩ (by
    have hp := inv_pos.mpr S.neck.delta_pos
    constructor <;> linarith)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.oldOutput_boundaryOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    E.oldOutput (S.boundaryOldPoint hOld y) =
      S.inclusion (S.witness.capChart (capBoundaryCorePoint y)) := by
  have hret := S.retained_eq ⟨(y, 0), le_rfl, inv_pos.mpr S.neck.delta_pos⟩
  have hactual := E.oldOutput_eq (S.boundaryOldPoint hOld y)
  have heq : E.oldOutput (S.boundaryOldPoint hOld y) =
      S.inclusion (S.witness.retained ⟨(y, 0), le_rfl, inv_pos.mpr S.neck.delta_pos⟩) :=
    Sum.inl.inj (hactual.symm.trans hret)
  rw [heq]
  exact congrArg S.inclusion
    (S.witness.capChart_boundary y (capBoundaryCorePoint y).property).symm

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.exists_boundary_curve (hOld : E.old = E.transition.trace.retainedCore)
    (y z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    ∃ σ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ σ ∧ σ 0 = y ∧ σ 1 = z ∧
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun t => E.oldTerminal (S.boundaryOldPoint hOld (σ t))) ∧
      metricPathELength E.terminal.metric
        (fun t => E.oldTerminal (S.boundaryOldPoint hOld (σ t))) 0 1 ≤
        ENNReal.ofReal (Real.pi / Real.sqrt S.neck.scale * ‖(y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) - z‖) := by
  obtain ⟨σ, hσ, h0, h1, hγ, hlength⟩ := S.neck.exists_boundary_curve y z
  refine ⟨σ, hσ, h0, h1, ?_, ?_⟩
  · simpa only [S.oldTerminal_boundaryOldPoint hOld, Function.comp_def] using hγ
  · simpa only [S.oldTerminal_boundaryOldPoint hOld, Function.comp_def] using hlength

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.boundaryExtensionConstant : ℝ≥0 :=
  ⟨Real.pi / (DifferentialGeometry.Geometry.Neck.standardCapL * Real.sqrt S.neck.scale),
    le_of_lt (div_pos Real.pi_pos (mul_pos DifferentialGeometry.Geometry.Neck.standardCapL_pos
      (Real.sqrt_pos.mpr S.neck.scale_pos)))⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.exists_boundary_distance_extension
    (p : E.incoming.terminalRegularOpen) (N : ℝ≥0) :
    ∃ f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ, LipschitzWith S.boundaryExtensionConstant f ∧
      ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, f (capBoundaryCoordinate y) =
        (min (riemannianEDistOf E.terminal.metric (S.neck.boundaryPoint y) p)
          (N : ℝ≥0∞)).toReal := by
  let data : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → ℝ := fun y =>
    (min (riemannianEDistOf E.terminal.metric (S.neck.boundaryPoint y) p)
      (N : ℝ≥0∞)).toReal
  have hdata (y z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : edist (data y) (data z) ≤
      riemannianEDistOf E.terminal.metric (S.neck.boundaryPoint y) (S.neck.boundaryPoint z) := by
    let : RiemannianBundle (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : E.incoming.terminalRegularOpen → Type _) :=
      ⟨E.terminal.metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
        (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : E.incoming.terminalRegularOpen → Type _) :=
      ⟨E.terminal.metric.inner, E.terminal.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    let terminalMetricSpace : PseudoEMetricSpace E.incoming.terminalRegularOpen :=
      .ofRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
    have hdist (x z : E.incoming.terminalRegularOpen) :
        @edist E.incoming.terminalRegularOpen terminalMetricSpace.toEDist x z =
          riemannianEDistOf E.terminal.metric x z := rfl
    have h := @EMetric.lipschitzWith_truncated_edist_level
      E.incoming.terminalRegularOpen terminalMetricSpace p N
      (S.neck.boundaryPoint y) (S.neck.boundaryPoint z)
    simpa only [data, ENNReal.coe_one, one_mul, hdist] using h
  let f₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ := Function.extend capBoundaryCoordinate data (fun _ => 0)
  have hf₀ : LipschitzOnWith S.boundaryExtensionConstant f₀ (range capBoundaryCoordinate) := by
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
    change edist (f₀ (capBoundaryCoordinate y)) (f₀ (capBoundaryCoordinate z)) ≤ _
    dsimp only [f₀]
    rw [capBoundaryCoordinate_injective.extend_apply data (fun _ => 0) y,
      capBoundaryCoordinate_injective.extend_apply data (fun _ => 0) z]
    apply ((hdata y z).trans (S.neck.edist_boundaryPoint_le_chord y z)).trans_eq
    rw [edist_dist, dist_eq_norm, capBoundaryCoordinate, capBoundaryCoordinate,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos DifferentialGeometry.Geometry.Neck.standardCapL_pos]
    have hreal : Real.pi / Real.sqrt S.neck.scale * ‖(y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) - z‖ =
        (S.boundaryExtensionConstant : ℝ) * (DifferentialGeometry.Geometry.Neck.standardCapL * ‖(y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) - z‖) := by
      change _ = (Real.pi / (DifferentialGeometry.Geometry.Neck.standardCapL * Real.sqrt S.neck.scale)) *
        (DifferentialGeometry.Geometry.Neck.standardCapL * ‖(y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) - z‖)
      rw [mul_comm DifferentialGeometry.Geometry.Neck.standardCapL (Real.sqrt S.neck.scale), ← div_div,
        ← mul_assoc, div_mul_cancel₀ _ DifferentialGeometry.Geometry.Neck.standardCapL_pos.ne']
    exact (congrArg ENNReal.ofReal hreal).trans
      ((ENNReal.ofReal_mul S.boundaryExtensionConstant.coe_nonneg).trans
        (by rw [ENNReal.ofReal_coe_nnreal]))
  obtain ⟨f, hf, heq⟩ := hf₀.extend_real
  refine ⟨f, hf, ?_⟩
  intro y
  exact (heq (mem_range_self y)).symm.trans
    (capBoundaryCoordinate_injective.extend_apply data (fun _ => 0) y)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.exists_cap_distance_extension
    (hOld : E.old = E.transition.trace.retainedCore)
    (p : E.incoming.terminalRegularOpen) (N : ℝ≥0) :
    ∃ (f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ) (F : Q.Carrier → ℝ),
      LipschitzWith S.boundaryExtensionConstant f ∧
      (∀ x : Neck.StaticCap.standardCapClosedCore, F (S.inclusion (S.witness.capChart x)) = f x.val) ∧
      ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, F (E.oldOutput (S.boundaryOldPoint hOld y)) =
        (min (riemannianEDistOf E.terminal.metric
          (E.oldTerminal (S.boundaryOldPoint hOld y)) p) (N : ℝ≥0∞)).toReal := by
  obtain ⟨f, hf, hboundary⟩ := S.exists_boundary_distance_extension p N
  let j : Neck.StaticCap.standardCapClosedCore → Q.Carrier := fun x => S.inclusion (S.witness.capChart x)
  let : ChartedSpace (EuclideanHalfSpace 3) Neck.StaticCap.standardCapClosedCore := S.witness.modelCoreCharts
  let : IsManifold (𝓡∂ 3) ∞ Neck.StaticCap.standardCapClosedCore := S.witness.modelCoreSmooth
  have hj : Injective j := S.inclusion_smooth.isEmbedding.injective.comp
    S.witness.capChart_smooth.isEmbedding.injective
  let F : Q.Carrier → ℝ := Function.extend j (fun x => f x.val) (fun _ => 0)
  have hF (x : Neck.StaticCap.standardCapClosedCore) : F (j x) = f x.val :=
    hj.extend_apply (fun x => f x.val) (fun _ => 0) x
  refine ⟨f, F, hf, hF, ?_⟩
  intro y
  rw [S.oldOutput_boundaryOldPoint hOld, S.oldTerminal_boundaryOldPoint hOld]
  exact (hF (capBoundaryCorePoint y)).trans (hboundary y)

end MetricCutCapEvent.PresentedStaticCap

namespace GeometricCutoffRecord

universe u

theorem exists_cap_boundary_distance_extension
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
    (R : GeometricCutoffRecord H i parameters) (b : (H.event i).RetainedBoundaryIndex)
    (p : (H.event i).incoming.terminalRegularOpen) (N : ℝ≥0) :
    let S := R.static b
    ∃ (f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ) (F : (H.stage i.succ).Carrier → ℝ),
      LipschitzWith S.boundaryExtensionConstant f ∧
      (∀ x : Neck.StaticCap.standardCapClosedCore, F (S.inclusion (S.witness.capChart x)) = f x.val) ∧
      ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, F ((H.event i).oldOutput (S.boundaryOldPoint R.old_eq_retained y)) =
        (min (riemannianEDistOf (H.event i).terminal.metric
          ((H.event i).oldTerminal (S.boundaryOldPoint R.old_eq_retained y)) p)
          (N : ℝ≥0∞)).toReal :=
  (R.static b).exists_cap_distance_extension R.old_eq_retained p N

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold Function
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace NormalizedNeck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}
  (N : Neck.StaticCap.NormalizedNeck g δ k)

def _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.truncatedAnnulusDistance (p : M) (R : ℝ≥0) (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : ℝ :=
  (min (riemannianEDistOf g (N.annulusPoint x) p) (R : ℝ≥0∞)).toReal

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.truncatedAnnulusDistance_lipschitzOn (p : M) (R : ℝ≥0)
    {x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hx₀ : ‖x₀‖ = DifferentialGeometry.Geometry.Neck.standardCapL) :
    LipschitzOnWith N.annulusDerivativeConstant (N.truncatedAnnulusDistance p R)
      (Metric.ball x₀ Neck.capSeamWidth) := by
  intro x hx y hy
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M
  let : RiemannianBundle (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M
  have h := EMetric.lipschitzWith_truncated_edist_level p R (N.annulusPoint x) (N.annulusPoint y)
  apply (show edist (N.truncatedAnnulusDistance p R x)
    (N.truncatedAnnulusDistance p R y) ≤
      riemannianEDistOf g (N.annulusPoint x) (N.annulusPoint y) by
        simp only [ENNReal.coe_one, one_mul] at h
        exact h).trans
  exact N.annulusPoint_edist_le hx₀ hx hy

end NormalizedNeck

namespace MetricCutCapEvent.PresentedStaticCap

universe u
variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : Neck.StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
  (S : E.PresentedStaticCap fixed D m η b)

private local instance _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.terminalSigmaCompact : SigmaCompactSpace E.incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      E.incoming.terminalRegularOpen.isOpen)

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (x : Neck.StaticCap.neckRetainedCollar S.delta) : E.old :=
  ⟨(S.retainedPoint x).val, hOld.symm ▸ (S.retainedPoint x).property⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.oldTerminal_collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (x : Neck.StaticCap.neckRetainedCollar S.delta) (hx : x.val ∈ Neck.StaticCap.neckBuffer S.delta) :
    E.oldTerminal (S.collarOldPoint hOld x) = S.neck.chart ⟨x.val, hx⟩ := by
  apply Subtype.ext
  rw [E.oldTerminal_eq]
  exact S.retained_point_eq x hx

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.oldOutput_collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (x : Neck.StaticCap.neckRetainedCollar S.delta) :
    E.oldOutput (S.collarOldPoint hOld x) = S.inclusion (S.witness.retained x) :=
  Sum.inl.inj ((E.oldOutput_eq (S.collarOldPoint hOld x)).symm.trans (S.retained_eq x))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.window_collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (hcoord : S.witness.HasRadialCoordinates) (x : Neck.StaticCap.neckRetainedCollar S.delta)
    (hx : (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow D) :
    S.inclusion (S.witness.window
      ⟨(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩) =
        E.oldOutput (S.collarOldPoint hOld x) := by
  rw [hcoord.2 x hx, S.oldOutput_collarOldPoint hOld x]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.exists_local_scalar_glue (p : E.incoming.terminalRegularOpen) (R : ℝ≥0) :
    ∃ (f φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ),
      LipschitzWith S.boundaryExtensionConstant f ∧
      (∀ x ∈ Neck.StaticCap.standardCapClosedCore, φ x = f x) ∧
      (∀ x, DifferentialGeometry.Geometry.Neck.standardCapL ≤ ‖x‖ → φ x = S.neck.truncatedAnnulusDistance p R x) ∧
      ∀ x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, ‖x₀‖ = DifferentialGeometry.Geometry.Neck.standardCapL →
        LipschitzOnWith (S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant)
          φ (Metric.ball x₀ Neck.capSeamWidth) := by
  classical
  obtain ⟨f, hf, hboundary⟩ := S.exists_boundary_distance_extension p R
  let exterior := S.neck.truncatedAnnulusDistance p R
  have hseam : EqOn f exterior (Metric.sphere (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Geometry.Neck.standardCapL) := by
    intro x hx
    have hnorm : ‖x‖ = DifferentialGeometry.Geometry.Neck.standardCapL := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    have hL : 0 < DifferentialGeometry.Geometry.Neck.standardCapL := by
      rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd]
      exact Neck.transitionEnd_pos
    let y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 := (Neck.capRadialCoordinates x).1
    have hcoord : capBoundaryCoordinate y = x := by
      change DifferentialGeometry.Geometry.Neck.standardCapL • (DifferentialGeometry.Topology.Manifold.sphereDirection
        (Classical.choice (inferInstance : Nonempty (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = x
      rw [← hnorm]
      exact DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection _
        (norm_pos_iff.mp (hnorm.symm ▸ hL))
    rw [← hcoord, hboundary]
    dsimp only [exterior, Neck.StaticCap.NormalizedNeck.truncatedAnnulusDistance, capBoundaryCoordinate]
    rw [S.neck.annulusPoint_boundary]
  let φ := (Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Geometry.Neck.standardCapL).piecewise f exterior
  refine ⟨f, φ, hf, ?_, ?_, ?_⟩
  · intro x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  · intro x hx
    by_cases hmem : x ∈ Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Geometry.Neck.standardCapL
    · have heq : ‖x‖ = DifferentialGeometry.Geometry.Neck.standardCapL := le_antisymm
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hmem) hx
      exact (Set.piecewise_eq_of_mem _ _ _ hmem).trans
        (hseam (by simpa only [Metric.mem_sphere, dist_zero_right] using heq))
    · exact Set.piecewise_eq_of_notMem _ _ _ hmem
  · intro x₀ hx₀
    apply DifferentialGeometry.Topology.MetricSpace.lipschitzOnWith_piecewise_closedBall_of_eqOn_sphere
      (convex_ball x₀ Neck.capSeamWidth)
    · exact hf.lipschitzOnWith
    · exact (S.neck.truncatedAnnulusDistance_lipschitzOn p R hx₀).mono inter_subset_left
    · exact hseam.mono inter_subset_right

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.exists_local_scalar_glue_on_cap
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcoord : S.witness.HasRadialCoordinates)
    (p : E.incoming.terminalRegularOpen) (R : ℝ≥0) :
    ∃ (f φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ),
      LipschitzWith S.boundaryExtensionConstant f ∧
      (∀ (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : x ∈ Neck.StaticCap.standardCapWindow D) (hc : x ∈ Neck.StaticCap.standardCapClosedCore),
        S.inclusion (S.witness.window ⟨x, hx⟩) =
          S.inclusion (S.witness.capChart ⟨x, hc⟩) ∧ φ x = f x) ∧
      (∀ (x : Neck.StaticCap.neckRetainedCollar S.delta)
        (hx : (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow D),
        (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.capSeamOpen →
        S.inclusion (S.witness.window
          ⟨(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩) =
            E.oldOutput (S.collarOldPoint hOld x) ∧
        φ ((DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
          (min (riemannianEDistOf E.terminal.metric
            (E.oldTerminal (S.collarOldPoint hOld x)) p) (R : ℝ≥0∞)).toReal) ∧
      ∀ x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, ‖x₀‖ = DifferentialGeometry.Geometry.Neck.standardCapL →
        LipschitzOnWith (S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant)
          φ (Metric.ball x₀ Neck.capSeamWidth) := by
  obtain ⟨f, φ, hf, hinside, houtside, hlocal⟩ := S.exists_local_scalar_glue p R
  refine ⟨f, φ, hf, ?_, ?_, hlocal⟩
  · intro x hx hc
    exact ⟨congrArg S.inclusion (hcoord.1 x hx hc), hinside x hc⟩
  · intro x hx hnear
    refine ⟨S.window_collarOldPoint hOld hcoord x hx, ?_⟩
    have hL : 0 < DifferentialGeometry.Geometry.Neck.standardCapL := by
      rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd]
      exact Neck.transitionEnd_pos
    have hr : 0 < DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2 := add_pos_of_pos_of_nonneg hL x.property.1
    have hnorm : ‖(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ =
        DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
    have hbuffer : x.val ∈ Neck.StaticCap.neckBuffer S.delta := by
      have hp := inv_pos.mpr S.neck.delta_pos
      constructor <;> linarith [x.property.1, x.property.2]
    rw [houtside _ (by rw [hnorm]; linarith [x.property.1])]
    dsimp only [Neck.StaticCap.NormalizedNeck.truncatedAnnulusDistance]
    rw [S.neck.annulusPoint_retained x hnear hbuffer,
      S.oldTerminal_collarOldPoint hOld x hbuffer]

end MetricCutCapEvent.PresentedStaticCap
end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

section

set_option autoImplicit false
noncomputable section

open Set Bundle Filter Manifold Function
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem inverse_norm_sq_le {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (g : Q.Metric) (F : PartialDiffeomorph Background.ThreeModel Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q.Carrier
      (∞ : WithTop ℕ∞)) (L : ℝ)
    (hlower : ∀ x ∈ F.source, ∀ v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      ‖v‖ ^ 2 ≤ L ^ 2 * g.inner (F x)
        (mfderiv Background.ThreeModel Background.ThreeModel (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) x v)
        (mfderiv Background.ThreeModel Background.ThreeModel (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) x v))
    (y : Q.Carrier) (hy : y ∈ F.target) (v : TangentSpace Background.ThreeModel y) :
    ‖mfderiv Background.ThreeModel Background.ThreeModel (F.symm : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) y v‖ ^ 2 ≤
      L ^ 2 * g.inner y v v := by
  have hF := F.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) (F.map_target' hy)
  have hInv := F.symm.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hy
  have heq : (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) ∘ (F.symm : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =ᶠ[𝓝 y] id :=
    Filter.Eventually.mono (F.open_target.mem_nhds hy) fun _ hz => F.right_inv' hz
  have hder : mfderiv Background.ThreeModel Background.ThreeModel (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) (F.symm y)
      (mfderiv Background.ThreeModel Background.ThreeModel (F.symm : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) y v) = v := by
    have hcomp := mfderiv_comp_apply y hF hInv v
    have hmaps := heq.mfderiv_eq (I := Background.ThreeModel) (I' := Background.ThreeModel)
    have hid := DFunLike.congr_fun hmaps v
    rw [mfderiv_id] at hid
    exact hcomp.symm.trans hid
  have hb := hlower (F.symm y) (F.map_target' hy)
    (mfderiv Background.ThreeModel Background.ThreeModel (F.symm : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) y v)
  have hright : (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) (F.symm y) = y := F.right_inv' hy
  rw [hder, hright] at hb
  rw [norm_tangentSpace_vectorSpace]
  exact hb

private theorem edistOf_euclidean_eq (x y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    riemannianEDistOf (I := Background.ThreeModel) (DifferentialGeometry.euclideanMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) x y =
      edist x y := by
  exact (IsRiemannianManifold.out (I := Background.ThreeModel) x y).symm

theorem exists_uniform_local_window_inverse_on_closed_core :
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
        {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m ε b),
        S.hasCanonicalWindow → ε ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ D →
        ∀ x₀ : Neck.StaticCap.standardCapWindow D, ‖x₀.val‖ ≤ DifferentialGeometry.Geometry.Neck.standardCapL →
        ∀ r : ℝ, 0 < r → r ≤ Neck.capSeamWidth →
        ∃ (U : TopologicalSpace.Opens Q.Carrier) (χ : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
          S.window x₀ ∈ U ∧
          (∀ y ∈ U, ∃ x : Neck.StaticCap.standardCapWindow D,
            x.val = χ y ∧ S.window x = y ∧
              x.val ∈ Metric.ball x₀.val r) ∧
          (∀ x : Neck.StaticCap.standardCapWindow D, S.window x ∈ U → χ (S.window x) = x.val) ∧
          ∀ y ∈ U, ∀ z ∈ U,
            edist (χ y) (χ z) ≤ ENNReal.ofReal (Λ * Real.sqrt S.neck.scale) *
              riemannianEDistOf E.outputMetric y z := by
  obtain ⟨Λ, hΛ, hmetric⟩ := exists_uniform_presented_window_ellipticity.{u} (DifferentialGeometry.Geometry.Neck.standardCapL + 1 / 2)
  refine ⟨Λ, hΛ, ?_⟩
  intro P Q a s E fixed D ε m b S hcanonical hε hD x₀ hx₀ r hr hrwidth
  classical
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  let V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := Metric.ball x₀.val r
  have hx₀V : x₀.val ∈ V := Metric.mem_ball_self hr
  have hVwindow : V ⊆ (Neck.StaticCap.standardCapWindow D : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
    intro x hx
    have hxnorm : ‖x‖ < DifferentialGeometry.Geometry.Neck.standardCapL + Neck.capSeamWidth := by
      have hd := Metric.mem_ball.mp hx
      have hn := norm_le_norm_add_norm_sub' x x₀.val
      rw [← dist_eq_norm] at hn
      linarith
    change ‖x‖ < D + 1
    have ha := Neck.capSeamWidth_le_one
    linarith
  have hVR : ∀ x ∈ V, ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.standardCapL + 1 / 2 := by
    intro x hx
    have hd := Metric.mem_ball.mp hx
    have hn := norm_le_norm_add_norm_sub' x x₀.val
    rw [← dist_eq_norm] at hn
    have ha := Neck.capSeamWidth_le_one
    linarith
  let F₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier := Function.extend
    (Subtype.val : Neck.StaticCap.standardCapWindow D → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) S.window (fun _ => S.window x₀)
  have hF₀ (x : Neck.StaticCap.standardCapWindow D) : F₀ x.val = S.window x :=
    Subtype.val_injective.extend_apply _ _ x
  have hF₀restrict : (fun x : Neck.StaticCap.standardCapWindow D => F₀ x.val) = S.window := funext hF₀
  have hF₀der (x : Neck.StaticCap.standardCapWindow D) :
      mfderiv Background.ThreeModel Background.ThreeModel F₀ x.val =
        mfderiv Background.ThreeModel Background.ThreeModel S.window x := by
    have h := mfderiv_restrict_open (I := Background.ThreeModel) (J := Background.ThreeModel)
      F₀ (Neck.StaticCap.standardCapWindow D) x
    rw [hF₀restrict] at h
    exact h.symm
  have hF₀smooth : ContMDiffOn Background.ThreeModel Background.ThreeModel ∞ F₀ V := by
    have h := contMDiffOn_extend_from_open (Neck.StaticCap.standardCapWindow D) S.window
      (fun _ => S.window x₀) isOpen_univ S.window_smooth.contMDiff.contMDiffOn
    apply h.mono
    intro x hx
    exact ⟨⟨x, hVwindow hx⟩, mem_univ _, rfl⟩
  have hF₀inv : ∀ x ∈ V, (mfderiv Background.ThreeModel Background.ThreeModel F₀ x).IsInvertible := by
    intro x hx
    rw [hF₀der ⟨x, hVwindow hx⟩]
    have hb := bijective_mfderiv_of_isImmersionAt Background.ThreeModel Background.ThreeModel S.window
      ⟨x, hVwindow hx⟩ (S.window_smooth.isImmersion.isImmersionAt _) rfl
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv Background.ThreeModel Background.ThreeModel S.window ⟨x, hVwindow hx⟩).toLinearMap hb
      ).toContinuousLinearEquiv, by ext; rfl⟩
  have hF₀local := hF₀smooth.isLocalDiffeomorphOn_of_isInvertible_mfderiv
    Metric.isOpen_ball (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)) hF₀inv
  have hF₀inj : InjOn F₀ V := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (S.window_smooth.isEmbedding.injective
      ((hF₀ ⟨x, hVwindow hx⟩).symm.trans (hxy.trans (hF₀ ⟨y, hVwindow hy⟩))))
  obtain ⟨F, hsource, _, hfun⟩ :=
    hF₀local.exists_partialDiffeomorph_of_injOn Metric.isOpen_ball ⟨x₀.val, hx₀V⟩ hF₀inj
  have hFfun : (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) = F₀ := hfun
  have hx₀source : x₀.val ∈ F.source := hsource.symm ▸ hx₀V
  have hFcenter : F x₀.val = S.window x₀ := by rw [hFfun]; exact hF₀ x₀
  let L : ℝ := Λ * Real.sqrt S.neck.scale
  have hL : 0 < L := mul_pos hΛpos (Real.sqrt_pos.mpr S.neck.scale_pos)
  have hlower : ∀ x ∈ F.source, ∀ v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      ‖v‖ ^ 2 ≤ L ^ 2 * E.outputMetric.inner (F x)
        (mfderiv Background.ThreeModel Background.ThreeModel (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) x v)
        (mfderiv Background.ThreeModel Background.ThreeModel (F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier) x v) := by
    intro x hx v
    have hxV : x ∈ V := hsource ▸ hx
    let xw : Neck.StaticCap.standardCapWindow D := ⟨x, hVwindow hxV⟩
    have hb := (hmetric S hcanonical hε (by linarith) xw (hVR x hxV) v).1
    have hgi := metric_inner_self_nonneg E.outputMetric (S.window xw)
      (mfderiv Background.ThreeModel Background.ThreeModel S.window xw v)
    have hscaled := mul_le_mul_of_nonneg_left hb hΛpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hΛpos.ne', one_mul] at hscaled
    have hΛsq : Λ ≤ Λ ^ 2 := by nlinarith
    have hlarger := mul_le_mul_of_nonneg_right hΛsq
      (mul_nonneg S.neck.scale_pos.le hgi)
    have hfinal : ‖v‖ ^ 2 ≤ L ^ 2 * E.outputMetric.inner (S.window xw)
        (mfderiv Background.ThreeModel Background.ThreeModel S.window xw v)
        (mfderiv Background.ThreeModel Background.ThreeModel S.window xw v) := by
      dsimp only [L]
      rw [mul_pow, Real.sq_sqrt S.neck.scale_pos.le]
      rw [mul_assoc]
      exact hscaled.trans hlarger
    rw [hFfun, hF₀der xw, hF₀ xw]
    exact hfinal
  obtain ⟨ρ, hρ, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds E.outputMetric
    (F x₀.val) (F.open_target.mem_nhds (F.map_source' hx₀source))
  have hclosed : riemannianClosedBallOf E.outputMetric (F x₀.val) (ρ / 2) ⊆ F.target := by
    intro y hy
    apply hball
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith))
  have hupper : ∀ y ∈ riemannianClosedBallOf E.outputMetric (F x₀.val) (ρ / 2),
      ∀ v : TangentSpace Background.ThreeModel y,
      (DifferentialGeometry.euclideanMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).inner (F.symm y)
        (mfderiv Background.ThreeModel Background.ThreeModel (F.symm : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) y v)
        (mfderiv Background.ThreeModel Background.ThreeModel (F.symm : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) y v) ≤
          L ^ 2 * E.outputMetric.inner y v v := by
    intro y hy v
    simpa only [DifferentialGeometry.euclideanMetric_inner, real_inner_self_eq_norm_sq] using
      inverse_norm_sq_le E.outputMetric F L hlower y (hclosed hy) v
  let Uset := riemannianBallOf E.outputMetric (F x₀.val) (ρ / 8)
  have hUopen : IsOpen Uset := by
    let : RiemannianBundle (TangentSpace Background.ThreeModel : Q.Carrier → Type _) :=
      ⟨E.outputMetric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace Background.ThreeModel : Q.Carrier → Type _) :=
      ⟨E.outputMetric.inner, E.outputMetric.contMDiff.continuous, fun _ _ _ => rfl⟩
    let : PseudoEMetricSpace Q.Carrier := .ofRiemannianMetric Background.ThreeModel Q.Carrier
    change IsOpen {y : Q.Carrier | edist (F x₀.val) y < ENNReal.ofReal (ρ / 8)}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let U : TopologicalSpace.Opens Q.Carrier := ⟨Uset, hUopen⟩
  have hUclosed : (U : Set Q.Carrier) ⊆
      riemannianClosedBallOf E.outputMetric (F x₀.val) (ρ / 8) :=
    fun y hy =>
      (show riemannianEDistOf E.outputMetric (F x₀.val) y < ENNReal.ofReal (ρ / 8) from hy).le
  have hUtarget : (U : Set Q.Carrier) ⊆ F.target := by
    intro y hy
    exact hclosed ((hUclosed hy).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hrepr (y : Q.Carrier) (hy : y ∈ U) : ∃ x : Neck.StaticCap.standardCapWindow D,
      x.val = F.symm y ∧ S.window x = y ∧ x.val ∈ Metric.ball x₀.val r := by
    have hxV : F.symm y ∈ V := hsource ▸ F.map_target' (hUtarget hy)
    refine ⟨⟨F.symm y, hVwindow hxV⟩, rfl, ?_, hxV⟩
    rw [← hF₀ ⟨F.symm y, hVwindow hxV⟩, ← hFfun]
    exact F.right_inv' (hUtarget hy)
  refine ⟨U, F.symm, ?_, hrepr, ?_, ?_⟩
  · change riemannianEDistOf E.outputMetric (F x₀.val) (S.window x₀) < ENNReal.ofReal (ρ / 8)
    rw [hFcenter, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  · intro x hx
    obtain ⟨z, hz, hzw, _⟩ := hrepr (S.window x) hx
    exact hz.symm.trans (congrArg Subtype.val (S.window_smooth.isEmbedding.injective hzw))
  · intro y hy z hz
    have h := Metric.Comparison.edistOf_map_le_of_metric_upper_on_buffered_ball
      E.outputMetric (DifferentialGeometry.euclideanMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) F.symm
      (F x₀.val) y z (by linarith : 0 ≤ ρ / 8) (by linarith : 3 * (ρ / 8) < ρ / 2)
      hL hclosed hupper (hUclosed hy) (hUclosed hz)
    rw [edistOf_euclidean_eq] at h
    exact h

theorem exists_uniform_local_window_inverse :
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
        {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m ε b),
        S.hasCanonicalWindow → ε ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ D →
        ∀ x₀ : Neck.StaticCap.standardCapWindow D, ‖x₀.val‖ = DifferentialGeometry.Geometry.Neck.standardCapL →
        ∃ (U : TopologicalSpace.Opens Q.Carrier) (χ : Q.Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
          S.window x₀ ∈ U ∧
          (∀ y ∈ U, ∃ x : Neck.StaticCap.standardCapWindow D,
            x.val = χ y ∧ S.window x = y ∧
              x.val ∈ Metric.ball x₀.val Neck.capSeamWidth) ∧
          (∀ x : Neck.StaticCap.standardCapWindow D, S.window x ∈ U → χ (S.window x) = x.val) ∧
          ∀ y ∈ U, ∀ z ∈ U,
            edist (χ y) (χ z) ≤ ENNReal.ofReal (Λ * Real.sqrt S.neck.scale) *
              riemannianEDistOf E.outputMetric y z := by
  obtain ⟨Λ, hΛ, hinverse⟩ := exists_uniform_local_window_inverse_on_closed_core.{u}
  refine ⟨Λ, hΛ, ?_⟩
  intro P Q a s E fixed D ε m b S hcanonical hε hD x₀ hx₀
  exact hinverse S hcanonical hε hD x₀ hx₀.le
    Neck.capSeamWidth Neck.capSeamWidth_pos le_rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold Function
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def capPhysicalScalarConstant (Λ : ℝ) : ℝ≥0 :=
  ⟨max 1 (Λ * (Real.pi / DifferentialGeometry.Geometry.Neck.standardCapL +
    Real.sqrt 2 * Neck.capRadialDerivativeConstant)),
    zero_le_one.trans (le_max_left _ _)⟩

private theorem scalar_inverse_constant_cancel
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : Neck.StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m η b) (Λ : ℝ) :
    ((S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant : ℝ≥0) : ℝ) *
      (Λ * Real.sqrt S.neck.scale) =
        Λ * (Real.pi / DifferentialGeometry.Geometry.Neck.standardCapL + Real.sqrt 2 * Neck.capRadialDerivativeConstant) := by
  change (Real.pi / (DifferentialGeometry.Geometry.Neck.standardCapL * Real.sqrt S.neck.scale) +
    Real.sqrt 2 * Neck.capRadialDerivativeConstant / Real.sqrt S.neck.scale) *
      (Λ * Real.sqrt S.neck.scale) = _
  calc
    _ = ((Real.pi / DifferentialGeometry.Geometry.Neck.standardCapL + Real.sqrt 2 * Neck.capRadialDerivativeConstant) /
        Real.sqrt S.neck.scale) * (Λ * Real.sqrt S.neck.scale) := by
      rw [add_div, div_div]
    _ = Λ * (((Real.pi / DifferentialGeometry.Geometry.Neck.standardCapL + Real.sqrt 2 * Neck.capRadialDerivativeConstant) /
        Real.sqrt S.neck.scale) * Real.sqrt S.neck.scale) := mul_left_comm _ _ _
    _ = _ := by rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr S.neck.scale_pos).ne']

theorem exists_uniform_local_physical_scalar_glue_on_closed_core :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
        {fixed : Neck.StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m η b)
        (hOld : E.old = E.transition.trace.retainedCore),
        S.witness.HasRadialCoordinates → S.hasCanonicalWindow → η ≤ 1 / 2 →
        DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ D → ∀ (p : E.incoming.terminalRegularOpen) (R : ℝ≥0),
        ∃ (f φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ),
          LipschitzWith S.boundaryExtensionConstant f ∧
          (∀ (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : x ∈ Neck.StaticCap.standardCapWindow D) (hc : x ∈ Neck.StaticCap.standardCapClosedCore),
            S.inclusion (S.witness.window ⟨x, hx⟩) =
              S.inclusion (S.witness.capChart ⟨x, hc⟩) ∧ φ x = f x) ∧
          (∀ (x : Neck.StaticCap.neckRetainedCollar S.delta)
            (hx : (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow D),
            (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.capSeamOpen →
            S.inclusion (S.witness.window
              ⟨(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩) =
                E.oldOutput (S.collarOldPoint hOld x) ∧
            φ ((DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
              (min (riemannianEDistOf E.terminal.metric
                (E.oldTerminal (S.collarOldPoint hOld x)) p) (R : ℝ≥0∞)).toReal) ∧
          ∀ x₀ : Neck.StaticCap.standardCapWindow D, ‖x₀.val‖ ≤ DifferentialGeometry.Geometry.Neck.standardCapL →
            ∃ (U : TopologicalSpace.Opens Q.Carrier) (Ψ : Q.Carrier → ℝ),
              S.window x₀ ∈ U ∧
              (∀ y ∈ U, ∀ z ∈ U,
                edist (Ψ y) (Ψ z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z) ∧
              (∀ x : Neck.StaticCap.standardCapWindow D, S.window x ∈ U → Ψ (S.window x) = φ x.val) ∧
              (U : Set Q.Carrier) ⊆
                S.window '' {x : Neck.StaticCap.standardCapWindow D | x.val ∈ Metric.ball x₀.val Neck.capSeamWidth} := by
  obtain ⟨Λ, _, hinverse⟩ := exists_uniform_local_window_inverse_on_closed_core.{u}
  refine ⟨capPhysicalScalarConstant Λ, ?_, ?_⟩
  · change (1 : ℝ) ≤ max 1 (Λ * (Real.pi / DifferentialGeometry.Geometry.Neck.standardCapL +
      Real.sqrt 2 * Neck.capRadialDerivativeConstant))
    exact le_max_left _ _
  intro P Q a s E fixed D η m b S hOld hcoord hcanonical hη hD p R
  obtain ⟨f, φ, hf, hinside, hretained, hlocal⟩ :=
    S.exists_local_scalar_glue_on_cap hOld hcoord p R
  let K : ℝ≥0 := S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant
  refine ⟨f, φ, hf, hinside, hretained, ?_⟩
  intro x₀ hx₀
  have hbuffer : ∃ r : ℝ, 0 < r ∧ r ≤ Neck.capSeamWidth ∧
      LipschitzOnWith K φ (Metric.ball x₀.val r) := by
    rcases lt_or_eq_of_le hx₀ with hstrict | hseam
    · let r : ℝ := min Neck.capSeamWidth ((DifferentialGeometry.Geometry.Neck.standardCapL - ‖x₀.val‖) / 2)
      have hr : 0 < r := lt_min Neck.capSeamWidth_pos (by linarith)
      have hrwidth : r ≤ Neck.capSeamWidth := min_le_left _ _
      have hrgap : r ≤ (DifferentialGeometry.Geometry.Neck.standardCapL - ‖x₀.val‖) / 2 := min_le_right _ _
      have hφ (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : x ∈ Metric.ball x₀.val r) : φ x = f x := by
        have hd := Metric.mem_ball.mp hx
        have hn := norm_le_norm_add_norm_sub' x x₀.val
        rw [← dist_eq_norm] at hn
        have hxnorm : ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.standardCapL := by linarith
        have hxwindow : x ∈ Neck.StaticCap.standardCapWindow D := by
          change ‖x‖ < D + 1
          linarith
        have hxcore : x ∈ Neck.StaticCap.standardCapClosedCore := by
          simpa only [Neck.StaticCap.standardCapClosedCore, Metric.mem_closedBall, dist_zero_right] using hxnorm
        exact (hinside x hxwindow hxcore).2
      refine ⟨r, hr, hrwidth, ?_⟩
      intro x hx y hy
      rw [hφ x hx, hφ y hy]
      have hK : S.boundaryExtensionConstant ≤ K := le_add_of_nonneg_right zero_le
      exact (hf x y).trans (mul_le_mul' (ENNReal.coe_le_coe.mpr hK) le_rfl)
    · exact ⟨Neck.capSeamWidth, Neck.capSeamWidth_pos, le_rfl, hlocal x₀.val hseam⟩
  obtain ⟨r, hr, hrwidth, hφ⟩ := hbuffer
  obtain ⟨U, χ, hcenter, hrepr, hpullback, hχ⟩ :=
    hinverse S hcanonical hη hD x₀ hx₀ r hr hrwidth
  have hfactor : (K : ℝ≥0∞) * ENNReal.ofReal (Λ * Real.sqrt S.neck.scale) ≤
      (capPhysicalScalarConstant Λ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_mul K.coe_nonneg,
      scalar_inverse_constant_cancel S Λ]
    exact ENNReal.ofReal_le_coe.mpr (le_max_right _ _)
  have hcoords (y : Q.Carrier) (hy : y ∈ U) : χ y ∈ Metric.ball x₀.val r := by
    obtain ⟨x, hx, _, hball⟩ := hrepr y hy
    exact hx ▸ hball
  refine ⟨U, φ ∘ χ, hcenter, ?_, ?_, ?_⟩
  · intro y hy z hz
    calc
      edist ((φ ∘ χ) y) ((φ ∘ χ) z) ≤ (K : ℝ≥0∞) * edist (χ y) (χ z) :=
        hφ (hcoords y hy) (hcoords z hz)
      _ ≤ (K : ℝ≥0∞) * (ENNReal.ofReal (Λ * Real.sqrt S.neck.scale) *
          riemannianEDistOf E.outputMetric y z) := mul_le_mul' le_rfl (hχ y hy z hz)
      _ = ((K : ℝ≥0∞) * ENNReal.ofReal (Λ * Real.sqrt S.neck.scale)) *
          riemannianEDistOf E.outputMetric y z := (mul_assoc _ _ _).symm
      _ ≤ (capPhysicalScalarConstant Λ : ℝ≥0∞) *
          riemannianEDistOf E.outputMetric y z := mul_le_mul' hfactor le_rfl
  · intro x hx
    exact congrArg φ (hpullback x hx)
  · intro y hy
    obtain ⟨x, _, hxy, hball⟩ := hrepr y hy
    exact ⟨x, Metric.mem_ball.mpr ((Metric.mem_ball.mp hball).trans_le hrwidth), hxy⟩

theorem exists_uniform_local_physical_scalar_glue :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
        {fixed : Neck.StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m η b)
        (hOld : E.old = E.transition.trace.retainedCore),
        S.witness.HasRadialCoordinates → S.hasCanonicalWindow → η ≤ 1 / 2 →
        DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ D → ∀ (p : E.incoming.terminalRegularOpen) (R : ℝ≥0),
        ∃ (f φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ),
          LipschitzWith S.boundaryExtensionConstant f ∧
          (∀ (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : x ∈ Neck.StaticCap.standardCapWindow D) (hc : x ∈ Neck.StaticCap.standardCapClosedCore),
            S.inclusion (S.witness.window ⟨x, hx⟩) =
              S.inclusion (S.witness.capChart ⟨x, hc⟩) ∧ φ x = f x) ∧
          (∀ (x : Neck.StaticCap.neckRetainedCollar S.delta)
            (hx : (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow D),
            (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.capSeamOpen →
            S.inclusion (S.witness.window
              ⟨(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩) =
                E.oldOutput (S.collarOldPoint hOld x) ∧
            φ ((DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
              (min (riemannianEDistOf E.terminal.metric
                (E.oldTerminal (S.collarOldPoint hOld x)) p) (R : ℝ≥0∞)).toReal) ∧
          ∀ x₀ : Neck.StaticCap.standardCapWindow D, ‖x₀.val‖ = DifferentialGeometry.Geometry.Neck.standardCapL →
            ∃ (U : TopologicalSpace.Opens Q.Carrier) (Ψ : Q.Carrier → ℝ),
              S.window x₀ ∈ U ∧
              (∀ y ∈ U, ∀ z ∈ U,
                edist (Ψ y) (Ψ z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z) ∧
              (∀ x : Neck.StaticCap.standardCapWindow D, S.window x ∈ U → Ψ (S.window x) = φ x.val) ∧
              (U : Set Q.Carrier) ⊆
                S.window '' {x : Neck.StaticCap.standardCapWindow D | x.val ∈ Metric.ball x₀.val Neck.capSeamWidth} := by
  obtain ⟨C, hC, hmake⟩ := exists_uniform_local_physical_scalar_glue_on_closed_core.{u}
  refine ⟨C, hC, ?_⟩
  intro P Q a s E fixed D η m b S hOld hcoord hcanonical hη hD p R
  obtain ⟨f, φ, hf, hinside, hretained, hlocal⟩ :=
    hmake S hOld hcoord hcanonical hη hD p R
  exact ⟨f, φ, hf, hinside, hretained, fun x₀ hx₀ => hlocal x₀ hx₀.le⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

set_option autoImplicit false
noncomputable section

open Set Bundle Filter Function Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology NNReal ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem local_distance_scalar_bound_on_old_interior
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s)
    (p : E.incoming.terminalRegularOpen) (N : ℝ≥0) (G : Q.Carrier → ℝ)
    (hG : ∀ z : E.old, G (E.oldOutput z) =
      (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p)
        (N : ℝ≥0∞)).toReal)
    (q : Q.Carrier) (hq : q ∈ interior (range E.oldOutput)) :
    ∃ U : TopologicalSpace.Opens Q.Carrier, q ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        edist (G y) (G z) ≤ riemannianEDistOf E.outputMetric y z := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let : IsManifold (𝓡∂ 3) ∞ E.old := E.oldSmooth
  obtain ⟨_, z, hzint, _, hzq⟩ :=
    E.exists_terminal_regularCrossing_of_mem_interior_oldOutput q hq
  have hnhds : Subtype.val '' E.old ∈ 𝓝 z.val.val := by
    have h := DifferentialGeometry.Topology.immersion_image_mem_nhds
      (E.old_induced.isImmersion.isImmersionAt z) rfl hzint
      (s := (univ : Set E.old)) Filter.univ_mem
    have hr : range (fun w : E.old => w.val.val) = Subtype.val '' E.old := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w.val, w.property, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
    simpa only [image_univ, hr] using h
  let W : Opens E.incoming.terminalRegularOpen :=
    ⟨Subtype.val ⁻¹' interior (Subtype.val '' E.old),
      isOpen_interior.preimage continuous_subtype_val⟩
  have hzW : E.oldTerminal z ∈ W := by
    change (E.oldTerminal z).val ∈ interior (Subtype.val '' E.old)
    rw [E.oldTerminal_eq]
    exact mem_interior_iff_mem_nhds.mpr hnhds
  have hW (x : E.incoming.terminalRegularOpen) (hx : x ∈ W) :
      x.val ∈ interior (Subtype.val '' E.old) := hx
  obtain ⟨F, hsource, _, hFold, hmetric⟩ :=
    E.exists_survivor_partialDiffeomorph W ⟨E.oldTerminal z, hzW⟩ hW
  have hFz : F (E.oldTerminal z) = q := (hFold z hzW).trans hzq
  have hqtarget : q ∈ F.target := hFz ▸ F.map_source' (hsource.symm ▸ hzW)
  have hinverse : ∀ y ∈ F.target, ∀ v : TangentSpace Background.ThreeModel y,
      E.terminal.metric.inner (F.symm y)
        (mfderiv Background.ThreeModel Background.ThreeModel (F.symm : Q.Carrier → _) y v)
        (mfderiv Background.ThreeModel Background.ThreeModel (F.symm : Q.Carrier → _) y v) ≤
          (1 : ℝ) ^ 2 * E.outputMetric.inner y v v := by
    have h := DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.metric_upper_symm_of_metric_lower
      F E.terminal.metric E.outputMetric (V := F.source) (L := 1) subset_rfl
      (fun x hx v => by
        simpa only [one_pow, one_mul] using
          (hmetric x (by rw [hsource] at hx; exact hx) v v).symm.le)
    intro y hy v
    exact h y ⟨F.symm y, F.map_target' hy, F.right_inv' hy⟩ v
  obtain ⟨ρ, hρ, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds
    E.outputMetric q (F.open_target.mem_nhds hqtarget)
  have hclosed : riemannianClosedBallOf E.outputMetric q (ρ / 2) ⊆ F.target := by
    intro y hy
    exact hball (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith)))
  let : RiemannianBundle (TangentSpace Background.ThreeModel : Q.Carrier → Type _) :=
    ⟨E.outputMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (TangentSpace Background.ThreeModel : Q.Carrier → Type _) :=
    ⟨E.outputMetric.inner, E.outputMetric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Q.Carrier := .ofRiemannianMetric Background.ThreeModel Q.Carrier
  let U : Opens Q.Carrier :=
    ⟨riemannianBallOf E.outputMetric q (ρ / 8),
      isOpen_lt (continuous_const.edist continuous_id) continuous_const⟩
  have hUclosed : (U : Set Q.Carrier) ⊆
      riemannianClosedBallOf E.outputMetric q (ρ / 8) := fun y hy =>
    (show riemannianEDistOf E.outputMetric q y < ENNReal.ofReal (ρ / 8) from hy).le
  have hUtarget : (U : Set Q.Carrier) ⊆ F.target := by
    intro y hy
    exact hclosed ((hUclosed hy).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hvalues (y : Q.Carrier) (hy : y ∈ U) :
      G y = (min (riemannianEDistOf E.terminal.metric (F.symm y) p)
        (N : ℝ≥0∞)).toReal := by
    have hxW : F.symm y ∈ W := by
      have h := F.map_target' (hUtarget hy)
      rw [hsource] at h
      exact h
    obtain ⟨w, hw, _, _⟩ := E.exists_oldTerminal_eq_of_mem_interior_old
      (F.symm y) (hW _ hxW)
    have hwout : E.oldOutput w = y := by
      rw [← hFold w (hw.symm ▸ hxW), hw]
      exact F.right_inv' (hUtarget hy)
    calc
      G y = G (E.oldOutput w) := congrArg G hwout.symm
      _ = _ := hG w
      _ = _ := by rw [hw]
  refine ⟨U, ?_, ?_⟩
  · change riemannianEDistOf E.outputMetric q q < ENNReal.ofReal (ρ / 8)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  · intro y hy z hz
    rw [hvalues y hy, hvalues z hz]
    let : RiemannianBundle
        (TangentSpace Background.ThreeModel : E.incoming.terminalRegularOpen → Type _) :=
      ⟨E.terminal.metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
        (TangentSpace Background.ThreeModel : E.incoming.terminalRegularOpen → Type _) :=
      ⟨E.terminal.metric.inner, E.terminal.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    let : PseudoEMetricSpace E.incoming.terminalRegularOpen :=
      .ofRiemannianMetric Background.ThreeModel E.incoming.terminalRegularOpen
    have htrunc := EMetric.lipschitzWith_truncated_edist_level p N (F.symm y) (F.symm z)
    have hinv := Metric.Comparison.edistOf_map_le_of_metric_upper_on_buffered_ball
      E.outputMetric E.terminal.metric F.symm q y z
      (by linarith : 0 ≤ ρ / 8) (by linarith : 3 * (ρ / 8) < ρ / 2)
      (by norm_num : (0 : ℝ) < 1) hclosed
      (fun x hx => hinverse x (hclosed hx)) (hUclosed hy) (hUclosed hz)
    exact (show edist
      ((min (riemannianEDistOf E.terminal.metric (F.symm y) p) (N : ℝ≥0∞)).toReal)
      ((min (riemannianEDistOf E.terminal.metric (F.symm z) p) (N : ℝ≥0∞)).toReal) ≤
        riemannianEDistOf E.terminal.metric (F.symm y) (F.symm z) by
          simp only [ENNReal.coe_one, one_mul] at htrunc
          exact htrunc).trans
      (by
        simp only [_root_.ENNReal.ofReal_one, one_mul] at hinv
        exact hinv)

private theorem real_edistOf_euclidean (x y : ℝ) :
    riemannianEDistOf (I := 𝓘(ℝ, ℝ))
      (DifferentialGeometry.euclideanMetric (E := ℝ)) x y = edist x y :=
  (IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)) x y).symm

private theorem fods_closed_window :
    ∀ (P : ThreeManifold.EventData.OrientedThreeStage.{u}) {ι : Type} [Finite ι] {precision : ι → ℝ}
      (hδ : ∀ j, 0 < precision j)
      (f : ∀ j : ι, bufferedCylinder (precision j) → P.Carrier)
      (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
      (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
      (hs : ∀ j, IsLocalDiffeomorph StaticCap.NeckCylinderModel Background.ThreeModel ∞ (f j))
      (R : Set (ConnectedComponents (cutCore f))) (c : ℝ) (hc : 4 ≤ c),
    letI : LocallyPathConnectedSpace P.Carrier :=
      originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
    let Qcap := FiniteCapQuotient Neck.transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj
    let Ret := finiteCapRetained Neck.transitionEnd_pos hδ f hf hdisj R
    let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
      finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
      finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Qcap := finiteCapQuotient_t2Space
      Neck.transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace
      Neck.transitionEnd_pos hδ f hf hdisj R).1
    ∀ (oRet : SmoothOrientation Background.ThreeModel Ret) {a s : ℝ}
      (E : EventData.MetricCutCapEvent P (ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) a s)
      {fixed : StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ}
      (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m η b),
    ∀ (xB : Bidx → E.incoming.terminalRegularOpen) (kB : Bidx → ℕ)
      (d : ∀ b : Bidx, normalizedDatum E.terminal.metric (xB b)
        (c * precision b.val.1) (kB b))
      (w : ∀ b : Bidx, StandardCap.CanonicalStaticInsertionWitness (d b)
        fixed.collarLength fixed.collar_pos D m η)
      (eB : E.RetainedBoundaryIndex ≃ Bidx),
    (∀ (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D),
      (S b).window x = finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
        Neck.transitionEnd_pos hδ f hf hdisj hs R c hc (eB b) ((w (eB b)).window x)) →
    ∀ (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D) (hx : ‖x.val‖ ≤ Neck.standardCapL),
      (S b).window x = (⟨finiteCapInclusion Neck.transitionEnd_pos hδ f
        (fun j => (hf j).injective) hdisj ⟨(eB b).val, ⟨x.val, hx⟩⟩, (eB b).property⟩ : Ret) := by
  intro P ι _ precision hδ f hf hdisj hs R c hc
  let : LocallyPathConnectedSpace P.Carrier :=
    originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  let Qcap := FiniteCapQuotient Neck.transitionEnd_pos hδ f
    (fun j => (hf j).injective) hdisj
  let Ret := finiteCapRetained Neck.transitionEnd_pos hδ f hf hdisj R
  let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Qcap := finiteCapQuotient_t2Space
    Neck.transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace
    Neck.transitionEnd_pos hδ f hf hdisj R).1
  dsimp only
  intro oRet a s E fixed D η m S xB kB d w eB hwindow b x hx
  classical
  have hxcore : x.val ∈ StaticCap.standardCapClosedCore := by
    simpa only [StaticCap.standardCapClosedCore, Metric.mem_closedBall, dist_zero_right] using hx
  have hw : (w (eB b)).window x =
      adjunctionCell (radialCapBoundary Neck.transitionEnd_pos)
        (retainedBoundary (inv_pos.mpr (d (eB b)).precision_pos)) ⟨x.val, hx⟩ := by
    change (w (eB b)).data.windowMap x = _
    rw [show (w (eB b)).data.windowMap x = _ from
      (w (eB b)).windowMap_eq_capChart x.val x.property hxcore]
    change (w (eB b)).data.capMap (StandardCap.standardCapCoreHomeomorph ⟨x.val, hxcore⟩) = _
    rw [(w (eB b)).properties.capMap_eq, (w (eB b)).properties.capInclusion_eq]
    rfl
  rw [hwindow b x]
  apply Subtype.ext
  let := radialCapAttachmentChartedSpace Neck.transitionEnd_pos
    (preparedFullCapWidth_bounds c (precision (eB b).val.1) hc (hδ (eB b).val.1)).1
  change ((finiteCapFullInsertionDiffeomorph Background.ThreeModel finrank_threeSpace_eq_three
    Neck.transitionEnd_pos hδ f hf hdisj hs (eB b).val
    (preparedFullCapWidth_bounds c (precision (eB b).val.1) hc (hδ (eB b).val.1)).2.le
    (preparedFullCapWidth_bounds c (precision (eB b).val.1) hc (hδ (eB b).val.1)).1).symm
      ((w (eB b)).window x)).val = _
  have key := finiteCapFullInsertionDiffeomorph_symm_cap Background.ThreeModel
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs (eB b).val
    (preparedFullCapWidth_bounds c (precision (eB b).val.1) hc (hδ (eB b).val.1)).2.le
    (preparedFullCapWidth_bounds c (precision (eB b).val.1) hc (hδ (eB b).val.1)).1
    ⟨x.val, hx⟩
  have key2 := congrArg Subtype.val key
  refine Eq.trans ?_ key2
  exact congrArg (fun y => ((finiteCapFullInsertionDiffeomorph Background.ThreeModel
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs (eB b).val
    (preparedFullCapWidth_bounds c (precision (eB b).val.1) hc (hδ (eB b).val.1)).2.le
    (preparedFullCapWidth_bounds c (precision (eB b).val.1) hc (hδ (eB b).val.1)).1).symm y).val)
    hw

private theorem fods_collar_value
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m η b) (hOld : E.old = E.transition.trace.retainedCore)
    (p : E.incoming.terminalRegularOpen) (N : ℝ≥0) (G : Q.Carrier → ℝ) (φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ)
    (hGold : ∀ z : E.old, G (E.oldOutput z) =
      (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p) (N : ℝ≥0∞)).toReal)
    (hretained : ∀ (x : StaticCap.neckRetainedCollar S.delta)
      (hx : (Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ StaticCap.standardCapWindow D),
      (Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ capSeamOpen →
      S.inclusion (S.witness.window
        ⟨(Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩) =
          E.oldOutput (S.collarOldPoint hOld x) ∧
      φ ((Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
        (min (riemannianEDistOf E.terminal.metric
          (E.oldTerminal (S.collarOldPoint hOld x)) p) (N : ℝ≥0∞)).toReal)
    (x₀ x : StaticCap.standardCapWindow D)
    (hx₀ : ‖x₀.val‖ ≤ Neck.standardCapL) (hx : x.val ∈ Metric.ball x₀.val capSeamWidth)
    (hout : Neck.standardCapL < ‖x.val‖) : G (S.window x) = φ x.val := by
  have hL : 0 < Neck.standardCapL := Neck.transitionEnd_pos
  have hnorm : ‖x.val‖ < Neck.standardCapL + capSeamWidth := by
    have hdist := Metric.mem_ball.mp hx
    have htri := norm_le_norm_add_norm_sub' x.val x₀.val
    rw [← dist_eq_norm] at htri
    linarith
  have hinv : 1 < S.delta⁻¹ :=
    (one_lt_inv₀ S.neck.delta_pos).mpr S.neck.delta_lt_one
  let z : StaticCap.neckRetainedCollar S.delta := ⟨capRadialCoordinates x.val, by
    change 0 ≤ ‖x.val‖ - Neck.standardCapL ∧ ‖x.val‖ - Neck.standardCapL < S.delta⁻¹
    constructor <;> linarith [capSeamWidth_le_one]⟩
  have hz : (Neck.standardCapL + z.val.2) • (z.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = x.val := by
    change (Neck.standardCapL + (‖x.val‖ - Neck.standardCapL)) •
      (sphereDirection (Classical.choice (inferInstance : Nonempty (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2))) x.val :
        DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = x.val
    rw [show Neck.standardCapL + (‖x.val‖ - Neck.standardCapL) = ‖x.val‖ by ring]
    exact norm_smul_sphereDirection _ (norm_pos_iff.mp (hL.trans hout))
  have hzwindow : (Neck.standardCapL + z.val.2) • (z.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈
      StaticCap.standardCapWindow D := hz.symm ▸ x.property
  have hznear : (Neck.standardCapL + z.val.2) • (z.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ capSeamOpen := by
    rw [hz]
    change |‖x.val‖ - Neck.standardCapL| < 2 * capSeamWidth
    rw [abs_of_pos (sub_pos.mpr hout)]
    linarith [capSeamWidth_pos]
  obtain ⟨hpoint, hvalue⟩ := hretained z hzwindow hznear
  have hxw : (⟨(Neck.standardCapL + z.val.2) • (z.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hzwindow⟩ :
      StaticCap.standardCapWindow D) = x := Subtype.ext hz
  change S.window _ = _ at hpoint
  rw [hxw] at hpoint
  rw [hz] at hvalue
  rw [hpoint, hGold, hvalue]

private theorem fods_local_patch
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m η b) (C : ℝ≥0) (G : Q.Carrier → ℝ)
    (φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ) (x₀ : StaticCap.standardCapWindow D)
    (hlocal : ∃ (U : TopologicalSpace.Opens Q.Carrier) (Ψ : Q.Carrier → ℝ),
      S.window x₀ ∈ U ∧
      (∀ y ∈ U, ∀ z ∈ U,
        edist (Ψ y) (Ψ z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z) ∧
      (∀ x : StaticCap.standardCapWindow D, S.window x ∈ U → Ψ (S.window x) = φ x.val) ∧
      (U : Set Q.Carrier) ⊆
        S.window '' {x : StaticCap.standardCapWindow D | x.val ∈ Metric.ball x₀.val capSeamWidth})
    (hGeq : ∀ x : StaticCap.standardCapWindow D, x.val ∈ Metric.ball x₀.val capSeamWidth →
      G (S.window x) = φ x.val) :
    ∃ U : TopologicalSpace.Opens Q.Carrier, S.window x₀ ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U,
      edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z := by
  obtain ⟨U, Ψ, hxU, hΨ, hpullback, hsubset⟩ := hlocal
  have hequal (y : Q.Carrier) (hy : y ∈ U) : G y = Ψ y := by
    obtain ⟨x, hxball, hxy⟩ := hsubset hy
    rw [← hxy, hpullback x (hxy.symm ▸ hy)]
    exact hGeq x hxball
  refine ⟨U, hxU, ?_⟩
  intro y hy z hz
  rw [hequal y hy, hequal z hz]
  exact hΨ y hy z hz

private theorem fods_global_of_local {Q : ThreeManifold.EventData.OrientedThreeStage.{u}} (g : Q.Metric)
    (G : Q.Carrier → ℝ) (C : ℝ≥0) (hC : 1 ≤ C)
    (hloc : ∀ q : Q.Carrier, ∃ U : TopologicalSpace.Opens Q.Carrier, q ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf g y z) :
    ∀ y z : Q.Carrier, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf g y z := by
  have hCne : C ≠ 0 := (zero_lt_one.trans_le hC).ne'
  have hglobal := riemannianEDistOf_comp_le_of_local_riemannianCurveVariation_of_ne_zero
    g (DifferentialGeometry.euclideanMetric (E := ℝ)) G C hCne (by
      intro q
      obtain ⟨U, hqU, hU⟩ := hloc q
      refine ⟨(U : Set Q.Carrier), U.isOpen.mem_nhds hqU, ?_⟩
      intro a b γ _ _ hγ _
      have h := riemannianCurveVariation_comp_le_of_mapsTo g
        (DifferentialGeometry.euclideanMetric (E := ℝ)) G (U : Set Q.Carrier) (ell := (C : ℝ))
        (fun y hy z hz => by
          rw [real_edistOf_euclidean, ENNReal.ofReal_coe_nnreal]
          exact hU y hy z hz) γ a b hγ
      simp only [ENNReal.ofReal_coe_nnreal] at h
      exact h)
  intro y z
  simpa only [real_edistOf_euclidean] using hglobal y z

private theorem fods_boundary_scalar :
    ∀ (P : ThreeManifold.EventData.OrientedThreeStage.{u}) {ι : Type} [Finite ι] {precision : ι → ℝ}
      (hδ : ∀ j, 0 < precision j)
      (f : ∀ j : ι, bufferedCylinder (precision j) → P.Carrier)
      (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
      (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
      (hs : ∀ j, IsLocalDiffeomorph StaticCap.NeckCylinderModel Background.ThreeModel ∞ (f j))
      (R : Set (ConnectedComponents (cutCore f))),
    letI : LocallyPathConnectedSpace P.Carrier :=
      originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
    let Qcap := FiniteCapQuotient Neck.transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj
    let Ret := finiteCapRetained Neck.transitionEnd_pos hδ f hf hdisj R
    let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
      finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
      finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Qcap := finiteCapQuotient_t2Space
      Neck.transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace
      Neck.transitionEnd_pos hδ f hf hdisj R).1
    ∀ (oRet : SmoothOrientation Background.ThreeModel Ret) {a s : ℝ}
      (E : EventData.MetricCutCapEvent P (ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) a s)
      {fixed : StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ}
      (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m η b),
    (hOld : E.old = E.transition.trace.retainedCore) →
    Neck.standardCapL + 1 ≤ D →
    ∀ (eB : E.RetainedBoundaryIndex ≃ Bidx),
    range E.oldOutput = range (finiteRetainedCoreInclusion
      Neck.transitionEnd_pos hδ f hf hdisj R) →
    ∀ (p : E.incoming.terminalRegularOpen) (N : ℝ≥0)
      (fcap φ : E.RetainedBoundaryIndex → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ),
    (∀ b : E.RetainedBoundaryIndex, ∀ (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : x ∈ StaticCap.standardCapWindow D)
      (hcc : x ∈ StaticCap.standardCapClosedCore),
      (S b).inclusion ((S b).witness.window ⟨x, hx⟩) =
        (S b).inclusion ((S b).witness.capChart ⟨x, hcc⟩) ∧ φ b x = fcap b x) →
    (∀ b : E.RetainedBoundaryIndex, ∀ (x : StaticCap.neckRetainedCollar (S b).delta)
      (hx : (Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ StaticCap.standardCapWindow D),
      (Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ capSeamOpen →
      (S b).inclusion ((S b).witness.window
        ⟨(Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩) =
          E.oldOutput ((S b).collarOldPoint hOld x) ∧
      φ b ((Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
        (min (riemannianEDistOf E.terminal.metric
          (E.oldTerminal ((S b).collarOldPoint hOld x)) p) (N : ℝ≥0∞)).toReal) →
    (∀ (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D) (hx : ‖x.val‖ ≤ Neck.standardCapL),
      (S b).window x = (⟨finiteCapInclusion Neck.transitionEnd_pos hδ f
        (fun j => (hf j).injective) hdisj ⟨(eB b).val, ⟨x.val, hx⟩⟩, (eB b).property⟩ : Ret)) →
    ∃ Gfull : Qcap → ℝ,
      (∀ z : E.old, Gfull (show Ret from E.oldOutput z).val =
        (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p)
          (N : ℝ≥0∞)).toReal) ∧
      ∀ (b : Bidx) (x : {v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖v‖ ≤ Neck.standardCapL}),
        Gfull (finiteCapInclusion Neck.transitionEnd_pos hδ f
          (fun j => (hf j).injective) hdisj ⟨b.val, x⟩) = fcap (eB.symm b) x.val := by
  intro P ι _ precision hδ f hf hdisj hs R
  let : LocallyPathConnectedSpace P.Carrier :=
    originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  let Qcap := FiniteCapQuotient Neck.transitionEnd_pos hδ f
    (fun j => (hf j).injective) hdisj
  let Ret := finiteCapRetained Neck.transitionEnd_pos hδ f hf hdisj R
  let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Qcap := finiteCapQuotient_t2Space
    Neck.transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace
    Neck.transitionEnd_pos hδ f hf hdisj R).1
  dsimp only
  intro oRet a s E fixed D η m S hOld hD eB hOldRange p N fcap φ hinside hretained hcw
  classical
  have hL : 0 < Neck.standardCapL := Neck.transitionEnd_pos
  let capPoint (b : Bidx) (x : {v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖v‖ ≤ Neck.standardCapL}) : Ret :=
    ⟨finiteCapInclusion Neck.transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj ⟨b.val, x⟩, b.property⟩
  have hclosedWindow (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D)
      (hx : ‖x.val‖ ≤ Neck.standardCapL) :
      (S b).window x = capPoint (eB b) ⟨x.val, hx⟩ := hcw b x hx
  let oldScalar : Ret → ℝ := Function.extend E.oldOutput
    (fun z => (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p)
      (N : ℝ≥0∞)).toReal) (fun _ => 0)
  have holdScalar (z : E.old) : oldScalar (E.oldOutput z) =
      (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p)
        (N : ℝ≥0∞)).toReal := E.oldOutput_injective.extend_apply _ _ z
  let coreValue (x : cutCore f) : ℝ :=
    if hx : finiteCoreInclusion Neck.transitionEnd_pos hδ f
        (fun j => (hf j).injective) hdisj x ∈ (Ret : Set Qcap) then
      oldScalar ⟨finiteCoreInclusion Neck.transitionEnd_pos hδ f
        (fun j => (hf j).injective) hdisj x, hx⟩ else 0
  let capValue (x : IndexedCaps ι Neck.standardCapL) : ℝ :=
    if hb : cuttingSphereComponent hδ f hf hdisj x.1 ∈ R then
      fcap (eB.symm ⟨x.1, hb⟩) x.2.val else 0
  have hboundary (x : CuttingSpheres ι) :
      capValue (indexedCapBoundary Neck.transitionEnd_pos x) =
        coreValue (cuttingSphereAttachment hδ f (fun j => (hf j).injective) hdisj x) := by
    rcases x with ⟨idx, y⟩
    have hmembership :
        finiteCoreInclusion Neck.transitionEnd_pos hδ f
          (fun j => (hf j).injective) hdisj
          (cuttingSphereAttachment hδ f (fun j => (hf j).injective) hdisj ⟨idx, y⟩)
          ∈ (Ret : Set Qcap) ↔ cuttingSphereComponent hδ f hf hdisj idx ∈ R := by
      change ConnectedComponents.mk
        (cuttingSphereAttachment hδ f (fun j => (hf j).injective) hdisj ⟨idx, y⟩) ∈ R ↔ _
      rw [cuttingSphere_component_eq hδ f hf hdisj idx y]
    by_cases hidx : cuttingSphereComponent hδ f hf hdisj idx ∈ R
    · have hmem := hmembership.mpr hidx
      let b : E.RetainedBoundaryIndex := eB.symm ⟨idx, hidx⟩
      have hnorm : ‖Neck.standardCapL • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ = Neck.standardCapL := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, norm_eq_of_mem_sphere, mul_one]
      have hxwindow : Neck.standardCapL • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ StaticCap.standardCapWindow D := by
        change ‖Neck.standardCapL • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < D + 1
        rw [hnorm]
        linarith
      let xw : StaticCap.standardCapWindow D := ⟨Neck.standardCapL • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hxwindow⟩
      have hxcore : xw.val ∈ StaticCap.standardCapClosedCore := by
        simpa only [StaticCap.standardCapClosedCore, Metric.mem_closedBall, dist_zero_right]
          using hnorm.le
      let z₀ : StaticCap.neckRetainedCollar (S b).delta :=
        ⟨(y, 0), le_rfl, inv_pos.mpr (S b).neck.delta_pos⟩
      have hzwindow : (Neck.standardCapL + z₀.val.2) • (z₀.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈
          StaticCap.standardCapWindow D := by simpa only [z₀, add_zero] using hxwindow
      have hznear : (Neck.standardCapL + z₀.val.2) • (z₀.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ capSeamOpen := by
        change |‖(Neck.standardCapL + 0) • (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ - Neck.standardCapL| < 2 * capSeamWidth
        rw [add_zero, hnorm, sub_self, abs_zero]
        exact mul_pos (by norm_num) capSeamWidth_pos
      have hret : (S b).window xw = E.oldOutput ((S b).collarOldPoint hOld z₀) ∧
          φ b xw.val = (min (riemannianEDistOf E.terminal.metric
            (E.oldTerminal ((S b).collarOldPoint hOld z₀)) p) (N : ℝ≥0∞)).toReal := by
        have h := hretained b z₀ hzwindow hznear
        simp only [z₀, add_zero] at h
        exact h
      have hwin : (S b).window xw = capPoint ⟨idx, hidx⟩
          (radialCapBoundary Neck.transitionEnd_pos y) := by
        have h := hclosedWindow b xw hnorm.le
        simp only [b, eB.apply_symm_apply] at h
        exact h
      have hsame : (⟨finiteCoreInclusion Neck.transitionEnd_pos hδ f
            (fun j => (hf j).injective) hdisj
            (cuttingSphereAttachment hδ f (fun j => (hf j).injective) hdisj ⟨idx, y⟩),
          hmem⟩ : Ret) = (S b).window xw := by
        rw [hwin]
        apply Subtype.ext
        exact (finiteCapQuotient_coherence Neck.transitionEnd_pos hδ f
          (fun j => (hf j).injective) hdisj ⟨idx, y⟩).symm
      have hvalue : fcap b xw.val = oldScalar ((S b).window xw) := by
        calc
          _ = φ b xw.val := (hinside b xw.val xw.property hxcore).2.symm
          _ = _ := hret.2
          _ = oldScalar (E.oldOutput ((S b).collarOldPoint hOld z₀)) :=
            (holdScalar _).symm
          _ = _ := congrArg oldScalar hret.1.symm
      have h := hvalue.trans (congrArg oldScalar hsame.symm)
      simp only [capValue, coreValue, indexedCapBoundary, dite_eq_left hidx, dite_eq_left hmem]
      exact h
    · have hmem := mt hmembership.mp hidx
      simp only [capValue, coreValue, indexedCapBoundary, dite_eq_right hidx, dite_eq_right hmem]
  have hex := exists_lift_finiteCapQuotient
    Neck.transitionEnd_pos hδ f hf hdisj
    coreValue capValue hboundary
  obtain ⟨Gfull, hGcore, hGcap⟩ := hex
  let G : Ret → ℝ := fun y => Gfull y.val
  have hGold (z : E.old) : G (E.oldOutput z) =
      (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p)
        (N : ℝ≥0∞)).toReal := by
    have hzrange : E.oldOutput z ∈ range (finiteRetainedCoreInclusion
        Neck.transitionEnd_pos hδ f hf hdisj R) := hOldRange ▸ mem_range_self z
    obtain ⟨x, hx⟩ := hzrange
    have hmem : finiteCoreInclusion Neck.transitionEnd_pos hδ f
        (fun j => (hf j).injective) hdisj x.val ∈ (Ret : Set Qcap) := x.property
    calc
      G (E.oldOutput z) = G (finiteRetainedCoreInclusion
          Neck.transitionEnd_pos hδ f hf hdisj R x) := congrArg G hx.symm
      _ = coreValue x.val := hGcore x.val
      _ = oldScalar (finiteRetainedCoreInclusion
          Neck.transitionEnd_pos hδ f hf hdisj R x) := dite_eq_left hmem
      _ = oldScalar (E.oldOutput z) := congrArg oldScalar hx
      _ = _ := holdScalar z
  have hGcapPoint (b : Bidx) (x : {v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖v‖ ≤ Neck.standardCapL}) :
      G (capPoint b x) = fcap (eB.symm b) x.val := by
    change Gfull (finiteCapInclusion Neck.transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj ⟨b.val, x⟩) = _
    rw [hGcap]
    exact dite_eq_left b.property
  exact ⟨Gfull, fun z => hGold z, fun b x => hGcapPoint b x⟩

theorem exists_uniform_finite_output_distance_scalar :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ (P : ThreeManifold.EventData.OrientedThreeStage.{u}) {ι : Type} [Fintype ι] {precision : ι → ℝ}
        (hδ : ∀ j, 0 < precision j)
        (f : ∀ j : ι, bufferedCylinder (precision j) → P.Carrier)
        (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
        (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
        (hs : ∀ j, IsLocalDiffeomorph StaticCap.NeckCylinderModel Background.ThreeModel ∞ (f j))
        (R : Set (ConnectedComponents (cutCore f))) (c : ℝ) (hc : 4 ≤ c),
      letI : LocallyPathConnectedSpace P.Carrier :=
        originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
      let Qcap := FiniteCapQuotient Neck.transitionEnd_pos hδ f
        (fun j => (hf j).injective) hdisj
      let Ret := finiteCapRetained Neck.transitionEnd_pos hδ f hf hdisj R
      let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
      letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
        finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj
      letI : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
        finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs
      letI : T2Space Qcap := finiteCapQuotient_t2Space
        Neck.transitionEnd_pos hδ f hf hdisj
      letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace
        Neck.transitionEnd_pos hδ f hf hdisj R).1
      ∀ (oRet : SmoothOrientation Background.ThreeModel Ret) {a s : ℝ}
        (E : EventData.MetricCutCapEvent P (ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) a s)
        {fixed : StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ}
        (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m η b),
      E.old = E.transition.trace.retainedCore →
      (∀ b, (S b).witness.HasRadialCoordinates) →
      (∀ b, (S b).hasCanonicalWindow) → η ≤ 1 / 2 → Neck.standardCapL + 1 ≤ D →
      ∀ (xB : Bidx → E.incoming.terminalRegularOpen) (kB : Bidx → ℕ)
        (d : ∀ b : Bidx, normalizedDatum E.terminal.metric (xB b)
          (c * precision b.val.1) (kB b))
        (w : ∀ b : Bidx, StandardCap.CanonicalStaticInsertionWitness (d b)
          fixed.collarLength fixed.collar_pos D m η)
        (eB : E.RetainedBoundaryIndex ≃ Bidx),
      range E.oldOutput = range (finiteRetainedCoreInclusion
        Neck.transitionEnd_pos hδ f hf hdisj R) →
      (∀ (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D),
        (S b).window x = finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
          Neck.transitionEnd_pos hδ f hf hdisj hs R c hc (eB b) ((w (eB b)).window x)) →
      E.HasUniformDistanceScalar C := by
  have hglue := exists_uniform_local_physical_scalar_glue_on_closed_core.{u}
  obtain ⟨C, hC, hphysical⟩ := hglue
  refine ⟨C, hC, ?_⟩
  intro P ι _ precision hδ f hf hdisj hs R c hc
  let : LocallyPathConnectedSpace P.Carrier :=
    originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  let Qcap := FiniteCapQuotient Neck.transitionEnd_pos hδ f
    (fun j => (hf j).injective) hdisj
  let Ret := finiteCapRetained Neck.transitionEnd_pos hδ f hf hdisj R
  let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
    finrank_threeSpace_eq_three Neck.transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Qcap := finiteCapQuotient_t2Space
    Neck.transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace
    Neck.transitionEnd_pos hδ f hf hdisj R).1
  dsimp only
  intro oRet a s E fixed D η m S hOld hcoordinates hcanonical hη hD xB kB d w eB
    hOldRange hwindow p N
  classical
  have hL : 0 < Neck.standardCapL := Neck.transitionEnd_pos
  let capPoint (b : Bidx) (x : {v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖v‖ ≤ Neck.standardCapL}) : Ret :=
    ⟨finiteCapInclusion Neck.transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj ⟨b.val, x⟩, b.property⟩
  have hclosedWindow (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D)
      (hx : ‖x.val‖ ≤ Neck.standardCapL) :
      (S b).window x = capPoint (eB b) ⟨x.val, hx⟩ :=
    fods_closed_window P hδ f hf hdisj hs R c hc oRet E S xB kB d w eB hwindow b x hx
  choose fcap φ _hfcap hinside hretained hlocal using fun b : E.RetainedBoundaryIndex =>
    hphysical (S b) hOld (hcoordinates b) (hcanonical b) hη hD p N
  have hbd := fods_boundary_scalar P hδ f hf hdisj hs R oRet E S
    hOld hD eB hOldRange p N fcap φ hinside hretained hclosedWindow
  obtain ⟨Gfull, hGoldFull, hGcapFull⟩ := hbd
  let G : Ret → ℝ := fun y => Gfull y.val
  have hGold (z : E.old) : G (E.oldOutput z) =
      (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p)
        (N : ℝ≥0∞)).toReal := hGoldFull z
  have hGcapPoint (b : Bidx) (x : {v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖v‖ ≤ Neck.standardCapL}) :
      G (capPoint b x) = fcap (eB.symm b) x.val := hGcapFull b x
  have hGclosed (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D)
      (hx : ‖x.val‖ ≤ Neck.standardCapL) : G ((S b).window x) = φ b x.val := by
    rw [hclosedWindow b x hx, hGcapPoint, eB.symm_apply_apply]
    exact (hinside b x.val x.property (by
      simpa only [StaticCap.standardCapClosedCore, Metric.mem_closedBall, dist_zero_right] using hx)).2.symm
  have hGcollar (b : E.RetainedBoundaryIndex) (x₀ x : StaticCap.standardCapWindow D)
      (hx₀ : ‖x₀.val‖ ≤ Neck.standardCapL) (hx : x.val ∈ Metric.ball x₀.val capSeamWidth)
      (hout : Neck.standardCapL < ‖x.val‖) : G ((S b).window x) = φ b x.val :=
    fods_collar_value (S b) hOld p N G (φ b) hGold (hretained b) x₀ x hx₀ hx hout
  have hGloc (q : Ret) : ∃ U : Opens Ret, q ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z := by
    by_cases hq : q ∈ interior (range E.oldOutput)
    · obtain ⟨U, hqU, hU⟩ := local_distance_scalar_bound_on_old_interior E p N G hGold q hq
      refine ⟨U, hqU, fun y hy z hz => (hU y hy z hz).trans ?_⟩
      calc
        _ = (1 : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z := (one_mul _).symm
        _ ≤ _ := mul_le_mul' (ENNReal.coe_le_coe.mpr hC) le_rfl
    · have hqcap : q ∈ (interior (range (finiteRetainedCoreInclusion
          Neck.transitionEnd_pos hδ f hf hdisj R)))ᶜ := by
        rwa [← hOldRange]
      rw [finiteRetained_compl_interior_core Neck.transitionEnd_pos hδ f hf hdisj R]
        at hqcap
      obtain ⟨bidx, x, hxq⟩ := mem_iUnion.mp hqcap
      let b : E.RetainedBoundaryIndex := eB.symm bidx
      have hxwindow : x.val ∈ StaticCap.standardCapWindow D := by
        change ‖x.val‖ < D + 1
        have hxn : ‖x.val‖ ≤ Neck.standardCapL := x.property
        linarith
      let x₀ : StaticCap.standardCapWindow D := ⟨x.val, hxwindow⟩
      have hx₀ : ‖x₀.val‖ ≤ Neck.standardCapL := x.property
      have hcenter : (S b).window x₀ = q := by
        rw [hclosedWindow b x₀ x.property]
        simp only [b, eB.apply_symm_apply]
        exact hxq
      have hGeq : ∀ x : StaticCap.standardCapWindow D, x.val ∈ Metric.ball x₀.val capSeamWidth →
          G ((S b).window x) = φ b x.val := by
        intro x hxball
        by_cases hxcore : ‖x.val‖ ≤ Neck.standardCapL
        · exact hGclosed b x hxcore
        · exact hGcollar b x₀ x hx₀ hxball (lt_of_not_ge hxcore)
      obtain ⟨U, hU, hUloc⟩ := fods_local_patch (S b) C G (φ b) x₀ (hlocal b x₀ hx₀) hGeq
      exact ⟨U, hcenter ▸ hU, hUloc⟩
  exact ⟨G, hGold, fods_global_of_local E.outputMetric G C hC hGloc⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
