module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapBoundaryChord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckAnnulusControlPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapCoordinates
public import DifferentialGeometry.Topology.MetricSpace.BallPasting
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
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

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold Function
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace NormalizedNeck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}
  (N : NormalizedNeck g δ k)

def truncatedAnnulusDistance (p : M) (R : ℝ≥0) (x : ThreeSpace) : ℝ :=
  (min (riemannianEDistOf g (N.annulusPoint x) p) (R : ℝ≥0∞)).toReal

theorem truncatedAnnulusDistance_lipschitzOn (p : M) (R : ℝ≥0)
    {x₀ : ThreeSpace} (hx₀ : ‖x₀‖ = Neck.StandardCap.standardCapL) :
    LipschitzOnWith N.annulusDerivativeConstant (N.truncatedAnnulusDistance p R)
      (Metric.ball x₀ Neck.capSeamWidth) := by
  intro x hx y hy
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  let : RiemannianBundle (TangentSpace ThreeModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (TangentSpace ThreeModel : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric ThreeModel M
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
variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
  (S : E.PresentedStaticCap fixed D m η b)

private local instance terminalSigmaCompact : SigmaCompactSpace E.incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      E.incoming.terminalRegularOpen.isOpen)

def collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (x : neckRetainedCollar S.delta) : E.old :=
  ⟨(S.retainedPoint x).val, hOld.symm ▸ (S.retainedPoint x).property⟩

theorem oldTerminal_collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (x : neckRetainedCollar S.delta) (hx : x.val ∈ neckBuffer S.delta) :
    E.oldTerminal (S.collarOldPoint hOld x) = S.neck.chart ⟨x.val, hx⟩ := by
  apply Subtype.ext
  rw [E.oldTerminal_eq]
  exact S.retained_point_eq x hx

theorem oldOutput_collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (x : neckRetainedCollar S.delta) :
    E.oldOutput (S.collarOldPoint hOld x) = S.inclusion (S.witness.retained x) :=
  Sum.inl.inj ((E.oldOutput_eq (S.collarOldPoint hOld x)).symm.trans (S.retained_eq x))

theorem window_collarOldPoint (hOld : E.old = E.transition.trace.retainedCore)
    (hcoord : S.witness.HasRadialCoordinates) (x : neckRetainedCollar S.delta)
    (hx : (Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ standardCapWindow D) :
    S.inclusion (S.witness.window
      ⟨(Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace), hx⟩) =
        E.oldOutput (S.collarOldPoint hOld x) := by
  rw [hcoord.2 x hx, S.oldOutput_collarOldPoint hOld x]

theorem exists_local_scalar_glue (p : E.incoming.terminalRegularOpen) (R : ℝ≥0) :
    ∃ (f φ : ThreeSpace → ℝ),
      LipschitzWith S.boundaryExtensionConstant f ∧
      (∀ x ∈ standardCapClosedCore, φ x = f x) ∧
      (∀ x, Neck.StandardCap.standardCapL ≤ ‖x‖ → φ x = S.neck.truncatedAnnulusDistance p R x) ∧
      ∀ x₀ : ThreeSpace, ‖x₀‖ = Neck.StandardCap.standardCapL →
        LipschitzOnWith (S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant)
          φ (Metric.ball x₀ Neck.capSeamWidth) := by
  classical
  obtain ⟨f, hf, hboundary⟩ := S.exists_boundary_distance_extension p R
  let exterior := S.neck.truncatedAnnulusDistance p R
  have hseam : EqOn f exterior (Metric.sphere (0 : ThreeSpace) Neck.StandardCap.standardCapL) := by
    intro x hx
    have hnorm : ‖x‖ = Neck.StandardCap.standardCapL := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    have hL : 0 < Neck.StandardCap.standardCapL := by
      rw [Neck.StandardCap.standardCapL_eq_transitionEnd]
      exact StandardCap.transitionEnd_pos
    let y : Sphere 2 := (Neck.capRadialCoordinates x).1
    have hcoord : capBoundaryCoordinate y = x := by
      change Neck.StandardCap.standardCapL • (DifferentialGeometry.Topology.Manifold.sphereDirection
        (Classical.choice (inferInstance : Nonempty (Sphere 2))) x : ThreeSpace) = x
      rw [← hnorm]
      exact DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection _
        (norm_pos_iff.mp (hnorm.symm ▸ hL))
    rw [← hcoord, hboundary]
    dsimp only [exterior, NormalizedNeck.truncatedAnnulusDistance, capBoundaryCoordinate]
    rw [S.neck.annulusPoint_boundary]
  let φ := (Metric.closedBall (0 : ThreeSpace) Neck.StandardCap.standardCapL).piecewise f exterior
  refine ⟨f, φ, hf, ?_, ?_, ?_⟩
  · intro x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  · intro x hx
    by_cases hmem : x ∈ Metric.closedBall (0 : ThreeSpace) Neck.StandardCap.standardCapL
    · have heq : ‖x‖ = Neck.StandardCap.standardCapL := le_antisymm
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hmem) hx
      exact (Set.piecewise_eq_of_mem _ _ _ hmem).trans
        (hseam (by simpa only [Metric.mem_sphere, dist_zero_right] using heq))
    · exact Set.piecewise_eq_of_notMem _ _ _ hmem
  · intro x₀ hx₀
    apply DifferentialGeometry.Analysis.lipschitzOnWith_piecewise_closedBall_of_eqOn_sphere
      (convex_ball x₀ Neck.capSeamWidth)
    · exact hf.lipschitzOnWith
    · exact (S.neck.truncatedAnnulusDistance_lipschitzOn p R hx₀).mono inter_subset_left
    · exact hseam.mono inter_subset_right

theorem exists_local_scalar_glue_on_cap
    (hOld : E.old = E.transition.trace.retainedCore)
    (hcoord : S.witness.HasRadialCoordinates)
    (p : E.incoming.terminalRegularOpen) (R : ℝ≥0) :
    ∃ (f φ : ThreeSpace → ℝ),
      LipschitzWith S.boundaryExtensionConstant f ∧
      (∀ (x : ThreeSpace) (hx : x ∈ standardCapWindow D) (hc : x ∈ standardCapClosedCore),
        S.inclusion (S.witness.window ⟨x, hx⟩) =
          S.inclusion (S.witness.capChart ⟨x, hc⟩) ∧ φ x = f x) ∧
      (∀ (x : neckRetainedCollar S.delta)
        (hx : (Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ standardCapWindow D),
        (Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ capSeamOpen →
        S.inclusion (S.witness.window
          ⟨(Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace), hx⟩) =
            E.oldOutput (S.collarOldPoint hOld x) ∧
        φ ((Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace)) =
          (min (riemannianEDistOf E.terminal.metric
            (E.oldTerminal (S.collarOldPoint hOld x)) p) (R : ℝ≥0∞)).toReal) ∧
      ∀ x₀ : ThreeSpace, ‖x₀‖ = Neck.StandardCap.standardCapL →
        LipschitzOnWith (S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant)
          φ (Metric.ball x₀ Neck.capSeamWidth) := by
  obtain ⟨f, φ, hf, hinside, houtside, hlocal⟩ := S.exists_local_scalar_glue p R
  refine ⟨f, φ, hf, ?_, ?_, hlocal⟩
  · intro x hx hc
    exact ⟨congrArg S.inclusion (hcoord.1 x hx hc), hinside x hc⟩
  · intro x hx hnear
    refine ⟨S.window_collarOldPoint hOld hcoord x hx, ?_⟩
    have hL : 0 < Neck.StandardCap.standardCapL := by
      rw [Neck.StandardCap.standardCapL_eq_transitionEnd]
      exact StandardCap.transitionEnd_pos
    have hr : 0 < Neck.StandardCap.standardCapL + x.val.2 := add_pos_of_pos_of_nonneg hL x.property.1
    have hnorm : ‖(Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace)‖ =
        Neck.StandardCap.standardCapL + x.val.2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
    have hbuffer : x.val ∈ neckBuffer S.delta := by
      have hp := inv_pos.mpr S.neck.delta_pos
      constructor <;> linarith [x.property.1, x.property.2]
    rw [houtside _ (by rw [hnorm]; linarith [x.property.1])]
    dsimp only [NormalizedNeck.truncatedAnnulusDistance]
    rw [S.neck.annulusPoint_retained x hnear hbuffer,
      S.oldTerminal_collarOldPoint hOld x hbuffer]

end MetricCutCapEvent.PresentedStaticCap
end DifferentialGeometry.RicciFlow.Surgery.Topology
