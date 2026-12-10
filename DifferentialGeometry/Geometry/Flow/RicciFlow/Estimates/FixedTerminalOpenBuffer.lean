module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_fixed_open_terminal_buffer
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf (S.metric 0) p R))
    (J : Set ℝ) (B : ℕ → ℝ)
    (hjets : ∀ k : ℕ, ∀ s ∈ J,
      ∀ y ∈ riemannianClosedBallOf (S.metric 0) p (R/4),
        curvDerivNorm k (S.metric s) y ≤ B k) :
    ∃ V : Opens M,
      (V : Set M) = riemannianBallOf (S.metric 0) p (R/4) ∧
      p ∈ V ∧ IsCompact (closure (V : Set M)) ∧
      closure (V : Set M) ⊆ riemannianClosedBallOf (S.metric 0) p (R/4) ∧
      letI : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
      let T := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen S V
      IsSolutionOn T D ∧
      (∀ s : ℝ, T.metric s = (S.metric s).restrictOpen V) ∧
      ∀ k : ℕ, ∀ s ∈ J, ∀ y : V,
        curvDerivNorm k (T.metric s) y ≤ B k := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let V : Opens M := ⟨riemannianBallOf (S.metric 0) p (R/4),
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric 0) p)
      continuous_const⟩
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  have hsub : (V : Set M) ⊆ riemannianClosedBallOf (S.metric 0) p (R/4) := by
    intro y hy
    change riemannianEDistOf (S.metric 0) p y < ENNReal.ofReal (R/4) at hy
    change riemannianEDistOf (S.metric 0) p y ≤ ENNReal.ofReal (R/4)
    exact hy.le
  have hclosure : closure (V : Set M) ⊆
      riemannianClosedBallOf (S.metric 0) p (R/4) :=
    closure_minimal hsub (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  have hsmall : IsCompact (riemannianClosedBallOf (S.metric 0) p (R/4)) :=
    hcompact.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (riemannianClosedBallOf_mono _ _ (by linarith : R/4 ≤ R))
  have hp : p ∈ V := by
    change riemannianEDistOf (S.metric 0) p p < ENNReal.ofReal (R/4)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨V,rfl,hp,hsmall.of_isClosed_subset isClosed_closure hclosure,hclosure,?_,?_,?_⟩
  · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen S hS V
  · intro s
    rfl
  · intro k s hs y
    change curvDerivNorm k ((S.metric s).restrictOpen V) y ≤ B k
    rw [curvDerivNorm_restrictOpen]
    exact hjets k s hs y.val (hsub y.property)

end DifferentialGeometry.RicciFlow
