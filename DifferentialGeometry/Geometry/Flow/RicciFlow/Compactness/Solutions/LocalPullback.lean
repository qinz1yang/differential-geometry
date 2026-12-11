module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Solutions

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

theorem exists_local_solution_of_partialDiffeomorph
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N))
    (hS : IsSolutionOn S D) (Phi : PartialDiffeomorph I I M N ∞)
    (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source) :
    ∃ S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U), IsSolutionOn S' D ∧
      ∀ t (x : U) (v w : TangentSpace I x),
        (S'.metric t).inner x v w =
          (S.metric t).inner (Phi x)
            (mfderiv I I Phi x v) (mfderiv I I Phi x w) := by
  let V : TopologicalSpace.Opens N :=
    ⟨(Phi : M → N) '' (U : Set M), image_opens_isOpen Phi hU⟩
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  let e : U ≃ₘ⟮I, I⟯ V := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU
  let S' := solutionOnPullback (solutionOnRestrictOpen S V) e
  refine ⟨S', isSolutionOn_pullback _ (isSolutionOn_restrictOpen S hS V) e, ?_⟩
  intro t x v w
  change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((S.metric t).restrictOpen V) e).inner x v w = _
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
  exact congrArg₂ (fun v' w' => (S.metric t).inner (Phi (x : M)) v' w')
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x v)
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x w)

theorem exists_local_solution_of_pullback
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N))
    (hS : IsSolutionOn (I := I) S D)
    (Phi : PartialDiffeomorph I I M N ∞)
    (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmet : ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
      (g t).inner x v w = (S.metric t).inner (Phi x)
        (mfderiv I I (Phi : M → N) x v) (mfderiv I I (Phi : M → N) x w)) :
    ∃ S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U),
      IsSolutionOn (I := I) S' D ∧
      ∀ t : ℝ, S'.metric t = (g t).restrictOpen (I := I) U := by
  obtain ⟨S', hS', hmetric⟩ := exists_local_solution_of_partialDiffeomorph S hS Phi U hU
  refine ⟨S', hS', ?_⟩
  intro t
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact (hmetric t x v w).trans (hmet t (x : M) x.property v w).symm


end DifferentialGeometry.RicciFlow.Compactness.Solutions
