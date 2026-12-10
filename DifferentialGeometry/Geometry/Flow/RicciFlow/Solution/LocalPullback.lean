module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.OpenCover
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Analysis.Matrix.Continuity
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

noncomputable section

section

open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {D : Analysis.TimeInterval.RealTimeInterval}

def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (p : M → N)
    (hp : IsLocalDiffeomorph I J ∞ p) : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
  { metric := fun t => localPullMetric (S.metric t) p hp }

omit [FiniteDimensional ℝ F] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_metric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (p : M → N)
    (hp : IsLocalDiffeomorph I J ∞ p) (t : ℝ) :
    (S.localPullback p hp).metric t = localPullMetric (S.metric t) p hp := rfl

variable [T2Space N] [I.Boundaryless] [J.Boundaryless]

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_scalar
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (p : M → N)
    (hp : IsLocalDiffeomorph I J ∞ p) (t : ℝ) (x : M) :
    (S.localPullback p hp).scalar t x = S.scalar t (p x) := by
  exact metricScalarAt_localPull (S.metric t) p hp x

end DifferentialGeometry.RicciFlow

end

section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]

theorem IsSolutionOn.localPullback {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)}
    (hS : IsSolutionOn S D) (p : M → N) (hp : IsLocalDiffeomorph I J ∞ p) :
    IsSolutionOn (S.localPullback p hp) D := by
  classical
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  choose Φ hΦmem hΦeq using fun x => hp x
  let U (x : M) : Opens M := ⟨(Φ x).source,(Φ x).open_source⟩
  apply isSolutionOn_of_open_cover (fun t => localPullMetric (S.metric t) p hp) U
    (fun x => ⟨x,hΦmem x⟩)
  intro x
  let e := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo (Φ x) (U := U x) (show (U x : Set M) ⊆ (Φ x).source from Subset.rfl)
  let V' : Opens N := ⟨(Φ x) '' (U x : Set M),
    DifferentialGeometry.image_opens_isOpen (Φ x) (show (U x : Set M) ⊆ (Φ x).source from Subset.rfl)⟩
  let : SigmaCompactSpace V' := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen J V'.isOpen)
  have heq (t : ℝ) : ((solutionOnRestrictOpen S V').pullback e).metric t =
      (localPullMetric (S.metric t) p hp).restrictOpen (U x) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    change (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((S.metric t).restrictOpen V') e).inner y v w = _
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    change (S.metric t).inner ((Φ x) (y : M))
      (mfderiv I J (e : U x → V') y v) (mfderiv I J (e : U x → V') y w) =
      (localPullMetric (S.metric t) p hp).inner (y : M) v w
    have hgerm : p =ᶠ[𝓝 (y : M)] (Φ x : M → N) :=
      Filter.eventuallyEq_of_mem ((Φ x).open_source.mem_nhds y.property) (hΦeq x)
    have hdv := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo (Φ x)
      (show (U x : Set M) ⊆ (Φ x).source from Subset.rfl) y v
    have hdw := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo (Φ x)
      (show (U x : Set M) ⊆ (Φ x).source from Subset.rfl) y w
    calc
      _ = (S.metric t).inner ((Φ x) (y : M))
          (mfderiv I J (Φ x : M → N) (y : M) v)
          (mfderiv I J (Φ x : M → N) (y : M) w) :=
        congrArg₂ (fun V W => (S.metric t).inner ((Φ x) (y : M)) V W) hdv hdw
      _ = (S.metric t).inner (p (y : M))
          (mfderiv I J p (y : M) v) (mfderiv I J p (y : M) w) := by
        rw [hgerm.eq_of_nhds, hgerm.mfderiv_eq]
        rfl
      _ = _ := (localPullMetric_inner (S.metric t) p hp (y : M) v w).symm
  exact (IsSolutionOn.pullback (solutionOnRestrictOpen S V')
    (isSolutionOn_restrictOpen S hS V') e).congr_metric (fun t _ => heq t)

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false
noncomputable section

open Bundle Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_chartGramMatrix_joint_contMDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (p : M → N)
    (hp : IsLocalDiffeomorph I J ∞ p) (A : Set ℝ)
    (hg : ∀ (y₀ : N) (i j : Fin (Module.finrank ℝ F)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞
        (fun q : ℝ × N => chartGramMatrix (S.metric q.1) y₀ q.2 i j)
        (A ×ˢ (trivializationAt F (TangentSpace J) y₀).baseSet))
    (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => chartGramMatrix
        ((S.localPullback p hp).metric q.1) x₀ q.2 i j)
      (A ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)
  have hj := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on S.metric A hg
  exact DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback S.metric A hj
    (fun t => (S.localPullback p hp).metric t) p hp.contMDiff
    (fun _ _ x v w => localPullMetric_inner _ p hp x v w) x₀ i j

end DifferentialGeometry.RicciFlow
