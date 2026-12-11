module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Compact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.NonnegativeRicci
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.VectorBundle.Constructions

public section

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

theorem ricci_flow_pullback_eq_of_initial_isometry
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico a b ×ˢ (Set.univ : Set M)))
    (hpde : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        (-2 * ricciTensor (g t) x v w) (Ici a) t)
    (Φ : M ≃ₘ⟮I, I⟯ M) (hinit : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g a) Φ = g a) :
    ∀ t ∈ Ico a b, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g t) Φ = g t := by
  have hpullgram := DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback g (Ico a b) hjoint
    (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g t) Φ) Φ Φ.contMDiff
    (fun t _ x v w => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (g t) Φ x v w)
  have hpulljoint := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g t) Φ) (Ico a b) hpullgram
  apply ricci_flow_forward_unique_of_joint_contMDiffOn
    (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g t) Φ) g hab
    hpulljoint hjoint ?_ hpde hinit
  intro t ht x v w
  simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback] using
    hpde t ht (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w)

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem ricci_flow_pullback_eq_on_slab_of_initial_isometry
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) (S.metric a) 0)
    (Phi : M ≃ₘ⟮I, I⟯ M)
    (hinitial : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric a) Phi = S.metric a) :
    ∀ t ∈ Icc a b, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi = S.metric t := by
  have hcurvPull : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S ((S.pullback Phi).metric t) x 4 ((S.pullback Phi).rm04 t x) ≤ K := by
    obtain ⟨K, hK, h⟩ := hcurv
    refine ⟨K, hK, fun t ht x => ?_⟩
    change normSq0S (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi) x 4
      (metricRm04At (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi) x) ≤ K
    rw [riemannNormSq_cross]
    exact h t ht (Phi x)
  have he := forward_unique_on_slab_of_ricci_nonnegative S (S.pullback Phi)
    hS (hS.pullback S Phi) hbuffer hab hslab hreg hcomplete
    (RiemannianMetricComplete.pullbackCross _ Phi hcomplete)
    hcurv hcurvPull hRic hinitial.symm
  exact fun t ht => (he t ht).symm

end DifferentialGeometry.RicciFlow
