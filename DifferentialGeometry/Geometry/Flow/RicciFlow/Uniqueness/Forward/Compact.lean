import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.Higher
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.SmoothSolutions
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.FiniteArrayNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivativeBounds
import DifferentialGeometry.Topology.Manifold.ModelWithCorners
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Metric.SolutionBasic

noncomputable section

open Bundle Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

section InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

private theorem compact_ricci_flow_unique_inner_product
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (h1smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h2smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => Tensor.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h1pde : ∀ t ∈ Set.Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g₁ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₁ t) x v w) (Set.Ici a) t)
    (h2pde : ∀ t ∈ Set.Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g₂ s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g₂ t) x v w) (Set.Ici a) t)
    (h0 : g₁ a = g₂ a) :
    ∀ t ∈ Set.Ico a b, g₁ t = g₂ t := by
  exact forward_unique_of_gram (I := I) g₁ g₂ hab
    h1smooth h2smooth h1pde h2pde h0
    (forwardUniquenessSlab_of_gram (I := I) g₁ g₂ h1smooth h2smooth h1pde h2pde)
    (energyEdgeCont (I := I) g₁ g₂ hab h1smooth h2smooth)

end InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

theorem ricci_flow_forward_unique_of_joint_contMDiffOn
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (h1smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g₁ p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico a b ×ˢ (Set.univ : Set M)))
    (h2smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g₂ p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico a b ×ˢ (Set.univ : Set M)))
    (h1pde : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g₁ s).inner x v w)
        (-2 * ricciTensor (g₁ t) x v w) (Ici a) t)
    (h2pde : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g₂ s).inner x v w)
        (-2 * ricciTensor (g₂ t) x v w) (Ici a) t)
    (hinit : g₁ a = g₂ a) : ∀ t ∈ Ico a b, g₁ t = g₂ t := by
  by_cases hE : Module.finrank ℝ E = 0
  · let _ : Subsingleton E := Module.finrank_zero_iff.mp hE
    intro t ht
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    let _ : Subsingleton (TangentSpace I x) := by unfold TangentSpace; infer_instance
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv]
    simp
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hE⟩
    let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
        (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
    let J := I.transContinuousLinearEquiv e
    let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
    let k₁ : ℝ → SmoothRiemannianMetric J M := fun t => (g₁ t).transContinuousLinearEquiv e
    let k₂ : ℝ → SmoothRiemannianMetric J M := fun t => (g₂ t).transContinuousLinearEquiv e
    let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
      ⟨by simpa using (NeZero.ne (Module.finrank ℝ E))⟩
    have hk₁ := chartGramMatrix_joint_contMDiffOn_of_pullback g₁ (Ico a b) h1smooth k₁
      Φ.symm Φ.symm.contMDiff (fun t _ x v w =>
        Diffeomorph.pullbackMetricCross_inner (g₁ t) Φ.symm x v w)
    have hk₂ := chartGramMatrix_joint_contMDiffOn_of_pullback g₂ (Ico a b) h2smooth k₂
      Φ.symm Φ.symm.contMDiff (fun t _ x v w =>
        Diffeomorph.pullbackMetricCross_inner (g₂ t) Φ.symm x v w)
    have hp₁ : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace J x,
        HasDerivWithinAt (fun s : ℝ => (k₁ s).inner x v w)
          (-2 * ricciTensor (k₁ t) x v w) (Ici a) t := by
      intro t ht x v w
      change HasDerivWithinAt
        (fun s => (Diffeomorph.pullbackMetricCross (g₁ s) Φ.symm).inner x v w)
        (-2 * ricciTensor (Diffeomorph.pullbackMetricCross (g₁ t) Φ.symm) x v w) (Ici a) t
      simpa only [Diffeomorph.pullbackMetricCross_inner,
        DifferentialGeometry.CheegerGromovCompactness.ricciTensor_cross] using
        h1pde t ht (Φ.symm x) (mfderiv J I Φ.symm x v) (mfderiv J I Φ.symm x w)
    have hp₂ : ∀ t ∈ Ico a b, ∀ x : M, ∀ v w : TangentSpace J x,
        HasDerivWithinAt (fun s : ℝ => (k₂ s).inner x v w)
          (-2 * ricciTensor (k₂ t) x v w) (Ici a) t := by
      intro t ht x v w
      change HasDerivWithinAt
        (fun s => (Diffeomorph.pullbackMetricCross (g₂ s) Φ.symm).inner x v w)
        (-2 * ricciTensor (Diffeomorph.pullbackMetricCross (g₂ t) Φ.symm) x v w) (Ici a) t
      simpa only [Diffeomorph.pullbackMetricCross_inner,
        DifferentialGeometry.CheegerGromovCompactness.ricciTensor_cross] using
        h2pde t ht (Φ.symm x) (mfderiv J I Φ.symm x v) (mfderiv J I Φ.symm x w)
    have hkinit : k₁ a = k₂ a := congrArg (fun g => g.transContinuousLinearEquiv e) hinit
    have hunique := compact_ricci_flow_unique_inner_product k₁ k₂ hab hk₁ hk₂ hp₁ hp₂ hkinit
    intro t ht
    have h := congrArg (fun g => Diffeomorph.pullbackMetricCross g Φ) (hunique t ht)
    simpa only [k₁, k₂, Φ, SmoothRiemannianMetric.pullback_transContinuousLinearEquiv] using h

theorem metric_eq_on_Ico_of_initial_of_compact
    {D₁ D₂ : RealTimeInterval} (S₁ : SolutionOn (I := I) (M := M) D₁)
    (hS₁ : IsSolutionOn S₁) (S₂ : SolutionOn (I := I) (M := M) D₂)
    (hS₂ : IsSolutionOn S₂) {a b : ℝ} (hab : a < b)
    (hreg₁ : Ico a b ⊆ D₁.regular) (hreg₂ : Ico a b ⊆ D₂.regular)
    (hinit : S₁.family.metric a = S₂.family.metric a) :
    ∀ t ∈ Ico a b, S₁.family.metric t = S₂.family.metric t := by
  apply ricci_flow_forward_unique_of_joint_contMDiffOn S₁.family.metric S₂.family.metric hab
  · intro p hp
    exact (hS₁.smoothMetric.metricCLMSmoothAt
      (D₁.regular_isOpen.mem_nhds (hreg₁ hp.1))).contMDiffWithinAt
  · intro p hp
    exact (hS₂.smoothMetric.metricCLMSmoothAt
      (D₂.regular_isOpen.mem_nhds (hreg₂ hp.1))).contMDiffWithinAt
  · intro t ht x v w
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      (metricDerivAt S₁ hS₁ ⟨t, hreg₁ ht⟩ x v w).hasDerivWithinAt (s := Ici a)
  · intro t ht x v w
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      (metricDerivAt S₂ hS₂ ⟨t, hreg₂ ht⟩ x v w).hasDerivWithinAt (s := Ici a)
  · exact hinit

end DifferentialGeometry.RicciFlow
