module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth
public import DifferentialGeometry.Geometry.Connection.ChartBridge.CovariantDerivativeCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Basic
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointGramRegularity
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldComponents
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGramInner
public import DifferentialGeometry.Geometry.TensorField.Smoothness
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricJointSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Curvature.RiemannDifferenceJointSmoothness

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffAt metricDiffAt_apply metricDiffSq metricDiffSq_def)

open Bundle _root_.Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold _root_.Topology ContDiff BigOperators Matrix

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

section JointInvGram

variable (g : ℝ → SmoothRiemannianMetric I M)




end JointInvGram


omit [T2Space M] [CompactSpace M] in
private theorem prodOpen_nhdsWithin {S : Set M} (hS : IsOpen S) {x₀ : M} (hx₀ : x₀ ∈ S)
    (J : Set ℝ) (t : ℝ) :
    J ×ˢ S ∈ 𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) := by
  have hset : (J ×ˢ (Set.univ : Set M)) ∩ ((fun p : ℝ × M => p.2) ⁻¹' S) = J ×ˢ S := by
    ext p
    simp [Set.mem_prod]
  have hopen : ((fun p : ℝ × M => p.2) ⁻¹' S) ∈ nhds ((t, x₀) : ℝ × M) :=
    (hS.preimage continuous_snd).mem_nhds hx₀
  have h := inter_mem_nhdsWithin (J ×ˢ (Set.univ : Set M)) (a := ((t, x₀) : ℝ × M)) hopen
  rwa [hset] at h

section MetricDiff

variable (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem metricDiffSq_jointContMDiffOn {J : Set ℝ}
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => metricDiffSq (I := I) (g₁ p.1) (g₂ p.1) p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  simp only [metricDiffSq_def]
  refine normSq0S_jointContMDiffOn (I := I) g₁
    (fun t x => metricDiffAt (I := I) (g₁ t) (g₂ t) x) hgram₁ ?_
  intro x₀ K t ht
  have hsub : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        (g₁ p.1).inner p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (K 0) p.2)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (K 1) p.2) -
          (g₂ p.1).inner p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (K 0) p.2)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (K 1) p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    (DifferentialGeometry.Geometry.contMDiffOn_chartGram_inner (I := I) g₁ hgram₁ x₀ (K 0) (K 1)).sub
      (DifferentialGeometry.Geometry.contMDiffOn_chartGram_inner (I := I) g₂ hgram₂ x₀ (K 0) (K 1))
  have hnhd : J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet ∈
      𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) :=
    prodOpen_nhdsWithin (trivializationAt E (TangentSpace I) x₀).open_baseSet
      (FiberBundle.mem_baseSet_trivializationAt' x₀) J t
  refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ((hsub.congr ?_) ((t, x₀) : ℝ × M)
    ⟨ht, FiberBundle.mem_baseSet_trivializationAt' x₀⟩) hnhd
  intro p _
  exact (metricDiffAt_apply (I := I) (g₁ p.1) (g₂ p.1) p.2
    (fun a : Fin 2 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (K a) p.2)).symm

end MetricDiff


section JointChart

end JointChart

section Density

variable (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem dens_jointContMDiffOn {J : Set ℝ}
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  have h := ((metricDiffSq_jointContMDiffOn (I := I) g₁ g₂ hgram₁ hgram₂).add
    (DifferentialGeometry.Geometry.Metric.connectionDifferenceSq_jointContMDiffOn (I' := I) g₁ g₂ hgram₁ hgram₂)).add
    (rmDiffSq_jointContMDiffOn (I := I) g₁ g₂ hgram₁ hgram₂)
  exact h.congr fun p _ => rfl

end Density

section Integrability

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem dens_integrable (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (hdcont : Continuous (fun x : M => forwardUniqueDensity (I := I) g₁ g₂ t x)) :
    Integrable (fun x : M => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t) := by
  rw [riemannianMeasureFamily_def]
  exact integrable_of_continuous_riemannianVolumeMeasure (I := I) (M := M) (g₁ t) hdcont

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem dens_continuous_of_joint (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b)
    (hdens : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (Set.Ioo a b ×ˢ (Set.univ : Set M))) :
    Continuous (fun x : M => forwardUniqueDensity (I := I) g₁ g₂ t x) := by
  have hslice : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (t, x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hmaps : Set.MapsTo (fun x : M => (t, x)) Set.univ
      (Set.Ioo a b ×ˢ (Set.univ : Set M)) :=
    fun x _ => ⟨ht, Set.mem_univ x⟩
  have hcomp := hdens.comp hslice.contMDiffOn hmaps
  rw [contMDiffOn_univ] at hcomp
  exact hcomp.continuous

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem dens_continuous (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    Continuous (fun x : M => forwardUniqueDensity (I := I) g₁ g₂ t x) := by
  have hconst : ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ p.2 i j)
        (Set.Ioo (t - 1) (t + 1) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro g x₀ i j
    have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => p.2)
        (Set.Ioo (t - 1) (t + 1) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
      contMDiffOn_snd
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g x₀ i j).comp hsnd fun p hp => hp.2
  have ht : t ∈ Set.Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hcont := dens_continuous_of_joint (I := I) (fun _ => g₁ t) (fun _ => g₂ t) ht
    (dens_jointContMDiffOn (I := I) (fun _ => g₁ t) (fun _ => g₂ t)
      (fun x₀ i j => hconst (g₁ t) x₀ i j) (fun x₀ i j => hconst (g₂ t) x₀ i j))
  have hfun :
      (fun x : M => forwardUniqueDensity (I := I) (fun _ => g₁ t) (fun _ => g₂ t) t x) =
        fun x : M => forwardUniqueDensity (I := I) g₁ g₂ t x := rfl
  rwa [hfun] at hcont

omit [NeZero (Module.finrank ℝ E)] in
theorem dcont_idens (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    Continuous (fun x : M => forwardUniqueDensity (I := I) g₁ g₂ t x) ∧
      Integrable (fun x : M => forwardUniqueDensity (I := I) g₁ g₂ t x)
        (riemannianMeasureFamily (I := I) (M := M) g₁ t) :=
  ⟨dens_continuous (I := I) g₁ g₂ t,
    dens_integrable (I := I) g₁ g₂ t (dens_continuous (I := I) g₁ g₂ t)⟩

end Integrability

end DifferentialGeometry.RicciFlow

end
