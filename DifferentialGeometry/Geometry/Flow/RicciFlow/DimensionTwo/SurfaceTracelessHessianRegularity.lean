module

public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.FamilyRegularity
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ParametricComponents
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.SurfaceCommutator
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.Hessian
public import DifferentialGeometry.Geometry.Connection.MetricTrace.IteratedCovariantCalculus
public import DifferentialGeometry.Geometry.Operator.TracelessHessian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.RicciFlow
open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

section Flow

variable {T : ℝ} {hT : 0 < T}

omit [I.Boundaryless] in
theorem surfaceFlow_chartGram_contMDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric p.1) x₀ p.2 i j)
      (Ioo 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  have hmetric := DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.metricCLMSection_contMDiffOn
    (D := Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) hS.smoothMetric (J := Ioo 0 T) subset_rfl
  exact DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn (fun t => S.metric t) (Ioo 0 T) hmetric x₀ i j

theorem tracelessHess_frameComp_contMDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (Mf : ℝ → TF 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    (x₀ : M) (n : Fin 2 → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => frameComp0S (Mf p.1) (coordinateFrameAt (I := I) x₀) p.2 n)
      (Ioo 0 T ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hgram := surfaceFlow_chartGram_contMDiffOn S hS
  have hJ : UniqueDiffOn ℝ (Ioo 0 T) := isOpen_Ioo.uniqueDiffOn
  have hsub : Ioo 0 T ×ˢ chartLeviCivitaGoodSet (I := I) x₀ ⊆ Ioo 0 T ×ˢ univ :=
    prod_mono subset_rfl (subset_univ _)
  have hH := iterCov_family_components_contMDiffOn (fun t => S.metric t) (Ioo 0 T) hJ
    hgram (fun t => Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) (f t) (f t).contMDiff) x₀
    (fun m => (hf.mono hsub).congr fun p _ => by
      simp only [frameComp0S_apply, Tensor0SField.fromScalarField_apply]) 2 n
  have hL := laplacian_family_contMDiffOn hS.smoothMetric isOpen_Ioo subset_rfl
    (u := fun s y => f s y) hf
  have hG := DifferentialGeometry.Geometry.Metric.coordinate_model_contMDiffOn (I := I) (Ioo 0 T) x₀
    (fun q : ℝ × E => metricFlatModelInChartComponent (S.metric q.1) x₀ (n 0) (n 1) q.2)
    (((DifferentialGeometry.Geometry.Metric.metricFlatModel_contDiffOn (fun t => S.metric t) (Ioo 0 T) hgram x₀).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const)
  refine (hH.sub (((hL.mono hsub).div_const 2).mul hG)).congr fun p hp => ?_
  have hx : p.2 ∈ coordinateFrameSet (I := I) x₀ := chartLeviCivitaGoodSet_mem_baseSet hp.2
  simp only [frameComp0S_apply]
  have hlap : laplacian (leviCivitaConnection (S.metric p.1)) (S.metric p.1)
      (fun y => f p.1 y) p.2 = ΔG (S.metric p.1) (f p.1) p.2 :=
    laplacian_levi_eq (S.metric p.1) (f p.1).contMDiff p.2
  rw [show (fun q => coordinateFrameAt (I := I) x₀ (n q) p.2) =
      frameTuple (coordinateFrameAt (I := I) x₀) p.2 n from rfl, hM p.1 hp.1,
    tracelessHessAt_frameTuple, Pi.mul_apply, hlap,
    metricFlatModelInChart_component_of_mem (S.metric p.1) x₀ hx]

theorem tracelessHess_iterCov_components_contMDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (Mf : ℝ → TF 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    (q : ℕ) (x₀ : M) (n : Fin (2 + q) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (S.metric p.1) 2 (Mf p.1) q p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (Ioo 0 T ×ˢ chartLeviCivitaGoodSet (I := I) x₀) :=
  iterCov_family_components_contMDiffOn (fun t => S.metric t) (Ioo 0 T)
    isOpen_Ioo.uniqueDiffOn (surfaceFlow_chartGram_contMDiffOn S hS) Mf x₀
    (tracelessHess_frameComp_contMDiffOn S hS f hf Mf hM x₀) q n

theorem tracelessHess_iterCov_normSq_contMDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (Mf : ℝ → TF 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x) (q : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric p.1) p.2 (2 + q)
        (iterCov (S.metric p.1) 2 (Mf p.1) q p.2)) (Ioo 0 T ×ˢ univ) :=
  family_normSq_contMDiffOn (fun t => S.metric t) (Ioo 0 T)
    (surfaceFlow_chartGram_contMDiffOn S hS) (fun t => iterCov (S.metric t) 2 (Mf t) q)
    (tracelessHess_iterCov_components_contMDiffOn S hS f hf Mf hM q)

theorem tracelessHess_iterCov_apply_contMDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (Mf : ℝ → TF 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x) (q : ℕ)
    (V : Fin (2 + q) → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (S.metric p.1) 2 (Mf p.1) q p.2 (fun i => V i p.2))
      (Ioo 0 T ×ˢ univ) :=
  family_apply_sections_contMDiffOn (fun t => iterCov (S.metric t) 2 (Mf t) q)
    (tracelessHess_iterCov_components_contMDiffOn S hS f hf Mf hM q) V

end Flow

end DifferentialGeometry.Geometry
