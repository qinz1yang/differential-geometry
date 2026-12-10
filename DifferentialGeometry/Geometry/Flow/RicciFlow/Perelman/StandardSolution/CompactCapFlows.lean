module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.CompactFlowExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MixedCurvatureBounds
public import DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCurvature
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Neck.StandardCap

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.E4 := EuclideanSpace ℝ (Fin 4)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.E4) 1

theorem exists_uniform_compact_cap_flows :
    ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧
      ∀ (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) (R : ℝ) (hR : max transitionEnd 2 + 2 ≤ R),
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le) ∧ S.metric 0 = compactDoubleMetric north R hR ∧
        (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (S.metric t)) ∧
        (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.E3)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric p.1) x₀ p.2 i j)
            (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
        (∀ t ∈ Icc 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) (v w : TangentSpace (𝓡 3) x),
          HasDerivWithinAt (fun r => (S.metric r).inner x v w)
            (-2 * ricciTensor (S.metric t) x v w) (Ici 0) t) ∧
        ∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3,
          Real.sqrt (normSq0S (S.metric t) x (4 + a)
            (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin S.metric
              (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r a x) (Icc 0 τ) b t)) ≤ B N := by
  obtain ⟨A, _, hA⟩ := exists_pos_bounds_iterCov_compactDoubleMetric
  let τ := compactCurvatureControlTime 3 (A 0)
  have hτ : 0 < τ := compactCurvatureControlTime_pos _ _
  let K := Real.sqrt (2 * A 0 ^ 2 + 1)
  let B := fun N => endpointMixedCurvatureBound 3 N τ K A
  refine ⟨τ, hτ, B, (fun N => endpointMixedCurvatureBound_nonneg _ N _ _ _), ?_⟩
  intro north R hR
  let g₀ : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3 := compactDoubleMetric north R hR
  have hi (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) : Real.sqrt (normSq0S g₀ x 4 (metricRm04 g₀ x)) ≤ A 0 := hA north R hR 0 x
  obtain ⟨T, hT, ⟨P⟩⟩ := exists_compact_flow_beyond_control_time g₀ (by simp) (A 0) hi
  have hτT : τ < T := by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hT
  let D := Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) := P.S
  have hsub : Icc 0 τ ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hτT⟩
  have hS : IsSolutionOn S D := isSolutionOn_timeRestrict P.isSolution hsub
    (fun t ht => ⟨ht.1, ht.2.trans hτT⟩)
  have hstart : S.metric 0 = g₀ := P.start
  have hg (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.E3)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric p.1) x₀ p.2 i j)
        (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.E3 (TangentSpace (𝓡 3)) x₀).baseSet) :=
    (P.joint x₀ i j).mono (_root_.Set.prod_mono hsub subset_rfl)
  have hcurv : ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3,
      Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ K := by
    have hinitial (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) : Real.sqrt (normSq0S (P.S.metric 0) x 4
        (metricRm04 (P.S.metric 0) x)) ≤ A 0 := by
      have he : P.S.metric 0 = g₀ := P.start
      rw [he]
      exact hi x
    exact curvature_bound_from_initial_compact τ hτ.le (A 0) (by simp only [τ, finrank_euclideanSpace,
      Fintype.card_fin, le_refl]) _ P.S P.isSolution hsub
      (fun t ht => ⟨ht.1, ht.2.trans hτT⟩)
      hg hinitial
  have hinit (j : ℕ) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3) :
      Real.sqrt (nablaKRm04NormSqIntrinsic S j 0 y) ≤ A j := by
    unfold nablaKRm04NormSqIntrinsic
    rw [DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov]
    change Real.sqrt (normSq0S (S.metric 0) y (4 + j)
      (iterCov (S.metric 0) 4 (metricRm04 (S.metric 0)) j y)) ≤ A j
    rw [hstart]
    exact hA north R hR j y
  have hdense : D.carrier ⊆ closure D.regular := by
    change Icc 0 τ ⊆ closure (Ioo 0 τ)
    rw [closure_Ioo hτ.ne]
  refine ⟨S, hS, hstart, (fun _ _ => ⟨by infer_instance⟩), hg, ?_, ?_⟩
  · intro t ht x v w
    exact P.pde t (hsub ht) x v w
  · intro N a b hab t ht x
    have hh := mixed_curvature_bound_on_slab τ hτ.le N K A D S hS (uniqueDiffOn_Icc hτ)
      hg hdense (Or.inr (inferInstance : CompactSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapFlows.S3)) subset_rfl subset_rfl hcurv
      (fun j _ y => hinit j y)
      a b hab t ht x
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hh
    exact hh
end DifferentialGeometry.RicciFlow
