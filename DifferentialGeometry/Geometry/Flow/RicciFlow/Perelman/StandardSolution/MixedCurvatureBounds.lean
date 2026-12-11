module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ExpressionBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.TerminalSpatialBounds

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

def spatialBound (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) : ℝ :=
  completeCurvatureBoundOnSlab n N T (max 0 K) A +
    compactCurvatureBoundOnSlab n N T (max 0 K) A

private theorem spatialBound_nonneg (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) :
    0 ≤ spatialBound n N T K A :=
  add_nonneg ((add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ => abs_nonneg (A k))))
    (compactCurvatureBoundOnSlab_nonneg _ _ _ _ _)

def endpointMixedCurvatureBound (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
    ((DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature a).timeIter b).normBound n (spatialBound n N T K A)

theorem endpointMixedCurvatureBound_nonneg (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) :
    0 ≤ endpointMixedCurvatureBound n N T K A :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    DifferentialGeometry.Geometry.Neck.CurvatureExpression.normBound_nonneg n _ (spatialBound_nonneg n N T K A)
      ((DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature a).timeIter b)

theorem endpointMixedCurvatureBound_congr_initial (n N : ℕ) (T K : ℝ) (A B : ℕ → ℝ)
    (hAB : ∀ j ≤ 3 * N, A j = B j) :
    endpointMixedCurvatureBound n N T K A = endpointMixedCurvatureBound n N T K B := by
  have hab (j : ℕ) (hj : j ≤ N) : A j = B j := hAB j (by omega)
  unfold endpointMixedCurvatureBound spatialBound
  rw [completeCurvatureBoundOnSlab_congr_initial n N T (max 0 K) A B hab,
    compactCurvatureBoundOnSlab_congr_initial n N T (max 0 K) A B hab]

private theorem program_bound_le (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ)
    (a b : ℕ) (hab : a + 2 * b ≤ N) :
    ((DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature a).timeIter b).normBound n (spatialBound n N T K A) ≤
      endpointMixedCurvatureBound n N T K A := by
  let F := fun i j => ((DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature i).timeIter j).normBound n
    (spatialBound n N T K A)
  have hF (i j : ℕ) : 0 ≤ F i j :=
    DifferentialGeometry.Geometry.Neck.CurvatureExpression.normBound_nonneg n _ (spatialBound_nonneg n N T K A) _
  have hi : F a b ≤ ∑ j ∈ Finset.range (N + 1), F a j :=
    Finset.single_le_sum (fun j _ => hF a j) (Finset.mem_range.mpr (by omega))
  exact hi.trans (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hF i j))
    (Finset.mem_range.mpr (by omega)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem tensor_zero_dim {s : ℕ} (hs : 0 < s) {x : M}
    (h0 : Module.finrank ℝ E = 0) (T : Tensor0SSpace s I x) : T = 0 := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp h0
  apply Tensor0SSpace.toModel_injective
  change Tensor0SSpace.toModel T = Tensor0SSpace.toModel (0 : Tensor0SSpace s I x)
  rw [Tensor0SSpace.toModel_zero]
  ext v
  exact (Tensor0SSpace.toModel T).map_coord_zero (⟨0, hs⟩ : Fin s) (Subsingleton.elim _ _)

variable [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]

theorem mixed_curvature_bound_on_slab (T : ℝ) (hT : 0 ≤ T) (N : ℕ) (K : ℝ) (A : ℕ → ℝ)
    (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hJ : UniqueDiffOn ℝ D.carrier)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric p.1) x₀ p.2 i j)
        (D.carrier ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdense : D.carrier ⊆ closure D.regular)
    (hkind : RiemannianMetricComplete (I := I) (S.metric 0) ∨ CompactSpace M)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ K)
    (hinit : ∀ j ≤ 3 * N, ∀ x : M, Real.sqrt (nablaKRm04NormSqIntrinsic S j 0 x) ≤ A j) :
    ∀ a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + a)
        (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin S.metric
          (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r a x) D.carrier b t)) ≤
        endpointMixedCurvatureBound (Module.finrank ℝ E) N T K A := by
  by_cases h0 : Module.finrank ℝ E = 0
  · intro a b _ t _ x
    have hu := tensor_zero_dim (by omega : 0 < 4 + a) h0
      (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin S.metric
        (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r a x) D.carrier b t)
    rw [hu]
    have hz : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + a) (0 : Tensor0SSpace (4 + a) I x) = 0 := by
      simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] using
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul (S.metric t) (0 : ℝ) (0 : Tensor0SSpace (4 + a) I x)
    rw [hz, Real.sqrt_zero]
    exact endpointMixedCurvatureBound_nonneg _ _ _ _ _
  · let : NeZero (Module.finrank ℝ E) := ⟨h0⟩
    have hK : 0 ≤ max 0 K := le_max_left _ _
    have hcurv' (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :=
      (hcurv t ht x).trans (le_max_right 0 K)
    have hi (j : ℕ) (hj : j ≤ N) (x : M) := hinit j (by omega) x
    have hg (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :=
      (hgram x₀ i j).mono (_root_.Set.prod_mono hslab subset_rfl)
    have hb : ∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x : M,
        Real.sqrt (nablaKRm04NormSqIntrinsic S j t x) ≤
          spatialBound (Module.finrank ℝ E) N T K A := by
      rcases hkind with hc | hc
      · have hh := curvature_bound_on_slab_of_complete_of_Ioo_regular T hT N (max 0 K) hK A D S hS hc
          hslab hregular hg hcurv' hi
        intro j hj t ht x
        exact (hh j hj t ht x).trans
          (le_add_of_nonneg_right (compactCurvatureBoundOnSlab_nonneg _ _ _ _ _))
      · let : CompactSpace M := hc
        have hh := curvature_bound_on_slab_of_compact_of_Ioo_regular T hT N (max 0 K) hK A D S hS
          hslab hregular hg hcurv' hi
        intro j hj t ht x
        apply (hh j hj t ht x).trans
        unfold spatialBound completeCurvatureBoundOnSlab
        linarith [Real.sqrt_nonneg (DifferentialGeometry.Analysis.endpointTowerBoundWithGradient
          (∑ k ∈ Finset.range (N + 1), rmTowerCost (Module.finrank ℝ E) k) (max 0 K) T A N)]
    intro a b hab t ht x
    have ho := DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_timeIter_le (.curvature a) b
    have he := DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_timeIter_on S hS hJ hgram hdense (.curvature a) b x t
      (hslab ht)
    have hn := DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_norm_le S t x _ (spatialBound_nonneg _ _ _ _ _)
      ((DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature a).timeIter b)
      (fun j hj => hb j (hj.trans (ho.trans hab)) t ht x)
    exact ((congrArg (fun U : Tensor0SSpace (4 + a) I x =>
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + a) U)) he).trans_le hn).trans
        (program_bound_le _ N T K A a b hab)
end DifferentialGeometry.RicciFlow
