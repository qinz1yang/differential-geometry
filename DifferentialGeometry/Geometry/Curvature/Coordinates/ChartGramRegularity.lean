module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartCurvatureSmoothness
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Cartesian
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_ChartGramRegularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g
open Set Bundle Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem contMDiffOn_chartGramMatrix_of_contMDiffOn_cartesianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (DifferentialGeometry.RicciFlow.cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (x₀ : E) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (K ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet) := by
  have hpair := (hg.clm_apply
    (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i))).clm_apply
    (contDiffOn_const (c := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))
  have hgram : ContDiffOn ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (K ×ˢ (univ : Set E)) := by
    apply hpair.congr
    intro p _
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber,
      TangentBundle.symmL_model_space]
    rfl
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (hgram.mono (prod_mono subset_rfl (subset_univ _))).contMDiffOn

private theorem metricRm04_coord_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (x₀ : E)
    (idx : Fin 4 → Fin (Module.finrank ℝ E)) {x : E}
    (hx : x ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀) :
    (metricRm04At (I := 𝓘(ℝ, E)) g x)
        (fun k : Fin 4 => chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ (idx k) x) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := 𝓘(ℝ, E)) g x₀ (idx 2) (idx 0) (idx 1) l
            (↑(extChartAt 𝓘(ℝ, E) x₀ x)) *
          chartGramMatrix (I := 𝓘(ℝ, E)) g x₀ x (idx 3) l := by
  have hcov := leviCivita_contMDiffCovariantDerivativeLocally (I := 𝓘(ℝ, E)) g
  have hvec : (fun k : Fin 4 => chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ (idx k) x) =
      vec4 (chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ (idx 0) x)
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ (idx 1) x)
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ (idx 2) x)
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ (idx 3) x) := by
    funext k
    fin_cases k <;> rfl
  rw [hvec, metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (I := 𝓘(ℝ, E)) (cov := LeviCivita (I := 𝓘(ℝ, E)) g) (hcov := hcov),
    riemannOp_chartBasisVec_alpha_eq (I := 𝓘(ℝ, E)) g x₀ (idx 2) (idx 0) (idx 1) hx, map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_smul, smul_eq_mul, ← chartGramMatrix_apply]

theorem tensor0SFamilyContinuousOn_metricRm04
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hK : UniqueDiffOn ℝ K)
    (hg : ContDiffOn ℝ ∞ (DifferentialGeometry.RicciFlow.cartesianMetricFamily g)
      (K ×ˢ (univ : Set E))) :
    tensor0SFamilyContinuousOnSet (I := 𝓘(ℝ, E)) (M := E) 4 K
      (fun t x => metricRm04 (g t) x) := by
  classical
  have hgram : ∀ (x₀ : E) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × E =>
          chartGramMatrix (I := 𝓘(ℝ, E)) (g p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet) :=
    fun x₀ i j => contMDiffOn_chartGramMatrix_of_contMDiffOn_cartesianMetric g K hg x₀ i j
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun x₀ => chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀)
    (hN := fun x₀ => (chartLeviCivitaGoodSet_isOpen (I := 𝓘(ℝ, E)) x₀).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀))
  intro x₀ idx
  have hRiem (i j k l : Fin (Module.finrank ℝ E)) :
      ContinuousOn
        (fun p : ℝ × E =>
          chartRiemannTensor (I := 𝓘(ℝ, E)) (g p.1) x₀ i j k l p.2)
        (K ×ˢ interior (extChartAt 𝓘(ℝ, E) x₀).target) :=
    (DifferentialGeometry.RicciFlow.chartRiemann_contDiffOn
      (I := 𝓘(ℝ, E)) (M := E) g K hK hgram x₀ i j k l).continuousOn
  have hincl : ContinuousOn
      (fun q : {t : ℝ // t ∈ K} × E =>
        (q.1.1, extChartAt 𝓘(ℝ, E) x₀ q.2))
      {q : {t : ℝ // t ∈ K} × E |
        q.2 ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀} := by
    refine (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk ?_
    exact (continuousOn_extChartAt (I := 𝓘(ℝ, E)) x₀).comp continuous_snd.continuousOn
      (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source hq)
  have hmaps : Set.MapsTo
      (fun q : {t : ℝ // t ∈ K} × E =>
        (q.1.1, extChartAt 𝓘(ℝ, E) x₀ q.2))
      {q : {t : ℝ // t ∈ K} × E |
        q.2 ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀}
      (K ×ˢ interior (extChartAt 𝓘(ℝ, E) x₀).target) :=
    fun q hq => ⟨q.1.2, chartLeviCivitaGoodSet_extChartAt_mem_interior hq⟩
  have hinclGram : ContinuousOn
      (fun q : {t : ℝ // t ∈ K} × E => (q.1.1, q.2))
      {q : {t : ℝ // t ∈ K} × E |
        q.2 ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀} :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk continuous_snd.continuousOn
  have hmapsGram : Set.MapsTo
      (fun q : {t : ℝ // t ∈ K} × E => (q.1.1, q.2))
      {q : {t : ℝ // t ∈ K} × E |
        q.2 ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀}
      (K ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet) :=
    fun q hq => ⟨q.1.2, chartLeviCivitaGoodSet_mem_baseSet hq⟩
  have hsum : ContinuousOn
      (fun q : {t : ℝ // t ∈ K} × E =>
        ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := 𝓘(ℝ, E)) (g q.1.1) x₀ (idx 2) (idx 0) (idx 1) l
              (↑(extChartAt 𝓘(ℝ, E) x₀ q.2)) *
            chartGramMatrix (I := 𝓘(ℝ, E)) (g q.1.1) x₀ q.2 (idx 3) l)
      {q : {t : ℝ // t ∈ K} × E |
        q.2 ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀} := by
    refine continuousOn_finsetSum _ (fun l _ => ?_)
    exact (hRiem (idx 2) (idx 0) (idx 1) l).comp hincl hmaps |>.mul
      ((hgram x₀ (idx 3) l).continuousOn.comp hinclGram hmapsGram)
  refine hsum.congr ?_
  intro q hq
  simpa only [metricRm04_apply] using
    metricRm04_coord_eq (g q.1.1) x₀ idx hq

end DifferentialGeometry.Geometry.Curvature
