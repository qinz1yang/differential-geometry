module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ParametricComponents
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartCurvatureSmoothness
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M] in
private theorem nativeFrame_chart_expansion (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀) (i : CoordinateIdx (𝕜 := ℝ) E) :
    coordinateFrameAt (I := I) x₀ i x = ∑ j : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((Module.finBasis ℝ E) i) j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x := by
  let e := trivializationAt E (TangentSpace I) x₀
  have he : coordinateFrameAt (I := I) x₀ i x = e.symmL ℝ x ((Module.finBasis ℝ E) i) := by
    change e.localFrame (Module.finBasis ℝ E) i x = _
    rw [e.localFrame_apply_of_mem_baseSet (b := Module.finBasis ℝ E) hx]
    unfold Bundle.Trivialization.basisAt
    rw [Module.Basis.map_apply, e.symmL_apply hx]
    rfl
  rw [he]
  conv_lhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr ((Module.finBasis ℝ E) i), map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_metricFrameComponents
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∀ (x₀ : M) (idx : Fin 2 → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (MetricCompatibility.Tensor.metricTensorField (g p.1))
          (coordinateFrameAt (I := I) x₀) p.2 idx)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  classical
  intro x₀ idx
  let c := fun (i : CoordinateIdx (𝕜 := ℝ) E) j =>
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((Module.finBasis ℝ E) i) j
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (c (idx 0) i * c (idx 1) j) * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro p hp
    exact ContMDiffWithinAt.sum fun i _ => ContMDiffWithinAt.sum fun j _ =>
      contMDiffWithinAt_const.mul (((hgram x₀ i j).mono
        (_root_.Set.prod_mono subset_rfl (fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx))) p hp)
  apply hs.congr
  intro p hp
  change (g p.1).inner p.2 (coordinateFrameAt (I := I) x₀ (idx 0) p.2)
    (coordinateFrameAt (I := I) x₀ (idx 1) p.2) = _
  rw [nativeFrame_chart_expansion x₀ (chartLeviCivitaGoodSet_mem_baseSet hp.2),
    nativeFrame_chart_expansion x₀ (chartLeviCivitaGoodSet_mem_baseSet hp.2)]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change c (idx 1) j * (c (idx 0) i * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j) = _
  ring
omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_metricCovDerivNorm
    (g : ℝ → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) (a : ℕ) :
    (∀ (x₀ : M) (idx : Fin 2 → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (MetricCompatibility.Tensor.metricTensorField (g p.1))
          (coordinateFrameAt (I := I) x₀) p.2 idx)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀)) ∧
    (∀ (x₀ : M) (n : Fin (2 + a) → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => iterCov gRef 2 (MetricCompatibility.Tensor.metricTensorField (g p.1)) a p.2
          (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S gRef p.2 (2 + a)
        (iterCov gRef 2 (MetricCompatibility.Tensor.metricTensorField (g p.1)) a p.2)) (J ×ˢ (univ : Set M)) ∧
    ContinuousOn (fun p : ℝ × M => Bounds.metricCovDerivNorm a (g p.1) gRef p.2)
      (J ×ˢ (univ : Set M)) := by
  classical
  have hframe := contDiffOn_metricFrameComponents g J hgram
  have hcomp : ∀ (x₀ : M) (n : Fin (2 + a) → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => iterCov gRef 2 (MetricCompatibility.Tensor.metricTensorField (g p.1)) a p.2
          (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro x₀ n
    have hsub : chartLeviCivitaGoodSet (I := I) x₀ ⊆ coordinateFrameSet (I := I) x₀ :=
      fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx
    have hc := Convergence.iterCovComp_joint_contMDiffOn J (chartLeviCivitaGoodSet (I := I) x₀)
      (chartLeviCivitaGoodSet_isOpen (I := I) x₀) (coordinateFrameAt (I := I) x₀)
      (fun i => ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn i).mono hsub)
      (fun _ x => Connection.christoffelSymbolInFrame (leviCivitaConnection gRef)
        (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x)
      (fun t => frameComp0S (MetricCompatibility.Tensor.metricTensorField (g t)) (coordinateFrameAt (I := I) x₀))
      (fun i j k => (connectionComponents_contMDiffOn (fun _ => gRef) univ
        (fun x₀ i j =>
  (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn gRef x₀ i j).comp
    contMDiffOn_snd (fun _ hp => hp.2)) uniqueDiffOn_univ x₀ i j k).mono (_root_.Set.prod_mono (subset_univ J) subset_rfl))
      (hframe x₀) a n
    apply hc.congr
    intro p hp
    exact (Convergence.iterCovComp_eq_iterCov gRef (MetricCompatibility.Tensor.metricTensorField (g p.1)) (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) (coordinateFrameSet_open (I := I) x₀)
      a (hsub hp.2) n).symm
  have hnorm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S gRef p.2 (2 + a)
        (iterCov gRef 2 (MetricCompatibility.Tensor.metricTensorField (g p.1)) a p.2)) (J ×ˢ (univ : Set M)) := by
    intro p hp
    let u := chartLeviCivitaGoodSet (I := I) p.2
    let frame := coordinateFrameAt (I := I) p.2
    let inv := fun q : ℝ × M => fun i j : CoordinateIdx (𝕜 := ℝ) E =>
      MetricCompatibility.inverseMetricFlatModelInChartComponent gRef p.2 i j (extChartAt I p.2 q.2)
    let comp := fun q : ℝ × M => fun n : Fin (2 + a) → CoordinateIdx (𝕜 := ℝ) E =>
      iterCov gRef 2 (MetricCompatibility.Tensor.metricTensorField (g q.1)) a q.2 (frameTuple frame q.2 n)
    have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => ∑ ns : Fin (2 + a) → CoordinateIdx (𝕜 := ℝ) E,
          ∑ ms : Fin (2 + a) → CoordinateIdx (𝕜 := ℝ) E,
            (∏ i : Fin (2 + a), inv q (ns i) (ms i)) * comp q ns * comp q ms) (J ×ˢ u) := by
      intro q hq
      refine ContMDiffWithinAt.sum fun ns _ => ContMDiffWithinAt.sum fun ms _ => ?_
      exact ((ContMDiffWithinAt.prod fun i _ =>
        ((inverseComponents_contMDiffOn (fun _ => gRef) univ (fun x₀ i j =>
  (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn gRef x₀ i j).comp
    contMDiffOn_snd (fun _ hp => hp.2))
          p.2 (ns i) (ms i)).mono (_root_.Set.prod_mono (subset_univ J) subset_rfl)) q hq).mul
          (hcomp p.2 ns q hq)).mul
          (hcomp p.2 ms q hq)
    have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => normSq0S gRef q.2 (2 + a)
          (iterCov gRef 2 (MetricCompatibility.Tensor.metricTensorField (g q.1)) a q.2)) (J ×ˢ u) := by
      apply hs.congr
      intro q hq
      have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
      rw [normSq0S_eq_coord gRef q.2 (2 + a) (coordinateFrameAtBasis (I := I) p.2 hx)
        (inv q) (MetricCompatibility.gInvBasisAt gRef p.2 hx)]
      have hb (slots : Fin (2 + a) → CoordinateIdx (𝕜 := ℝ) E) :
          (fun j => coordinateFrameAtBasis (I := I) p.2 hx (slots j)) = frameTuple frame q.2 slots := by
        funext j
        exact coordinateFrameAt_basis_apply (I := I) p.2 hx (slots j)
      simp only [coordInner0S, tensor0SComponent_apply, hb]
      rfl
    have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
    apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
    have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
      ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
    exact ⟨hq.1, hqu⟩
  have hcont : ContinuousOn (fun p : ℝ × M => Bounds.metricCovDerivNorm a (g p.1) gRef p.2)
      (J ×ˢ (univ : Set M)) := by
    have hc := hnorm.continuousOn.sqrt
    apply hc.congr
    intro p _
    obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gRef p.2
    have hinv : TensorInner.Cotangent.MetricInverseInBasis gRef p.2 basis
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I p.2)))) := by
      have hh := TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal gRef basis hON
      intro i j
      simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using hh i j
    exact Convergence.DerivativeNorm.metricCovDerivNorm_eq_iterCov (g p.1) gRef a basis hinv
  exact ⟨hframe, hcomp, hnorm, hcont⟩


omit [NeZero (Module.finrank ℝ E)] in
private theorem rm04_coord_eq
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (idx : Fin 4 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) x₀) :
    DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g x
        (fun k : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) x)
      = ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) g x₀ (idx 2) (idx 0) (idx 1) l (extChartAt I x₀ x) *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x₀ x (idx 3) l := by
  let := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  have hcov := leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g
  have hchart := riemannOp_chartBasisVec_alpha_eq (I := I) g x₀ (idx 2) (idx 0) (idx 1) hx
  have hvec : (fun k : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) x)
      = DifferentialGeometry.Geometry.Curvature.vec4
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 0) x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 1) x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 2) x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 3) x) := by
    funext k; fin_cases k <;> rfl
  rw [hvec, metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := hcov),
    hchart, map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_smul, smul_eq_mul, ← DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_riemannCovDerivNorm
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) (a : ℕ) :
    (∀ (x₀ : M) (idx : Fin 4 → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (metricRm04 (g p.1))
          (coordinateFrameAt (I := I) x₀) p.2 idx)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀)) ∧
    (∀ (x₀ : M) (idx : Fin 4 → Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => metricRm04 (g p.1) p.2
          (fun q => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx q) p.2))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀)) ∧
    (∀ (x₀ : M) (n : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => iterCov (g p.1) 4 (metricRm04 (g p.1)) a p.2
          (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 (4 + a)
        (iterCov (g p.1) 4 (metricRm04 (g p.1)) a p.2)) (J ×ˢ (univ : Set M)) := by
  classical
  have hchart : ∀ (x₀ : M) (idx : Fin 4 → Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => metricRm04 (g p.1) p.2
          (fun q => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx q) p.2))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro x₀ idx
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × E => ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (g p.1) x₀ (idx 2) (idx 0) (idx 1) l p.2 *
          Coordinates.chartGramOnE (g p.1) x₀ (idx 3) l p.2)
        (J ×ˢ interior (extChartAt I x₀).target) :=
      ContDiffOn.sum fun l _ =>
        (chartRiemann_contDiffOn g J hJ hgram x₀ (idx 2) (idx 0) (idx 1) l).mul
          (chartGramOnE_set g J x₀ hgram (idx 3) l)
    apply (coordinate_model_contMDiffOn J x₀ _ hs).congr
    intro p hp
    rw [metricRm04_apply, rm04_coord_eq (g p.1) x₀ idx hp.2]
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    rw [Coordinates.chartGramOnE_def, (extChartAt I x₀).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source hp.2)]
  have hcomponents : ∀ (x₀ : M) (idx : Fin 4 → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (metricRm04 (g p.1))
          (coordinateFrameAt (I := I) x₀) p.2 idx)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro x₀ idx
    let c := fun (i : CoordinateIdx (𝕜 := ℝ) E) j =>
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((Module.finBasis ℝ E) i) j
    have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => ∑ slots : Fin 4 → Fin (Module.finrank ℝ E),
          (∏ q : Fin 4, c (idx q) (slots q)) *
            metricRm04 (g p.1) p.2 (fun q => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (slots q) p.2))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
      intro p hp
      exact ContMDiffWithinAt.sum fun slots _ => contMDiffWithinAt_const.mul
        (hchart x₀ slots p hp)
    apply hs.congr
    intro p hp
    let A := metricRm04 (g p.1) p.2
    change A (fun q => coordinateFrameAt (I := I) x₀ (idx q) p.2) = _
    calc
      A (fun q => coordinateFrameAt (I := I) x₀ (idx q) p.2) =
          A (fun q => ∑ j : Fin (Module.finrank ℝ E), c (idx q) j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j p.2) := by
        congr 1
        funext q
        exact nativeFrame_chart_expansion x₀ (chartLeviCivitaGoodSet_mem_baseSet hp.2) (idx q)
      _ = ∑ slots : Fin 4 → Fin (Module.finrank ℝ E),
          A (fun q => c (idx q) (slots q) • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (slots q) p.2) :=
        A.map_sum fun q j => c (idx q) j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j p.2
      _ = _ := by
        apply Finset.sum_congr rfl
        intro slots _
        rw [A.map_smul_univ, smul_eq_mul]
  have hcov : ∀ (x₀ : M) (n : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => iterCov (g p.1) 4 (metricRm04 (g p.1)) a p.2
          (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro x₀ n
    have hsub : chartLeviCivitaGoodSet (I := I) x₀ ⊆ coordinateFrameSet (I := I) x₀ :=
      fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx
    have hc := Convergence.iterCovComp_joint_contMDiffOn J (chartLeviCivitaGoodSet (I := I) x₀)
      (chartLeviCivitaGoodSet_isOpen (I := I) x₀) (coordinateFrameAt (I := I) x₀)
      (fun i => ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn i).mono hsub)
      (fun t x => Connection.christoffelSymbolInFrame (leviCivitaConnection (g t))
        (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x)
      (fun t => frameComp0S (metricRm04 (g t)) (coordinateFrameAt (I := I) x₀))
      (fun i j k => connectionComponents_contMDiffOn g J hgram hJ x₀ i j k)
      (hcomponents x₀) a n
    apply hc.congr
    intro p hp
    exact (Convergence.iterCovComp_eq_iterCov (g p.1) (metricRm04 (g p.1)) (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) (coordinateFrameSet_open (I := I) x₀)
      a (hsub hp.2) n).symm
  have hnorm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 (4 + a)
        (iterCov (g p.1) 4 (metricRm04 (g p.1)) a p.2)) (J ×ˢ (univ : Set M)) := by
    intro p hp
    let u := chartLeviCivitaGoodSet (I := I) p.2
    let frame := coordinateFrameAt (I := I) p.2
    let inv := fun q : ℝ × M => fun i j : CoordinateIdx (𝕜 := ℝ) E =>
      MetricCompatibility.inverseMetricFlatModelInChartComponent (g q.1) p.2 i j (extChartAt I p.2 q.2)
    let comp := fun q : ℝ × M => fun n : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E =>
      iterCov (g q.1) 4 (metricRm04 (g q.1)) a q.2 (frameTuple frame q.2 n)
    have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => ∑ ns : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E,
          ∑ ms : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E,
            (∏ i : Fin (4 + a), inv q (ns i) (ms i)) * comp q ns * comp q ms) (J ×ˢ u) := by
      intro q hq
      refine ContMDiffWithinAt.sum fun ns _ => ContMDiffWithinAt.sum fun ms _ => ?_
      exact ((ContMDiffWithinAt.prod fun i _ =>
        inverseComponents_contMDiffOn g J hgram p.2 (ns i) (ms i) q hq).mul
          (hcov p.2 ns q hq)).mul
          (hcov p.2 ms q hq)
    have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => normSq0S (g q.1) q.2 (4 + a)
          (iterCov (g q.1) 4 (metricRm04 (g q.1)) a q.2)) (J ×ˢ u) := by
      apply hs.congr
      intro q hq
      have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
      rw [normSq0S_eq_coord (g q.1) q.2 (4 + a) (coordinateFrameAtBasis (I := I) p.2 hx)
        (inv q) (MetricCompatibility.gInvBasisAt (g q.1) p.2 hx)]
      have hb (slots : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E) :
          (fun j => coordinateFrameAtBasis (I := I) p.2 hx (slots j)) = frameTuple frame q.2 slots := by
        funext j
        exact coordinateFrameAt_basis_apply (I := I) p.2 hx (slots j)
      simp only [coordInner0S, tensor0SComponent_apply, hb]
      rfl
    have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
    apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
    have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
      ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
    exact ⟨hq.1, hqu⟩
  exact ⟨hcomponents, hchart, hcov, hnorm⟩

end DifferentialGeometry.Geometry.Metric
