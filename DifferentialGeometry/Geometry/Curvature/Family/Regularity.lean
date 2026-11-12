module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.JointRicciContinuity
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter

@[expose] public section

open Set Function Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma spatialJet_set
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → E → F} {J : Set ℝ} {V : Set E}
    (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V)) (k : ℕ) :
    ContDiffOn ℝ ∞
      (Function.uncurry (fun t y => iteratedFDeriv ℝ k (G t) y)) (J ×ˢ V) := by
  exact DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn hV hG k

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem chartGram_jet_set
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (α : M)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Sp : Set (ℝ × M)}
    (hSp : Sp ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α)
    (k : ℕ) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M =>
        iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g q.1) α i j)
          (extChartAt I α q.2)) Sp := by
  have hF := DifferentialGeometry.RicciFlow.chartGramOnE_set (I := I) g J α hsmooth i j
  have hcore := (spatialJet_set
    (G := fun t y => DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g t) α i j y)
    isOpen_interior hF k).continuousOn
  have hΨcont : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I α q.2)) Sp :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) (hSp hq).2))
  have hΨmaps : Set.MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) Sp
      (J ×ˢ interior ((extChartAt I α).target)) :=
    fun q hq => ⟨(hSp hq).1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hSp hq).2⟩
  refine (hcore.comp hΨcont hΨmaps).congr ?_
  intro q _
  rfl

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem ricciCont_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      J (fun t x => metricRicciAt (I := I) (g t) x) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp _
    (fun x₀ => chartLeviCivitaGoodSet (I := I) x₀)
    (fun x₀ => (chartLeviCivitaGoodSet_isOpen (I := I) x₀).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) (α := x₀)))
  intro x₀ idx
  have hframe := JointRicciContinuity.ricciChartFrameComp_jointContinuousOn (I := I) g x₀
    (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) (fun q hq => hq.2)
    (fun a' b' => chartGram_jet_set
      (I := I) g J x₀ hsmooth subset_rfl 0 a' b')
    (fun a' b' => chartGram_jet_set
      (I := I) g J x₀ hsmooth subset_rfl 1 a' b')
    (fun a' b' => chartGram_jet_set
      (I := I) g J x₀ hsmooth subset_rfl 2 a' b')
    (idx 0) (idx 1)
  have hincl : ContinuousOn
      (fun q : {t : ℝ // t ∈ J} × M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ J} × M | q.2 ∈ chartLeviCivitaGoodSet (I := I) x₀} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : Set.MapsTo
      (fun q : {t : ℝ // t ∈ J} × M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ J} × M | q.2 ∈ chartLeviCivitaGoodSet (I := I) x₀}
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hcomp := hframe.comp hincl hmaps
  refine hcomp.congr ?_
  intro q _
  have hvec : (fun k : Fin 2 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx k) q.2)
      = DifferentialGeometry.Geometry.Curvature.vec2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx 0) q.2)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx 1) q.2) := by
    funext k; fin_cases k <;> rfl
  change metricRicciAt (I := I) (g q.1.1) q.2
      (fun k : Fin 2 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx k) q.2) = _
  rw [hvec]
  exact metricRicciAt_apply_eq_ricciTensor (g q.1.1) q.2 _ _

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem ricciCont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Ioo a b) (fun t x => metricRicciAt (I := I) (g t) x) :=
  ricciCont_of_joint (I := I) g (Set.Ioo a b) hsmooth

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem rm04Cont_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      J
      (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g t) x) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp _
    (fun x₀ => chartLeviCivitaGoodSet (I := I) x₀)
    (fun x₀ => (chartLeviCivitaGoodSet_isOpen (I := I) x₀).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) (α := x₀)))
  intro x₀ idx
  have hsum : ContinuousOn
      (fun q : ℝ × M =>
        ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) (g q.1) x₀ (idx 2) (idx 0) (idx 1) l (extChartAt I x₀ q.2) *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g q.1) x₀ q.2 (idx 3) l)
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    refine continuousOn_finsetSum _ (fun l _ => ?_)
    refine (JointRicciContinuity.chartRiemannTensor_joint_continuousOn (I := I) g x₀
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) (fun q hq => hq.2)
        (fun a' b' => chartGram_jet_set
          (I := I) g J x₀ hsmooth subset_rfl 0 a' b')
        (fun a' b' => chartGram_jet_set
          (I := I) g J x₀ hsmooth subset_rfl 1 a' b')
        (fun a' b' => chartGram_jet_set
          (I := I) g J x₀ hsmooth subset_rfl 2 a' b')
        (idx 2) (idx 0) (idx 1) l).mul ?_
    exact ((hsmooth x₀ (idx 3) l).continuousOn).mono
      (Set.prod_mono subset_rfl
        (fun y hy => chartLeviCivitaGoodSet_mem_baseSet (I := I) hy))
  have hincl : ContinuousOn
      (fun q : {t : ℝ // t ∈ J} × M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ J} × M | q.2 ∈ chartLeviCivitaGoodSet (I := I) x₀} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : Set.MapsTo
      (fun q : {t : ℝ // t ∈ J} × M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ J} × M | q.2 ∈ chartLeviCivitaGoodSet (I := I) x₀}
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hcomp := hsum.comp hincl hmaps
  refine hcomp.congr ?_
  intro q hq
  exact DifferentialGeometry.RicciFlow.coord_eq (I := I) (g q.1.1) x₀ idx hq

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem rm04Cont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      (Set.Ioo a b)
      (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g t) x) :=
  rm04Cont_of_joint (I := I) g (Set.Ioo a b) hsmooth

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem scalarCont_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g q.1) q.2)
      (J ×ˢ (Set.univ : Set M)) := by
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  have hgood : p.2 ∈ chartLeviCivitaGoodSet (I := I) p.2 :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := p.2)
  let U : Set (ℝ × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) p.2
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) p.2),
    ⟨Set.mem_univ p.1, hgood⟩, ?_⟩
  have hcs := JointRicciContinuity.chartScalar_jointContinuousOn (I := I) g p.2
    (J ×ˢ chartLeviCivitaGoodSet (I := I) p.2) (fun q hq => hq.2)
    (fun a' b' => chartGram_jet_set
      (I := I) g J p.2 hsmooth subset_rfl 0 a' b')
    (fun a' b' => chartGram_jet_set
      (I := I) g J p.2 hsmooth subset_rfl 1 a' b')
    (fun a' b' => chartGram_jet_set
      (I := I) g J p.2 hsmooth subset_rfl 2 a' b')
  refine hcs.mono ?_
  intro q hq
  exact ⟨hq.1.1, hq.2.2⟩

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem scalarCont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g q.1) q.2)
      (Set.Ioo a b ×ˢ (Set.univ : Set M)) :=
  scalarCont_of_joint (I := I) g (Set.Ioo a b) hsmooth

end DifferentialGeometry.Geometry.Curvature
