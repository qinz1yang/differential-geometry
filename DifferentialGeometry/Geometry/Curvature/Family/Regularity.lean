module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.JointRicciContinuity
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
public import DifferentialGeometry.Analysis.Matrix.SmoothInverse
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative

public section

open Set Function Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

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
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Sp : Set (ℝ × M)}
    (hSp : Sp ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α)
    (k : ℕ) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M =>
        iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) α i j)
          (extChartAt I α q.2)) Sp := by
  have hF := DifferentialGeometry.Geometry.Metric.chartGramOnE_set (I := I) g J α hsmooth i j
  have hcore := (spatialJet_set
    (G := fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α i j y)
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
theorem continuousOn_ricci_riemann_scalar_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      J (fun t x => metricRicciAt (I := I) (g t) x) ∧
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      J
      (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g t) x) ∧
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g q.1) q.2)
      (J ×ˢ (Set.univ : Set M)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet_of_chartBasisComp _
      (fun x₀ => chartLeviCivitaGoodSet (I := I) x₀)
      (fun x₀ => (chartLeviCivitaGoodSet_isOpen (I := I) x₀).mem_nhds
        (self_mem_chartLeviCivitaGoodSet (I := I) (α := x₀)))
    intro x₀ idx
    have hframe := Coordinates.MetricJet.ricciChartFrameComp_jointContinuousOn (I := I) g x₀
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
    have hvec : (fun k : Fin 2 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) q.2)
        = DifferentialGeometry.Geometry.Curvature.vec2
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 0) q.2)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 1) q.2) := by
      funext k; fin_cases k <;> rfl
    change metricRicciAt (I := I) (g q.1.1) q.2
        (fun k : Fin 2 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) q.2) = _
    rw [hvec]
    exact metricRicciAt_apply_eq_ricciTensor (g q.1.1) q.2 _ _
  · apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet_of_chartBasisComp _
      (fun x₀ => chartLeviCivitaGoodSet (I := I) x₀)
      (fun x₀ => (chartLeviCivitaGoodSet_isOpen (I := I) x₀).mem_nhds
        (self_mem_chartLeviCivitaGoodSet (I := I) (α := x₀)))
    intro x₀ idx
    have hsum : ContinuousOn
        (fun q : ℝ × M =>
          ∑ l : Fin (Module.finrank ℝ E),
            chartRiemannTensor (I := I) (g q.1) x₀ (idx 2) (idx 0) (idx 1) l (extChartAt I x₀ q.2) *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g q.1) x₀ q.2 (idx 3) l)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
      refine continuousOn_finsetSum _ (fun l _ => ?_)
      refine (Coordinates.MetricJet.chartRiemannTensor_joint_continuousOn (I := I) g x₀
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
    exact DifferentialGeometry.Geometry.Curvature.coord_eq (I := I) (g q.1.1) x₀ idx hq
  · refine continuousOn_of_locally_continuousOn ?_
    intro p hp
    have hgood : p.2 ∈ chartLeviCivitaGoodSet (I := I) p.2 :=
      self_mem_chartLeviCivitaGoodSet (I := I) (α := p.2)
    let U : Set (ℝ × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) p.2
    refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) p.2),
      ⟨Set.mem_univ p.1, hgood⟩, ?_⟩
    have hcs := Coordinates.MetricJet.chartScalar_jointContinuousOn (I := I) g p.2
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
theorem ricciCont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Ioo a b) (fun t x => metricRicciAt (I := I) (g t) x) :=
  (continuousOn_ricci_riemann_scalar_of_chartGram (I := I) g (Set.Ioo a b) hsmooth).1

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem rm04Cont_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      J
      (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g t) x) :=
  (continuousOn_ricci_riemann_scalar_of_chartGram (I := I) g J hsmooth).2.1

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem rm04Cont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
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
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g q.1) q.2)
      (J ×ˢ (Set.univ : Set M)) :=
  (continuousOn_ricci_riemann_scalar_of_chartGram (I := I) g J hsmooth).2.2

omit [CompactSpace M] in
omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem scalarCont_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g q.1) q.2)
      (Set.Ioo a b ×ˢ (Set.univ : Set M)) :=
  scalarCont_of_joint (I := I) g (Set.Ioo a b) hsmooth

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_jointContDiffOn {G : ℝ × E → ℝ} {U : Set (ℝ × E)}
    (hUopen : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun z : E => G (q.1, z)) q.2) U := by
  have hUniq : UniqueDiffOn ℝ U := hUopen.uniqueDiffOn
  have hfd : ContDiffOn ℝ ∞ (fun q : ℝ × E => fderiv ℝ G q) U :=
    (hG.fderivWithin hUniq (by simp)).congr
      (fun q hq => (fderivWithin_of_isOpen hUopen hq).symm)
  refine (hfd.clm_apply (contDiffOn_const
    (c := ((0, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m) : ℝ × E)))).congr ?_
  intro q hq
  have hdiffAt : DifferentiableAt ℝ G q :=
    (hG.differentiableOn (by simp)).differentiableAt (hUopen.mem_nhds hq)
  have hι : HasFDerivAt (fun z : E => (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ E) q.2 := by
    have hι' : HasFDerivAt (fun z : E => (q.1, z))
        (ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E)) q.2 :=
      (hasFDerivAt_const (q.1) q.2).prodMk (hasFDerivAt_id q.2)
    refine hι'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hslice : HasFDerivAt (fun z : E => G (q.1, z))
      ((fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ E)) q.2 :=
    hdiffAt.hasFDerivAt.comp q.2 hι
  change fderiv ℝ (fun z : E => G (q.1, z)) q.2 ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m)
      = (fderiv ℝ G q) ((0, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m) : ℝ × E)
  rw [hslice.fderiv]
  simp [ContinuousLinearMap.inr_apply]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_set {G : ℝ × E → ℝ} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G (J ×ˢ V)) (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun z : E => G (q.1, z)) q.2)
      (J ×ˢ V) := by
  have hfd := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => G (t, y)) hJ hV hG
  refine (hfd.clm_apply (contDiffOn_const (c := (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m))).congr ?_
  intro q _
  rfl

private lemma matrixDet_contDiffOn {n : ℕ} {s : Set ℝ}
    (N : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun t : ℝ => N t a b) s) :
    ContDiffOn ℝ ∞ (fun t : ℝ => (N t).det) s := by
  exact DifferentialGeometry.Analysis.contDiffOn_matrix_det hN

private lemma matrixAdjugate_contDiffOn {n : ℕ} {s : Set ℝ}
    (N : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun t : ℝ => N t a b) s) (k l : Fin n) :
    ContDiffOn ℝ ∞ (fun t : ℝ => (N t).adjugate k l) s := by
  exact DifferentialGeometry.Analysis.contDiffOn_matrix_adjugate_entry hN k l

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma chartInvGramOnE_contDiff_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E) (s : Set ℝ)
    (h_entry : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s)
    (hx : ((extChartAt I α).symm y) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun t : ℝ => chartInvGramOnE (I := I) (g_DT t) α i j y) s := by
  classical
  set Gmat : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun t => Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y with hGmat_def
  have hGmat_eq : ∀ t, Gmat t = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α ((extChartAt I α).symm y) := by
    intro t; ext a b; rw [hGmat_def]; simp only [Matrix.of_apply]; rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
  have hentryG : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => Gmat t a b) s := by
    intro a b; simpa only [hGmat_def, Matrix.of_apply] using h_entry a b
  have hcongr : ∀ t ∈ s,
      chartInvGramOnE (I := I) (g_DT t) α i j y = ((Gmat t).det)⁻¹ * (Gmat t).adjugate i j := by
    intro t _
    rw [chartInvGramOnE_def]
    unfold chartInvGramMatrix
    rw [Matrix.inv_def]
    change (Ring.inverse (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α
            ((extChartAt I α).symm y)).det •
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α ((extChartAt I α).symm y)).adjugate) i j =
        ((Gmat t).det)⁻¹ * (Gmat t).adjugate i j
    rw [Matrix.smul_apply, smul_eq_mul, hGmat_eq t]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContDiffOn.congr ?_ hcongr
  refine ContDiffOn.mul ?_ (matrixAdjugate_contDiffOn Gmat hentryG i j)
  refine (matrixDet_contDiffOn Gmat hentryG).inv ?_
  intro t _
  have hpos := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT t) α hx
  have heq : (Gmat t).det
      = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α ((extChartAt I α).symm y)).det := by rw [hGmat_eq t]
  rw [heq]; exact ne_of_gt hpos

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma chartChristoffelBracket_contDiff
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (i j l : Fin (Module.finrank ℝ E))
    (y : E) (s : Set ℝ)
    (hp1 : ∀ m a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContDiffOn ℝ ∞ (fun t : ℝ => chartChristoffelBracket (I := I) (g_DT t) α i j l y) s := by
  have heq : (fun t : ℝ => chartChristoffelBracket (I := I) (g_DT t) α i j l y)
      = fun t : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l j) y +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l i) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y := by
    funext t; rfl
  rw [heq]
  exact ((hp1 i l j).add (hp1 j l i)).sub (hp1 l i j)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma chartChristoffelBracketDeriv_contDiff
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (m i j l : Fin (Module.finrank ℝ E))
    (y : E) (s : Set ℝ)
    (hp2 : ∀ m' l' a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m' (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l' (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b))
          y)
        s) :
    ContDiffOn ℝ ∞ (fun t : ℝ => chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y) s := by
  have heq : (fun t : ℝ => chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y)
      = fun t : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l j)) y +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l i)) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j)) y := by
    funext t; rfl
  rw [heq]
  exact ((hp2 m i l j).add (hp2 m j l i)).sub (hp2 m l i j)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_chartInvGramOnE_contDiff
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (m k l : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hp0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s)
    (hp1 : ∀ m' a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m' (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContDiffOn ℝ ∞
      (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y) s := by
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y =
        -∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT t) α k a y *
              chartInvGramOnE (I := I) (g_DT t) α b l y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y := by
    intro t _
    exact partialDeriv_chartInvGramOnE_eq (I := I) (g_DT t) α y m k l hy
  refine ContDiffOn.congr ?_ heq
  refine ContDiffOn.neg ?_
  refine ContDiffOn.sum (fun a _ => ContDiffOn.sum (fun b _ => ?_))
  exact ((chartInvGramOnE_contDiff_in_metric_at (I := I) g_DT α y s hp0 hx k a).mul
    (chartInvGramOnE_contDiff_in_metric_at (I := I) g_DT α y s hp0 hx b l)).mul (hp1 m a b)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma chartChristoffel_contDiff_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (a b k : Fin (Module.finrank ℝ E))
    (y : E) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hp0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s)
    (hp1 : ∀ m a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContDiffOn ℝ ∞ (fun t : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b k y) s := by
  have hrewrite : (fun t : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b k y) =
      fun t : ℝ =>
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) (g_DT t) α ((extChartAt I α).symm y) k l *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l b) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l a) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) := by
    funext t; rw [ChartBridge.chartChristoffel_def]
  rw [hrewrite]
  refine ContDiffOn.mul contDiffOn_const ?_
  refine ContDiffOn.sum (fun l _ => ?_)
  refine ContDiffOn.mul ?_ ?_
  · have hcongr : (fun t : ℝ => chartInvGramMatrix (I := I) (g_DT t) α
          ((extChartAt I α).symm y) k l)
        = fun t : ℝ => chartInvGramOnE (I := I) (g_DT t) α k l y := by funext t; rfl
    rw [hcongr]
    exact chartInvGramOnE_contDiff_in_metric_at (I := I) g_DT α y s hp0 hx k l
  · exact ((hp1 a l b).add (hp1 b l a)).sub (hp1 l a b)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_chartChristoffel_contDiff
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (m i j k : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hp0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s)
    (hp1 : ∀ m a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (hp2 : ∀ m' l' a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m' (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l' (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b))
          y)
        s) :
    ContDiffOn ℝ ∞
      (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j k) y) s := by
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j k) y =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y *
              chartChristoffelBracket (I := I) (g_DT t) α i j l y +
            chartInvGramOnE (I := I) (g_DT t) α k l y *
              chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y) := by
    intro t _
    exact partialDeriv_chartChristoffel_eq (I := I) (g_DT t) α m i j k hy
  refine ContDiffOn.congr ?_ heq
  refine ContDiffOn.mul contDiffOn_const ?_
  refine ContDiffOn.sum (fun l _ => ?_)
  refine ContDiffOn.add (ContDiffOn.mul ?_ ?_) (ContDiffOn.mul ?_ ?_)
  · exact partialDeriv_chartInvGramOnE_contDiff (I := I) g_DT α m k l hy s hx hp0 hp1
  · exact chartChristoffelBracket_contDiff (I := I) g_DT α i j l y s hp1
  · exact chartInvGramOnE_contDiff_in_metric_at (I := I) g_DT α y s hp0 hx k l
  · exact chartChristoffelBracketDeriv_contDiff (I := I) g_DT α m i j l y s hp2

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma chartRiemannTensor_contDiff
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (i j k r : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hp0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s)
    (hp1 : ∀ m a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (hp2 : ∀ m' l' a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m' (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l' (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b))
          y)
        s) :
    ContDiffOn ℝ ∞ (fun t : ℝ => chartRiemannTensor (I := I) (g_DT t) α i j k r y) s := by
  have heq : (fun t : ℝ => chartRiemannTensor (I := I) (g_DT t) α i j k r y)
      = fun t : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i k r) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j r) y +
            (∑ n : Fin (Module.finrank ℝ E),
              (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α j n r y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i k n y -
                ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α k n r y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j n y)) := by
    funext t; rw [chartRiemannTensor_def]
  rw [heq]
  have hΓ : ∀ a b c : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b c y) s :=
    fun a b c => chartChristoffel_contDiff_in_metric_at (I := I) g_DT α a b c y s hx hp0 hp1
  refine ContDiffOn.add (ContDiffOn.sub ?_ ?_) ?_
  · exact partialDeriv_chartChristoffel_contDiff (I := I) g_DT α j i k r hy s hx hp0 hp1 hp2
  · exact partialDeriv_chartChristoffel_contDiff (I := I) g_DT α k i j r hy s hx hp0 hp1 hp2
  · refine ContDiffOn.sum (fun n _ => ?_)
    exact ((hΓ j n r).mul (hΓ i k n)).sub ((hΓ k n r).mul (hΓ i j n))

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chartRicciTensor_contDiff
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (i k : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hp0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s)
    (hp1 : ∀ m a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (hp2 : ∀ m' l' a b : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m' (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l' (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b))
          y)
        s) :
    ContDiffOn ℝ ∞ (fun t : ℝ => chartRicciTensor (I := I) (g_DT t) α i k y) s := by
  have heq : (fun t : ℝ => chartRicciTensor (I := I) (g_DT t) α i k y)
      = fun t : ℝ => ∑ j : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) (g_DT t) α i j k j y := by
    funext t; rw [chartRicciTensor_def]
  rw [heq]
  refine ContDiffOn.sum (fun j _ => ?_)
  exact chartRiemannTensor_contDiff (I := I) g_DT α i j k j hy s hx hp0 hp1 hp2

omit [CompactSpace M] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chartTimeSlice_contDiffOn {α : M} {J : Set ℝ} {y : E}
    (hy : y ∈ interior (extChartAt I α).target) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ interior (extChartAt I α).target)) :
    ContDiffOn ℝ ∞ (fun t : ℝ => f (t, y)) J :=
  hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hy⟩)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarTime_of_joint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ J) (x : M) :
    DifferentiableWithinAt ℝ (fun s : ℝ => metricScalarAt (I := I) (g s) x) J t := by
  classical
  have hgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hyint : (extChartAt I x x) ∈ interior (extChartAt I x).target :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hgood
  have hxbase : ((extChartAt I x).symm (extChartAt I x x)) ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [(extChartAt I x).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hgood)]
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hgood
  have hjoint : ∀ c d : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) x c d p.2)
        (J ×ˢ interior (extChartAt I x).target) :=
    fun c d => DifferentialGeometry.Geometry.Metric.chartGramOnE_set (I := I) g J x hsmooth c d
  have hp0 : ∀ c d : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g s) x c d (extChartAt I x x))
        J :=
    fun c d => chartTimeSlice_contDiffOn hyint (hjoint c d)
  have hp1 : ∀ m c d : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g s) x c d) (extChartAt I x x)) J :=
    fun m c d => chartTimeSlice_contDiffOn hyint
      (partialDeriv_set hJ isOpen_interior (hjoint c d) m)
  have hp2 : ∀ m l c d : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g s) x c d))
          (extChartAt I x x)) J :=
    fun m l c d => chartTimeSlice_contDiffOn hyint
      (partialDeriv_set hJ isOpen_interior
        (partialDeriv_set hJ isOpen_interior (hjoint c d) l) m)
  have hcd : ContDiffOn ℝ ∞
      (fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (g s) x i j (extChartAt I x x) *
          chartRicciTensor (I := I) (g s) x i j (extChartAt I x x)) J := by
    refine ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => ?_))
    exact (chartInvGramOnE_contDiff_in_metric_at (I := I) g x (extChartAt I x x) J
        hp0 hxbase i j).mul
      (chartRicciTensor_contDiff (I := I) g x i j hyint J hxbase hp0 hp1 hp2)
  have hsum_eq : ∀ s' : ℝ, metricScalarAt (I := I) (g s') x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (g s') x i j (extChartAt I x x) *
          chartRicciTensor (I := I) (g s') x i j (extChartAt I x x) := by
    intro s'
    rw [DifferentialGeometry.Geometry.Curvature.metricScalar_chartTrace_eq (I := I) (g s') x hgood]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [ricciTensor_chartBasisVec_alpha_eq (I := I) (g s') x i j hgood]
  exact ((hcd.congr (fun s' _ => hsum_eq s')).differentiableOn (by simp)) t ht

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarTime_interior_of_chartGram [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ Set.Ioo a b) (x : M) :
    DifferentiableWithinAt ℝ (fun s : ℝ => metricScalarAt (I := I) (g s) x) (Set.Ioo a b) t :=
  scalarTime_of_joint (I := I) g (Set.Ioo a b) isOpen_Ioo.uniqueDiffOn hsmooth t ht x
end DifferentialGeometry.Geometry.Curvature
