module

public import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.Bound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Completeness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.CompactFlowExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MixedCurvatureBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.ChartJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.UniformMetricTimeBounds
public import DifferentialGeometry.Geometry.Metric.CompactDoublePatchCurvature
public import DifferentialGeometry.Geometry.Metric.MetricTruncationNorm
public import DifferentialGeometry.Geometry.Curvature.Bounds.ReferenceCurvatureBounds
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

section x_descaf_design_111_20


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

theorem exists_uniform_compact_flows_of_curvature_derivative_bounds
    (hdim : Module.finrank ℝ E = 3) (A : ℕ → ℝ) :
    ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
      (∀ k : ℕ, ∀ x : M,
        Real.sqrt (normSq0S g₀ x (4 + k) (iterCov g₀ 4 (metricRm04 g₀) k x)) ≤ A k) →
      ∃ S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 τ hτ.le),
        IsSolutionOn S ∧ S.base.metric 0 = g₀ ∧
        (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (S.base.metric t)) ∧
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 τ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
        (∀ t ∈ Icc 0 τ, ∀ (x : M) (v w : TangentSpace I x),
          HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
            (-2 * ricciTensor (S.base.metric t) x v w) (Ici 0) t) ∧
        ∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : M,
          Real.sqrt (normSq0S (S.base.metric t) x (4 + a)
            (iteratedCovariantTimeDerivWithin S.base.metric
              (fun r => nablaKRm04Field S r a x) (Icc 0 τ) b t)) ≤ B N := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let τ := compactCurvatureControlTime 3 (A 0)
  have hτ : 0 < τ := compactCurvatureControlTime_pos _ _
  let K := Real.sqrt (2 * A 0 ^ 2 + 1)
  let B := fun N => endpointMixedCurvatureBound 3 N τ K A
  refine ⟨τ, hτ, B, (fun N => endpointMixedCurvatureBound_nonneg _ N _ _ _), ?_⟩
  intro g₀ hA
  have hi (x : M) : Real.sqrt (normSq0S g₀ x 4 (metricRm04 g₀ x)) ≤ A 0 := hA 0 x
  obtain ⟨T, hT, ⟨P⟩⟩ := exists_compact_flow_beyond_control_time g₀ hdim (A 0) hi
  have hτT : τ < T := by simpa only [hdim] using hT
  let D := RealTimeInterval.closed 0 τ hτ.le
  let S := P.S.timeRestrict D
  have hsub : Icc 0 τ ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hτT⟩
  have hS : IsSolutionOn S := isSolutionOn_timeRestrict P.isSolution hsub
    (fun t ht => ⟨ht.1, ht.2.trans hτT⟩)
  have hstart : S.base.metric 0 = g₀ := P.start
  have hg (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 τ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    (P.joint x₀ i j).mono (prod_mono hsub subset_rfl)
  have hcurv : ∀ t ∈ Icc 0 τ, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) ≤ K := by
    have hinitial (x : M) : Real.sqrt (normSq0S (P.S.base.metric 0) x 4
        (metricRm04 (P.S.base.metric 0) x)) ≤ A 0 := by
      have he : P.S.base.metric 0 = g₀ := P.start
      rw [he]
      exact hi x
    exact curvature_bound_from_initial_compact τ hτ.le (A 0) (by simp only [τ, hdim, le_refl]) _ P.S P.isSolution hsub
      (fun t ht => ⟨ht.1, ht.2.trans hτT⟩)
      (fun x₀ i j => (P.joint x₀ i j).mono (prod_mono hsub subset_rfl)) hinitial
  refine ⟨S, hS, hstart, (fun _ _ => ⟨by infer_instance⟩), hg, ?_, ?_⟩
  · intro t ht x v w
    exact P.pde t (hsub ht) x v w
  · intro N a b hab t ht x
    have hinit (j : ℕ) (_hj : j ≤ 3 * N) (y : M) :
        Real.sqrt (nablaKRm04NormSqIntrinsic S j 0 y) ≤ A j := by
      unfold nablaKRm04NormSqIntrinsic
      rw [nablaKRm_eq_iterCov]
      change Real.sqrt (normSq0S (S.base.metric 0) y (4 + j)
        (iterCov (S.base.metric 0) 4 (metricRm04 (S.base.metric 0)) j y)) ≤ A j
      rw [hstart]
      exact hA j y
    have hdense : D.carrier ⊆ closure D.regular := by
      change Icc 0 τ ⊆ closure (Ioo 0 τ)
      rw [closure_Ioo hτ.ne]
    have hh := mixed_curvature_bound_on_slab τ hτ.le N K A D S hS (uniqueDiffOn_Icc hτ)
      hg hdense (Or.inr (inferInstance : CompactSpace M)) subset_rfl subset_rfl hcurv hinit
      a b hab t ht x
    simp only [hdim] at hh
    convert hh using 1
    all_goals rfl
end DifferentialGeometry.RicciFlow
end


open DifferentialGeometry.RicciFlow

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.RicciFlow

section JetContinuity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem closed_gram_jets_of_time_bounds
    (gRef : SmoothRiemannianMetric I M) (τ : ℝ) (g : ℝ → SmoothRiemannianMetric I M)
    (hlip : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
        metricDerivNorm a (g s) (g t) gRef x ≤ Lp * |s - t|) :
    ∀ (r : ℕ) (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × E => iteratedFDeriv ℝ r (chartGramOnE (g p.1) x₀ i j) p.2)
        (Icc 0 τ ×ˢ interior (extChartAt I x₀).target) := by
  intro r x₀ i j p₀ hp₀
  obtain ⟨C, hCc, hCint, hCsub⟩ := exists_compact_subset isOpen_interior hp₀.2
  have hCtgt : C ⊆ (extChartAt I x₀).target := hCsub.trans interior_subset
  let K : Set M := (extChartAt I x₀).symm '' C
  have hKc : IsCompact K :=
    hCc.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) x₀).mono hCtgt)
  obtain ⟨Lp, hLp, hb⟩ := hlip K hKc r
  have hcOn : ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ r (chartGramOnE (g p.1) x₀ i j) p.2)
      (Icc 0 τ ×ˢ C) :=
    DifferentialGeometry.CheegerGromovCompactness.chartGram_jets_continuousOn_of_metric_time_lipschitz
      (g := g) (R := gRef) (J := Icc 0 τ) (p := x₀) (r := r) hCc hCtgt hb i j
  have hmem : Icc 0 τ ×ˢ C ∈ 𝓝[Icc 0 τ ×ˢ interior (extChartAt I x₀).target] p₀ := by
    have hnhds : (univ ×ˢ interior C : Set (ℝ × E)) ∈ 𝓝 p₀ :=
      prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hCint)
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hnhds) ?_
    rintro ⟨t, z⟩ ⟨⟨ht, _⟩, _, hzC⟩
    exact ⟨ht, interior_subset hzC⟩
  exact (hcOn.continuousWithinAt ⟨hp₀.1, interior_subset hCint⟩).mono_of_mem_nhdsWithin hmem

end JetContinuity

section ReferenceLimit
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq (I := I)} {P : PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ}

theorem exists_complete_closed_reference_limit
    (Φ : PointedCGHMaps (I := I) X P subseq)
    (τ : ℝ) (hτ : 0 < τ)
    (hcar : X.D.carrier ⊆ Icc 0 τ) (hreg : Ioo 0 τ ⊆ X.D.regular)
    (hP : MetricComplete (I := I) P)
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hinit : ∀ j : ℕ,
      sourceMetric Φ hsrc htgt j 0 = sourceMetricRestriction Φ P.metric j)
    (hequiv :
      letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : T2Space P.M := P.t2
      letI : IsManifold I ∞ P.M := P.smooth
      letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ j : ℕ,
        letI : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
        letI : ChartedSpace H (SourceDomain Φ j) := sourceDomCharted Φ j
        letI : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
        letI : IsManifold I ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
        letI : SigmaCompactSpace (SourceDomain Φ j) := sourceDomSigmaOf Φ j (hsrc j)
        ∀ t ∈ Icc 0 τ,
          MetricUniformEquivalentOn univ (sourceMetricRestriction Φ P.metric j)
            (sourceMetric Φ hsrc htgt j t) Λ)
    (src : SourceMetricCovariantLipschitzBounds Φ P.metric hsrc htgt 0 τ) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ∃ bf : BumpFamily Φ,
    ∃ co : FlowMetricConvergenceData Φ P.metric bf hsrc htgt 0 τ,
      (∀ (j : ℕ) (t : ℝ), t ∈ Icc 0 τ →
        letI : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
        letI : ChartedSpace H (SourceDomain Φ j) := sourceDomCharted Φ j
        letI : IsManifold I ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
        ∀ (y : SourceDomain Φ j) (v : TangentSpace I y),
          Λ⁻¹ * P.metric.inner y.val v v ≤
            (sourceMetric Φ hsrc htgt j t).inner y v v) ∧
      (∀ q : ℕ, ∃ Cq : ℝ, ∀ (j : ℕ) (t : ℝ), t ∈ Icc 0 τ →
        ∀ x ∈ bf.grow j,
          metricCovDerivNorm q (gSeqExt Φ P.metric bf hsrc htgt j t)
            P.metric x ≤ Cq) ∧
      co.gInf 0 = P.metric ∧
      (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
      (∀ (r : ℕ) (x₀ : P.M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × E => iteratedFDeriv ℝ r
            (chartGramOnE (co.gInf p.1) x₀ i j) p.2)
          (Icc 0 τ ×ˢ interior (extChartAt I x₀).target)) ∧
      (∀ (x₀ : P.M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × P.M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (co.gInf p.1) x₀ p.2 i j)
          (Icc 0 τ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Ioo 0 τ, ∀ (x : P.M) (v w : TangentSpace I x),
        HasDerivAt (fun s => (co.gInf s).inner x v w)
          (-2 * ricciTensor (co.gInf t) x v w) t) ∧
      ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
        ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
          metricDerivNorm a (co.gInf s) (co.gInf t) P.metric x ≤ Lp * |s - t| := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let bf : BumpFamily Φ := Classical.choice (nonempty_bumpFamily Φ)
  let co := metricConvergenceDataOfSourceCovariantLipschitz Φ P.metric bf hsrc htgt hτ.le hΛ hequiv src
  have hlow : 0 < Λ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  have hbound : ∀ (j : ℕ) (t : ℝ), t ∈ Icc 0 τ →
      letI : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
      letI : ChartedSpace H (SourceDomain Φ j) := sourceDomCharted Φ j
      letI : IsManifold I ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
      ∀ (y : SourceDomain Φ j) (v : TangentSpace I y),
        Λ⁻¹ * P.metric.inner y.val v v ≤
          (sourceMetric Φ hsrc htgt j t).inner y v v := by
    intro j t ht
    let : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
    let : ChartedSpace H (SourceDomain Φ j) := sourceDomCharted Φ j
    let : IsManifold I ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
    intro y v
    exact ((hequiv j t ht).2 y (mem_univ y) v).1
  have hcovTail := covTail_of_bounds Φ P.metric bf hsrc htgt 0 τ (by
    intro q
    obtain ⟨Cq, hCq, hcov⟩ := src.cov q
    exact ⟨Cq, hCq, fun j t ht y _ => hcov j t ht y⟩)
  have hlipTail := lipTail_of_source Φ P.metric bf hsrc htgt 0 τ (by
    intro p
    obtain ⟨Lp, hLp, hlip⟩ := src.lip p
    exact ⟨Lp, hLp, fun j s t hs ht a ha y _ => hlip j s t hs ht a ha y⟩)
  have hseq := gSeqExt_lower Φ P.metric bf hsrc htgt Λ⁻¹ 0 τ hlow hbound
  have hzero : co.gInf 0 = P.metric := by
    apply gInf_zero_eq Φ P.metric bf hsrc htgt 0 τ co ⟨le_rfl, hτ.le⟩ P.metric
    intro x v w ε hε
    refine ⟨0, ?_⟩
    intro j _ hx
    let : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
    let : ChartedSpace H (SourceDomain Φ j) := sourceDomCharted Φ j
    let : IsManifold I ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
    rw [hinit j]
    change |P.metric.inner x v w - P.metric.inner x v w| < ε
    simpa only [sub_self, abs_zero] using hε
  have hcomplete (t : ℝ) (ht : t ∈ Icc 0 τ) :
      RiemannianMetricComplete (co.gInf t) := by
    exact ⟨co.complete_at Φ hP (lt_min hlow zero_lt_one)
      (fun j r hr x v => hseq (co.φ j) r hr x v) ht⟩
  have hlimLip : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
        metricDerivNorm a (co.gInf s) (co.gInf t) P.metric x ≤ Lp * |s - t| := by
    intro K hK p
    obtain ⟨Lp, hLp, hseqLip⟩ := hgLip_gSeqExt Φ P.metric bf hsrc htgt 0 τ hlipTail (by
      intro j C _ p
      obtain ⟨Lp, hLp, hlip⟩ := src.lip p
      exact ⟨Lp, hLp, fun s t hs ht a ha y _ => hlip j s t hs ht a ha y⟩) K hK p
    refine ⟨Lp, hLp, ?_⟩
    apply metric_limit_derivative_norm_lipschitz K 0 τ p (gSeqExt Φ P.metric bf hsrc htgt) co.gInf P.metric co.φ Lp hseqLip
    intro t ht ε hε
    obtain ⟨j₀, hj₀⟩ := co.convergencePt K hK p ε hε
    exact ⟨j₀, fun j hj a ha x hx => hj₀ j hj t ht a ha x hx⟩
  have hjets := closed_gram_jets_of_time_bounds P.metric τ co.gInf hlimLip
  refine ⟨bf, co, hbound, hcovTail, hzero, hcomplete, hjets, ?_, ?_, hlimLip⟩
  · exact co.gramSmoothIcc Φ hτ hcar hreg hjets
  · intro t ht x v w
    exact co.metricPDE_regular Φ hcar (hreg ht) x v w

end ReferenceLimit
end DifferentialGeometry.RicciFlow
end

end x_descaf_design_111_20

open DifferentialGeometry.Geometry.Neck.StandardCap

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.StandardCap DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.RicciFlow
abbrev CapReferenceRestart.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CapReferenceRestart.E4 := EuclideanSpace ℝ (Fin 4)
abbrev CapReferenceRestart.S3 := Metric.sphere (0 : CapReferenceRestart.E4) 1
private local instance (U : Opens CapReferenceRestart.E3) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)

private theorem intrinsic_bound_on_ambient (k : ℕ) (ell B A : ℝ)
    (hA : ∀ (U : Opens CapReferenceRestart.E3) (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
      (∀ v : TangentSpace (𝓡 3) q,
        ell * (Geometry.Neck.StandardCap.metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
      (∀ j ≤ k + 2, metricDerivNorm j g
        (Geometry.Neck.StandardCap.metric.restrictOpen U)
        (Geometry.Neck.StandardCap.metric.restrictOpen U) q ≤ B) →
      Real.sqrt (normSq0S g q (4 + k) (iterCov g 4 (metricRm04 g) k q)) ≤ A)
    (g : SmoothRiemannianMetric (𝓡 3) CapReferenceRestart.E3)
    (hlow : ∀ (x : CapReferenceRestart.E3) (v : TangentSpace (𝓡 3) x),
      ell * Geometry.Neck.StandardCap.metric.inner x v v ≤ g.inner x v v)
    (hb : ∀ j ≤ k + 2, ∀ x : CapReferenceRestart.E3, metricDerivNorm j g
      Geometry.Neck.StandardCap.metric Geometry.Neck.StandardCap.metric x ≤ B)
    (x : CapReferenceRestart.E3) :
    Real.sqrt (normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x)) ≤ A := by
  let U : Opens CapReferenceRestart.E3 := ⊤
  let q : U := ⟨x, mem_univ x⟩
  have hh := hA U (g.restrictOpen U) q
    (fun v => hlow x v)
    (fun j hj => (metricDerivNorm_restrictOpen g Geometry.Neck.StandardCap.metric
      Geometry.Neck.StandardCap.metric U j q).le.trans (hb j hj x))
  have he := normSq_iterCov_metricRm04_of_metric_isometry_on_open
    (g.restrictOpen U) g (⊤ : Opens U) (Subtype.val : U → CapReferenceRestart.E3)
    (contMDiff_subtype_val.contMDiffOn)
    (fun y _ v w => by
      rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
      exact SmoothRiemannianMetric.restrictOpen_inner g U y v w)
    k ⟨q, mem_univ q⟩
  exact (congrArg Real.sqrt he).symm.le.trans hh

theorem exists_uniform_compact_truncation_curvature_bounds
    (ell : ℝ) (hell : 0 < ell) (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k) :
    ∃ A : ℕ → ℝ, (∀ k, 0 < A k) ∧
      ∀ g : SmoothRiemannianMetric (𝓡 3) CapReferenceRestart.E3,
      (∀ (x : CapReferenceRestart.E3) (v : TangentSpace (𝓡 3) x),
        ell * Geometry.Neck.StandardCap.metric.inner x v v ≤ g.inner x v v) →
      (∀ k : ℕ, ∀ x : CapReferenceRestart.E3, metricDerivNorm k g
        Geometry.Neck.StandardCap.metric Geometry.Neck.StandardCap.metric x ≤ C k) →
      ∀ (north : CapReferenceRestart.S3) (R : ℝ) (hR : max transitionEnd 2 + 2 ≤ R),
        transitionEnd + 4 ≤ R → ∀ k : ℕ, ∀ x : CapReferenceRestart.S3,
          Real.sqrt (normSq0S (compactDoubleTruncationMetric north R hR g) x (4 + k)
            (iterCov (compactDoubleTruncationMetric north R hR g) 4
              (metricRm04 (compactDoubleTruncationMetric north R hR g)) k x)) ≤ A k := by
  choose κ hκ hκbound using exists_uniform_metricTruncation_derivative_bound
  let Q : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (N + 1), C j
  have hQ (N : ℕ) : 0 ≤ Q N := Finset.sum_nonneg (fun j _ => hC j)
  let D : ℕ → ℝ := fun N => κ N * Q N
  have hD (N : ℕ) : 0 ≤ D N := mul_nonneg (hκ N).le (hQ N)
  let ell' : ℝ := min ell 1
  have hell' : 0 < ell' := lt_min hell zero_lt_one
  choose A _hA hAbound using fun k =>
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets_on_opens
      k ell' (D (k + 2)) hell' (hD (k + 2))
  obtain ⟨AC, hAC, hpatch⟩ := exists_uniform_bounds_iterCov_compactDoublePatchedMetric A
  refine ⟨AC, hAC, ?_⟩
  intro g hlower hjets north R hR hlarge
  have hRtwo : 2 < R := by linarith [le_max_right transitionEnd 2]
  have hinput (N j : ℕ) (hjN : j ≤ N) (x : CapReferenceRestart.E3) :
      metricDerivNorm j g Geometry.Neck.StandardCap.metric
        Geometry.Neck.StandardCap.metric x ≤ Q N := by
    exact (hjets j x).trans
      (Finset.single_le_sum (s := Finset.range (N + 1)) (a := j) (f := C)
        (fun i _ => hC i) (Finset.mem_range.mpr (by omega)))
  have htruncLower (x : CapReferenceRestart.E3) (v : TangentSpace (𝓡 3) x) :
      ell' * Geometry.Neck.StandardCap.metric.inner x v v ≤
        (metricTruncation g R hRtwo).inner x v v :=
    metricTruncation_lower g R hRtwo ell hlower x v
  have hb (N j : ℕ) (hjN : j ≤ N) (x : CapReferenceRestart.E3) :
      metricDerivNorm j (metricTruncation g R hRtwo)
        Geometry.Neck.StandardCap.metric Geometry.Neck.StandardCap.metric x ≤ D N :=
    hκbound N g R hRtwo hlarge (Q N) (hQ N) (hinput N) j hjN x
  have hcurv (k : ℕ) (x : CapReferenceRestart.E3) :
      Real.sqrt (normSq0S (metricTruncation g R hRtwo) x (4 + k)
        (iterCov (metricTruncation g R hRtwo) 4
          (metricRm04 (metricTruncation g R hRtwo)) k x)) ≤ A k :=
    intrinsic_bound_on_ambient k ell' (D (k + 2)) (A k) (hAbound k)
      (metricTruncation g R hRtwo) htruncLower (hb (k + 2)) x
  exact hpatch north R hR (metricTruncation g R hRtwo)
    (fun _ hx v w => metricTruncation_inner_end g R hRtwo hx v w) hcurv

private theorem ricci_bound_of_mixed_zero
    (τ : ℝ) (hτ : 0 < τ)
    (Z : SolutionOn (I := 𝓡 3) (M := CapReferenceRestart.S3) (RealTimeInterval.closed 0 τ hτ.le))
    (B : ℝ)
    (hRm : ∀ t ∈ Icc 0 τ, ∀ y : CapReferenceRestart.S3,
      Real.sqrt (normSq0S (Z.base.metric t) y 4 (nablaKRm04Field Z t 0 y)) ≤ B) :
    ∀ t ∈ Icc 0 τ, ∀ y : CapReferenceRestart.S3, ricciNorm Z t y ≤ 81 * B ^ 2 := by
  intro t ht y
  have hRsq := (Real.sqrt_le_iff.mp (hRm t ht y)).2
  have hh := ricTower_normSq_le Z t 0 y
  norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    Nat.reduceAdd, pow_succ, pow_zero] at hh
  change ricciNorm Z t y ≤ 81 *
    normSq0S (Z.base.metric t) y 4 (nablaKRm04Field Z t 0 y) at hh
  nlinarith only [hRsq, hh]

theorem exists_uniform_complete_cap_reference_core_restarts
    (ell : ℝ) (hell : 0 < ell) (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k) :
    ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧
      ∃ ΛZ : ℝ, 1 ≤ ΛZ ∧ ∃ CZ LZ : ℕ → ℝ,
      (∀ N, 0 ≤ CZ N) ∧ (∀ N, 0 ≤ LZ N) ∧
      ∀ g : SmoothRiemannianMetric (𝓡 3) CapReferenceRestart.E3,
      (∀ (x : CapReferenceRestart.E3) (v : TangentSpace (𝓡 3) x),
        ell * Geometry.Neck.StandardCap.metric.inner x v v ≤ g.inner x v v) →
      (∀ k : ℕ, ∀ x : CapReferenceRestart.E3, metricDerivNorm k g
        Geometry.Neck.StandardCap.metric Geometry.Neck.StandardCap.metric x ≤ C k) →
      ∀ north : CapReferenceRestart.S3,
        ∃ Z : ℕ → SolutionOn (I := 𝓡 3) (M := CapReferenceRestart.S3) (RealTimeInterval.closed 0 τ hτ.le),
        ∃ hZ : ∀ j, IsSolutionOn (Z j),
          (∀ stage : ℕ,
            let R := compactCapApproximationRadius (stage + 2)
            let hR := compactCapApproximationRadius_large (stage + 2)
            (Z stage).base.metric 0 = compactDoubleTruncationMetric north R hR g ∧
            (∀ t ∈ Icc 0 τ, RiemannianMetricComplete ((Z stage).base.metric t)) ∧
            (∀ (x₀ : CapReferenceRestart.S3) (i j : Fin (Module.finrank ℝ CapReferenceRestart.E3)),
              ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                (fun p : ℝ × CapReferenceRestart.S3 => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix ((Z stage).base.metric p.1) x₀ p.2 i j)
                (Icc 0 τ ×ˢ (trivializationAt CapReferenceRestart.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
            (∀ t ∈ Icc 0 τ, ∀ (x : CapReferenceRestart.S3) (v w : TangentSpace (𝓡 3) x),
              HasDerivWithinAt (fun r => ((Z stage).base.metric r).inner x v w)
                (-2 * ricciTensor ((Z stage).base.metric t) x v w) (Ici 0) t) ∧
            (∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : CapReferenceRestart.S3,
              Real.sqrt (normSq0S ((Z stage).base.metric t) x (4 + a)
                (iteratedCovariantTimeDerivWithin (Z stage).base.metric
                  (fun r => nablaKRm04Field (Z stage) r a x) (Icc 0 τ) b t)) ≤ B N) ∧
            (∀ x ∈ Metric.ball (0 : CapReferenceRestart.E3) (R + 1), ∀ v w : CapReferenceRestart.E3,
              ((Z stage).base.metric 0).inner (compactDoubleCapMap north R x)
                (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                  (metricTruncation g R (by linarith [le_max_right transitionEnd 2])).inner x v w) ∧
            (∀ (x : CapReferenceRestart.E3), ‖x‖ ≤ R - 2 → ∀ v w : CapReferenceRestart.E3,
              ((Z stage).base.metric 0).inner (compactDoubleCapMap north R x)
                (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) = g.inner x v w) ∧
            (∀ t ∈ Icc 0 τ, MetricUniformEquivalentOn univ
              ((Z stage).base.metric 0) ((Z stage).base.metric t) ΛZ) ∧
            (∀ N : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : CapReferenceRestart.S3,
              metricCovDerivNorm N ((Z stage).base.metric t) ((Z stage).base.metric 0) x ≤ CZ N) ∧
            ∀ N : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : CapReferenceRestart.S3,
              metricDerivNorm N ((Z stage).base.metric s) ((Z stage).base.metric t)
                ((Z stage).base.metric 0) x ≤ LZ N * |s - t|) ∧
          let Φ := compactCorePointedMaps g north Z hZ
          let hsrc := compactCorePointedMaps_sourceSigma g north Z hZ
          let htgt := compactCorePointedMaps_targetSigma g north Z hZ
          ∃ bf : BumpFamily Φ,
          ∃ co : FlowMetricConvergenceData Φ g bf hsrc htgt 0 τ,
            (∀ stage t, t ∈ Icc 0 τ →
              letI : TopologicalSpace (SourceDomain Φ stage) := sourceDomTop Φ stage
              letI : ChartedSpace CapReferenceRestart.E3 (SourceDomain Φ stage) := sourceDomCharted Φ stage
              letI : IsManifold (𝓡 3) ∞ (SourceDomain Φ stage) := sourceDomSmooth Φ stage
              ∀ (y : SourceDomain Φ stage) (v : TangentSpace (𝓡 3) y),
                ΛZ⁻¹ * g.inner y.val v v ≤ (sourceMetric Φ hsrc htgt stage t).inner y v v) ∧
            (∀ q : ℕ, ∃ Cq : ℝ, ∀ stage t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow stage,
              metricCovDerivNorm q (gSeqExt Φ g bf hsrc htgt stage t) g x ≤ Cq) ∧
            co.gInf 0 = g ∧
            (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
            (∀ (r : ℕ) (x₀ : CapReferenceRestart.E3) (i j : Fin (Module.finrank ℝ CapReferenceRestart.E3)),
              ContinuousOn
                (fun p : ℝ × CapReferenceRestart.E3 => iteratedFDeriv ℝ r (chartGramOnE (co.gInf p.1) x₀ i j) p.2)
                (Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
            (∀ (x₀ : CapReferenceRestart.E3) (i j : Fin (Module.finrank ℝ CapReferenceRestart.E3)),
              ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                (fun p : ℝ × CapReferenceRestart.E3 => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (co.gInf p.1) x₀ p.2 i j)
                (Icc 0 τ ×ˢ (trivializationAt CapReferenceRestart.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
            (∀ t ∈ Ioo 0 τ, ∀ (x : CapReferenceRestart.E3) (v w : TangentSpace (𝓡 3) x),
              HasDerivAt (fun r => (co.gInf r).inner x v w)
                (-2 * ricciTensor (co.gInf t) x v w) t) ∧
            (∀ K : Set CapReferenceRestart.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
              ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
                metricDerivNorm a (co.gInf s) (co.gInf t) g x ≤ Lp * |s - t|) ∧
            ∀ t ∈ Icc 0 τ, ∀ x : CapReferenceRestart.E3,
              Real.sqrt (normSq0S (co.gInf t) x 4 (metricRm04 (co.gInf t) x)) ≤ 567 * B 0 := by
  obtain ⟨AC, _hAC, hcurv⟩ :=
    exists_uniform_compact_truncation_curvature_bounds ell hell C hC
  obtain ⟨τ, hτ, B, hB, hflow⟩ :=
    exists_uniform_compact_flows_of_curvature_derivative_bounds (I := 𝓡 3) (M := CapReferenceRestart.S3) (by simp) AC
  obtain ⟨ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, henrich⟩ :=
    exists_uniform_metric_time_bounds_of_spatial_curvature_bounds
      (I := 𝓡 3) (M := CapReferenceRestart.S3) (by simp) τ hτ B hB
  refine ⟨τ, hτ, B, hB, ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, ?_⟩
  intro g hlower hjets north
  have hcomplete : RiemannianMetricComplete g :=
    RiemannianMetricComplete.of_lower Geometry.Neck.StandardCap.metric_complete hell hlower
  choose Z hZ hflowProps using fun j : ℕ =>
    hflow (compactDoubleTruncationMetric north (compactCapApproximationRadius (j + 2))
      (compactCapApproximationRadius_large (j + 2)) g)
      (hcurv g hlower hjets north (compactCapApproximationRadius (j + 2))
        (compactCapApproximationRadius_large (j + 2)) (compactCapCoreApproximationRadius_large j))
  have hz := fun j => (hflowProps j).1
  have hcomp := fun j => (hflowProps j).2.1
  have hg := fun j => (hflowProps j).2.2.1
  have hp := fun j => (hflowProps j).2.2.2.1
  have hm := fun j => (hflowProps j).2.2.2.2
  have henrichZ (j : ℕ) := henrich (Z j) (hZ j) (hg j) (hp j)
    (fun k t ht x => hm j k k 0 (by omega) t ht x)
  have heZ := fun j => (henrichZ j).1
  have hcZ := fun j => (henrichZ j).2.1
  have hlZ := fun j => (henrichZ j).2.2
  refine ⟨Z, hZ, ?_, ?_⟩
  · intro stage
    refine ⟨hz stage, hcomp stage, hg stage, hp stage, hm stage, ?_, ?_,
      heZ stage, hcZ stage, hlZ stage⟩
    · intro x hx v w
      rw [hz stage]
      exact compactDoubleTruncationMetric_cap_pullback north
        (compactCapApproximationRadius (stage + 2))
        (compactCapApproximationRadius_large (stage + 2)) g x hx v w
    · intro x hx v w
      rw [hz stage]
      exact compactDoubleTruncationMetric_cap_pullback_core north
        (compactCapApproximationRadius (stage + 2))
        (compactCapApproximationRadius_large (stage + 2)) g x hx v w
  · let Φ := compactCorePointedMaps g north Z hZ
    let hsrc := compactCorePointedMaps_sourceSigma g north Z hZ
    let htgt := compactCorePointedMaps_targetSigma g north Z hZ
    have hi := compactCorePointedMaps_initial g north Z hZ hz
    obtain ⟨hesrc, hbounds⟩ :=
      compactCorePointedMaps_reference_bounds g north Z hZ hz τ ΛZ CZ LZ hCZ hLZ heZ hcZ hlZ
    obtain ⟨bf, co, hbound, hcovTail, hinit, hc, hjlim, hglim, hplim, hllim⟩ :=
      exists_complete_closed_reference_limit Φ τ hτ subset_rfl subset_rfl
        hcomplete.complete hsrc htgt ΛZ hΛZ hi hesrc hbounds
    refine ⟨bf, co, hbound, hcovTail, hinit, hc, hjlim, hglim, hplim, hllim, ?_⟩
    have hRicSeq := fun j => ricci_bound_of_mixed_zero τ hτ (Z j) (B 0)
      (hm j 0 0 0 (by norm_num))
    intro t ht x
    have hlow : 0 < ΛZ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛZ)
    have hconv := co.ricNorm_convergence_at Φ g bf hsrc htgt 0 τ ΛZ⁻¹ hlow hbound hcovTail ht x
    have hRic : normSq0S (co.gInf t) x 2 (metricRicci (co.gInf t) x) ≤ 81 * (B 0) ^ 2 := by
      apply le_of_tendsto hconv
      exact Filter.Eventually.of_forall (fun j => hRicSeq (co.φ j) t ht _)
    have hsqrt : Real.sqrt (normSq0S (co.gInf t) x 2 (metricRicci (co.gInf t) x)) ≤ 9 * B 0 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (hB 0), by nlinarith only [hRic]⟩
    have hthree := sqrt_normSq_metricRm04_le_ricci_three (co.gInf t) x
      (by change Module.finrank ℝ CapReferenceRestart.E3 = 3; exact finrank_euclideanSpace_fin)
    nlinarith only [hsqrt, hthree]
end DifferentialGeometry.RicciFlow
