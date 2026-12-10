module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedRestart
public import DifferentialGeometry.Analysis.Calculus.TimeJet.ClosedJetEvolution
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Curvature.Bounds.ReferenceCurvatureBounds
public import DifferentialGeometry.Geometry.Curvature.DerivativeIsometry
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.UniformMetricTimeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.CompactFlowExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MixedCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CapReferenceRestart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.Bound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Completeness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.ChartJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMetricControl
public import DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoublePatchCurvature
public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Geometry.Neck.StandardCap.MetricTruncationNorm
public import DifferentialGeometry.Geometry.Metric.TerminalFamily

@[expose] public section
@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Metric DifferentialGeometry.Analysis
open scoped Manifold ContDiff BigOperators Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 := EuclideanSpace ℝ (Fin 3)

private theorem pi_jet_continuous {E F A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype A] (f : A → ℝ → E → F) (J : Set ℝ) (V : Set E) (hV : IsOpen V)
    (hs : ∀ i, ∀ t ∈ J, ContDiffOn ℝ ∞ (f i t) V)
    (hj : ∀ i, ∀ r : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ r (f i p.1) p.2) (J ×ˢ V)) (r : ℕ) :
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ r (fun x i => f i p.1 x) p.2) (J ×ˢ V) := by
  exact DifferentialGeometry.continuousOn_iteratedFDeriv_pi hV hs hj r

private theorem jetRicciFlow_regular_domain {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (b : Fin n → E) :
    IsOpen {p : Coordinates.MetricJet.MatJet E n | (Matrix.of p.1).det ≠ 0} ∧
      ContDiffOn ℝ ∞ (Coordinates.MetricJet.jetRicciFlow b) {p : Coordinates.MetricJet.MatJet E n | (Matrix.of p.1).det ≠ 0} := by
  constructor
  · exact isOpen_ne_fun
      ((contDiff_det_of_entries (fun p : Coordinates.MetricJet.MatJet E n => Matrix.of p.1)
        (fun a b => Coordinates.MetricJet.contDiff_jetVal a b)).continuous) continuous_const
  · exact fun p hp => (Coordinates.MetricJet.contDiffAt_jetRicciFlow b hp).contDiffWithinAt

private theorem closed_metric_gram (g : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)
    (T : ℝ) (hT : 0 < T)
    (hjets : ∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)),
      ContinuousOn (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => iteratedFDeriv ℝ r (Coordinates.chartGramOnE (g p.1) x₀ i j) p.2)
        (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target))
    (hpde : ∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (v w : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) (Ici 0) t) :
    ∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 (TangentSpace (𝓡 3)) x₀).baseSet) := by
  intro x₀ i j
  let V := interior (extChartAt (𝓡 3) x₀).target
  let G := fun t => chartGramPi (g t) x₀
  have hs (a b : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)) (t : ℝ) (_ht : t ∈ Icc 0 T) :
      ContDiffOn ℝ ∞ (Coordinates.chartGramOnE (g t) x₀ a b) V :=
    (Coordinates.chartGramOnE_contDiffOn (g t) x₀ a b).mono interior_subset
  have hGs (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (G t) V :=
    contDiffOn_pi.mpr (fun a => contDiffOn_pi.mpr (fun b => hs a b t ht))
  have hGjets (r : ℕ) : ContinuousOn
      (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => iteratedFDeriv ℝ r (G p.1) p.2) (Icc 0 T ×ˢ V) := by
    apply pi_jet_continuous (fun a t x b => Coordinates.chartGramOnE (g t) x₀ a b x) (Icc 0 T) V isOpen_interior
    · intro a t ht
      exact contDiffOn_pi.mpr (fun b => hs a b t ht)
    · intro a k
      exact pi_jet_continuous (fun b t => Coordinates.chartGramOnE (g t) x₀ a b) (Icc 0 T) V
        isOpen_interior (hs a) (fun b k => hjets k x₀ a b) k
  let Ω : Set (Coordinates.MetricJet.MatJet DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)) := {p | (Matrix.of p.1).det ≠ 0}
  obtain ⟨hΩ, hΦ⟩ := jetRicciFlow_regular_domain (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)
  have hmap : MapsTo (Function.uncurry (fun t y => jet2 (G t) y)) (Icc 0 T ×ˢ V) Ω := by
    intro p _
    change (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ ((extChartAt (𝓡 3) x₀).symm p.2)).det ≠ 0
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (g p.1) x₀ (by change _ ∈ (univ : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3); trivial)).ne'
  have hGPDE (t : ℝ) (ht : t ∈ Ioo 0 T) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (hy : y ∈ V) :
      HasDerivAt (fun s => G s y) (Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (jet2 (G t) y)) t := by
    have hAt := (hGs t (Ioo_subset_Icc_self ht) y hy).contDiffAt (isOpen_interior.mem_nhds hy)
    have hG1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (G t) z := by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz
      exact ((hGs t (Ioo_subset_Icc_self ht) z hz).contDiffAt
        (isOpen_interior.mem_nhds hz)).differentiableAt (by simp)
    have hG2 := (hAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hyT : y ∈ (extChartAt (𝓡 3) x₀).target := interior_subset hy
    have hgs : (extChartAt (𝓡 3) x₀).symm y ∈ chartLeviCivitaGoodSet (I := 𝓡 3) x₀ := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
      exact (extChartAt (𝓡 3) x₀).map_target hyT
    have hflow := jetRicciFlow_chartGram (g t) x₀ hy
      (hAt.differentiableAt (by simp)) hG1 hG2
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    change HasDerivAt (fun s => Coordinates.chartGramOnE (g s) x₀ a b y)
      (Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (jet2 (G t) y) a b) t
    have hmetric := (hpde t ⟨ht.1.le, ht.2⟩ ((extChartAt (𝓡 3) x₀).symm y)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := 𝓡 3) x₀ a ((extChartAt (𝓡 3) x₀).symm y))
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := 𝓡 3) x₀ b ((extChartAt (𝓡 3) x₀).symm y))).hasDerivAt
        (Ici_mem_nhds ht.1)
    have hentry := (chartGramEntryPDE_of_metricPDE g x₀ (sL := univ) hgs
      ((extChartAt (𝓡 3) x₀).right_inv hyT) a b hmetric.hasDerivWithinAt).hasDerivAt univ_mem
    exact (congrArg
      (fun d : ℝ => HasDerivAt (fun s => Coordinates.chartGramOnE (g s) x₀ a b y) d t)
      (hflow a b)).mpr hentry
  have hSmooth := (contDiffOn_and_equation_Icc_of_spatial_jets G 0 T hT V isOpen_interior
    (Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)) Ω hΩ hΦ hmap hGs hGjets hGPDE).1
  have hentry := (contDiffOn_pi.mp (contDiffOn_pi.mp hSmooth i)) j
  have hnative : ContDiffOn ℝ ∞ (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (Icc 0 T ×ˢ (univ : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)) := by
    change ContDiffOn ℝ ∞
      (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ ((extChartAt (𝓡 3) x₀).symm p.2) i j)
      (Icc 0 T ×ˢ V) at hentry
    simpa only [V, extChartAt_model_space_eq_id, PartialEquiv.refl_target, interior_univ,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq] using hentry
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (hnative.mono (_root_.Set.prod_mono subset_rfl (subset_univ _))).contMDiffOn

private theorem equation_closed (g : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)
    (T : ℝ) (hT : 0 < T)
    (hgram : ∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 (TangentSpace (𝓡 3)) x₀).baseSet))
    (hpde : ∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (v w : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) (Ici 0) t) :
    ∀ t ∈ Icc 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (v w : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) (Icc 0 T) t := by
  have hCartesian := Family.cartesian_contDiffOn_of_chartGram g (Icc 0 T) hgram
  have hRicField :=
    (DifferentialGeometry.Geometry.Curvature.continuousOn_ricci_riemann_scalar_of_chartGram
      g (Icc 0 T) hgram).1
  intro t ht x v w
  have hg : ContinuousOn (fun s => (g s).inner x v w) (Icc 0 T) := by
    have hh := hCartesian.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, mem_univ x⟩)
    exact (hh.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hRic : ContinuousOn (fun s => ricciTensor (g s) x v w) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc 0 T => ricciTensor (g s.val) x v w)
    have hh := hRicField.eval_continuous
      (P := Icc 0 T) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun s => s.property) continuous_const
      (v := fun i _ => vec2 v w i) (fun _ => continuous_const)
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hh
  exact hasDerivIcc_of_int hT hg (continuousOn_const.mul hRic)
    (fun s hs => (hpde s ⟨hs.1.le, hs.2⟩ x v w).hasDerivAt (Ici_mem_nhds hs.1)) ht

private theorem closed_seed :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        ENNReal.ofReal T ≤ S.lifetime →
        ∃ G : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧
          G 0 = DifferentialGeometry.Geometry.Neck.metric ∧
          (∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t)) ∧
          (∀ t ∈ Icc 0 T, MetricUniformEquivalentOn univ DifferentialGeometry.Geometry.Neck.metric (G t) Λ) ∧
          (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3,
            metricCovDerivNorm N (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ C N) ∧
          (∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3,
            Convergence.metricDerivNorm N (G s) (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ L N * |s - t|) ∧
          (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)),
            ContinuousOn
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => iteratedFDeriv ℝ r (Coordinates.chartGramOnE (G p.1) x₀ i j) p.2)
              (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
          ∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Ici 0) t := by
  obtain ⟨α, hα, Λ, hΛ, C, L, hC, hL, hb⟩ := standard_uniform_fixed_cap_metric_bounds
  refine ⟨α, hα, Λ, hΛ, C, L, hC, hL, ?_⟩
  intro S T hT hTα hTS
  have hw (θ : ℝ) (hθ : θ ∈ Ico 0 T) := hb S θ hθ.1 (hθ.2.le.trans hTα)
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hθ.1).mpr hθ.2 |>.trans_le hTS)
  have he (t : ℝ) (ht : t ∈ Ico 0 T) := (hw t ht).1 t ⟨ht.1, le_rfl⟩
  have hc (N : ℕ) (t : ℝ) (ht : t ∈ Ico 0 T) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) := (hw t ht).2.1 N t ⟨ht.1, le_rfl⟩ x
  have hl (N : ℕ) (s : ℝ) (hs : s ∈ Ico 0 T) (t : ℝ) (ht : t ∈ Ico 0 T) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) :=
    (hw (max s t) ⟨hs.1.trans (le_max_left _ _), max_lt hs.2 ht.2⟩).2.2 N
      s ⟨hs.1, le_max_left _ _⟩ t ⟨ht.1, le_max_right _ _⟩ x
  obtain ⟨G, hEq, hComp, hEquiv, hCov, hLip, hJets⟩ :=
    exists_closed_terminal_family_of_reference_bounds (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)
      inferInstance DifferentialGeometry.Geometry.Neck.metric Geometry.Neck.StandardCap.metric_complete
      S.metric T Λ hT hΛ C L hL he hc hl
  refine ⟨G, hEq, (hEq 0 ⟨le_rfl, hT⟩).trans S.initial, hComp, hEquiv, hCov, hLip, hJets, ?_⟩
  intro t ht x v w
  have hdom : t ∈ S.domain := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mpr
    ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr ht.2 |>.trans_le hTS⟩
  have hgerm : (fun s => (G s).inner x v w) =ᶠ[𝓝[Ici 0] t]
      (fun s => (S.metric s).inner x v w) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs hsT
    rw [hEq s ⟨hs, hsT⟩]
  rw [hEq t ht]
  exact (S.equation t hdom x v w).congr_of_eventuallyEq hgerm (by rw [hEq t ht])

theorem standard_uniform_smooth_terminal_families :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        ENNReal.ofReal T ≤ S.lifetime →
        ∃ G : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧
          G 0 = DifferentialGeometry.Geometry.Neck.metric ∧
          (∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t)) ∧
          (∀ t ∈ Icc 0 T, MetricUniformEquivalentOn univ DifferentialGeometry.Geometry.Neck.metric (G t) Λ) ∧
          (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3,
            metricCovDerivNorm N (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ C N) ∧
          (∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3,
            Convergence.metricDerivNorm N (G s) (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ L N * |s - t|) ∧
          (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)),
            ContinuousOn
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => iteratedFDeriv ℝ r (Coordinates.chartGramOnE (G p.1) x₀ i j) p.2)
              (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
          (∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Ici 0) t) ∧
          (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (G p.1) x₀ p.2 i j)
              (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          ∀ t ∈ Icc 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalRegularity.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Icc 0 T) t := by
  obtain ⟨α, hα, Λ, hΛ, C, L, hC, hL, hs⟩ := closed_seed
  refine ⟨α, hα, Λ, hΛ, C, L, hC, hL, ?_⟩
  intro S T hT hTα hTS
  obtain ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde⟩ := hs S T hT hTα hTS
  have hgram := closed_metric_gram G T hT hj hpde
  exact ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, equation_closed G T hT hgram hpde⟩
end DifferentialGeometry.RicciFlow
end
end
@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3 := EuclideanSpace ℝ (Fin 3)
private local instance (U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)

private theorem intrinsic_bound_on_ambient (k : ℕ) (ell B A : ℝ)
    (hA : ∀ (U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
      (∀ v : TangentSpace (𝓡 3) q,
        ell * (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
      (∀ j ≤ k + 2, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j g
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U)
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) q ≤ B) →
      Real.sqrt (normSq0S g q (4 + k) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k q)) ≤ A)
    (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3)
    (hlow : ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (v : TangentSpace (𝓡 3) x),
      ell * DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤ g.inner x v v)
    (hb : ∀ j ≤ k + 2, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j g
      DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric x ≤ B)
    (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) :
    Real.sqrt (normSq0S g x (4 + k) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k x)) ≤ A := by
  let U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3 := ⊤
  let q : U := ⟨x, mem_univ x⟩
  let gU := g.restrictOpen U
  have hh := hA U gU q
    (fun v => hlow x v)
    (fun j hj => (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen g DifferentialGeometry.Geometry.Neck.metric
      DifferentialGeometry.Geometry.Neck.metric U j q).le.trans (hb j hj x))
  have he := normSq_iterCov_metricRm04_of_metric_isometry_on_open
    gU g (⊤ : Opens U) (Subtype.val : U → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3)
    (contMDiff_subtype_val.contMDiffOn)
    (fun y _ v w => by
      rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
      exact SmoothRiemannianMetric.restrictOpen_inner g U y v w)
    k ⟨q, mem_univ q⟩
  exact (congrArg Real.sqrt he).symm.le.trans hh

theorem standard_uniform_terminal_truncation_jets :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L D A : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧ (∀ N, 0 ≤ D N) ∧ (∀ N, 0 < A N) ∧
      ∃ ell : ℝ, 0 < ell ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        ENNReal.ofReal T ≤ S.lifetime →
        ∃ G : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧
          G 0 = DifferentialGeometry.Geometry.Neck.metric ∧
          (∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t)) ∧
          (∀ t ∈ Icc 0 T, MetricUniformEquivalentOn univ DifferentialGeometry.Geometry.Neck.metric (G t) Λ) ∧
          (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3,
            metricCovDerivNorm N (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ C N) ∧
          (∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (G s) (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ L N * |s - t|) ∧
          (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3)),
            ContinuousOn
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (G p.1) x₀ i j) p.2)
              (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
          (∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Ici 0) t) ∧
          (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (G p.1) x₀ p.2 i j)
              (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ t ∈ Icc 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Icc 0 T) t) ∧
          (∀ (R : ℝ) (hR : 2 < R),
            RiemannianMetricComplete (Geometry.Neck.StandardCap.metricTruncation (G T) R hR) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (v : TangentSpace (𝓡 3) x),
              ell * DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤
                (Geometry.Neck.StandardCap.metricTruncation (G T) R hR).inner x v v) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3), ‖x‖ ≤ R - 2 → ∀ (v w : TangentSpace (𝓡 3) x),
              (Geometry.Neck.StandardCap.metricTruncation (G T) R hR).inner x v w = (G T).inner x v w) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3), R - 1 ≤ ‖x‖ → ∀ (v w : TangentSpace (𝓡 3) x),
              (Geometry.Neck.StandardCap.metricTruncation (G T) R hR).inner x v w =
                DifferentialGeometry.Geometry.Neck.metric.inner x v w)) ∧
          ∀ (R : ℝ) (hR : 2 < R), transitionEnd + 4 ≤ R →
            (∀ N j : ℕ, j ≤ N → ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j (Geometry.Neck.StandardCap.metricTruncation (G T) R hR)
                DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric x ≤ D N) ∧
            (∀ k : ℕ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3,
              Real.sqrt (normSq0S (Geometry.Neck.StandardCap.metricTruncation (G T) R hR) x (4 + k)
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (Geometry.Neck.StandardCap.metricTruncation (G T) R hR) 4
                  (metricRm04 (Geometry.Neck.StandardCap.metricTruncation (G T) R hR)) k x)) ≤ A k) := by
  obtain ⟨α, hα, Λ, hΛ, C, L, hC, hL, hs⟩ := standard_uniform_smooth_terminal_families
  choose κ hκ hκbound using Geometry.Neck.StandardCap.exists_uniform_metricTruncation_derivative_bound
  let Q : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (N + 1), L j * α
  have hQ (N : ℕ) : 0 ≤ Q N := Finset.sum_nonneg (fun j _ => mul_nonneg (hL j) hα.le)
  let D : ℕ → ℝ := fun N => κ N * Q N
  have hD (N : ℕ) : 0 ≤ D N := mul_nonneg (hκ N).le (hQ N)
  let ell : ℝ := min Λ⁻¹ 1
  have hell : 0 < ell := lt_min (inv_pos.mpr (zero_lt_one.trans_le hΛ)) zero_lt_one
  choose A hA hAbound using fun k =>
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets_on_opens
      k ell (D (k + 2)) hell (hD (k + 2))
  refine ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell, ?_⟩
  intro S T hT hTα hTS
  obtain ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed⟩ := hs S T hT hTα hTS
  have hlower (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (v : TangentSpace (𝓡 3) x) :
      Λ⁻¹ * DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤ (G T).inner x v v :=
    ((he T ⟨hT.le, le_rfl⟩).2 x (mem_univ x) v).1
  have htruncLower (R : ℝ) (hR : 2 < R) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) (v : TangentSpace (𝓡 3) x) :
      ell * DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤
        (Geometry.Neck.StandardCap.metricTruncation (G T) R hR).inner x v v :=
    Geometry.Neck.StandardCap.metricTruncation_lower (G T) R hR Λ⁻¹ hlower x v
  have hinput (N j : ℕ) (hjN : j ≤ N) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) :
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j (G T) DifferentialGeometry.Geometry.Neck.metric
        DifferentialGeometry.Geometry.Neck.metric x ≤ Q N := by
    have hh := hLip j T ⟨hT.le, le_rfl⟩ 0 ⟨le_rfl, hT.le⟩ x
    rw [hzero, sub_zero, abs_of_nonneg hT.le] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hTα (hL j)).trans
      (Finset.single_le_sum (s := Finset.range (N + 1)) (a := j) (f := fun i => L i * α)
        (fun i _ => mul_nonneg (hL i) hα.le) (Finset.mem_range.mpr (by omega))))
  exact ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    fun R hR => ⟨Geometry.Neck.StandardCap.metricTruncation_complete (G T) R hR Λ⁻¹
        (inv_pos.mpr (zero_lt_one.trans_le hΛ)) hlower,
      htruncLower R hR,
      fun _ hx v w => Geometry.Neck.StandardCap.metricTruncation_inner_core (G T) R hR hx v w,
      fun _ hx v w => Geometry.Neck.StandardCap.metricTruncation_inner_end (G T) R hR hx v w⟩,
    fun R hR hlarge => by
      have hb (N j : ℕ) (hjN : j ≤ N) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalTruncation.E3) :
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j (Geometry.Neck.StandardCap.metricTruncation (G T) R hR)
            DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric x ≤ D N :=
        hκbound N (G T) R hR hlarge (Q N) (hQ N) (hinput N) j hjN x
      exact ⟨hb, fun k x => intrinsic_bound_on_ambient k ell (D (k + 2)) (A k) (hAbound k)
        (Geometry.Neck.StandardCap.metricTruncation (G T) R hR) (htruncLower R hR) (hb (k + 2)) x⟩⟩
end DifferentialGeometry.RicciFlow
end
end
@[expose] public section

open DifferentialGeometry.Geometry.Neck.StandardCap

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E4 := EuclideanSpace ℝ (Fin 4)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E4) 1

theorem standard_uniform_terminal_compact_flows :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L D A : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧ (∀ N, 0 ≤ D N) ∧ (∀ N, 0 < A N) ∧
      ∃ ell : ℝ, 0 < ell ∧ ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ,
      (∀ N, 0 ≤ B N) ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        ENNReal.ofReal T ≤ S.lifetime →
        ∃ G : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧
          G 0 = DifferentialGeometry.Geometry.Neck.metric ∧
          (∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t)) ∧
          (∀ t ∈ Icc 0 T, MetricUniformEquivalentOn univ DifferentialGeometry.Geometry.Neck.metric (G t) Λ) ∧
          (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3,
            metricCovDerivNorm N (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ C N) ∧
          (∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (G s) (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ L N * |s - t|) ∧
          (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3)),
            ContinuousOn
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (G p.1) x₀ i j) p.2)
              (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
          (∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Ici 0) t) ∧
          (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (G p.1) x₀ p.2 i j)
              (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ t ∈ Icc 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Icc 0 T) t) ∧
          (∀ (R : ℝ) (hR : 2 < R),
            RiemannianMetricComplete (metricTruncation (G T) R hR) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3) (v : TangentSpace (𝓡 3) x),
              ell * DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤
                (metricTruncation (G T) R hR).inner x v v) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3), ‖x‖ ≤ R - 2 → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w = (G T).inner x v w) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3), R - 1 ≤ ‖x‖ → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w =
                DifferentialGeometry.Geometry.Neck.metric.inner x v w)) ∧
          (∀ (R : ℝ) (hR : 2 < R), transitionEnd + 4 ≤ R →
            (∀ N j : ℕ, j ≤ N → ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j (metricTruncation (G T) R hR)
                DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric x ≤ D N) ∧
            (∀ k : ℕ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3,
              Real.sqrt (normSq0S (metricTruncation (G T) R hR) x (4 + k)
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (metricTruncation (G T) R hR) 4
                  (metricRm04 (metricTruncation (G T) R hR)) k x)) ≤ A k)) ∧
          ∀ (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3) (R : ℝ) (hR : max transitionEnd 2 + 2 ≤ R),
            transitionEnd + 4 ≤ R →
            ∃ Z : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3),
              IsSolutionOn Z (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le) ∧ Z.metric 0 = compactDoubleTruncationMetric north R hR (G T) ∧
              (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (Z.metric t)) ∧
              (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (Z.metric p.1) x₀ p.2 i j)
                  (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
              (∀ t ∈ Icc 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3) (v w : TangentSpace (𝓡 3) x),
                HasDerivWithinAt (fun r => (Z.metric r).inner x v w)
                  (-2 * ricciTensor (Z.metric t) x v w) (Ici 0) t) ∧
              (∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3,
                Real.sqrt (normSq0S (Z.metric t) x (4 + a)
                  (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin Z.metric
                    (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field Z r a x) (Icc 0 τ) b t)) ≤ B N) ∧
              (∀ x ∈ Metric.ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3) (R + 1), ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3,
                (Z.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (metricTruncation (G T) R (by linarith [le_max_right transitionEnd 2])).inner x v w) ∧
              (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3), ‖x‖ ≤ R - 2 → ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.E3,
                (Z.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (G T).inner x v w) := by
  obtain ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell, hs⟩ :=
    standard_uniform_terminal_truncation_jets
  obtain ⟨AC, hAC, hpatch⟩ := exists_uniform_bounds_iterCov_compactDoublePatchedMetric A
  obtain ⟨τ, hτ, B, hB, hflow⟩ :=
    exists_uniform_compact_flows_of_curvature_derivative_bounds (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3) (by simp) AC
  refine ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell, τ, hτ, B, hB, ?_⟩
  intro S T hT hTα hTS
  obtain ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed, htrunc, hjets⟩ :=
    hs S T hT hTα hTS
  refine ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed, htrunc, hjets, ?_⟩
  intro north R hR hlarge
  have hRtwo : 2 < R := by linarith only [hR, le_max_right transitionEnd 2]
  have hcurv : ∀ k : ℕ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3,
      Real.sqrt (normSq0S (compactDoubleTruncationMetric north R hR (G T)) x (4 + k)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (compactDoubleTruncationMetric north R hR (G T)) 4
          (metricRm04 (compactDoubleTruncationMetric north R hR (G T))) k x)) ≤ AC k :=
    hpatch north R hR (metricTruncation (G T) R hRtwo)
      (fun _ hx v w => metricTruncation_inner_end (G T) R hRtwo hx v w)
      (hjets R hRtwo hlarge).2
  obtain ⟨Z, hZ, hz, hcomp, hg, hp, hm⟩ :=
    hflow (compactDoubleTruncationMetric north R hR (G T)) hcurv
  have hslot (p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3) (v w : TangentSpace (𝓡 3) p) :
      (Z.metric 0).inner p v w =
        (compactDoubleTruncationMetric north R hR (G T)).inner p v w :=
    congrArg (fun h : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactFlows.S3 => h.inner p v w) hz
  refine ⟨Z, hZ, hz, hcomp, hg, hp, hm, ?_, ?_⟩
  · intro x hx v w
    exact (hslot (compactDoubleCapMap north R x) _ _).trans
      (compactDoubleTruncationMetric_cap_pullback north R hR (G T) x hx v w)
  · intro x hx v w
    exact (hslot (compactDoubleCapMap north R x) _ _).trans
      (compactDoubleTruncationMetric_cap_pullback_core north R hR (G T) x hx v w)
end DifferentialGeometry.RicciFlow
end
end
@[expose] public section

open DifferentialGeometry.Geometry.Neck.StandardCap

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E4 := EuclideanSpace ℝ (Fin 4)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E4) 1

theorem standard_uniform_terminal_compact_metric_bounds :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L D A : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧ (∀ N, 0 ≤ D N) ∧ (∀ N, 0 < A N) ∧
      ∃ ell : ℝ, 0 < ell ∧ ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ,
      (∀ N, 0 ≤ B N) ∧ ∃ ΛZ : ℝ, 1 ≤ ΛZ ∧ ∃ CZ LZ : ℕ → ℝ,
      (∀ N, 0 ≤ CZ N) ∧ (∀ N, 0 ≤ LZ N) ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        ENNReal.ofReal T ≤ S.lifetime →
        ∃ G : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧
          G 0 = DifferentialGeometry.Geometry.Neck.metric ∧
          (∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t)) ∧
          (∀ t ∈ Icc 0 T, MetricUniformEquivalentOn univ DifferentialGeometry.Geometry.Neck.metric (G t) Λ) ∧
          (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3,
            metricCovDerivNorm N (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ C N) ∧
          (∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (G s) (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ L N * |s - t|) ∧
          (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3)),
            ContinuousOn
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (G p.1) x₀ i j) p.2)
              (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
          (∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Ici 0) t) ∧
          (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (G p.1) x₀ p.2 i j)
              (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ t ∈ Icc 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Icc 0 T) t) ∧
          (∀ (R : ℝ) (hR : 2 < R),
            RiemannianMetricComplete (metricTruncation (G T) R hR) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3) (v : TangentSpace (𝓡 3) x),
              ell * DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤
                (metricTruncation (G T) R hR).inner x v v) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3), ‖x‖ ≤ R - 2 → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w = (G T).inner x v w) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3), R - 1 ≤ ‖x‖ → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w =
                DifferentialGeometry.Geometry.Neck.metric.inner x v w)) ∧
          (∀ (R : ℝ) (hR : 2 < R), transitionEnd + 4 ≤ R →
            (∀ N j : ℕ, j ≤ N → ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j (metricTruncation (G T) R hR)
                DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric x ≤ D N) ∧
            (∀ k : ℕ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3,
              Real.sqrt (normSq0S (metricTruncation (G T) R hR) x (4 + k)
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (metricTruncation (G T) R hR) 4
                  (metricRm04 (metricTruncation (G T) R hR)) k x)) ≤ A k)) ∧
          ∀ (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3) (R : ℝ) (hR : max transitionEnd 2 + 2 ≤ R),
            transitionEnd + 4 ≤ R →
            ∃ Z : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3),
              IsSolutionOn Z (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le) ∧ Z.metric 0 = compactDoubleTruncationMetric north R hR (G T) ∧
              (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (Z.metric t)) ∧
              (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (Z.metric p.1) x₀ p.2 i j)
                  (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
              (∀ t ∈ Icc 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3) (v w : TangentSpace (𝓡 3) x),
                HasDerivWithinAt (fun r => (Z.metric r).inner x v w)
                  (-2 * ricciTensor (Z.metric t) x v w) (Ici 0) t) ∧
              (∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3,
                Real.sqrt (normSq0S (Z.metric t) x (4 + a)
                  (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin Z.metric
                    (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field Z r a x) (Icc 0 τ) b t)) ≤ B N) ∧
              (∀ x ∈ Metric.ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3) (R + 1), ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3,
                (Z.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (metricTruncation (G T) R (by linarith [le_max_right transitionEnd 2])).inner x v w) ∧
              (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3), ‖x‖ ≤ R - 2 → ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.E3,
                (Z.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (G T).inner x v w) ∧
              (∀ t ∈ Icc 0 τ, MetricUniformEquivalentOn univ
                (Z.metric 0) (Z.metric t) ΛZ) ∧
              (∀ N : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3,
                metricCovDerivNorm N (Z.metric t) (Z.metric 0) x ≤ CZ N) ∧
              ∀ N : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3,
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (Z.metric s) (Z.metric t)
                  (Z.metric 0) x ≤ LZ N * |s - t| := by
  obtain ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell,
    τ, hτ, B, hB, hfamily⟩ := standard_uniform_terminal_compact_flows
  obtain ⟨ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, henrich⟩ :=
    exists_uniform_metric_time_bounds_of_spatial_curvature_bounds
      (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3) (by simp) τ hτ B hB
  refine ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell,
    τ, hτ, B, hB, ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, fun S T hT hTα hTS => ?_⟩
  obtain ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    htrunc, hjets, hflows⟩ := hfamily S T hT hTα hTS
  refine ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    htrunc, hjets, fun north R hR hlarge => ?_⟩
  obtain ⟨Z, hZ, hz, hcomp, hg, hp, hm, hfull, hcore⟩ := hflows north R hR hlarge
  have hspatial := fun (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCompactMetricBounds.S3) =>
    hm k k 0 (Nat.le_refl k) t ht x
  obtain ⟨heZ, hcZ, hlZ⟩ := henrich Z hZ hg hp hspatial
  exact ⟨Z, hZ, hz, hcomp, hg, hp, hm, hfull, hcore, heZ, hcZ, hlZ⟩
end DifferentialGeometry.RicciFlow
end
end
@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Neck.StandardCap

open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E4 := EuclideanSpace ℝ (Fin 4)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E4) 1

private theorem ricci_bound_of_mixed_zero
    (τ : ℝ)
    (Z : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3))
    (B : ℝ)
    (hRm : ∀ t ∈ Icc 0 τ, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
      Real.sqrt (normSq0S (Z.metric t) y 4 (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field Z t 0 y)) ≤ B) :
    ∀ t ∈ Icc 0 τ, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3, DifferentialGeometry.Geometry.Metric.Family.ricciNorm Z t y ≤ 81 * B ^ 2 := by
  intro t ht y
  have hRsq := (Real.sqrt_le_iff.mp (hRm t ht y)).2
  have hh := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le Z t 0 y
  norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    Nat.reduceAdd, pow_succ, pow_zero] at hh
  change DifferentialGeometry.Geometry.Metric.Family.ricciNorm Z t y ≤ 81 *
    normSq0S (Z.metric t) y 4 (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field Z t 0 y) at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hRsq (by norm_num))

private theorem sqrt_rm_bound_of_ricci_bound
    (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)
    (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (B : ℝ) (hB : 0 ≤ B)
    (hRic : normSq0S g x 2 (metricRicci g x) ≤ 81 * B ^ 2) :
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 567 * B := by
  have hsqrt : Real.sqrt (normSq0S g x 2 (metricRicci g x)) ≤ 9 * B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) hB, ?_⟩
    calc
      normSq0S g x 2 (metricRicci g x) ≤ 81 * B ^ 2 := hRic
      _ = (9 * B) ^ 2 := by ring
  have hthree := sqrt_normSq_metricRm04_le_ricci_three g x
    (by change Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 = 3; exact finrank_euclideanSpace_fin)
  calc
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤
        63 * Real.sqrt (normSq0S g x 2 (metricRicci g x)) := hthree
    _ ≤ 63 * (9 * B) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = 567 * B := by ring

private theorem compact_core_limit_rm_bound
    (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)
    (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3) (τ : ℝ) (hτ : 0 < τ)
    (Z : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3))
    (hZ : ∀ j, IsSolutionOn (Z j) (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le)) (B Λ : ℝ) (hB : 0 ≤ B) (hΛ : 1 ≤ Λ)
    (hRm : ∀ j, ∀ t ∈ Icc 0 τ, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
      Real.sqrt (normSq0S ((Z j).metric t) y 4 (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (Z j) t 0 y)) ≤ B) :
    let Φ := compactCorePointedMaps g north Z hZ
    let hsrc := compactCorePointedMaps_sourceSigma g north Z hZ
    ∀ (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ) (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ g bf hsrc 0 τ),
      (∀ stage t, t ∈ Icc 0 τ →
        letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop Φ stage
        letI : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted Φ stage
        letI : IsManifold (𝓡 3) ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth Φ stage
        ∀ (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) (v : TangentSpace (𝓡 3) y),
          Λ⁻¹ * g.inner y.val v v ≤ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ stage t).inner y v v) →
      (∀ q : ℕ, ∃ Cq : ℝ, ∀ stage t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow stage,
        metricCovDerivNorm q (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Φ g bf hsrc stage t) g x ≤ Cq) →
      ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
        Real.sqrt (normSq0S (co.gInf t) x 4 (metricRm04 (co.gInf t) x)) ≤ 567 * B := by
  intro Φ hsrc bf co hbound hcovTail t ht x
  have htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ := compactCorePointedMaps_targetSigma g north Z hZ
  have hRicSeq := fun j => ricci_bound_of_mixed_zero τ (Z j) B (hRm j)
  have hlow : 0 < Λ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  have hconv := co.ricNorm_convergence_at Φ g bf hsrc htgt 0 τ Λ⁻¹ hlow hbound hcovTail ht x
  have hRic : normSq0S (co.gInf t) x 2 (metricRicci (co.gInf t) x) ≤ 81 * B ^ 2 := by
    apply le_of_tendsto hconv
    exact Filter.Eventually.of_forall (fun j => hRicSeq (co.φ j) t ht _)
  exact sqrt_rm_bound_of_ricci_bound (co.gInf t) x B hB hRic

private theorem exists_compact_core_reference_limit
    (g : SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)
    (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3) (τ : ℝ) (hτ : 0 < τ)
    (Z : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3))
    (hZ : ∀ j, IsSolutionOn (Z j) (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le)) (hg : RiemannianMetricComplete g)
    (hzero : ∀ j, (Z j).metric 0 =
      compactDoubleTruncationMetric north (compactCapApproximationRadius (j + 2))
        (compactCapApproximationRadius_large (j + 2)) g)
    (B Λ : ℝ) (hB : 0 ≤ B) (hΛ : 1 ≤ Λ)
    (C L : ℕ → ℝ) (hC : ∀ N, 0 ≤ C N) (hL : ∀ N, 0 ≤ L N)
    (he : ∀ j, ∀ t ∈ Icc 0 τ,
      MetricUniformEquivalentOn univ ((Z j).metric 0) ((Z j).metric t) Λ)
    (hc : ∀ j N, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
      metricCovDerivNorm N ((Z j).metric t) ((Z j).metric 0) x ≤ C N)
    (hl : ∀ j N, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N ((Z j).metric s) ((Z j).metric t)
        ((Z j).metric 0) x ≤ L N * |s - t|)
    (hRm : ∀ j, ∀ t ∈ Icc 0 τ, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
      Real.sqrt (normSq0S ((Z j).metric t) y 4 (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (Z j) t 0 y)) ≤ B) :
    let Φ := compactCorePointedMaps g north Z hZ
    let hsrc := compactCorePointedMaps_sourceSigma g north Z hZ
    ∃ bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ,
    ∃ co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ g bf hsrc 0 τ,
      (∀ stage t, t ∈ Icc 0 τ →
        letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop Φ stage
        letI : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted Φ stage
        letI : IsManifold (𝓡 3) ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth Φ stage
        ∀ (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) (v : TangentSpace (𝓡 3) y),
          Λ⁻¹ * g.inner y.val v v ≤
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ stage t).inner y v v) ∧
      (∀ q : ℕ, ∃ Cq : ℝ, ∀ stage t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow stage,
        metricCovDerivNorm q (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Φ g bf hsrc stage t) g x ≤ Cq) ∧
      co.gInf 0 = g ∧
      (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
      (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
        ContinuousOn
          (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf p.1) x₀ i j) p.2)
          (Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
      (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (co.gInf p.1) x₀ p.2 i j)
          (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
      (∀ t ∈ Ioo 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
        HasDerivAt (fun r => (co.gInf r).inner x v w)
          (-2 * ricciTensor (co.gInf t) x v w) t) ∧
      (∀ K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
        ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (co.gInf s) (co.gInf t) g x ≤ Lp * |s - t|) ∧
      ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
        Real.sqrt (normSq0S (co.gInf t) x 4 (metricRm04 (co.gInf t) x)) ≤ 567 * B := by
  intro Φ hsrc
  have htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ := compactCorePointedMaps_targetSigma g north Z hZ
  have hi := compactCorePointedMaps_initial g north Z hZ hzero
  obtain ⟨hesrc, hbounds⟩ :=
    compactCorePointedMaps_reference_bounds g north Z hZ hzero τ Λ C L hC hL he hc hl
  obtain ⟨bf, co, hbound, hcovTail, hinit, hcomplete, hjlim, hglim, hplim, hllim⟩ :=
    exists_complete_closed_reference_limit Φ τ hτ subset_rfl subset_rfl
      hg.complete hsrc htgt Λ hΛ hi hesrc hbounds
  refine ⟨bf, co, hbound, hcovTail, hinit, hcomplete, hjlim, hglim, hplim, hllim, ?_⟩
  exact compact_core_limit_rm_bound g north τ hτ Z hZ B Λ hB hΛ hRm bf co hbound hcovTail

theorem standard_uniform_terminal_core_limits :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L D A : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧ (∀ N, 0 ≤ D N) ∧ (∀ N, 0 < A N) ∧
      ∃ ell : ℝ, 0 < ell ∧ ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ,
      (∀ N, 0 ≤ B N) ∧ ∃ ΛZ : ℝ, 1 ≤ ΛZ ∧ ∃ CZ LZ : ℕ → ℝ,
      (∀ N, 0 ≤ CZ N) ∧ (∀ N, 0 ≤ LZ N) ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        ENNReal.ofReal T ≤ S.lifetime →
        ∃ G : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧
          G 0 = DifferentialGeometry.Geometry.Neck.metric ∧
          (∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t)) ∧
          (∀ t ∈ Icc 0 T, MetricUniformEquivalentOn univ DifferentialGeometry.Geometry.Neck.metric (G t) Λ) ∧
          (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
            metricCovDerivNorm N (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ C N) ∧
          (∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (G s) (G t) DifferentialGeometry.Geometry.Neck.metric x ≤ L N * |s - t|) ∧
          (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
            ContinuousOn
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (G p.1) x₀ i j) p.2)
              (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
          (∀ t ∈ Ico 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Ici 0) t) ∧
          (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (G p.1) x₀ p.2 i j)
              (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ t ∈ Icc 0 T, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Icc 0 T) t) ∧
          (∀ (R : ℝ) (hR : 2 < R),
            RiemannianMetricComplete (metricTruncation (G T) R hR) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (v : TangentSpace (𝓡 3) x),
              ell * DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤
                (metricTruncation (G T) R hR).inner x v v) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3), ‖x‖ ≤ R - 2 → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w = (G T).inner x v w) ∧
            (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3), R - 1 ≤ ‖x‖ → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w =
                DifferentialGeometry.Geometry.Neck.metric.inner x v w)) ∧
          (∀ (R : ℝ) (hR : 2 < R), transitionEnd + 4 ≤ R →
            (∀ N j : ℕ, j ≤ N → ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j (metricTruncation (G T) R hR)
                DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric x ≤ D N) ∧
            (∀ k : ℕ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
              Real.sqrt (normSq0S (metricTruncation (G T) R hR) x (4 + k)
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (metricTruncation (G T) R hR) 4
                  (metricRm04 (metricTruncation (G T) R hR)) k x)) ≤ A k)) ∧
          (∀ (north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3) (R : ℝ) (hR : max transitionEnd 2 + 2 ≤ R),
            transitionEnd + 4 ≤ R →
            ∃ Z : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3),
              IsSolutionOn Z (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le) ∧ Z.metric 0 = compactDoubleTruncationMetric north R hR (G T) ∧
              (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (Z.metric t)) ∧
              (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (Z.metric p.1) x₀ p.2 i j)
                  (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
              (∀ t ∈ Icc 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3) (v w : TangentSpace (𝓡 3) x),
                HasDerivWithinAt (fun r => (Z.metric r).inner x v w)
                  (-2 * ricciTensor (Z.metric t) x v w) (Ici 0) t) ∧
              (∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
                Real.sqrt (normSq0S (Z.metric t) x (4 + a)
                  (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin Z.metric
                    (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field Z r a x) (Icc 0 τ) b t)) ≤ B N) ∧
              (∀ x ∈ Metric.ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (R + 1), ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
                (Z.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (metricTruncation (G T) R (by linarith [le_max_right transitionEnd 2])).inner x v w) ∧
              (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3), ‖x‖ ≤ R - 2 → ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
                (Z.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (G T).inner x v w) ∧
              (∀ t ∈ Icc 0 τ, MetricUniformEquivalentOn univ
                (Z.metric 0) (Z.metric t) ΛZ) ∧
              (∀ N : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
                metricCovDerivNorm N (Z.metric t) (Z.metric 0) x ≤ CZ N) ∧
              ∀ N : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (Z.metric s) (Z.metric t)
                  (Z.metric 0) x ≤ LZ N * |s - t|) ∧
          ∀ north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
            ∃ Z : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3),
            ∃ hZ : ∀ j, IsSolutionOn (Z j) (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le),
              (∀ stage : ℕ,
                let R := compactCapApproximationRadius (stage + 2)
                let hR := compactCapApproximationRadius_large (stage + 2)
                (Z stage).metric 0 = compactDoubleTruncationMetric north R hR (G T) ∧
              (∀ t ∈ Icc 0 τ, RiemannianMetricComplete ((Z stage).metric t)) ∧
              (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix ((Z stage).metric p.1) x₀ p.2 i j)
                  (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
              (∀ t ∈ Icc 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3) (v w : TangentSpace (𝓡 3) x),
                HasDerivWithinAt (fun r => ((Z stage).metric r).inner x v w)
                  (-2 * ricciTensor ((Z stage).metric t) x v w) (Ici 0) t) ∧
              (∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
                Real.sqrt (normSq0S ((Z stage).metric t) x (4 + a)
                  (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin (Z stage).metric
                    (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (Z stage) r a x) (Icc 0 τ) b t)) ≤ B N) ∧
              (∀ x ∈ Metric.ball (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (R + 1), ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
                ((Z stage).metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (metricTruncation (G T) R (by linarith [le_max_right transitionEnd 2])).inner x v w) ∧
              (∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3), ‖x‖ ≤ R - 2 → ∀ v w : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
                ((Z stage).metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (G T).inner x v w) ∧
              (∀ t ∈ Icc 0 τ, MetricUniformEquivalentOn univ
                ((Z stage).metric 0) ((Z stage).metric t) ΛZ) ∧
              (∀ N : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
                metricCovDerivNorm N ((Z stage).metric t) ((Z stage).metric 0) x ≤ CZ N) ∧
              ∀ N : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.S3,
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N ((Z stage).metric s) ((Z stage).metric t)
                  ((Z stage).metric 0) x ≤ LZ N * |s - t|) ∧
              let Φ := compactCorePointedMaps (G T) north Z hZ
              let hsrc := compactCorePointedMaps_sourceSigma (G T) north Z hZ
              ∃ bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ,
              ∃ co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ (G T) bf hsrc 0 τ,
                (∀ stage t, t ∈ Icc 0 τ →
                  letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop Φ stage
                  letI : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted Φ stage
                  letI : IsManifold (𝓡 3) ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth Φ stage
                  ∀ (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain Φ stage) (v : TangentSpace (𝓡 3) y),
                    ΛZ⁻¹ * (G T).inner y.val v v ≤
                      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ stage t).inner y v v) ∧
                (∀ q : ℕ, ∃ Cq : ℝ, ∀ stage t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow stage,
                  metricCovDerivNorm q (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Φ (G T) bf hsrc stage t) (G T) x ≤ Cq) ∧
                co.gInf 0 = G T ∧
                (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
                (∀ (r : ℕ) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
                  ContinuousOn
                    (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf p.1) x₀ i j) p.2)
                    (Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
                (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3)),
                  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                    (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (co.gInf p.1) x₀ p.2 i j)
                    (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
                (∀ t ∈ Ioo 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
                  HasDerivAt (fun r => (co.gInf r).inner x v w)
                    (-2 * ricciTensor (co.gInf t) x v w) t) ∧
                (∀ K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
                  ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
                    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (co.gInf s) (co.gInf t) (G T) x ≤ Lp * |s - t|) ∧
                ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.StandardTerminalCoreLimits.E3,
                  Real.sqrt (normSq0S (co.gInf t) x 4 (metricRm04 (co.gInf t) x)) ≤ 567 * B 0 := by
  classical
  obtain ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell,
    τ, hτ, B, hB, ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, hfamily⟩ :=
      standard_uniform_terminal_compact_metric_bounds
  refine ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell,
    τ, hτ, B, hB, ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, ?_⟩
  intro S T hT hTα hTS
  obtain ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    htrunc, hjets, hflows⟩ := hfamily S T hT hTα hTS
  refine ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    htrunc, hjets, hflows, ?_⟩
  intro north
  let hstage := fun j : ℕ => hflows north (compactCapApproximationRadius (j + 2))
    (compactCapApproximationRadius_large (j + 2)) (compactCapCoreApproximationRadius_large j)
  obtain ⟨Z, hdata⟩ := Classical.axiomOfChoice hstage
  have hZ : ∀ j, IsSolutionOn (Z j) (Analysis.TimeInterval.RealTimeInterval.closed 0 τ hτ.le) := fun j => (hdata j).1
  have hz := fun j => (hdata j).2.1
  have hm := fun j => (hdata j).2.2.2.2.2.1
  have hmetrics := fun j => (hdata j).2.2.2.2.2.2.2.2
  have heZ := fun j => (hmetrics j).1
  have hcZ := fun j => (hmetrics j).2.1
  have hlZ := fun j => (hmetrics j).2.2
  refine ⟨Z, hZ, (fun j => (hdata j).2), ?_⟩
  exact exists_compact_core_reference_limit (G T) north τ hτ Z hZ (hc T ⟨hT.le, le_rfl⟩)
    hz (B 0) ΛZ (hB 0) hΛZ CZ LZ hCZ hLZ heZ hcZ hlZ
    (fun j => hm j 0 0 0 (by norm_num))
end DifferentialGeometry.RicciFlow
end
end

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : E4) 1

theorem standard_uniform_closed_restart_extension :
    ∃ α : ℝ, 0 < α ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        S.lifetime = ENNReal.ofReal T →
        ∃ G H : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.E3,
        ∃ Q : PartialStandardSolution,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧ H 0 = G T ∧
          Q.metric = gluedFamily G H T ∧
          Q.lifetime = ENNReal.ofReal (T + τ) ∧ S.IsExtendedBy Q ∧
          S.lifetime < Q.lifetime ∧
          (∀ t ∈ Icc 0 (T + τ), RiemannianMetricComplete (Q.metric t)) ∧
          ∀ t ∈ Icc 0 (T + τ), ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.E3,
            Real.sqrt (normSq0S (Q.metric t) x 4 (metricRm04 (Q.metric t) x)) ≤ K := by
  obtain ⟨α, hα, Λ, hΛ, C, L, D, A, hBounds⟩ :=
      standard_uniform_terminal_core_limits
  obtain ⟨ell, hell, τ, hτ, B, hBtail⟩ := hBounds.2.2.2.2
  obtain ⟨ΛZ, hΛZ, CZ, LZ, hZBounds⟩ := hBtail.2
  have hfamily := hZBounds.2.2
  obtain ⟨β, hβ, KG, hKG, hcurv⟩ := standard_uniform_initial_curvature_control
  refine ⟨min α β, lt_min hα hβ, τ, hτ, max 0 (max KG (567 * B 0)),
    le_max_left _ _, ?_⟩
  intro S T hT hTα htime
  obtain ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    htrunc, hjets, hflows, hlimits⟩ :=
      hfamily S T hT (hTα.trans (min_le_left _ _)) htime.symm.le
  let north : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Z, hZ, hZfields, bf, co, hbound, hcovTail, hinit, hcomplete,
    hjlim, hglim, hplim, hllim, hRm⟩ := hlimits north
  have hleft : ∀ t ∈ Ico 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart.E3,
      Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ KG := by
    intro t ht x
    have htl : ENNReal.ofReal t < S.lifetime := by
      rw [htime]
      exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2
    exact hcurv S t ht.1 (ht.2.le.trans (hTα.trans (min_le_right _ _))) htl
      t ⟨ht.1, le_rfl⟩ x
  obtain ⟨Q, hQtime, hQmetric, hExt, hstrict, hQcomp, hQcurv⟩ :=
    S.exists_strict_extension_of_closed_restart T τ hT hτ htime G co.gInf
      hEq hzero hc hj hpde (hclosed T ⟨hT.le, le_rfl⟩)
      hinit hcomplete hjlim hplim KG (567 * B 0) hleft hRm
  exact ⟨G, co.gInf, Q, hEq, hinit, hQmetric, hQtime, hExt, hstrict, hQcomp, hQcurv⟩
end DifferentialGeometry.RicciFlow
