module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Basic.ENNReal.Real
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Family.EndpointDerivative

@[expose] public section

noncomputable section
open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow

section InitialMetricDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

variable [CompleteSpace E]

theorem initial_metric_derivative
    {a b : ℝ} (hab : a < b)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab)) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (S.metric t).inner x v w)
      (-2 * ricciTensor (S.metric a) x v w) (Ici a) a := by
  apply DifferentialGeometry.Geometry.Metric.Family.hasDerivWithinAt_metric_inner_right_of_continuousOn_of_hasDerivAt_Ioo hab S.metric
  · exact hS.smoothMetric.coeff_cont
  · intro y u z
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Ico a b => ricciTensor (S.metric t.val) y u z)
    have h := hS.ricciCont.eval_continuous
      (P := Ico a b) (τ := Subtype.val) (b := fun _ => y)
      continuous_subtype_val (fun t => t.property) continuous_const
      (v := fun i _ => vec2 u z i) (fun _ => continuous_const)
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using h
  · intro t ht y u z
    have h := metricDerivAt S hS ⟨t, ht⟩ y u z
    change HasDerivAt (fun s => (S.metric s).inner y u z)
      (-2 * metricRicciAt (S.metric t) y (vec2 u z)) t at h
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h

end InitialMetricDerivative

section LifetimeInterval

def lifetimeInterval (T : ℝ≥0∞) (hT : 0 < T) : Analysis.TimeInterval.RealTimeInterval :=
  if htop : T = ⊤ then Analysis.TimeInterval.RealTimeInterval.closedInfinite 0
  else Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T.toReal (ENNReal.toReal_pos hT.ne' htop)

theorem lifetimeInterval_top :
    lifetimeInterval ⊤ (by simp) = Analysis.TimeInterval.RealTimeInterval.closedInfinite 0 := by
  simp only [lifetimeInterval, dite_true]

theorem lifetimeInterval_ofReal (T : ℝ) (hT : 0 < T) :
    lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT) =
      Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT := by
  simp only [lifetimeInterval, ENNReal.ofReal_ne_top, dite_false,
    ENNReal.toReal_ofReal hT.le]

theorem lifetimeInterval_initial (T : ℝ≥0∞) (hT : 0 < T) :
    (lifetimeInterval T hT).initial = 0 := by
  by_cases htop : T = ⊤ <;> simp only [lifetimeInterval, htop, ↓reduceDIte,
    Analysis.TimeInterval.RealTimeInterval.closedInfinite, Analysis.TimeInterval.RealTimeInterval.closedOpen]

theorem mem_lifetimeInterval_carrier (T : ℝ≥0∞) (hT : 0 < T) (t : ℝ) :
    t ∈ (lifetimeInterval T hT).carrier ↔ 0 ≤ t ∧ ENNReal.ofReal t < T := by
  by_cases htop : T = ⊤
  · subst T
    simp [lifetimeInterval_top, Analysis.TimeInterval.RealTimeInterval.closedInfinite]
  · simp only [lifetimeInterval, htop, dite_false, Analysis.TimeInterval.RealTimeInterval.closedOpen, mem_Ico]
    constructor
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1 htop).mpr ht.2⟩
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1 htop).mp ht.2⟩

theorem mem_lifetimeInterval_regular (T : ℝ≥0∞) (hT : 0 < T) (t : ℝ) :
    t ∈ (lifetimeInterval T hT).regular ↔ 0 < t ∧ ENNReal.ofReal t < T := by
  by_cases htop : T = ⊤
  · subst T
    simp [lifetimeInterval_top, Analysis.TimeInterval.RealTimeInterval.closedInfinite]
  · simp only [lifetimeInterval, htop, dite_false, Analysis.TimeInterval.RealTimeInterval.closedOpen, mem_Ioo]
    constructor
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le htop).mpr ht.2⟩
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le htop).mp ht.2⟩

theorem lifetimeInterval_carrier_mono {T T' : ℝ≥0∞} (hT : 0 < T) (hT' : 0 < T')
    (h : T ≤ T') : (lifetimeInterval T hT).carrier ⊆ (lifetimeInterval T' hT').carrier := by
  intro t ht
  rw [mem_lifetimeInterval_carrier] at ht ⊢
  exact ⟨ht.1, ht.2.trans_le h⟩

theorem lifetimeInterval_regular_mono {T T' : ℝ≥0∞} (hT : 0 < T) (hT' : 0 < T')
    (h : T ≤ T') : (lifetimeInterval T hT).regular ⊆ (lifetimeInterval T' hT').regular := by
  intro t ht
  rw [mem_lifetimeInterval_regular] at ht ⊢
  exact ⟨ht.1, ht.2.trans_le h⟩

theorem Icc_subset_lifetimeInterval_iff (T : ℝ≥0∞) (hT : 0 < T)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    Icc 0 θ ⊆ (lifetimeInterval T hT).carrier ↔ ENNReal.ofReal θ < T := by
  constructor
  · intro h
    exact ((mem_lifetimeInterval_carrier T hT θ).mp (h ⟨hθ, le_rfl⟩)).2
  · intro h t ht
    exact (mem_lifetimeInterval_carrier T hT t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt h⟩

theorem exists_finite_lifetime_window (T : ℝ≥0∞) (hT : 0 < T) :
    ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b < T := by
  obtain ⟨b, _, hb, hbT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT
  exact ⟨b, ENNReal.ofReal_pos.mp hb, hbT⟩

end LifetimeInterval

section LifetimeSolution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompleteSpace E]

theorem isSolutionOn_lifetime_restrict {T T' : ℝ≥0∞} (hT : 0 < T) (hT' : 0 < T')
    (h : T ≤ T') (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (lifetimeInterval T' hT')) :
    IsSolutionOn S (lifetimeInterval T hT) ∧
      S.metric = S.metric := by
  exact ⟨isSolutionOn_timeRestrict hS (lifetimeInterval_carrier_mono hT hT' h)
    (lifetimeInterval_regular_mono hT hT' h), rfl⟩

variable [BoundarylessManifold I M]

theorem initial_metric_derivative_lifetime (T : ℝ≥0∞) (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (lifetimeInterval T hT))
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (S.metric t).inner x v w)
      (-2 * ricciTensor (S.metric 0) x v w) (Ici 0) 0 := by
  obtain ⟨b, hb, hbT⟩ := exists_finite_lifetime_window T hT
  have hcar : Ico 0 b ⊆ (lifetimeInterval T hT).carrier := by
    intro t ht
    exact (mem_lifetimeInterval_carrier T hT t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hbT⟩
  have hreg : Ioo 0 b ⊆ (lifetimeInterval T hT).regular := by
    intro t ht
    exact (mem_lifetimeInterval_regular T hT t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hbT⟩
  exact initial_metric_derivative hb S
    (isSolutionOn_timeRestrict hS hcar hreg) x v w

end LifetimeSolution

section ClosedInitialRicciEquation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem solutionOn_of_closed_gram
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hRF : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (g t) x v w) t) :
    IsSolutionOn
      ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) := by
  apply solutionOn_of_joint hab g
  · intro x₀ i j
    exact (hgram x₀ i j).mono (Set.prod_mono_left Ico_subset_Icc_self)
  · intro t ht x v w
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · subst t
      exact DifferentialGeometry.Geometry.Metric.Family.hasDerivWithinAt_metric_inner_right_of_chartGram_of_hasDerivAt_Ioo hab g hgram hRF x v w
    · exact (hRF t ⟨hlt, ht.2⟩ x v w).hasDerivWithinAt

end ClosedInitialRicciEquation

end DifferentialGeometry.RicciFlow
