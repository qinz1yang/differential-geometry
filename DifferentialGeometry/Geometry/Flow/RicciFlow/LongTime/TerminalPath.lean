module

public import DifferentialGeometry.Geometry.Comparison.PathLength
public import DifferentialGeometry.Geometry.Comparison.Variation.ArcLengthContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmoothFirstExit
public import DifferentialGeometry.Geometry.Metric.Distance.PathLength
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
public import DifferentialGeometry.Geometry.Metric.PathLength.RestrictOpen

@[expose] public section
section PathLengthFlow

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.RicciFlow DifferentialGeometry.Topology.Manifold.Background
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
  DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

theorem continuousOn_pathLength {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hcarrier : Icc a b ⊆ D.carrier) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ) :
    ContinuousOn (fun t => metricPathELength (S.metric t) γ 0 1) (Icc a b) := by
  have hv : Continuous (fun z : ℝ =>
      (⟨γ z, mfderiv 𝓘(ℝ, ℝ) ThreeModel γ z (1 : ℝ)⟩ : TangentBundle ThreeModel M)) :=
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.continuous_tangentMap_unitLift le_rfl hγ
  have hc := Variation.continuousOn_arcLength_of_continuous_tangentLift
    isCompact_Icc zero_le_one S.metric hS.smoothMetric.metricTensor_cont
    id continuousOn_id hcarrier (fun _ : ℝ => γ) (hv.comp continuous_snd).continuousOn
  exact (ENNReal.continuous_ofReal.comp_continuousOn hc).congr
    (fun t _ => DifferentialGeometry.Geometry.pathLength_eq_ofReal_arcLength (S.metric t) hγ)

theorem pathLength_exp {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    {a b K v w : ℝ} (hK : 0 ≤ K) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular) (γ : ℝ → M)
    (hRm : ∀ t ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1,
      Real.sqrt (normSq0S (S.metric t) (γ z) 4 (S.rm04 t (γ z))) ≤ K)
    (hv : v ∈ Icc a b) (hw : w ∈ Icc a b) :
    metricPathELength (S.metric v) γ 0 1 ≤
      ENNReal.ofReal (Real.exp (9 * K * |v - w|)) * metricPathELength (S.metric w) γ 0 1 := by
  apply metricPathELength_le_mul_of_inner_le (I := ThreeModel) (S.metric v) (S.metric w) γ (Real.exp_pos _).le
  intro z hz V
  have hm := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular (γ z)
    (fun t ht => (Real.sqrt_le_iff.mp (hRm t ht z ⟨hz.1.le, hz.2.le⟩)).2) hv hw V).2
  rw [Real.sqrt_sq hK] at hm
  norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] at hm
  have heq : Real.exp (18 * K * |v - w|) = Real.exp (9 * K * |v - w|) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [heq] at hm

theorem pathLength_first_exit {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    {a b K ℓ R : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hℓ : 0 ≤ ℓ)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ)
    (hlen : metricPathELength (S.metric b) γ 0 1 ≤ ENNReal.ofReal ℓ)
    (hroom : Real.exp (9 * K * (b - a)) * ℓ < R)
    (hRm : ∀ t ∈ Icc a b, metricPathELength (S.metric t) γ 0 1 < ENNReal.ofReal R →
      ∀ z ∈ Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S (S.metric t) (γ z) 4 (S.rm04 t (γ z))) ≤ K) :
    ∀ t ∈ Icc a b,
      metricPathELength (S.metric t) γ 0 1 ≤
        ENNReal.ofReal (Real.exp (9 * K * (b - t))) * metricPathELength (S.metric b) γ 0 1 ∧
      metricPathELength (S.metric t) γ 0 1 < ENNReal.ofReal R ∧
      ∀ z ∈ Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S (S.metric t) (γ z) 4 (S.rm04 t (γ z))) ≤ K := by
  let B := Real.exp (9 * K * (b - a))
  have hB : 0 < B := Real.exp_pos _
  have hB1 : 1 ≤ B := Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
  have hℓR : ℓ < R := (le_mul_of_one_le_left hℓ hB1).trans_lt hroom
  have hR : 0 < R := hℓ.trans_lt hℓR
  have hc := continuousOn_pathLength S hS hcarrier hγ
  let f : ℝ × Unit → ℝ≥0∞ := fun q => metricPathELength (S.metric q.1) γ 0 1
  have hfc : ContinuousOn f (Icc a b ×ˢ (univ : Set Unit)) :=
    hc.comp continuousOn_fst (fun _ h => h.1)
  have hfinal : ∀ z : Unit, f (b, z) < ENNReal.ofReal R := fun _ =>
    hlen.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hℓR)
  have hstay : ∀ t ∈ Icc a b, metricPathELength (S.metric t) γ 0 1 < ENNReal.ofReal R := by
    have hh := DifferentialGeometry.Analysis.Order.compact_backward_first_exit hfc
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hroom) hfinal
    apply fun t ht => hh ?_ t ht ()
    intro v hv hgood z
    have hb := pathLength_exp S hS hK
      (fun t ht => hcarrier ⟨hv.1.trans ht.1, ht.2⟩)
      (fun t ht => hregular ⟨hv.1.trans_lt ht.1, ht.2⟩) γ
      (fun t ht => hRm t ⟨hv.1.trans ht.1, ht.2⟩ (hgood t ht ()))
      ⟨le_rfl, hv.2⟩ ⟨hv.2, le_rfl⟩
    have he : Real.exp (9 * K * |v - b|) ≤ B := by
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hv.1)]
    have hmul := mul_le_mul' (ENNReal.ofReal_le_ofReal he) hlen
    exact (hb.trans hmul).trans_eq (ENNReal.ofReal_mul hB.le).symm
  intro t ht
  refine ⟨?_, hstay t ht, hRm t ht (hstay t ht)⟩
  have hb := pathLength_exp S hS hK hcarrier hregular γ
    (fun v hv => hRm v hv (hstay v hv)) ht ⟨hab, le_rfl⟩
  simpa only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using hb

end DifferentialGeometry.RicciFlow.LongTime
end
end PathLengthFlow

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.RicciFlow DifferentialGeometry.Topology.Manifold.Background
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
  DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def terminalPathSolution {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}
    {G : P.IncomingSlab a b} (L : G.TerminalLimitMetric) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := G.terminalRegularOpen) :=
  { metric := L.extendedMetric }

theorem terminalPathSolution_isSolution {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}
    {G : P.IncomingSlab a b} (L : G.TerminalLimitMetric) :
    IsSolutionOn (terminalPathSolution L) (Analysis.TimeInterval.RealTimeInterval.closed a b G.lt.le) := by
  apply isSolutionOn_of_joint_metric (Analysis.TimeInterval.RealTimeInterval.closed a b G.lt.le)
    (uniqueDiffOn_Icc G.lt) L.extendedMetric (L.extendedMetric_jointContMDiffOn le_rfl G.lt)
  intro t ht x v w
  exact (L.extendedMetric_hasDerivAt ht x v w).hasDerivWithinAt

theorem incoming_path_estimate {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}
    (G : P.IncomingSlab a b) (L : G.TerminalLimitMetric)
    {c K ℓ R : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hK : 0 ≤ K) (hℓ : 0 ≤ ℓ)
    (γ : ℝ → G.terminalRegularOpen) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ)
    (hlen : metricPathELength L.metric γ 0 1 ≤ ENNReal.ofReal ℓ)
    (hroom : Real.exp (9 * K * (b - c)) * ℓ < R)
    (hterminal : ∀ z ∈ Icc (0 : ℝ) 1,
      Real.sqrt (normSq0S L.metric (γ z) 4 (metricRm04At L.metric (γ z))) ≤ K)
    (hRm : ∀ t ∈ Ico c b, ∀ x ∈ riemannianBallOf (G.flow.metric t) (γ 0).val R,
      Real.sqrt (normSq0S (G.flow.metric t) x 4 (G.flow.rm04 t x)) ≤ K) :
    ∀ t ∈ Ico c b,
      metricPathELength (G.flow.metric t) ((Subtype.val : G.terminalRegularOpen → P.Carrier) ∘ γ) 0 1 ≤
        ENNReal.ofReal (Real.exp (9 * K * (b - t))) * metricPathELength L.metric γ 0 1 ∧
      ∀ z ∈ Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S (G.flow.metric t) (γ z).val 4 (G.flow.rm04 t (γ z).val)) ≤ K := by
  let S := terminalPathSolution L
  have hS := terminalPathSolution_isSolution L
  have hcarrier : Icc c b ⊆ (Analysis.TimeInterval.RealTimeInterval.closed a b G.lt.le).carrier :=
    fun _ ht => ⟨hac.trans ht.1, ht.2⟩
  have hregular : Ioo c b ⊆ (Analysis.TimeInterval.RealTimeInterval.closed a b G.lt.le).regular :=
    fun _ ht => ⟨hac.trans_lt ht.1, ht.2⟩
  have htop : S.metric b = L.metric := L.extendedMetric_terminal
  have hconditional : ∀ t ∈ Icc c b,
      metricPathELength (S.metric t) γ 0 1 < ENNReal.ofReal R →
      ∀ z ∈ Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S (S.metric t) (γ z) 4 (S.rm04 t (γ z))) ≤ K := by
    intro t ht hshort z hz
    rcases lt_or_eq_of_le ht.2 with htb | heqb
    · have heq : S.metric t = (G.flow.metric t).restrictOpen G.terminalRegularOpen :=
        L.extendedMetric_before htb
      have hlenEq : metricPathELength (S.metric t) γ 0 1 =
          metricPathELength (G.flow.metric t) (Subtype.val ∘ γ) 0 1 := by
        rw [heq]
        exact metricPathELength_restrictOpen _ _ _ hγ
      have hγval : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (Subtype.val ∘ γ) :=
        (contMDiff_subtype_val (n := 1)).comp hγ
      have hd := edistOf_le_metricPathELength (G.flow.metric t) hz.1
        (hγval.contMDiffOn.mono (Icc_subset_Icc le_rfl hz.2))
      have hball : (γ z).val ∈ riemannianBallOf (G.flow.metric t) (γ 0).val R :=
        (hd.trans (metricPathELength_mono _ _ le_rfl hz.2)).trans_lt (hlenEq ▸ hshort)
      have hrm := hRm t ⟨ht.1, htb⟩ (γ z).val hball
      change Real.sqrt (normSq0S (S.metric t) (γ z) 4
        (metricRm04At (S.metric t) (γ z))) ≤ K
      rw [heq, Geometry.Neck.rmNormSq_restrictOpen]
      exact hrm
    · subst t
      change Real.sqrt (normSq0S (S.metric b) (γ z) 4
        (metricRm04At (S.metric b) (γ z))) ≤ K
      rw [htop]
      exact hterminal z hz
  have hresult := pathLength_first_exit S hS hcb hK hℓ hcarrier hregular γ hγ
    (htop.symm ▸ hlen) hroom hconditional
  intro t ht
  obtain ⟨hL, _, hcurv⟩ := hresult t ⟨ht.1, ht.2.le⟩
  have heq : S.metric t = (G.flow.metric t).restrictOpen G.terminalRegularOpen :=
    L.extendedMetric_before ht.2
  rw [heq, metricPathELength_restrictOpen _ _ _ hγ, htop] at hL
  refine ⟨hL, ?_⟩
  intro z hz
  have h := hcurv z hz
  change Real.sqrt (normSq0S (S.metric t) (γ z) 4
    (metricRm04At (S.metric t) (γ z))) ≤ K at h
  rwa [heq, Geometry.Neck.rmNormSq_restrictOpen] at h

end DifferentialGeometry.RicciFlow.LongTime
