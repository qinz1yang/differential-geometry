module

public import DifferentialGeometry.Analysis.Calculus.Interval
public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.RegularBaseTime
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.Perelman

open Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

section Obstruction

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem mem_regular_of_mem_lRegularizedDomain
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M) (Z : TangentSpace I x) {s : ℝ}
    (hs : s ∈ lRegularizedDomain S D T x Z) : T ∈ D.regular := by
  obtain ⟨alpha, J, _hJopen, _hJconn, h0J, _hsJ, halpha⟩ := hs
  have h := (halpha.2.2 0 h0J).1
  simpa using h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem zero_mem_lRegularizedDomain_iff_mem_regular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) (Z : TangentSpace I x) :
    (0 : ℝ) ∈ lRegularizedDomain S D T x Z ↔ T ∈ D.regular :=
  ⟨fun h => mem_regular_of_mem_lRegularizedDomain S T x Z h,
    fun h => zero_mem_lRegularizedDomain S hS T x Z h⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem lInjDomain_eq_empty_of_not_mem_regular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M)
    (hT : T ∉ D.regular) (tau : ℝ) : lInjDomain S D T x tau = ∅ := by
  ext Z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hZ
  obtain ⟨sigma, _hsigma, hmin⟩ := hZ
  have hmem : (Z, sigma) ∈ lMinDomain S D T x := hmin
  rw [DifferentialGeometry.RicciFlow.Perelman.lMinDomain_eq_empty_of_notMem_regular S T x hT] at hmem
  exact Set.notMem_empty _ hmem

end Obstruction

section DegenerateCutLocus

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem setLIntegral_lInjDomain_eq_zero_of_not_mem_regular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M) (tau : ℝ)
    (hT : T ∉ D.regular) :
    ∫⁻ Z in lInjDomain S D T x tau,
        ENNReal.ofReal (lReducedJacobian S D T x Z tau * lSourceDensity S T x)
        ∂DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E) = 0 := by
  rw [lInjDomain_eq_empty_of_not_mem_regular S T x hT tau]
  simp

end DegenerateCutLocus

section IcoBaseEq

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]

private theorem redVolume_anti_Ico_of_base_eq_of_mem_regular
    {D' : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hbase : S' = S) (hS' : IsSolutionOn (I := I) S' D')
    (T : ℝ) (x : M) {tau₁ tau₂ : ℝ}
    (htau₁ : 0 < tau₁) (h12 : tau₁ ≤ tau₂) (hT : T ∈ D'.regular)
    (hslab : Set.Ico (T - tau₂) T ⊆ D'.regular) :
    DifferentialGeometry.RicciFlow.Perelman.redVolume S T x tau₂ ≤
      DifferentialGeometry.RicciFlow.Perelman.redVolume S T x tau₁ :=
  redVolume_anti_Ico_of_base_eq S S' hbase hS' T x htau₁ h12
    (fun _ ht => (lt_or_eq_of_le ht.2).elim
      (fun htT => hslab ⟨ht.1, htT⟩) (fun htT => htT.symm ▸ hT))

end IcoBaseEq

end DifferentialGeometry.RicciFlow.Perelman

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set Filter
open CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

section AncientTerminal

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientReducedVolumeTerminalTopology : TopologicalSpace F.M := F.topology
local instance ancientReducedVolumeTerminalCharted : ChartedSpace H F.M := F.charted
local instance ancientReducedVolumeTerminalSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientReducedVolumeTerminalC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance ancientReducedVolumeTerminalT2 : T2Space F.M := F.t2
local instance ancientReducedVolumeTerminalTangentT2 : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle
local instance ancientReducedVolumeTerminalSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancientTimeInterval_terminal_lInjDomain_eq_empty (x : F.M) (tau : ℝ) :
    lInjDomain F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 x tau = ∅ :=
  lInjDomain_eq_empty_of_not_mem_regular F.S 0 x
    DifferentialGeometry.Geometry.Neck.not_ancientTimeInterval_zero_mem_regular tau

private theorem exists_Ico_ancientTimeInterval_regular_not_Icc (tau : ℝ) (htau : 0 < tau) :
    Set.Ico ((0 : ℝ) - tau) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular ∧
      ¬ (Set.Icc ((0 : ℝ) - tau) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular) ∧
      (0 : ℝ) ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using ht.2
  · exact DifferentialGeometry.Geometry.Neck.not_Icc_subset_ancientTimeInterval_regular
      DifferentialGeometry.Geometry.Neck.not_ancientTimeInterval_zero_mem_regular htau.le
  · simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using le_rfl

private theorem ancient_reducedVolume_antitone_of_baseTime_continuity
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (hcont : ∀ tau ∈ Set.Ioi 0,
      Tendsto (fun T : ℝ => intrinsicReducedVolume F.S T p tau)
        (𝓝[<] (0 : ℝ)) (𝓝 (intrinsicReducedVolume F.S 0 p tau))) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  apply antitoneOn_of_frequently_antitoneOn_of_tendsto
    (l := 𝓝[<] (0 : ℝ))
    (F := fun T : ℝ => intrinsicReducedVolume F.S T p)
    (f := intrinsicReducedVolume F.S 0 p)
    (s := Set.Ioi 0)
  · apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact ancient_reducedVolume_antitone_of_regular_base F hF p
      (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using hT)
  · intro tau htau
    exact hcont tau htau


end AncientTerminal

section MetricConstant

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

private theorem intrinsicReducedVolume_eq_of_metric_eq_const
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (g : SmoothRiemannianMetric I M)
    (hS : S.metric = fun _ => g) (T : ℝ) (p : M) (tau : ℝ) :
    intrinsicReducedVolume S T p tau = intrinsicReducedVolume S 0 p tau := by
  simp only [intrinsicReducedVolume, lCost, lLength, lDensity, lSpeedSq,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, hS]

theorem tendsto_intrinsicReducedVolume_of_metric_eq_const
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (g : SmoothRiemannianMetric I M)
    (hS : S.metric = fun _ => g) (p : M) (tau : ℝ) :
    Tendsto (fun T : ℝ => intrinsicReducedVolume S T p tau) (𝓝[<] (0 : ℝ))
      (𝓝 (intrinsicReducedVolume S 0 p tau)) := by
  have hfun : (fun T : ℝ => intrinsicReducedVolume S T p tau) =
      fun _ : ℝ => intrinsicReducedVolume S 0 p tau :=
    funext fun T => intrinsicReducedVolume_eq_of_metric_eq_const S g hS T p tau
  rw [hfun]
  exact tendsto_const_nhds

end MetricConstant

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance terminalReductionTopology : TopologicalSpace F.M := F.topology
local instance terminalReductionCharted : ChartedSpace H F.M := F.charted
local instance terminalReductionSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalReductionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance terminalReductionT2 : T2Space F.M := F.t2
local instance terminalReductionTangentT2 : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle
local instance terminalReductionSigma : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem exists_terminal_rmNormSq_le
    {kappa C : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hC : PointedFlowScalarBounded (I := I) F C)
    {a b : ℝ} (hb : b ≤ 0) :
    ∃ K : ℝ, ∀ t ∈ Set.Icc a b, ∀ z : F.M,
      normSq0S (I := I) (F.S.metric t) z 4 (F.S.rm04 t z) ≤ K := by
  refine ⟨((Module.finrank ℝ E : ℝ) ^ 2 * C) ^ 2, ?_⟩
  intro t ht z
  have htc : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
    exact ht.2.trans hb
  have hnonnegC : 0 ≤ C := (hC t htc z).1.trans (hC t htc z).2
  have hop : metricAlgebraicCurvatureTensorAt (I := I) (M := F.M) (F.S.metric t) z ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.metric t) z).mpr
    intro n c a b
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator t htc z n c a b
  have hsqrt := sqrt_metricRm_normSq_le_finrank_sq_mul_scalar (I := I) (F.S.metric t) z hop
  have hscalar : metricScalarAt (I := I) (F.S.metric t) z ≤ C := (hC t htc z).2
  have hn2 : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 := sq_nonneg _
  have hs := hsqrt.trans (mul_le_mul_of_nonneg_left hscalar hn2)
  exact (Real.sqrt_le_left (mul_nonneg hn2 hnonnegC)).mp hs

private theorem redVolume_anti_terminal_of_slab_extension
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (D' : Analysis.TimeInterval.RealTimeInterval) (hzero : (0 : ℝ) ∈ D'.regular)
    (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := F.M))
    (hbase : S' = F.S) (hS' : IsSolutionOn (I := I) S' D')
    {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁) (h₁₂ : tau₁ ≤ tau₂)
    (hslab : Set.Ico ((0 : ℝ) - tau₂) 0 ⊆ D'.regular) :
    DifferentialGeometry.RicciFlow.Perelman.redVolume F.S 0 p tau₂ ≤
      DifferentialGeometry.RicciFlow.Perelman.redVolume F.S 0 p tau₁ := by
  let _ : ConnectedSpace F.M := hF.connected
  let : TopologicalSpace.MetrizableSpace F.M :=
    Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  have h0 : (0 : ℝ) ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric 0) :=
    ⟨hF.complete 0 h0⟩
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  have htau₂ : 0 < tau₂ := htau₁.trans_le h₁₂
  have htau₂_nonneg : 0 ≤ tau₂ := le_of_lt htau₂
  have hslabIcc : Set.Icc ((0 : ℝ) - tau₂) 0 ⊆ D'.regular :=
    (Set.Icc_subset_iff_Ico_subset_and_mem (sub_nonpos.mpr htau₂_nonneg)).mpr
      ⟨hslab, hzero⟩
  exact DifferentialGeometry.RicciFlow.Perelman.redVolume_anti_of_rm_Ico_of_base_eq
    (I := I) (M := F.M) (D' := D')
    F.S S' hbase hS' 0 p hcomplete
    (fun sigma _ _ => exists_terminal_rmNormSq_le F hF hC le_rfl)
    htau₁ h₁₂ hslabIcc

private theorem ancient_reducedVolume_antitone_of_terminal_slab_extension
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (D' : Analysis.TimeInterval.RealTimeInterval) (hzero : (0 : ℝ) ∈ D'.regular)
    (hslab : ∀ {tau₂ : ℝ}, 0 < tau₂ → Set.Ico ((0 : ℝ) - tau₂) 0 ⊆ D'.regular)
    (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := F.M))
    (hbase : S' = F.S) (hS' : IsSolutionOn (I := I) S' D') :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  intro tau₁ h₁ tau₂ h₂ h₁₂
  exact redVolume_anti_terminal_of_slab_extension F hF p D' hzero S' hbase hS'
    h₁ h₁₂ (hslab h₂)

private theorem ancient_reducedVolume_antitone_of_exists_terminal_slab_extension
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (hext : ∃ (D' : Analysis.TimeInterval.RealTimeInterval) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := F.M)),
      (0 : ℝ) ∈ D'.regular ∧
      (∀ {tau₂ : ℝ}, 0 < tau₂ → Set.Ico ((0 : ℝ) - tau₂) 0 ⊆ D'.regular) ∧
      S' = F.S ∧ IsSolutionOn (I := I) S' D') :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  obtain ⟨D', S', hzero, hslab, hbase, hS'⟩ := hext
  exact ancient_reducedVolume_antitone_of_terminal_slab_extension F hF p D' hzero hslab S' hbase hS'

theorem ancient_reducedVolume_antitone_of_metric_eq_const
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (g : SmoothRiemannianMetric I F.M) (hconst : F.S.metric = fun _ => g) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  let : TopologicalSpace.MetrizableSpace F.M :=
    Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  exact ancient_reducedVolume_antitone_of_baseTime_continuity F hF p
    (fun tau _ => tendsto_intrinsicReducedVolume_of_metric_eq_const F.S g hconst p tau)

omit [I.Boundaryless] in
private theorem contDiffAt_zero_of_terminal_extension
    (D' : Analysis.TimeInterval.RealTimeInterval) (hcover : Set.Iic (0 : ℝ) ⊆ D'.regular)
    (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := F.M))
    (hbase : S' = F.S) (hS' : IsSolutionOn (I := I) S' D')
    (x : F.M) (v w : TangentSpace I x) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (F.S.metric t).inner x v w) 0 := by
  have hzero : (0 : ℝ) ∈ D'.regular := hcover (by simp)
  have hcoeff := (hS'.smoothMetric.coeff x v w).contDiffAt
    (D'.regular_isOpen.mem_nhds hzero)
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, hbase] using hcoeff

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance terminalSemicontinuityTopology : TopologicalSpace F.M := F.topology
local instance terminalSemicontinuityCharted : ChartedSpace H F.M := F.charted
local instance terminalSemicontinuitySmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalSemicontinuityC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance terminalSemicontinuityT2 : T2Space F.M := F.t2
local instance terminalSemicontinuityTangentT2 : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle
local instance terminalSemicontinuitySigma : SigmaCompactSpace F.M := F.sigmaCompact

def TerminalReducedVolumeLowerSemicontinuous (p : F.M) : Prop :=
  ∀ tau ∈ Set.Ioi 0,
    intrinsicReducedVolume F.S 0 p tau ≤
      liminf (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ))

def TerminalReducedVolumeUpperSemicontinuous (p : F.M) : Prop :=
  ∀ tau ∈ Set.Ioi 0,
    limsup (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ)) ≤
      intrinsicReducedVolume F.S 0 p tau

theorem ancient_reducedVolume_antitone_of_terminal_semicontinuity
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (hlower : TerminalReducedVolumeLowerSemicontinuous F p)
    (hupper : TerminalReducedVolumeUpperSemicontinuous F p) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  apply antitoneOn_of_frequently_antitoneOn_of_tendsto
    (l := 𝓝[<] (0 : ℝ))
    (F := fun T : ℝ => intrinsicReducedVolume F.S T p)
    (f := intrinsicReducedVolume F.S 0 p)
    (s := Set.Ioi 0)
  · apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact ancient_reducedVolume_antitone_of_regular_base F hF p
      (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using hT)
  · intro tau htau
    exact tendsto_of_le_liminf_of_limsup_le (hlower tau htau) (hupper tau htau)

omit [I.Boundaryless] in
theorem terminalReducedVolume_lowerSemicontinuous_of_metric_eq_const
    (p : F.M)
    (g : SmoothRiemannianMetric I F.M) (hconst : F.S.metric = fun _ => g) :
    TerminalReducedVolumeLowerSemicontinuous F p := by
  let : TopologicalSpace.MetrizableSpace F.M :=
    Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  intro tau htau
  have htend := tendsto_intrinsicReducedVolume_of_metric_eq_const F.S g hconst p tau
  rw [htend.liminf_eq]

omit [I.Boundaryless] in
theorem terminalReducedVolume_upperSemicontinuous_of_metric_eq_const
    (p : F.M)
    (g : SmoothRiemannianMetric I F.M) (hconst : F.S.metric = fun _ => g) :
    TerminalReducedVolumeUpperSemicontinuous F p := by
  let : TopologicalSpace.MetrizableSpace F.M :=
    Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  intro tau htau
  have htend := tendsto_intrinsicReducedVolume_of_metric_eq_const F.S g hconst p tau
  rw [htend.limsup_eq]

omit [I.Boundaryless] in
private theorem not_exists_terminal_extension_of_not_contDiffAt_zero
    (x : F.M) (v w : TangentSpace I x)
    (hbad : ¬ ContDiffAt ℝ ∞ (fun t : ℝ => (F.S.metric t).inner x v w) 0) :
    ¬ ∃ (D' : Analysis.TimeInterval.RealTimeInterval) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := F.M)),
      Set.Iic (0 : ℝ) ⊆ D'.regular ∧ S' = F.S ∧ IsSolutionOn (I := I) S' D' := by
  rintro ⟨D', S', hcover, hbase, hS'⟩
  exact hbad (contDiffAt_zero_of_terminal_extension F D' hcover S' hbase hS' x v w)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
