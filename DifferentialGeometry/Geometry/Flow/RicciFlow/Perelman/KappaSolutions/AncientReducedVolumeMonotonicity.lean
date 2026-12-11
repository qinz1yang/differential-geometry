module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Integral
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Monotonicity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section RegularBase

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance ancientReducedVolumeTopology : TopologicalSpace F.M := F.topology
local instance ancientReducedVolumeCharted : ChartedSpace H F.M := F.charted
local instance ancientReducedVolumeSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientReducedVolumeC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance ancientReducedVolumeT2 : T2Space F.M := F.t2
local instance ancientReducedVolumeTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle
local instance ancientReducedVolumeSigma : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem exists_rmNormSq_le_of_isAncientKappaSolution
    {kappa C : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hC : PointedFlowScalarBounded (I := I) F C)
    {a b : ℝ} (hb : b ≤ 0) :
    ∃ K : ℝ, ∀ t ∈ Set.Icc a b, ∀ z : F.M,
      normSq0S (I := I) (F.S.metric t) z 4 (F.S.rm04 t z) ≤ K := by
  refine ⟨((Module.finrank ℝ E : ℝ) ^ 2 * C) ^ 2, ?_⟩
  intro t ht z
  have htc : t ∈ Neck.ancientTimeInterval.carrier := by
    rw [Neck.ancientTimeInterval_carrier]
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

theorem ancient_reducedVolume_antitone_of_regular_base
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {T : ℝ} (hT : T ∈ Neck.ancientTimeInterval.regular) :
    AntitoneOn (intrinsicReducedVolume F.S T p) (Set.Ioi 0) := by
  have hTneg : T < 0 := by simpa only [Neck.ancientTimeInterval_regular, Set.mem_Iio] using hT
  let _ : ConnectedSpace F.M := hF.connected
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric T) :=
    ⟨hF.complete T (by rw [Neck.ancientTimeInterval_carrier]; exact hTneg.le)⟩
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  intro (tau₁ : ℝ) (h₁ : tau₁ ∈ Set.Ioi 0) (tau₂ : ℝ) (h₂ : tau₂ ∈ Set.Ioi 0)
    (h₁₂ : tau₁ ≤ tau₂)
  have hslab : Set.Icc (T - tau₂) T ⊆ Neck.ancientTimeInterval.regular := by
    intro t ht
    simp only [Neck.ancientTimeInterval_regular, Set.mem_Iio]
    exact ht.2.trans_lt hTneg
  have h := DifferentialGeometry.RicciFlow.Perelman.redVolume_anti_of_rm
    (I := I) (M := F.M) (D := Neck.ancientTimeInterval)
    F.S F.isSolution T hcomplete p
    (fun sigma _ _ => exists_rmNormSq_le_of_isAncientKappaSolution F hF hC hTneg.le)
    h₁ h₁₂ hslab
  exact h

end RegularBase

section TerminalExtension

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

attribute [local instance]
  ancientReducedVolumeTopology
  ancientReducedVolumeCharted
  ancientReducedVolumeSmooth
  ancientReducedVolumeC1
  ancientReducedVolumeT2
  ancientReducedVolumeTangentT2
  ancientReducedVolumeSigma

theorem ancient_reducedVolume_antitone_of_terminal_extension
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (D' : Analysis.TimeInterval.RealTimeInterval) (hcover : Set.Iic 0 ⊆ D'.regular)
    (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := F.M))
    (hbase : S' = F.S) (hS' : IsSolutionOn (I := I) S' D') :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  let _ : ConnectedSpace F.M := hF.connected
  let : TopologicalSpace.MetrizableSpace F.M :=
    Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  have h0 : (0 : ℝ) ∈ Neck.ancientTimeInterval.carrier := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric 0) :=
    ⟨hF.complete 0 h0⟩
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  intro (tau₁ : ℝ) (h₁ : tau₁ ∈ Set.Ioi 0) (tau₂ : ℝ) (h₂ : tau₂ ∈ Set.Ioi 0)
    (h₁₂ : tau₁ ≤ tau₂)
  have hslab : Set.Icc (0 - tau₂) 0 ⊆ D'.regular := by
    intro t ht
    exact hcover ht.2
  have h := DifferentialGeometry.RicciFlow.Perelman.redVolume_anti_of_rm_Ico_of_base_eq
    (I := I) (M := F.M) (D' := D')
    F.S S' hbase hS' 0 p hcomplete
    (fun sigma _ _ => exists_rmNormSq_le_of_isAncientKappaSolution F hF hC le_rfl)
    h₁ h₁₂ hslab
  exact h

theorem ancient_reducedVolume_antitone_of_exists_terminal_extension
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (hext : ∃ (D' : Analysis.TimeInterval.RealTimeInterval) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := F.M)),
      Set.Iic 0 ⊆ D'.regular ∧ S' = F.S ∧ IsSolutionOn (I := I) S' D') :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  obtain ⟨D', S', hcover, hbase, hS'⟩ := hext
  exact ancient_reducedVolume_antitone_of_terminal_extension F hF p D' hcover S' hbase hS'


end TerminalExtension

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
