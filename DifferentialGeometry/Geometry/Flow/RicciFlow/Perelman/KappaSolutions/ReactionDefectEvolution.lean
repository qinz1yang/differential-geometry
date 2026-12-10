module

public import Mathlib.Analysis.Matrix.Order
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.NullSectionalRankRigidity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalRankKernelFrontier
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.NullSectionalRicciReactionRank
public import DifferentialGeometry.Analysis.ODE.HamiltonIvey
public import DifferentialGeometry.Analysis.Calculus.ExpBounds
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Topology.Covering
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance terminalDefectTopology : TopologicalSpace F.M := F.topology
local instance terminalDefectCharted : ChartedSpace H F.M := F.charted
local instance terminalDefectSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalDefectC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalDefectC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalDefectT2 : T2Space F.M := F.t2
local instance terminalDefectSigma : SigmaCompactSpace F.M := F.sigmaCompact

private def TerminalReactionDefectVanishing (F : PointedFlowData.{u, uE, uH} (I := I) D) : Prop :=
  ∀ x : F.M, ricciReactionDefectAt (I := I) (F.S.metric 0) x = 0

private theorem terminalReactionDefectVanishing_iff :
    TerminalReactionDefectVanishing (I := I) F ↔
      ∀ x : F.M, ricciReactionDefectAt (I := I) (F.S.metric 0) x = 0 :=
  Iff.rfl

omit [I.Boundaryless] in
private theorem terminalCurvatureImageAt_eq_metricRm04_form (x : F.M) :
    terminalCurvatureImageAt (I := I) F x =
      curvatureOperatorImageAt (I := I) (F.S.metric 0) x
        ⟨metricRm04 (I := I) (F.S.metric 0) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.metric 0) x⟩ :=
  congrArg (fun A : algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x =>
      curvatureOperatorImageAt (I := I) (F.S.metric 0) x A)
    (Subtype.ext (metricRm04_apply (I := I) (M := F.M) (F.S.metric 0) x))

omit [I.Boundaryless] in
private theorem terminalCurvatureRankAt_eq_finrank_metricRm04_form (x : F.M) :
    terminalCurvatureRankAt (I := I) F x =
      Module.finrank ℝ (curvatureOperatorImageAt (I := I) (F.S.metric 0) x
        ⟨metricRm04 (I := I) (F.S.metric 0) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.metric 0) x⟩) := by
  refine congrArg
    (fun s : Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) => Module.finrank ℝ s) ?_
  exact terminalCurvatureImageAt_eq_metricRm04_form (I := I) F x

omit [I.Boundaryless] in
private theorem terminalCurvatureRankAt_of_finrank_metricRm04_form (x : F.M)
    (h : Module.finrank ℝ (curvatureOperatorImageAt (I := I) (F.S.metric 0) x
        ⟨metricRm04 (I := I) (F.S.metric 0) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.metric 0) x⟩) = 0 ∨
      Module.finrank ℝ (curvatureOperatorImageAt (I := I) (F.S.metric 0) x
        ⟨metricRm04 (I := I) (F.S.metric 0) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.metric 0) x⟩) = 1) :
    terminalCurvatureRankAt (I := I) F x = 0 ∨ terminalCurvatureRankAt (I := I) F x = 1 := by
  rw [terminalCurvatureRankAt_eq_finrank_metricRm04_form (I := I) F x]
  exact h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

section SliceKernel

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance reactionDefectVanishingTopology : TopologicalSpace F.M := F.topology
local instance reactionDefectVanishingCharted : ChartedSpace H F.M := F.charted
local instance reactionDefectVanishingSmooth : IsManifold I ∞ F.M := F.smooth
local instance reactionDefectVanishingC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectVanishingC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectVanishingT2 : T2Space F.M := F.t2
local instance reactionDefectVanishingSigma : SigmaCompactSpace F.M := F.sigmaCompact

private noncomputable abbrev terminalSliceCurvatureKernelAt (t : ℝ) (x : F.M) :
    Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  curvatureOperatorKernelAt (I := I) (F.S.metric t) x
    ⟨metricRm04At (I := I) (F.S.metric t) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (F.S.metric t) x⟩

omit [I.Boundaryless] in
private theorem terminalSliceCurvatureKernelAt_zero (x : F.M) :
    terminalSliceCurvatureKernelAt (I := I) F 0 x = terminalCurvatureKernelAt (I := I) F x :=
  rfl

omit [I.Boundaryless] in
private theorem not_exists_pastWindow_containing_zero_of_kLim {kappa : ℝ}
    (hK : KLim (I := I) kappa F) :
    ¬ ∃ a b : ℝ, b ≤ 0 ∧ Set.Ioo a b ⊆ D.regular ∧ (0 : ℝ) ∈ Set.Ioo a b := by
  rintro ⟨a, b, _hb, hreg, h0⟩
  have hmem : (0 : ℝ) ∈ Set.Iio (0 : ℝ) := by
    simpa only [hK.regular_eq] using hreg h0
  exact lt_irrefl 0 (Set.mem_Iio.mp hmem)

private theorem terminalSliceCurvatureKernelAt_parallel_of_sliceConstantRank_of_past
    {kappa : ℝ} (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    {a b t : ℝ} (hb : b ≤ 0) (hreg : Set.Ioo a b ⊆ D.regular) (ht : t ∈ Set.Ioo a b)
    (q : ℕ)
    (hrank : ∀ r ∈ Set.Ioo a b, ∀ x : F.M, terminalSliceCurvatureRankAt (I := I) F r x = q) :
    IsParallelContinuousAlternatingSubmoduleFamily (F.S.metric t)
      (fun x => terminalSliceCurvatureKernelAt (I := I) F t x) := by
  have hR : ∀ r ∈ Set.Ioo a b, ∀ x : F.M,
      (⟨metricRm04At (I := I) (F.S.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.metric r) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x) ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro r hr x
    have hrc : r ∈ D.carrier := by
      simpa only [hK.carrier_eq, Set.mem_Iic] using le_trans (le_of_lt hr.2) hb
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hK.nonnegativeCurvatureOperator r hrc x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using h
  have hR' : ∀ r ∈ Set.Ioo a b, ∀ x : F.M,
      (⟨metricRm04At (I := I) (F.S.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.metric r) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x) ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro r hr x
    exact hR r hr x
  exact DifferentialGeometry.RicciFlow.curvatureOperatorKernelAt_parallel_of_constant_rank
    (I := I) (M := F.M) F.S F.isSolution hdim (t := t) ht hreg hR' q
    (fun r hr x => hrank r hr x)

private theorem terminalCurvatureKernelAt_parallel_of_sliceConstantRank_of_mem
    (hdim : Module.finrank ℝ E = 3)
    {a b : ℝ} (hreg : Set.Ioo a b ⊆ D.regular) (h0 : (0 : ℝ) ∈ Set.Ioo a b) (q : ℕ)
    (hR : ∀ r ∈ Set.Ioo a b, ∀ x : F.M,
      (⟨metricRm04At (I := I) (F.S.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.metric r) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x) ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M))
    (hrank : ∀ r ∈ Set.Ioo a b, ∀ x : F.M,
      terminalSliceCurvatureRankAt (I := I) F r x = q) :
    IsParallelContinuousAlternatingSubmoduleFamily (F.S.metric 0)
      (fun x => terminalCurvatureKernelAt (I := I) F x) := by
  have h : IsParallelContinuousAlternatingSubmoduleFamily (F.S.metric 0)
      (fun x => terminalSliceCurvatureKernelAt (I := I) F 0 x) :=
    DifferentialGeometry.RicciFlow.curvatureOperatorKernelAt_parallel_of_constant_rank
      (I := I) (M := F.M) F.S F.isSolution hdim (t := 0) h0 hreg hR q
      (fun r hr x => hrank r hr x)
  simpa only [terminalSliceCurvatureKernelAt_zero, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using h

end SliceKernel

section DefectCompression

universe u₂ uE₂ uH₂

variable {E : Type uE₂} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u₂, uE₂, uH₂} (I := I) D)

local instance reactionDefectCompressionTopology : TopologicalSpace F.M := F.topology
local instance reactionDefectCompressionCharted : ChartedSpace H F.M := F.charted
local instance reactionDefectCompressionSmooth : IsManifold I ∞ F.M := F.smooth
local instance reactionDefectCompressionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectCompressionC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectCompressionT2 : T2Space F.M := F.t2
local instance reactionDefectCompressionSigma : SigmaCompactSpace F.M := F.sigmaCompact

local instance reactionDefectCompressionInhabited : Inhabited F.M := ⟨F.basepoint⟩

local instance reactionDefectCompressionLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M

local instance reactionDefectCompressionSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

private def NullPlaneReactionDefectVanishing (F : PointedFlowData.{u₂, uE₂, uH₂} (I := I) D) : Prop :=
  ∀ x : F.M, ∀ a b : TangentSpace I x,
    0 < (F.S.metric 0).inner x a a * (F.S.metric 0).inner x b b -
        ((F.S.metric 0).inner x a b) ^ 2 →
      metricRm04StandardAt (I := I) (M := F.M) (F.S.metric 0) x a b b a = 0 →
        ricciReactionDefectAt (I := I) (F.S.metric 0) x = 0

private theorem nullPlaneReactionDefectVanishing_of_terminalReactionDefectVanishing
    (h : TerminalReactionDefectVanishing (I := I) F) :
    NullPlaneReactionDefectVanishing (I := I) F :=
  fun x _ _ _ _ => h x

private theorem terminalCurvatureRankAt_ne_two_of_null_plane_of_ricciReactionDefectAt_eq_zero
    (hdim : Module.finrank ℝ E = 3)
    {x : F.M} {a b : TangentSpace I x}
    (hcone : metricAlgebraicCurvatureTensorAt (I := I) (M := F.M) (F.S.metric 0) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M))
    (hdefect : ricciReactionDefectAt (I := I) (F.S.metric 0) x = 0)
    (hgram : 0 < (F.S.metric 0).inner x a a * (F.S.metric 0).inner x b b -
        ((F.S.metric 0).inner x a b) ^ 2)
    (hsec : metricRm04StandardAt (I := I) (M := F.M) (F.S.metric 0) x a b b a = 0) :
    terminalCurvatureRankAt (I := I) F x ≠ 2 := by
  have hdimx : Module.finrank ℝ (TangentSpace I x) = 3 :=
    (show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl).trans hdim
  have hsub : (⟨metricRm04At (I := I) (F.S.metric 0) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (F.S.metric 0) x⟩ :
      algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x) =
      ⟨metricRm04 (I := I) (F.S.metric 0) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.metric 0) x⟩ :=
    Subtype.ext (metricRm04_apply (I := I) (M := F.M) (F.S.metric 0) x).symm
  have hne :=
    finrank_curvatureOperatorImageAt_ne_two_of_null_sectional_of_ricciReactionDefect_eq_zero
      (I := I) (M := F.M) (F.S.metric 0) x hdimx hcone hdefect hgram hsec
  intro htwo
  refine hne ?_
  rw [← hsub]
  exact htwo

private theorem terminalCurvatureRankAt_ne_two_of_nullPlaneReactionDefectVanishing
    (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ x : F.M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := F.M) (F.S.metric 0) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M))
    (hvan : NullPlaneReactionDefectVanishing (I := I) F)
    {x : F.M} {a b : TangentSpace I x}
    (hgram : 0 < (F.S.metric 0).inner x a a * (F.S.metric 0).inner x b b -
        ((F.S.metric 0).inner x a b) ^ 2)
    (hsec : metricRm04StandardAt (I := I) (M := F.M) (F.S.metric 0) x a b b a = 0) :
    terminalCurvatureRankAt (I := I) F x ≠ 2 :=
  terminalCurvatureRankAt_ne_two_of_null_plane_of_ricciReactionDefectAt_eq_zero
    (I := I) F hdim (hcone x) (hvan x a b hgram hsec) hgram hsec

private theorem terminalCurvatureRankAt_eq_zero_or_one_of_null_plane_of_ricciReactionDefectAt_eq_zero
    (hdim : Module.finrank ℝ E = 3)
    {x : F.M} {a b : TangentSpace I x}
    (hcone : metricAlgebraicCurvatureTensorAt (I := I) (M := F.M) (F.S.metric 0) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M))
    (hdefect : ricciReactionDefectAt (I := I) (F.S.metric 0) x = 0)
    (hgram : 0 < (F.S.metric 0).inner x a a * (F.S.metric 0).inner x b b -
        ((F.S.metric 0).inner x a b) ^ 2)
    (hsec : metricRm04StandardAt (I := I) (M := F.M) (F.S.metric 0) x a b b a = 0) :
    terminalCurvatureRankAt (I := I) F x = 0 ∨ terminalCurvatureRankAt (I := I) F x = 1 := by
  have hdimx : Module.finrank ℝ (TangentSpace I x) = 3 :=
    (show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl).trans hdim
  have h := metricCurvatureOperatorRankAt_eq_zero_or_one_of_null_sectional
    (I := I) (M := F.M) (F.S.metric 0) x hdimx hcone hdefect hgram hsec
  rw [metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
    (I := I) (M := F.M) (F.S.metric 0) x hdimx] at h
  simpa only [terminalCurvatureRankAt, terminalCurvatureImageAt] using h

private theorem terminalNullPlaneSplitting_of_constantRank_of_nullPlaneReactionDefectVanishing
    {kappa : ℝ} (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hG3 : ∃ q : ℕ, ∀ x : F.M, terminalCurvatureRankAt (I := I) F x = q)
    (hvan : NullPlaneReactionDefectVanishing (I := I) F)
    (hsplit : ∀ q : ℕ, (∀ x : F.M, terminalCurvatureRankAt (I := I) F x = q) → q = 1 →
      Nonempty (TerminalSurfaceProduct (I := I) (F.S.metric 0))) :
    TerminalNullPlaneSplitting (I := I) F := by
  intro x a b hgram hnull
  obtain ⟨q, hq⟩ := hG3
  have hcone := terminalCurvatureTensorAt_mem_nonnegativeCone (I := I) F hK
  rcases terminalCurvatureRankAt_eq_zero_or_one_of_null_plane_of_ricciReactionDefectAt_eq_zero
      (I := I) F hdim (hcone x) (hvan x a b hgram hnull) hgram hnull with h0 | h1
  · refine Or.inl fun y => ?_
    have hqx : q = 0 := (hq x).symm.trans h0
    exact rmNormSq_eq_zero_of_terminalCurvatureRankAt_eq_zero
      (I := I) F hdim y ((hq y).trans hqx)
  · exact Or.inr (hsplit q hq ((hq x).symm.trans h1))

private theorem klim_terminal_curvature_trichotomy_of_constantRank_of_nullPlaneReactionDefectVanishing
    {kappa : ℝ} (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hG3 : ∃ q : ℕ, ∀ x : F.M, terminalCurvatureRankAt (I := I) F x = q)
    (hvan : NullPlaneReactionDefectVanishing (I := I) F)
    (hsplit : ∀ q : ℕ, (∀ x : F.M, terminalCurvatureRankAt (I := I) F x = q) → q = 1 →
      Nonempty (TerminalSurfaceProduct (I := I) (F.S.metric 0))) :
    DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) (F.S.metric 0) ∨
      (∀ x : F.M, F.rmNormSq (I := I) 0 x = 0) ∨
      Nonempty (TerminalSurfaceProduct (I := I) (F.S.metric 0)) :=
  klim_terminal_curvature_trichotomy_of_nullPlaneSplitting F
    (terminalNullPlaneSplitting_of_constantRank_of_nullPlaneReactionDefectVanishing
      (I := I) F hK hdim hG3 hvan hsplit) hK hdim

end DefectCompression

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

section
noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private noncomputable def curvatureReactionDefectDirectional3
    (lambda mu nu dlambda dmu dnu : Real) : Real :=
  ((2 * lambda * mu ^ 2 - 2 * lambda * mu * nu + 2 * lambda * nu ^ 2 -
      mu ^ 2 * nu - mu * nu ^ 2) / 4) * dlambda +
    ((2 * mu * lambda ^ 2 - 2 * lambda * mu * nu - lambda ^ 2 * nu -
      lambda * nu ^ 2 + 2 * mu * nu ^ 2) / 4) * dmu +
      ((2 * nu * lambda ^ 2 + 2 * nu * mu ^ 2 - lambda ^ 2 * mu -
        lambda * mu ^ 2 - 2 * lambda * mu * nu) / 4) * dnu

private noncomputable def curvatureReactionDefectRate3 (lambda mu nu : Real) : Real :=
  curvatureReactionDefectDirectional3 lambda mu nu
    (lambda + lambda ^ 2 + mu * nu) (mu + mu ^ 2 + lambda * nu)
    (nu + nu ^ 2 + lambda * mu)

private theorem curvatureReactionDefectDirectional3_eq_directional_derivative
    (lambda mu nu dlambda dmu dnu : Real) :
    curvatureReactionDefectDirectional3 lambda mu nu dlambda dmu dnu =
      dlambda * ((2 * lambda * mu ^ 2 - 2 * lambda * mu * nu + 2 * lambda * nu ^ 2 -
          mu ^ 2 * nu - mu * nu ^ 2) / 4) +
        dmu * ((2 * mu * lambda ^ 2 - 2 * lambda * mu * nu - lambda ^ 2 * nu -
          lambda * nu ^ 2 + 2 * mu * nu ^ 2) / 4) +
          dnu * ((2 * nu * lambda ^ 2 + 2 * nu * mu ^ 2 - lambda ^ 2 * mu -
            lambda * mu ^ 2 - 2 * lambda * mu * nu) / 4) := by
  unfold curvatureReactionDefectDirectional3
  ring

private theorem curvatureReactionDefectRate3_add_four_mul (lambda mu nu : Real) :
    curvatureReactionDefectRate3 lambda mu nu =
      4 * Curvature.curvatureReactionSumSquares3 lambda mu nu +
        (lambda * mu + lambda * nu + mu * nu) *
          (mu * (lambda - nu) ^ 2 + nu * (mu - lambda) ^ 2 +
            lambda * (nu - mu) ^ 2) / 4 := by
  unfold curvatureReactionDefectRate3 curvatureReactionDefectDirectional3
    Curvature.curvatureReactionSumSquares3
  ring

private theorem four_mul_curvatureReactionSumSquares3_le_curvatureReactionDefectRate3
    {lambda mu nu : Real} (hl : 0 ≤ lambda) (hm : 0 ≤ mu) (hn : 0 ≤ nu) :
    4 * Curvature.curvatureReactionSumSquares3 lambda mu nu ≤
      curvatureReactionDefectRate3 lambda mu nu := by
  rw [curvatureReactionDefectRate3_add_four_mul]
  have h1 : 0 ≤ lambda * mu + lambda * nu + mu * nu := by nlinarith
  have h2 : 0 ≤ mu * (lambda - nu) ^ 2 + nu * (mu - lambda) ^ 2 +
      lambda * (nu - mu) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg hm (sq_nonneg _)) (mul_nonneg hn (sq_nonneg _)))
      (mul_nonneg hl (sq_nonneg _))
  have h3 : 0 ≤ (lambda * mu + lambda * nu + mu * nu) *
      (mu * (lambda - nu) ^ 2 + nu * (mu - lambda) ^ 2 +
        lambda * (nu - mu) ^ 2) / 4 :=
    div_nonneg (mul_nonneg h1 h2) (by norm_num)
  linarith

private theorem curvatureReactionDefectRate3_pos_of_sumSquares3_pos
    {lambda mu nu : Real} (hl : 0 ≤ lambda) (hm : 0 ≤ mu) (hn : 0 ≤ nu)
    (hpos : 0 < Curvature.curvatureReactionSumSquares3 lambda mu nu) :
    0 < curvatureReactionDefectRate3 lambda mu nu :=
  lt_of_lt_of_le (by linarith)
    (four_mul_curvatureReactionSumSquares3_le_curvatureReactionDefectRate3 hl hm hn)

private theorem curvatureReactionDefectRate3_eq_zero_of_sumSquares3_eq_zero
    {lambda mu nu : Real} (h : Curvature.curvatureReactionSumSquares3 lambda mu nu = 0) :
    curvatureReactionDefectRate3 lambda mu nu = 0 := by
  have hcases :=
    (Curvature.curvatureReactionSumSquares3_eq_zero_iff_of_const_or_two_zero lambda mu nu).mp h
  rw [curvatureReactionDefectRate3_add_four_mul, h, mul_zero, zero_add]
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    ring
  · rw [h1, h2]
    ring
  · rw [h1, h2]
    ring
  · rw [h1, h2]
    ring

private theorem curvatureReactionDefectRate3_one_one_zero :
    curvatureReactionDefectRate3 1 1 0 = 3 / 2 := by
  rw [curvatureReactionDefectRate3_add_four_mul]
  norm_num [Curvature.curvatureReactionSumSquares3]

private theorem curvatureReactionDefectRate3_one_zero_zero :
    curvatureReactionDefectRate3 1 0 0 = 0 :=
  curvatureReactionDefectRate3_eq_zero_of_sumSquares3_eq_zero
    (Curvature.curvatureReactionSumSquares3_one_zero_zero)

private theorem not_curvatureReactionDefectRate3_one_one_zero_add_mul_le_zero {c : Real}
    (hc : 0 ≤ c) :
    ¬ (curvatureReactionDefectRate3 1 1 0 +
      c * Curvature.curvatureReactionSumSquares3 1 1 0 ≤ 0) := by
  rw [curvatureReactionDefectRate3_one_one_zero, Curvature.curvatureReactionSumSquares3_one_one_zero]
  intro h
  nlinarith

private theorem hasDerivWithinAt_curvatureReactionSumSquares3_comp
    {lambda mu nu : Real → Real} {J : Set Real} {t dlambda dmu dnu : Real}
    (hl : HasDerivWithinAt lambda dlambda J t) (hm : HasDerivWithinAt mu dmu J t)
    (hn : HasDerivWithinAt nu dnu J t) :
    HasDerivWithinAt (fun s => Curvature.curvatureReactionSumSquares3 (lambda s) (mu s) (nu s))
      (curvatureReactionDefectDirectional3 (lambda t) (mu t) (nu t)
        dlambda dmu dnu) J t := by
  have hl1 : HasDerivWithinAt (fun s => lambda s) dlambda J t := hl
  have hm1 : HasDerivWithinAt (fun s => mu s) dmu J t := hm
  have hn1 : HasDerivWithinAt (fun s => nu s) dnu J t := hn
  have hmn : HasDerivWithinAt (fun s => mu s - nu s) (dmu - dnu) J t := hm1.sub hn1
  have hln : HasDerivWithinAt (fun s => lambda s - nu s) (dlambda - dnu) J t := hl1.sub hn1
  have hlm : HasDerivWithinAt (fun s => lambda s - mu s) (dlambda - dmu) J t := hl1.sub hm1
  have h1 := (hl1.pow 2).mul (hmn.pow 2)
  have h2 := (hm1.pow 2).mul (hln.pow 2)
  have h3 := (hn1.pow 2).mul (hlm.pow 2)
  have h4 := ((h1.add h2).add h3).div_const 8
  have hnorm : HasDerivWithinAt
      (fun x => (lambda x ^ 2 * (mu x - nu x) ^ 2 +
          mu x ^ 2 * (lambda x - nu x) ^ 2 +
            nu x ^ 2 * (lambda x - mu x) ^ 2) / 8)
      ((2 * lambda t * dlambda * (mu t - nu t) ^ 2 +
          lambda t ^ 2 * (2 * (mu t - nu t) * (dmu - dnu)) +
            (2 * mu t * dmu * (lambda t - nu t) ^ 2 +
              mu t ^ 2 * (2 * (lambda t - nu t) * (dlambda - dnu))) +
              (2 * nu t * dnu * (lambda t - mu t) ^ 2 +
                nu t ^ 2 * (2 * (lambda t - mu t) * (dlambda - dmu)))) / 8) J t := by
    simpa only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
      Nat.reduceSub, Nat.cast_ofNat, pow_one] using h4
  have hfun : (fun s => Curvature.curvatureReactionSumSquares3 (lambda s) (mu s) (nu s)) =
      (fun x => (lambda x ^ 2 * (mu x - nu x) ^ 2 +
          mu x ^ 2 * (lambda x - nu x) ^ 2 +
            nu x ^ 2 * (lambda x - mu x) ^ 2) / 8) := by
    funext s
    unfold Curvature.curvatureReactionSumSquares3
    ring
  have hderiv :
      (2 * lambda t * dlambda * (mu t - nu t) ^ 2 +
          lambda t ^ 2 * (2 * (mu t - nu t) * (dmu - dnu)) +
            (2 * mu t * dmu * (lambda t - nu t) ^ 2 +
              mu t ^ 2 * (2 * (lambda t - nu t) * (dlambda - dnu))) +
              (2 * nu t * dnu * (lambda t - mu t) ^ 2 +
                nu t ^ 2 * (2 * (lambda t - mu t) * (dlambda - dmu)))) / 8 =
      curvatureReactionDefectDirectional3 (lambda t) (mu t) (nu t) dlambda dmu dnu := by
    unfold curvatureReactionDefectDirectional3
    ring
  rw [hfun]
  simpa [hderiv] using hnorm

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Analysis.ODE
open scoped _root_.Matrix.Norms.Elementwise

private theorem hasDerivWithinAt_curvatureReactionSumSquares3_of_normalized_curvature_reaction_ode
    {A : Real → Matrix (Fin 3) (Fin 3) Real} {J : Set Real} {t : Real}
    (hA : IsIntegralCurveOn A (fun _ C => C + Curvature.DimensionThree.curvatureOperatorReaction3 C) J)
    (ht : t ∈ J)
    (hdiag : A t = Matrix.diagonal ![A t 0 0, A t 1 1, A t 2 2]) :
    HasDerivWithinAt
      (fun s => DifferentialGeometry.Geometry.Curvature.curvatureReactionSumSquares3
        (A s 0 0) (A s 1 1) (A s 2 2))
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.curvatureReactionDefectRate3
        (A t 0 0) (A t 1 1) (A t 2 2)) J t := by
  have h := hasDerivWithinAt_diagonal_of_normalized_curvature_reaction_ode hA ht hdiag
  have h0 : HasDerivWithinAt (fun s => A s 0 0)
      (A t 0 0 + A t 0 0 ^ 2 + A t 1 1 * A t 2 2) J t := by
    simpa using h 0
  have h1 : HasDerivWithinAt (fun s => A s 1 1)
      (A t 1 1 + A t 1 1 ^ 2 + A t 0 0 * A t 2 2) J t := by
    simpa using h 1
  have h2 : HasDerivWithinAt (fun s => A s 2 2)
      (A t 2 2 + A t 2 2 ^ 2 + A t 0 0 * A t 1 1) J t := by
    simpa using h 2
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.hasDerivWithinAt_curvatureReactionSumSquares3_comp
    h0 h1 h2

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Operator
open _root_.Bundle

section ReactionDefectEvolution

universe u₁ uE₁ uH₁

variable {E : Type uE₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type uH₁} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u₁, uE₁, uH₁} (I := I) D)

local instance reactionDefectEvolutionTopology : TopologicalSpace F.M := F.topology
local instance reactionDefectEvolutionCharted : ChartedSpace H F.M := F.charted
local instance reactionDefectEvolutionSmooth : IsManifold I ∞ F.M := F.smooth
local instance reactionDefectEvolutionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectEvolutionC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectEvolutionT2 : T2Space F.M := F.t2
local instance reactionDefectEvolutionSigma : SigmaCompactSpace F.M := F.sigmaCompact

private noncomputable def reactionDefectAtTime (t : ℝ) (x : F.M) : ℝ :=
  ricciReactionDefectAt (I := I) (F.S.metric t) x

private def FarPastReactionDefectComparison (c B : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → b ≤ 0 → a ∈ D.regular → ∀ x : F.M,
    reactionDefectAtTime F b x ≤ Real.exp (c * (a - b)) * B

private noncomputable def ReactionDefectParabolicDecay (T c B : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : F.M,
    -c * (Real.exp (-c * t) * B - reactionDefectAtTime F t x) ≤
      parabolicOperatorWithDrift (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) F.S) T
        (fun _ y => (0 : TangentSpace I y))
        (fun s y => Real.exp (-c * s) * B - reactionDefectAtTime F s y) t x

private theorem reactionDefectAtTime_le_exp_mul_of_parabolicDecay [CompactSpace F.M]
    {T c B : ℝ} (hc : 0 ≤ c) (hdecay : ReactionDefectParabolicDecay F T c B)
    (hcont : ContinuousOn (fun p : ℝ × F.M =>
      Real.exp (-c * p.1) * B - reactionDefectAtTime F p.1 p.2)
        (spacetimeSlab (M := F.M) T))
    (htime : ∀ t ∈ Set.Icc 0 T, ∀ x : F.M,
      DifferentiableWithinAt ℝ
        (fun s : ℝ => Real.exp (-c * s) * B - reactionDefectAtTime F s x)
        (Set.Icc 0 T) t)
    (hmdiff : ∀ t ∈ Set.Icc 0 T, ∀ x : F.M,
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun y : F.M => Real.exp (-c * t) * B - reactionDefectAtTime F t y) x)
    (hgrad : ∀ t ∈ Set.Icc 0 T, ∀ x : F.M,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y : F.M => TotalSpace.mk' E y
          (gradientFun (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) F.S).metric t)
            (fun z : F.M => Real.exp (-c * t) * B - reactionDefectAtTime F t z) y)) x)
    (hinit : ∀ x : F.M, 0 ≤ B - reactionDefectAtTime F 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : F.M,
      reactionDefectAtTime F t x ≤ Real.exp (-c * t) * B := by
  have h := scalar_weak_maximum_principle_supersolution_lower_bound (I := I) (M := F.M)
    (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) F.S) T (fun _ y => (0 : TangentSpace I y))
    (fun s y => Real.exp (-c * s) * B - reactionDefectAtTime F s y) 0
    (by simpa using hcont) (by simpa using htime) (by simpa using hmdiff)
    (by simpa using hgrad) (by simpa using hinit) ?_
  · intro t ht x
    have hv := h t ht x
    have hsub : 0 ≤ Real.exp (-c * t) * B - reactionDefectAtTime F t x := by simpa using hv
    linarith
  · intro t ht x hneg
    rcases eq_or_lt_of_le ht.1 with ht0 | htpos
    · rw [← ht0] at hneg
      simp only [mul_zero, Real.exp_zero, one_mul] at hneg
      exact absurd (hinit x) (not_le_of_gt hneg)
    · have hd := hdecay t ht htpos x
      have hnn : 0 ≤ -c * (Real.exp (-c * t) * B - reactionDefectAtTime F t x) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) hneg.le
      simpa only [sub_zero] using le_trans hnn hd

private theorem reactionDefectAtTime_terminal_eq_zero_of_farPastComparison
    {c B : ℝ} (hc : 0 < c)
    (hreg : ∀ a : ℝ, a < 0 → a ∈ D.regular)
    (hcmp : FarPastReactionDefectComparison F c B)
    (hnonneg : ∀ x : F.M, 0 ≤ reactionDefectAtTime F 0 x) :
    ∀ x : F.M, reactionDefectAtTime F 0 x = 0 := by
  intro x
  refine le_antisymm ?_ (hnonneg x)
  refine DifferentialGeometry.Analysis.Calculus.le_zero_of_forall_exp_mul_le (B := B) hc fun a ha => ?_
  have h := hcmp (a := a) (b := 0) (le_of_lt ha) le_rfl (hreg a ha) x
  simpa using h

private theorem terminalReactionDefectVanishing_of_kLim_farPastComparison
    {kappa c B : ℝ} (hK : KLim (I := I) kappa F) (hc : 0 < c)
    (hcmp : FarPastReactionDefectComparison F c B)
    (hnonneg : ∀ x : F.M, 0 ≤ reactionDefectAtTime F 0 x) :
    TerminalReactionDefectVanishing (I := I) F := by
  intro x
  have h := reactionDefectAtTime_terminal_eq_zero_of_farPastComparison (I := I) F hc
    (fun a ha => by rw [hK.regular_eq]; exact ha) hcmp hnonneg x
  simpa only [TerminalReactionDefectVanishing, reactionDefectAtTime] using h

end ReactionDefectEvolution

section ReactionDefectTerminal

universe u₂ uE₂ uH₂

variable {E : Type uE₂} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type uH₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u₂, uE₂, uH₂} (I := I) D)

local instance reactionDefectTerminalTopology : TopologicalSpace F.M := F.topology
local instance reactionDefectTerminalCharted : ChartedSpace H F.M := F.charted
local instance reactionDefectTerminalSmooth : IsManifold I ∞ F.M := F.smooth
local instance reactionDefectTerminalC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectTerminalC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance reactionDefectTerminalT2 : T2Space F.M := F.t2
local instance reactionDefectTerminalSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem nullPlaneReactionDefectVanishing_of_kLim_farPastComparison
    {kappa c B : ℝ} (hK : KLim (I := I) kappa F) (hc : 0 < c)
    (hcmp : FarPastReactionDefectComparison (I := I) F c B)
    (hnonneg : ∀ x : F.M, 0 ≤ reactionDefectAtTime (I := I) F 0 x) :
    NullPlaneReactionDefectVanishing (I := I) F :=
  nullPlaneReactionDefectVanishing_of_terminalReactionDefectVanishing (I := I) F
    (terminalReactionDefectVanishing_of_kLim_farPastComparison (I := I) F hK hc hcmp hnonneg)

end ReactionDefectTerminal

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end
