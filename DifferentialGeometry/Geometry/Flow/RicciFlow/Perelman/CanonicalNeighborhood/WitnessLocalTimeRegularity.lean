module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ComparisonTimeJets
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.OpenRestrictionVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowTimeJets
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N]

private theorem local_time_tower_chart_contDiffOn_closed
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {D : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)) (hT : IsSolutionOn T D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hzero : ∀ t, ∀ x : U, ∀ v : Fin 2 → TangentSpace I x,
      A 0 t (x : M) v = (T.metric t).inner x (v 0) (v 1))
    (hA : ∀ q t, t ∈ Icc c b → ∀ x ∈ U,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) (Icc c b) t)
    (p : U) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I (p : M) (p : M) ∈ V ∧
      V ⊆ (extChartAt I (p : M)).target ∧
      ∀ q : ℕ, ∀ slots : Fin 2 → Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun z : ℝ × E => A q z.1 ((extChartAt I (p : M)).symm z.2)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j)
            ((extChartAt I (p : M)).symm z.2))) (Icc c b ×ˢ V) := by
  obtain ⟨V, hV, hpV, hVt, hjet⟩ :=
    solution_chartGram_timeJets_contDiffOn_closed T hT hac hcb hslab hreg p
  refine ⟨V, hV, hpV, hVt.trans (DifferentialGeometry.Geometry.Metric.Coordinates.extChartAt_opens_target_subset U p), ?_⟩
  intro q slots
  apply (hjet q (slots 0) (slots 1)).congr
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  let x : U := (extChartAt I p).symm z
  have hxchart : (x : M) ∈ (chartAt H (p : M)).source := by
    have hxlocal := (extChartAt I p).map_target (hVt hz)
    rw [extChartAt_source_eq_chartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hxlocal
    exact hxlocal
  have hxcoe : (x : M) = (extChartAt I (p : M)).symm z :=
    Geometry.Metric.extChartAt_subtype_symm_eq U p (hVt hz)
  let v : Fin 2 → TangentSpace I (x : M) :=
    fun j => chartBasisVecFiber (I := I) (p : M) (slots j) (x : M)
  have hbase (s : ℝ) (_hs : s ∈ Icc c b) :
      iteratedDerivWithin 0
        (fun r => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (T.metric r) p (slots 0) (slots 1) z)
        (Icc c b) s = A 0 s (x : M) v := by
    rw [iteratedDerivWithin_zero, hzero s x v]
    change (T.metric s).inner x
      (chartBasisVecFiber (I := I) p (slots 0) x)
      (chartBasisVecFiber (I := I) p (slots 1) x) = _
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartBasisVecFiber_open U p x hxchart,
      DifferentialGeometry.Geometry.Metric.Coordinates.chartBasisVecFiber_open U p x hxchart]
  have heq := DifferentialGeometry.Analysis.derivWithin_tower_eq_of_hasDerivWithinAt (uniqueDiffOn_Icc hcb)
    (fun k s => iteratedDerivWithin k
      (fun r => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (T.metric r) p (slots 0) (slots 1) z) (Icc c b) s)
    (fun k s => A k s (x : M) v)
    (fun _ _ _ => by rw [iteratedDerivWithin_succ])
    (fun k s hs => (tensor0SEvalCLM (I := I) (M := M) (x := (x : M)) v).hasFDerivAt.comp_hasDerivWithinAt
      s (hA k s hs x x.property)) hbase q t ht
  dsimp only [v] at heq
  rw [hxcoe] at heq
  exact heq.symm

theorem partial_pullback_time_tower_contDiffOn_closed
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (Phi : PartialDiffeomorph I I M N ∞)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hU : (U : Set M) ⊆ Phi.source)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hzero : ∀ t, ∀ x ∈ U, ∀ v : Fin 2 → TangentSpace I x,
      A 0 t x v = (S.metric t).inner (Phi x)
        (mfderiv I I Phi x (v 0)) (mfderiv I I Phi x (v 1)))
    (hA : ∀ q t, t ∈ Icc c b → ∀ x ∈ U,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) (Icc c b) t)
    (p : U) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I (p : M) (p : M) ∈ V ∧
      V ⊆ (extChartAt I (p : M)).target ∧
      ∀ q : ℕ, ∀ slots : Fin 2 → Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun z : ℝ × E => A q z.1 ((extChartAt I (p : M)).symm z.2)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j)
            ((extChartAt I (p : M)).symm z.2))) (Icc c b ×ˢ V) := by
  let W : TopologicalSpace.Opens N := ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I W.isOpen)
  let e : U ≃ₘ⟮I, I⟯ W := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU
  let T := solutionOnPullback (solutionOnRestrictOpen S W) e
  have hT : IsSolutionOn T _ := isSolutionOn_pullback _ (isSolutionOn_restrictOpen S hS W) e
  apply local_time_tower_chart_contDiffOn_closed U T hT hac hcb hslab hreg A ?_ hA p
  intro t x v
  rw [hzero t x x.property v]
  change _ = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((S.metric t).restrictOpen W) e).inner x (v 0) (v 1)
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
  exact (congrArg₂ (fun v' w' => (S.metric t).inner (Phi (x : M)) v' w')
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x (v 0))
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x (v 1))).symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
