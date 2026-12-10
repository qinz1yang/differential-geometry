module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankNaturality
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ScalarPositivity
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.GlobalCurvatureProduct
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.TerminalRankOne
public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Topology.Morse.EuclideanModel
public import DifferentialGeometry.Geometry.Metric.Product.Completeness
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.UniformSpace.Pi

public section

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [SimplyConnectedSpace M]

theorem exists_surface_product_on_closed_interval_of_terminal_rank_one
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3) {a b : ℝ} (hab : a < b)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hR : ∀ t ∈ Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hcomplete : RiemannianMetricComplete (S.metric b))
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (x₀ : M) (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.metric b) x₀
      (metricAlgebraicCurvatureTensorAt (S.metric b) x₀)) = 1) :
    ∃ (N : Type uM) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N),
      ∃ _ : IsManifold (𝓡 2) ∞ N,
        ∃ _ : T2Space N,
          ∃ _ : SigmaCompactSpace N,
            ∃ (h : ℝ → SmoothRiemannianMetric (𝓡 2) N)
              (Phi : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), I⟯ M),
              ConnectedSpace N ∧ SimplyConnectedSpace N ∧
              (∀ t ∈ Icc a b, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi =
                (h t).prod (euclideanMetric (E := ℝ))) ∧
              (∀ t ∈ Icc a b, RiemannianMetricComplete (h t)) ∧
              ∀ t ∈ Ioc a b, ∀ y : N, 0 < metricScalarAt (h t) y := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hcomp (t : ℝ) (ht : t ∈ Icc a b) : RiemannianMetricComplete (S.metric t) := by
    obtain ⟨K,_,hK⟩ := hbound
    exact complete_of_curvature_bound S hS hcar hreg hK ht hb hcomplete
  have hr := curvatureOperatorImageAt_finrank_eq_one_of_terminal_rank_one S hS hdim
    hcar hreg hR (fun t ht => hcomp t ⟨ht.1.le,ht.2.le⟩) hbound x₀ hrank
  let e : E ≃L[ℝ] MorseModel 3 :=
    (Module.finBasisOfFinrankEq ℝ E hdim).equivFun.toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let Psi := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := S.pullback Psi.symm
  have hU : IsSolutionOn U D := hS.pullback S Psi.symm
  have hcompU (t : ℝ) (ht : t ∈ Icc a b) : RiemannianMetricComplete (U.metric t) :=
    Geometry.Metric.riemannianMetricComplete_pullbackMetricCross (hcomp t ht) Psi.symm
  have hRU (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      metricAlgebraicCurvatureTensorAt (U.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone := by
    exact (metricAlgebraicCurvatureTensorAt_pullbackMetricCross_mem_nonnegativeCone_iff
      (S.metric t) Psi.symm x).mpr (hR t ⟨ht.1.le,ht.2.le⟩ _)
  have hrU (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      Module.finrank ℝ (curvatureOperatorImageAt (U.metric t) x
        (metricAlgebraicCurvatureTensorAt (U.metric t) x)) = 1 := by
    have hdimJ : Module.finrank ℝ (MorseModel 3) = 3 := by simp [MorseModel]
    refine (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
      (U.metric t) x hdimJ).symm.trans ?_
    change DimensionThree.metricCurvatureOperatorRankAt
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Psi.symm) x hdimJ = 1
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      DimensionThree.metricCurvatureOperatorRankAt_localPull _ _ _ _ hdimJ hdim]
    exact (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
      (S.metric t) (Psi.symm x) hdim).trans (hr t ⟨ht.1,ht.2.le⟩ _)
  have hmid : (a+b)/2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
  obtain ⟨N,htop,hcs,_hman,ht2,hSigma,h,F,hconn,hsimply,hprod⟩ :=
    exists_global_product_on_Icc_of_curvatureOperatorImage_rank_eq_one U hU hcar hreg
      hmid (hcompU _ ⟨hmid.1.le,hmid.2.le⟩) hRU hrU
  let _ := morseModelEuclideanModelChartedSpace 2 N
  let _ := isManifold_morseModelEuclideanModel (n := 2) (M := N)
  let A := morseModelEuclideanModelDiffeomorph (n := 2) (M := N)
  let B := A.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let Phi := B.trans (F.trans Psi.symm)
  let k := fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h t) A
  have hk (t : ℝ) (ht : t ∈ Icc a b) :
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi = (k t).prod (euclideanMetric (E := ℝ)) := by
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans]
    change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (U.metric t) F) B = _
    have hp : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (U.metric t) F = (h t).prod (euclideanMetric (E := ℝ)) := hprod t ht
    rw [hp,DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr,DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
  refine ⟨N,htop,inferInstance,inferInstance,ht2,hSigma,k,Phi,hconn,hsimply,hk,?_,?_⟩
  · intro t ht
    have hh := Geometry.Metric.riemannianMetricComplete_pullbackMetricCross (hcomp t ht) Phi
    rw [hk t ht] at hh
    exact RiemannianMetricComplete.fst_of_prod hh (0 : ℝ)
  · intro t ht y
    have hh := metricScalarAt_localPull (S.metric t) Phi Phi.isLocalDiffeomorph (y,0)
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,hk t ⟨ht.1.le,ht.2⟩,
      metricScalarAt_productMetric,metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ))
        (by simp : Module.finrank ℝ ℝ ≤ 1),add_zero] at hh
    rw [hh]
    exact DimensionThree.metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
      hdim _ _ (hR t ⟨ht.1.le,ht.2⟩ _) (hr t ht _)

end DifferentialGeometry.RicciFlow
