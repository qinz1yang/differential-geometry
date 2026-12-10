module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
public import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
public import DifferentialGeometry.Geometry.Metric.MatrixHarnack
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Smoothness
public import DifferentialGeometry.Topology.FiberBundle.QuadraticLevel
public import DifferentialGeometry.Analysis.Calculus.Multilinear.AffineSlots
public import Mathlib.Algebra.Module.Torsion.Prod
public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Curvature.HamiltonPIdentities
public import DifferentialGeometry.Geometry.TensorField.Derivative
public import DifferentialGeometry.Geometry.Operator.Gradient.FamilyContinuity
public import DifferentialGeometry.Geometry.TensorField.Smoothness
public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureBlock
public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import all DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.BlockInterface

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Coordinates.Frame
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem chartInvGramMatrix_family_comp_continuous
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {K : Set Real} (hK : K ⊆ D.regular) (alpha : M)
    {P : Type*} [TopologicalSpace P]
    (pull : P → {t : Real // t ∈ K} × M) (hpull : Continuous pull)
    (hgood : ∀ q, (pull q).2 ∈ chartLeviCivitaGoodSet (I := I) alpha)
    (i j : Fin (Module.finrank Real E)) :
    Continuous
      (fun q : P =>
        chartInvGramMatrix (I := I) (G.metric (pull q).1.1)
          alpha (pull q).2 i j) :=
  (chartInvGramMatrix_family_continuousOn
    (I := I) hG hK alpha i j).comp_continuous hpull hgood

abbrev HarnackCarrierModel :=
  Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E × Tensor0SModel 1 Real E

abbrev HarnackCarrierFiber (x : M) :=
  Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x) × Tensor0SSpace 1 I x

abbrev HarnackCarrierTotal :=
  Bundle.TotalSpace (HarnackCarrierModel (E := E))
    (HarnackCarrierFiber (E := E) (I := I) (M := M))

theorem harnackCarrierModel_finrank_pos
    [NeZero (Module.finrank Real E)] :
    0 < Module.finrank Real (HarnackCarrierModel (E := E)) := by
  rw [Module.finrank_prod,
    DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.finrank_continuousMultilinearMap]
  have hE : 0 < Module.finrank Real E :=
    Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  simpa [pow_one] using
    Nat.add_pos_right (Module.finrank Real (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E)) hE

abbrev HarnackTwoFormTotal :=
  Bundle.TotalSpace (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E)
    (fun x : M => Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))

def harnackTwoFormToTensorTotal
    (p : HarnackTwoFormTotal (E := E) (I := I) (M := M)) :
    Bundle.TotalSpace (Tensor0SModel 2 Real E)
      (fun x : M => Tensor0SSpace 2 I x) :=
  Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) p.proj
    (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S (I := I) p.2)

theorem harnackTwoFormToTensorTotal_continuous :
    Continuous
      (harnackTwoFormToTensorTotal (E := E) (I := I) (M := M)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · exact (FiberBundle.continuous_proj (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E)
      (fun x : M => Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))).continuousAt
  · let ea := trivializationAt (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E)
      (fun x : M => Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x)) p₀.proj
    let et := trivializationAt (Tensor0SModel 2 Real E)
      (fun x : M => Tensor0SSpace 2 I x) p₀.proj
    have hea : ContinuousAt
        (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) =>
          (ea p).2) p₀ := by
      exact (FiberBundle.continuousAt_totalSpace (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E)
        (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) => p)).1
          continuousAt_id |>.2
    have heq :
        (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) =>
          (et (harnackTwoFormToTensorTotal
            (E := E) (I := I) (M := M) p)).2) =
        fun p => (ea p).2.toContinuousMultilinearMap := by
      funext p
      ext v
      change Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S (I := I) p.2
          (fun i => (trivializationAt E (TangentSpace I : M → Type _) p₀.proj).symmL
            Real p.proj (v i)) = _
      change p.2 (fun i =>
          (trivializationAt E (TangentSpace I : M → Type _) p₀.proj).symmL
            Real p.proj (v i)) = _
      have heaApply :=
        FiberBundle.trivializationAt_continuousAlternatingMap_apply
          (F₁ := E) (E₁ := (TangentSpace I : M → Type _))
          (F₂ := Real) (E₂ := Bundle.Trivial M Real)
          p₀.proj p
      change ea p = _ at heaApply
      rw [congrArg Prod.snd heaApply]
      simp [ContinuousAlternatingMap.inCoordinates]
      congr 1
    change ContinuousAt
      (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) =>
        (et (harnackTwoFormToTensorTotal
          (E := E) (I := I) (M := M) p)).2) p₀
    rw [heq]
    exact ContinuousAlternatingMap.continuous_toContinuousMultilinearMap.continuousAt.comp hea

theorem harnackCarrier_first_continuous :
    Continuous
      (fun p : HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        (Bundle.TotalSpace.mk' (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E) p.proj p.2.1 :
          HarnackTwoFormTotal (E := E) (I := I) (M := M))) := by
  have hdiag := FiberBundle.Prod.isInducing_diag
    (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E)
    (fun x : M => Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (Tensor0SModel 1 Real E) (fun x : M => Tensor0SSpace 1 I x)
  exact continuous_fst.comp hdiag.continuous

theorem harnackCarrier_second_continuous :
    Continuous
      (fun p : HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        (Bundle.TotalSpace.mk' (Tensor0SModel 1 Real E) p.proj p.2.2 :
          Bundle.TotalSpace (Tensor0SModel 1 Real E)
            (fun x : M => Tensor0SSpace 1 I x))) := by
  have hdiag := FiberBundle.Prod.isInducing_diag
    (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm E)
    (fun x : M => Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (Tensor0SModel 1 Real E) (fun x : M => Tensor0SSpace 1 I x)
  exact continuous_snd.comp hdiag.continuous

def harnackCarrierNormSq
    (g : SmoothRiemannianMetric I M)
    (p : HarnackCarrierTotal (E := E) (I := I) (M := M)) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g p.proj 2 p.2.1.toTensor0S +
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g p.proj 1 p.2.2

theorem harnackCarrierNormSq_continuous
    (g : SmoothRiemannianMetric I M) :
    Continuous (harnackCarrierNormSq (E := E) (I := I) (M := M) g) := by
  have hq2 := (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_total_cont (I := I) (M := M) (s := 2) g).comp
    (harnackTwoFormToTensorTotal_continuous.comp
      harnackCarrier_first_continuous)
  have hq1 := (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_total_cont (I := I) (M := M) (s := 1) g).comp
    harnackCarrier_second_continuous
  exact hq2.add hq1

theorem harnackCarrierNormSq_pos
    (g : SmoothRiemannianMetric I M)
    (p : HarnackCarrierTotal (E := E) (I := I) (M := M))
    (hp : p.2 ≠ 0) :
    0 < harnackCarrierNormSq (E := E) (I := I) (M := M) g p := by
  by_cases hfirst : p.2.1 = 0
  · have hsecond : p.2.2 ≠ 0 := by
      intro hsecond
      apply hp
      ext <;> simp_all
    exact add_pos_of_nonneg_of_pos
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := I) g p.proj 2 p.2.1.toTensor0S)
      ((DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g p.proj 1).inner_pos_of_ne_zero hsecond)
  · exact add_pos_of_pos_of_nonneg
      ((DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g p.proj 2).inner_pos_of_ne_zero
        (Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_ne_zero (I := I) hfirst))
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := I) g p.proj 1 p.2.2)

theorem harnackCarrierNormSq_smul
    (g : SmoothRiemannianMetric I M) (x : M) (c : Real)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x) :
    harnackCarrierNormSq (E := E) (I := I) (M := M) g
        (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x (c • z)) =
      c ^ 2 * harnackCarrierNormSq (E := E) (I := I) (M := M) g
        (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) := by
  change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 (c • z.1).toTensor0S +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 (c • z.2) =
    c ^ 2 * (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 z.1.toTensor0S +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 z.2)
  rw [Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_smul]
  have h2 := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul (I := I) g c z.1.toTensor0S
  have h1 := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul (I := I) g c z.2
  rw [h2, h1]
  ring

theorem harnackCarrierNormSq_level_isCompact
    [NeZero (Module.finrank Real E)] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) :
    IsCompact
      {p : HarnackCarrierTotal (E := E) (I := I) (M := M) |
        p.proj ∈ K ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) g p = 1} := by
  let _ : Nontrivial (HarnackCarrierModel (E := E)) :=
    Module.nontrivial_of_finrank_pos (R := Real)
      harnackCarrierModel_finrank_pos
  let _ : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional I
  exact DifferentialGeometry.Topology.quadratic_level_isCompact
    (harnackCarrierNormSq (E := E) (I := I) (M := M) g)
    (harnackCarrierNormSq_continuous (E := E) (I := I) (M := M) g)
    (harnackCarrierNormSq_pos (E := E) (I := I) (M := M) g)
    (harnackCarrierNormSq_smul (E := E) (I := I) (M := M) g)
    hK

theorem harnackCarrierNormSq_time_level_isCompact
    [NeZero (Module.finrank Real E)] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {T : Set Real} (hT : IsCompact T)
    {K : Set M} (hK : IsCompact K) :
    IsCompact
      {q : {t : Real // t ∈ T} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) |
        q.2.proj ∈ K ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) g q.2 = 1} := by
  let : CompactSpace {t : Real // t ∈ T} :=
    isCompact_iff_compactSpace.mp hT
  have hcarrier := harnackCarrierNormSq_level_isCompact
    (E := E) (I := I) (M := M) g hK
  have hprod : IsCompact
      ((Set.univ : Set {t : Real // t ∈ T}) ×ˢ
        {p : HarnackCarrierTotal (E := E) (I := I) (M := M) |
          p.proj ∈ K ∧
            harnackCarrierNormSq (E := E) (I := I) (M := M) g p = 1}) :=
    isCompact_univ.prod hcarrier
  convert hprod using 1
  ext q
  simp

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem hamiltonMAt_origin_family_continuous [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x =>
        hamiltonMbarAt (I := I) (S.metric t) x +
          (1 / (2 * (t - origin)) : Real) •
            metricRicci (I := I) (M := M) (S.metric t) x) := by
  classical
  have hnabla2 := (nabla2Ricci_cont (I := I) S hS).mono hK
  have hKcarrier : K ⊆ D.carrier := fun _ ht => D.regular_subset (hK ht)
  have hric := hS.ricciCont.mono hKcarrier
  have hrm := hS.rm04Cont.mono hKcarrier
  apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun alpha => chartLeviCivitaGoodSet (I := I) alpha)
    (hN := fun alpha => (chartLeviCivitaGoodSet_isOpen (I := I) alpha).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) (α := alpha)))
  intro alpha idx
  let U : Set ({t : Real // t ∈ K} × M) :=
    {q | q.2 ∈ chartLeviCivitaGoodSet (I := I) alpha}
  have hgoodBase : U ⊆
      {q : {t : Real // t ∈ K} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) alpha).baseSet} := by
    intro q hq
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hq
  have hn2 (a b c d : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        metricNabla2Ric (I := I) (M := M) (S.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2]) U := by
    refine ((DifferentialGeometry.Geometry.Metric.Family.tensor0SFamily_chartBasis_eval_continuousOn
      (I := I) hnabla2 alpha ![a, b, c, d]).mono hgoodBase).congr ?_
    intro q _
    change
      metricNabla2Ric (I := I) (M := M) (S.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2] =
        metricNabla2Ric (I := I) (M := M) (S.metric q.1.1) q.2
          (fun k => chartBasisVecFiber (I := I) alpha (![a, b, c, d] k) q.2)
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hricComp (a b : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        metricRicci (I := I) (M := M) (S.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2]) U := by
    refine ((DifferentialGeometry.Geometry.Metric.Family.tensor0SFamily_chartBasis_eval_continuousOn
      (I := I) hric alpha ![a, b]).mono hgoodBase).congr ?_
    intro q _
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci]
    change
      metricRicci (I := I) (M := M) (S.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2] =
        metricRicci (I := I) (M := M) (S.metric q.1.1) q.2
          (fun k => chartBasisVecFiber (I := I) alpha (![a, b] k) q.2)
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hrmComp (a b c d : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        metricRm04 (I := I) (M := M) (S.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2]) U := by
    refine ((DifferentialGeometry.Geometry.Metric.Family.tensor0SFamily_chartBasis_eval_continuousOn
      (I := I) hrm alpha ![a, b, c, d]).mono hgoodBase).congr ?_
    intro q _
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04]
    change
      metricRm04 (I := I) (M := M) (S.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2] =
        metricRm04 (I := I) (M := M) (S.metric q.1.1) q.2
          (fun k => chartBasisVecFiber (I := I) alpha (![a, b, c, d] k) q.2)
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hinv (i j : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        (chartInvGramMatrix (I := I) (S.metric q.1.1) alpha q.2) i j) U := by
    simpa only [U] using chartInvGramMatrix_family_continuousOn
      (I := I) (G := (S.family D)) hS.smoothMetric hK alpha i j
  have htime : Continuous
      (fun q : {t : Real // t ∈ K} × M => (q.1 : Real)) :=
    continuous_subtype_val.comp continuous_fst
  have helapsed : Continuous
      (fun q : {t : Real // t ∈ K} × M => (q.1 : Real) - origin) :=
    htime.sub continuous_const
  have hden : Continuous
      (fun q : {t : Real // t ∈ K} × M => 2 * ((q.1 : Real) - origin)) :=
    continuous_const.mul helapsed
  have hden_ne : ∀ q : {t : Real // t ∈ K} × M,
      2 * ((q.1 : Real) - origin) ≠ 0 := by
    intro q
    exact mul_ne_zero (by norm_num)
      (ne_of_gt (sub_pos.mpr (horigin q.1.1 q.1.2)))
  have hshift : Continuous
      (fun q : {t : Real // t ∈ K} × M =>
        1 / (2 * ((q.1 : Real) - origin))) :=
    continuous_const.div hden hden_ne
  have hfirst : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ∑ i, ∑ j,
          (chartInvGramMatrix (I := I) (S.metric q.1.1)
              alpha q.2) i j *
            metricNabla2Ric (I := I) (M := M) (S.metric q.1.1) q.2
              ![chartBasisVecFiber (I := I) alpha i q.2,
                chartBasisVecFiber (I := I) alpha j q.2,
                chartBasisVecFiber (I := I) alpha (idx 0) q.2,
                chartBasisVecFiber (I := I) alpha (idx 1) q.2]) U := by
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
      (hinv i j).mul (hn2 i j (idx 0) (idx 1))
  have hsecond : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ∑ i, ∑ j,
          (chartInvGramMatrix (I := I) (S.metric q.1.1)
              alpha q.2) i j *
            metricNabla2Ric (I := I) (M := M) (S.metric q.1.1) q.2
              ![chartBasisVecFiber (I := I) alpha i q.2,
                chartBasisVecFiber (I := I) alpha (idx 0) q.2,
                chartBasisVecFiber (I := I) alpha (idx 1) q.2,
                chartBasisVecFiber (I := I) alpha j q.2]) U := by
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
      (hinv i j).mul (hn2 i (idx 0) (idx 1) j)
  have hcurv : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ∑ i, ∑ j,
          (chartInvGramMatrix (I := I) (S.metric q.1.1)
              alpha q.2) i j *
            (∑ k, ∑ l,
              (chartInvGramMatrix (I := I) (S.metric q.1.1)
                  alpha q.2) k l *
                (metricRm04 (I := I) (M := M) (S.metric q.1.1) q.2
                    ![chartBasisVecFiber (I := I) alpha (idx 0) q.2,
                      chartBasisVecFiber (I := I) alpha k q.2,
                      chartBasisVecFiber (I := I) alpha i q.2,
                      chartBasisVecFiber (I := I) alpha (idx 1) q.2] *
                  metricRicci (I := I) (M := M) (S.metric q.1.1) q.2
                    ![chartBasisVecFiber (I := I) alpha l q.2,
                      chartBasisVecFiber (I := I) alpha j q.2]))) U := by
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
        (hinv i j).mul (continuousOn_finsetSum Finset.univ fun k _ =>
          continuousOn_finsetSum Finset.univ fun l _ =>
            (hinv k l).mul
              ((hrmComp (idx 0) k i (idx 1)).mul (hricComp l j)))
  have hformulaCont := ((hfirst.sub hsecond).add hcurv).add
    (hshift.continuousOn.mul (hricComp (idx 0) (idx 1)))
  refine hformulaCont.congr ?_
  intro q hq
  have hxbase : q.2 ∈ (trivializationAt E (TangentSpace I) alpha).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hq
  let basis := chartBasisFamily (I := I) alpha hxbase
  let clock : Analysis.Multilinear.Alternating.HarnackClock := ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
  have hinverse : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
      (S.metric q.1.1) q.2 basis
      (fun i j => (chartInvGramMatrix (I := I)
        (S.metric q.1.1) alpha q.2) i j) := by
    simpa only [basis] using chartInvGram_inverse
      (I := I) (S.metric q.1.1) alpha hxbase
  have hformula := hamiltonMAt_apply_basis
    (I := I) S hS clock (hK q.1.2) q.2 basis
      (fun i j => (chartInvGramMatrix (I := I)
      (S.metric q.1.1) alpha q.2) i j)
      hinverse (idx 0) (idx 1)
  have hvec2 (A B : TangentSpace I q.2) : vec2 A B = ![A, B] := by
    funext k
    fin_cases k <;> rfl
  have hvec4 (A B C D : TangentSpace I q.2) :
      vec4 A B C D = ![A, B, C, D] := by
    funext k
    fin_cases k <;> rfl
  simp_rw [hvec2, hvec4] at hformula
  have hslots :
      (fun k : Fin 2 => chartBasisVecFiber (I := I) alpha (idx k) q.2) =
        ![basis (idx 0), basis (idx 1)] := by
    funext k
    fin_cases k <;> simp [basis, chartBasisFamily_apply]
  have hM :
      hamiltonMbarAt (I := I) (S.metric q.1.1) q.2 +
          (1 / (2 * (q.1.1 - origin)) : Real) •
            metricRicci (I := I) (M := M) (S.metric q.1.1) q.2 =
        hamiltonMAt (I := I) clock (S.metric q.1.1) q.2 := by
    simp [hamiltonMAt, clock, Analysis.Multilinear.Alternating.HarnackClock.elapsed]
  change
    (hamiltonMbarAt (I := I) (S.metric q.1.1) q.2 +
        (1 / (2 * (q.1.1 - origin)) : Real) •
          metricRicci (I := I) (M := M) (S.metric q.1.1) q.2)
      (fun k => chartBasisVecFiber (I := I) alpha (idx k) q.2) = _
  rw [hM, hslots]
  simpa [clock, Analysis.Multilinear.Alternating.HarnackClock.elapsed, basis, chartBasisFamily_apply]
    using hformula

noncomputable def hamiltonHarnackQuadraticAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) : Real :=
  hamiltonQuadraticAt (S.metric clock.time)
    ⟨S.rm04 clock.time x,
      DifferentialGeometry.Geometry.Curvature.metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric clock.time) x⟩
    (hamiltonPAt (I := I) (S.metric clock.time) x)
    (hamiltonMAt (I := I) clock (S.metric clock.time) x) U W

noncomputable def hamiltonUnshiftedHarnackQuadraticAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) : Real :=
  hamiltonQuadraticAt (S.metric t)
    ⟨S.rm04 t x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩
    (hamiltonPAt (I := I) (S.metric t) x)
    (hamiltonMbarAt (I := I) (S.metric t) x) U W

omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadraticAt_eq_unshifted_add
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonHarnackQuadraticAt (I := I) S clock x U W =
      hamiltonUnshiftedHarnackQuadraticAt (I := I) S clock.time x U W +
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric clock.time) x 2
            (metricRicci (I := I) (M := M) (S.metric clock.time) x)
            (W.product W) / (2 * clock.elapsed) := by
  unfold hamiltonHarnackQuadraticAt hamiltonUnshiftedHarnackQuadraticAt
  unfold hamiltonQuadraticAt hamiltonMAt
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_add_left, _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left]
  ring

omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
      (S.metric clock.time) x basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := A))) :
    hamiltonHarnackQuadraticAt (I := I) S clock x U W =
      hamiltonBlockQuadratic
        (fun a b c d => tensor04StandardAt (I := I) (M := M)
          (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
        (fun a b c => hamiltonPAt (I := I)
          (S.metric clock.time) x ![basis a, basis b, basis c])
        (fun a b => hamiltonMAt (I := I) clock
          (S.metric clock.time) x ![basis a, basis b])
        (fun a b => U ![basis a, basis b])
        (fun a => W ![basis a]) := by
  unfold hamiltonHarnackQuadraticAt
  exact hamiltonQuadraticAt_eq_hamiltonBlockQuadratic
    (S.metric clock.time)
    ⟨S.rm04 clock.time x,
      DifferentialGeometry.Geometry.Curvature.metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric clock.time) x⟩
    (hamiltonPAt (I := I) (S.metric clock.time) x)
    (hamiltonMAt (I := I) clock (S.metric clock.time) x)
    U W basis hinv

omit [SigmaCompactSpace M] in
def hamiltonPerturbedHarnackQuadraticAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (phi psi : Real) (x : M)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) : Real :=
  hamiltonHarnackQuadraticAt (I := I) S clock x U W +
    (phi / clock.elapsed) *
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 1 W +
    psi * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2 U.toTensor0S

noncomputable def hamiltonMField
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (g : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  hamiltonMOriginField (I := I) clock.origin clock.time g

noncomputable def hamiltonKField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  Coordinates.Field.Tensor0SField.domDomCongr ∞ curvatureSlotSwap (S.rm04 t)

noncomputable def hamiltonMFamilyField
    (origin t : Real) (g : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  hamiltonMOriginField (I := I) origin t g

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem hamiltonMFamilyField_eq_hamiltonMField
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (g : SmoothRiemannianMetric I M) :
    hamiltonMFamilyField (I := I) clock.origin clock.time g =
      hamiltonMField (I := I) clock g := by
  rfl

omit [SigmaCompactSpace M] in
private theorem hamiltonMFamilyField_apply
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (origin : Real) {t : Real} (ht : t ∈ D.regular) (x : M) :
    hamiltonMFamilyField (I := I) origin t (S.metric t) x =
      hamiltonMbarAt (I := I) (S.metric t) x +
        (1 / (2 * (t - origin)) : Real) •
          metricRicci (I := I) (M := M) (S.metric t) x := by
  rw [hamiltonMFamilyField, hamiltonMOriginField_apply]
  have hbar :
      hamiltonDivPAt (I := I) (S.metric t) x +
          hamiltonCurvatureRicciAt (I := I) (S.metric t) x =
        hamiltonMbarAt (I := I) (S.metric t) x := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      (hamiltonMbarAt_eq_hamiltonDivPAt_add
        (I := I) S hS ⟨t, ht⟩ x).symm
  rw [hbar]

omit [SigmaCompactSpace M] in
theorem hamiltonMField_apply
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    hamiltonMField (I := I) clock (S.metric clock.time) x =
      hamiltonMAt (I := I) clock (S.metric clock.time) x := by
  rw [hamiltonMField, hamiltonMOriginField_apply]
  exact (hamiltonMAt_eq_hamiltonDivPAt_add (I := I) S hS clock ht x).symm

omit [CompleteSpace E] [FiniteDimensional Real E] [SigmaCompactSpace M]
  [T2Space M] [IsManifold I ∞ M] in
private theorem sub_mul_hasDerivWithinAt_of_continuousWithinAt
    {s : Set Real} {t : Real} {f : Real → Real}
    (hf : ContinuousWithinAt f s t) :
    HasDerivWithinAt (fun r : Real => (r - t) * f r) (f t) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht : Filter.Tendsto f (nhdsWithin t (s \ {t})) (nhds (f t)) :=
    hf.mono_left (nhdsWithin_mono t Set.sdiff_subset)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrt : r ≠ t := hr.2
  have hsub : r - t ≠ 0 := sub_ne_zero.mpr hrt
  simp only [slope, sub_self, zero_mul, vsub_eq_sub, sub_zero, smul_eq_mul]
  field_simp [hsub]

omit [CompleteSpace E] [FiniteDimensional Real E] [SigmaCompactSpace M]
  [T2Space M] [IsManifold I ∞ M] in
private theorem sub_sq_mul_hasDerivWithinAt_zero_of_continuousWithinAt
    {s : Set Real} {t : Real} {f : Real → Real}
    (hf : ContinuousWithinAt f s t) :
    HasDerivWithinAt (fun r : Real => ((r - t) * (r - t)) * f r) 0 s t := by
  have hlinear := sub_mul_hasDerivWithinAt_of_continuousWithinAt
    (s := s) (t := t) hf
  simpa only [sub_self, zero_mul, mul_assoc] using
    sub_mul_hasDerivWithinAt_of_continuousWithinAt hlinear.continuousWithinAt

omit [CompleteSpace E] [FiniteDimensional Real E] [SigmaCompactSpace M]
  [T2Space M] in
omit [IsManifold I ∞ M] in
private theorem tensor02At_hasDerivWithinAt_of_affine_slots
    {x : M} {s : Set Real} {t : Real}
    (T : Real → Tensor02At (I := I) (M := M) x)
    (A B RA RB : TangentSpace I x) (d : Real)
    (hT : ∀ X Y : TangentSpace I x,
      ContinuousWithinAt
        (fun r : Real => T r (vec2 (I := I) X Y)) s t)
    (hmove : HasDerivWithinAt
      (fun r : Real => T r
        (vec2 (I := I) (A + (r - t) • RA) (B + (r - t) • RB))) d s t) :
    HasDerivWithinAt
      (fun r : Real => T r (vec2 (I := I) A B))
      (d - T t (vec2 (I := I) RA B) - T t (vec2 (I := I) A RB)) s t := by
  change HasDerivWithinAt
    (fun r : Real => T r (DifferentialGeometry.Analysis.affinePair A B))
    (d - T t (DifferentialGeometry.Analysis.affinePair RA B) -
      T t (DifferentialGeometry.Analysis.affinePair A RB)) s t
  exact DifferentialGeometry.Analysis.hasDerivWithinAt_of_affine_slots
    (T := T) A B RA RB d s t hT hmove
omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadraticAt_smul
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M) (c : Real)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonHarnackQuadraticAt (I := I) S clock x (c • U) (c • W) =
      c ^ 2 * hamiltonHarnackQuadraticAt (I := I) S clock x U W := by
  have hUU :
      (c • U).toTensor0S.product (c • U).toTensor0S =
        c ^ 2 • U.toTensor0S.product U.toTensor0S := by
    ext v
    simp only [Tensor0SSpace.product_apply,
      Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_smul, Tensor0SSpace.smul_apply,
      Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_apply, smul_eq_mul]
    ring
  have hUW :
      (c • U).toTensor0S.product (c • W) =
        c ^ 2 • U.toTensor0S.product W := by
    ext v
    simp only [Tensor0SSpace.product_apply,
      Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_smul, Tensor0SSpace.smul_apply,
      Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_apply, smul_eq_mul]
    ring
  have hWW : (c • W).product (c • W) = c ^ 2 • W.product W := by
    ext v
    simp only [Tensor0SSpace.product_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
    ring
  unfold hamiltonHarnackQuadraticAt hamiltonQuadraticAt curvatureBlock
  rw [hUU, hUW, hWW]
  simp only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right]
  ring

omit [SigmaCompactSpace M] in
theorem hamiltonPerturbedHarnackQuadraticAt_smul
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (phi psi : Real) (x : M) (c : Real)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x
        (c • U) (c • W) =
      c ^ 2 * hamiltonPerturbedHarnackQuadraticAt
        (I := I) S clock phi psi x U W := by
  unfold hamiltonPerturbedHarnackQuadraticAt
  rw [hamiltonHarnackQuadraticAt_smul]
  rw [Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_smul]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
def normalizeHarnackCarrier
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x) :
    HarnackCarrierFiber (E := E) (I := I) (M := M) x := by
  classical
  exact if z = 0 then z else
    (Real.sqrt (harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
      (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z)))⁻¹ • z

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem normalizeHarnackCarrier_ne_zero
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hz : z ≠ 0) :
    normalizeHarnackCarrier (E := E) (I := I) (M := M) gRef x z ≠ 0 := by
  rw [normalizeHarnackCarrier, ite_eq_right hz]
  have hq := harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef
    (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) hz
  exact smul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hq))) hz

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem normalizeHarnackCarrier_normSq
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hz : z ≠ 0) :
    harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
        (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x
          (normalizeHarnackCarrier (E := E) (I := I) (M := M) gRef x z)) = 1 := by
  let q := harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
    (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z)
  have hq : 0 < q :=
    harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef
      (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) hz
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  rw [normalizeHarnackCarrier, ite_eq_right hz]
  rw [harnackCarrierNormSq_smul]
  change (Real.sqrt q)⁻¹ ^ 2 * q = 1
  field_simp [ne_of_gt hsqrt]
  exact (Real.sq_sqrt hq.le).symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def hamiltonPerturbedHarnackRayleigh
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (origin : Real) (phi : Real → M → Real) (psi : Real → Real)
    (gRef : SmoothRiemannianMetric I M)
    (t : Real) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x) : Real := by
  classical
  exact if ht : origin < t then
    if z = 0 then 1 else
      hamiltonPerturbedHarnackQuadraticAt (I := I) S ⟨origin, t, ht⟩
        (phi t x) (psi t) x z.1 z.2 /
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
            (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z)
  else 1

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def hamiltonPerturbedHarnackQuadraticValue
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (origin : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (t : Real) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x) : Real := by
  classical
  exact if ht : origin < t then
    if z = 0 then 1 else
      hamiltonPerturbedHarnackQuadraticAt (I := I) S ⟨origin, t, ht⟩
        (phi t x) (psi t) x z.1 z.2
  else 1

omit [SigmaCompactSpace M] in
theorem hamiltonPerturbedHarnackQuadraticValue_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (origin : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (t : Real) (x : M) :
    hamiltonPerturbedHarnackQuadraticValue
      (E := E) (I := I) (M := M) S origin phi psi t x 0 = 1 := by
  classical
  simp [hamiltonPerturbedHarnackQuadraticValue]

omit [SigmaCompactSpace M] in
theorem hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (origin : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (t : Real) (ht : origin < t) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hz : z ≠ 0) :
    hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin phi psi t x z =
      hamiltonPerturbedHarnackQuadraticAt (I := I) S ⟨origin, t, ht⟩
        (phi t x) (psi t) x z.1 z.2 := by
  classical
  simp only [hamiltonPerturbedHarnackQuadraticValue, dite_eq_left ht, ite_eq_right hz]

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackRayleigh_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (origin : Real) (phi : Real → M → Real) (psi : Real → Real)
    (gRef : SmoothRiemannianMetric I M) (t : Real) (x : M) :
    hamiltonPerturbedHarnackRayleigh (E := E) (I := I) (M := M)
      S origin phi psi gRef t x 0 = 1 := by
  classical
  simp [hamiltonPerturbedHarnackRayleigh]

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackRayleigh_normalize
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (origin : Real) (phi : Real → M → Real) (psi : Real → Real)
    (gRef : SmoothRiemannianMetric I M)
    (t : Real) (ht : origin < t) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hz : z ≠ 0) :
    hamiltonPerturbedHarnackRayleigh (E := E) (I := I) (M := M)
        S origin phi psi gRef t x
          (normalizeHarnackCarrier (E := E) (I := I) (M := M) gRef x z) =
      hamiltonPerturbedHarnackRayleigh (E := E) (I := I) (M := M)
        S origin phi psi gRef t x z := by
  let q := harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
    (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z)
  have hq : 0 < q :=
    harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef
      (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) hz
  let c := (Real.sqrt q)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hq))
  have hnorm :
      normalizeHarnackCarrier (E := E) (I := I) (M := M) gRef x z = c • z := by
    rw [normalizeHarnackCarrier, ite_eq_right hz]
  have hcz : c • z ≠ 0 := smul_ne_zero hc hz
  classical
  simp only [hamiltonPerturbedHarnackRayleigh, dite_eq_left ht]
  rw [ite_eq_right (normalizeHarnackCarrier_ne_zero
    (E := E) (I := I) (M := M) gRef x z hz), ite_eq_right hz, hnorm]
  change
    hamiltonPerturbedHarnackQuadraticAt (I := I) S ⟨origin, t, ht⟩
          (phi t x) (psi t) x (c • z.1) (c • z.2) /
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
          (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x (c • z)) = _
  rw [hamiltonPerturbedHarnackQuadraticAt_smul]
  rw [harnackCarrierNormSq_smul]
  change c ^ 2 * _ / (c ^ 2 * q) = _ / q
  field_simp [hc, ne_of_gt hq]

omit [SigmaCompactSpace M] in
theorem hamiltonPerturbedHarnackQuadraticAt_eq_block
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (phi psi : Real) (x : M)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
      (S.metric clock.time) x basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := A))) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W =
      hamiltonBlockQuadratic
        (hamiltonPerturbedCurvatureBlock
          (fun a b c d => tensor04StandardAt (I := I) (M := M)
            (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
          psi)
        (fun a b c => hamiltonPAt (I := I)
          (S.metric clock.time) x ![basis a, basis b, basis c])
        (hamiltonPerturbedMBlock clock
          (fun a b => hamiltonMAt (I := I) clock
            (S.metric clock.time) x ![basis a, basis b])
          phi)
        (fun a b => U ![basis a, basis b])
        (fun a => W ![basis a]) := by
  classical
  have hWnorm :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 1 W =
        ∑ a : A, (W ![basis a]) ^ 2 := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq
      (I := I) (S.metric clock.time) x 1 basis hinv W]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sum_fin_one_fun]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Coordinates.component0S_apply]
    congr 1
    exact congrArg W (by
      funext i
      fin_cases i
      rfl)
  have hUnorm :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2 U.toTensor0S =
        ∑ a : A, ∑ b : A, (U ![basis a, basis b]) ^ 2 := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq
      (I := I) (S.metric clock.time) x 2 basis hinv U.toTensor0S]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sum_fin_two_fun]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [Coordinates.component0S_apply, Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_apply]
    congr 1
    exact congrArg U (by
      funext i
      fin_cases i <;> rfl)
  have hUskew : ∀ a b : A,
      U ![basis a, basis b] = -U ![basis b, basis a] := by
    intro a b
    calc
      U ![basis a, basis b] = U (fun i => basis (![a, b] i)) := by
        exact congrArg U (by funext i; fin_cases i <;> rfl)
      _ = -U (fun i => basis (![b, a] i)) := by
        simpa only [Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.component, Coordinates.component0S_apply,
          Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_apply] using
            Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.component_skew (I := I) basis U a b
      _ = -U ![basis b, basis a] := by
        congr 1
        exact congrArg U (by funext i; fin_cases i <;> rfl)
  rw [hamiltonPerturbedBlockQuadratic_expand (hU := hUskew)]
  rw [← hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    (I := I) S clock x U W basis hinv]
  rw [← hWnorm, ← hUnorm]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonTensor0SOfComponents
    {A : Type*} [Fintype A] {s : Nat} {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : (Fin s -> A) -> Real) : Tensor0SSpace s I x :=
  (Coordinates.coordEquiv0S (I := I) basis s).symm c

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem hamiltonTensor0SOfComponents_apply
    {A : Type*} [Fintype A] {s : Nat} {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : (Fin s -> A) -> Real) (slots : Fin s -> A) :
    hamiltonTensor0SOfComponents (I := I) basis c
        (fun i => basis (slots i)) = c slots := by
  change Coordinates.component0S (I := I) basis
    (hamiltonTensor0SOfComponents (I := I) basis c) slots = c slots
  rw [← Coordinates.coordEquiv0S_apply]
  simp [hamiltonTensor0SOfComponents]

omit [SigmaCompactSpace M] in
private theorem hamiltonKField_hasDerivAt
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (horth : ∀ i j : A,
      (S.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    let Kdot := hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 4 → A =>
        let rmSlots := fun q : Fin 4 => slots (curvatureSlotSwap q)
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) basis
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := A))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x))
            (fun i => basis i) rmSlots +
          DifferentialGeometry.Geometry.Connection.hamiltonRmReact
            (fun q : Fin 4 → A =>
              S.rm04 (t : Real) x (fun p => basis (q p))) rmSlots)
    ∀ v : Fin 4 → TangentSpace I x,
      HasDerivAt
        (fun r : Real => hamiltonKField (I := I) S r x v)
        (Kdot v) (t : Real) := by
  dsimp only
  apply tensor0S_hasDerivAt_of_components (I := I) basis
  intro slots
  let rmSlots := fun q : Fin 4 => slots (curvatureSlotSwap q)
  have hbase := rm04Base_of_solution_any
    (I := I) S hS t x basis horth rmSlots
  have hbaseAt := hbase.hasDerivAt (D.regular_mem_nhds t.2)
  simpa only [hamiltonKField, Coordinates.Field.Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply,
    hamiltonTensor0SOfComponents_apply, rmSlots] using hbaseAt

omit [SigmaCompactSpace M] in
private theorem hamiltonPField_hasDerivAt
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    {A : Type*} [Fintype A]
    (basis : Module.Basis A Real (TangentSpace I x)) :
    let Pdot := hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 3 → A =>
        deriv (fun r : Real =>
          hamiltonPField (I := I) (S.metric r) x
            (fun i => basis (slots i))) (t : Real))
    ∀ v : Fin 3 → TangentSpace I x,
      HasDerivAt
        (fun r : Real => hamiltonPField (I := I) (S.metric r) x v)
        (Pdot v) (t : Real) := by
  dsimp only
  apply tensor0S_hasDerivAt_of_components (I := I) basis
  intro slots
  have hwithin := hamiltonPAt_hasDerivWithinAt_of_ricci_flow
    (I := I) S hS t x (fun i => basis (slots i))
  have hAt := hwithin.hasDerivAt (D.regular_mem_nhds t.2)
  rw [hamiltonTensor0SOfComponents_apply]
  exact hAt.congr_deriv hAt.deriv.symm

omit [SigmaCompactSpace M] in
private theorem hamiltonMFamilyField_eval_continuousAt
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (X Y : TangentSpace I x) :
    ContinuousAt
      (fun r : Real =>
        hamiltonMFamilyField (I := I) clock.origin r
          (S.metric r) x (vec2 (I := I) X Y))
      clock.time := by
  let K : Set Real := D.regular ∩ Set.Ioi clock.origin
  have hclockK : clock.time ∈ K := ⟨ht, clock.origin_lt_time⟩
  have hKsub : K ⊆ D.regular := fun _ hr => hr.1
  have horigin : ∀ r ∈ K, clock.origin < r := fun _ hr => hr.2
  have hfamily := hamiltonMAt_origin_family_continuous
    (I := I) S hS clock.origin hKsub horigin
  have heval : Continuous
      (fun q : {r : Real // r ∈ K} =>
        (hamiltonMbarAt (I := I) (S.metric q.1) x +
          (1 / (2 * (q.1 - clock.origin)) : Real) •
            metricRicci (I := I) (M := M) (S.metric q.1) x)
          (vec2 (I := I) X Y)) := by
    apply hfamily.eval_continuous
      (P := {r : Real // r ∈ K}) (τ := Subtype.val) (b := fun _ => x)
    · exact continuous_subtype_val
    · exact fun q => q.2
    · exact continuous_const
    · intro i
      exact continuous_const
  have hrestrict : ContinuousAt
      (fun q : {r : Real // r ∈ K} =>
        hamiltonMFamilyField (I := I) clock.origin q.1
          (S.metric q.1) x (vec2 (I := I) X Y))
      ⟨clock.time, hclockK⟩ := by
    have heq :
        (fun q : {r : Real // r ∈ K} =>
          hamiltonMFamilyField (I := I) clock.origin q.1
            (S.metric q.1) x (vec2 (I := I) X Y)) =
        fun q : {r : Real // r ∈ K} =>
          (hamiltonMbarAt (I := I) (S.metric q.1) x +
            (1 / (2 * (q.1 - clock.origin)) : Real) •
              metricRicci (I := I) (M := M) (S.metric q.1) x)
            (vec2 (I := I) X Y) := by
      funext q
      rw [hamiltonMFamilyField_apply (I := I) S hS clock.origin q.2.1 x]
    rw [heq]
    exact heval.continuousAt
  have hwithin : ContinuousWithinAt
      (fun r : Real =>
        hamiltonMFamilyField (I := I) clock.origin r
          (S.metric r) x (vec2 (I := I) X Y))
      K clock.time :=
    (continuousWithinAt_iff_continuousAt_domRestrict _ hclockK).2 hrestrict
  have hKnhds : K ∈ nhds clock.time :=
    Filter.inter_mem (D.regular_isOpen.mem_nhds ht)
      (isOpen_Ioi.mem_nhds clock.origin_lt_time)
  exact (continuousWithinAt_iff_continuousAt hKnhds).1 hwithin

omit [SigmaCompactSpace M] in
private theorem hamiltonMFamilyField_hasDerivAt
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    let Mdot := hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 2 → Fin n =>
        deriv (fun r : Real =>
          hamiltonMFamilyField (I := I) clock.origin r
            (S.metric r) x (fun i => basis (slots i))) clock.time)
    ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt
        (fun r : Real =>
          hamiltonMFamilyField (I := I) clock.origin r
            (S.metric r) x v)
        (Mdot v) clock.time := by
  dsimp only
  apply tensor0S_hasDerivAt_of_components (I := I) basis
  intro slots
  let Ric := metricRicci (I := I) (M := M)
    (S.metric clock.time) x
  let RicEnd := (ricciEndAt (I := I)
    (S.metric clock.time) Ric).toContinuousLinearMap
  let A := basis (slots 0)
  let B := basis (slots 1)
  let RA := RicEnd A
  let RB := RicEnd B
  have hmove := hamiltonMAt_hasDerivWithinAt_of_ricci_flow
    (I := I) S hS clock ht x basis horth (slots 0) (slots 1)
  dsimp only at hmove
  let moving : Real → Real := fun r =>
        hamiltonMFamilyField (I := I) clock.origin r
          (S.metric r) x
          (vec2 (I := I) (A + (r - clock.time) • RA)
            (B + (r - clock.time) • RB))
  have hmoveAt := hmove.hasDerivAt (D.regular_mem_nhds ht)
  have hmoveAt' : HasDerivAt moving (deriv moving clock.time) clock.time := by
    have hfun : moving = fun r : Real =>
        hamiltonDivPAt (I := I) (S.metric r) x
            (vec2 (I := I)
              (oneTimeUhlenbeckVector (I := I) (S.metric clock.time)
                clock.time r (basis (slots 0)))
              (oneTimeUhlenbeckVector (I := I) (S.metric clock.time)
                clock.time r (basis (slots 1)))) +
          hamiltonCurvatureRicciAt (I := I) (S.metric r) x
            (vec2 (I := I)
              (oneTimeUhlenbeckVector (I := I) (S.metric clock.time)
                clock.time r (basis (slots 0)))
              (oneTimeUhlenbeckVector (I := I) (S.metric clock.time)
                clock.time r (basis (slots 1)))) +
          (1 / (2 * (r - clock.origin))) *
            metricRicci (I := I) (M := M) (S.metric r) x
              (vec2 (I := I)
                (oneTimeUhlenbeckVector (I := I) (S.metric clock.time)
                  clock.time r (basis (slots 0)))
                (oneTimeUhlenbeckVector (I := I) (S.metric clock.time)
                  clock.time r (basis (slots 1)))) := by
      funext r
      simp only [moving, hamiltonMFamilyField, hamiltonMOriginField_apply,
        add_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap',
        A, B, RA, RB, RicEnd, Ric, oneTimeUhlenbeckVector]
    rw [hfun]
    exact hmoveAt.congr_deriv hmoveAt.deriv.symm
  have hmove' : HasDerivWithinAt
      (fun r : Real =>
        hamiltonMFamilyField (I := I) clock.origin r
          (S.metric r) x
          (vec2 (I := I) (A + (r - clock.time) • RA)
            (B + (r - clock.time) • RB)))
      (deriv moving clock.time) Set.univ clock.time := by
    simpa only [moving] using hmoveAt'.hasDerivWithinAt
  have hfixed := tensor02At_hasDerivWithinAt_of_affine_slots
    (I := I) (s := Set.univ)
    (fun r : Real =>
      hamiltonMFamilyField (I := I) clock.origin r
        (S.metric r) x)
    A B RA RB (deriv moving clock.time)
    (fun X Y =>
      (hamiltonMFamilyField_eval_continuousAt
        (I := I) S hS clock ht x X Y).continuousWithinAt)
    hmove'
  have hAt := hfixed.hasDerivAt Filter.univ_mem
  rw [hamiltonTensor0SOfComponents_apply]
  have hslots : (fun i => basis (slots i)) = vec2 (I := I) A B := by
    funext i
    fin_cases i <;> rfl
  rw [hslots]
  exact hAt.congr_deriv hAt.deriv.symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem ricciEnd_repr_orthonormal_matrix
    {x : M} {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (Ric : Tensor02At (I := I) (M := M) x) (i p : Idx) :
    basis.repr (ricciEndAt (I := I) g Ric (basis i)) p =
      Ric (vec2 (I := I) (basis i) (basis p)) := by
  classical
  let _ := Fintype.ofFinite Idx
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis horth
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.basis_repr_eq_sum_inv_inner (I := I) g x basis
    (fun i j => if i = j then (1 : Real) else 0) hinv]
  simp only [ricciEnd_inner, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [SigmaCompactSpace M] in
private theorem hamiltonK_fixedHeat_component
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hRm : Rm04Symm (fun a b c d =>
      S.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))))
    (hTrace : curvatureRicciTraceComponents
      (fun a b c d => S.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun a b => metricRicci (I := I) (M := M)
        (S.metric (t : Real)) x
          (vec2 (I := I) (basis a) (basis b)))) :
    let Kdot := hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 4 -> Fin n =>
        let rmSlots := fun q : Fin 4 => slots (curvatureSlotSwap q)
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) basis
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x))
            (fun i => basis i) rmSlots +
          DifferentialGeometry.Geometry.Connection.hamiltonRmReact
            (fun q : Fin 4 -> Fin n =>
              S.rm04 (t : Real) x (fun p => basis (q p))) rmSlots)
    let nabla2K := Coordinates.Field.Tensor0SField.domDomCongr ∞
      (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2)
    let roughK := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) (nabla2K x)
    let Ric := metricRicci (I := I) (M := M)
      (S.metric (t : Real)) x
    let RicEnd := (ricciEndAt (I := I) (S.metric (t : Real)) Ric).toContinuousLinearMap
    ∀ a b c d,
      (Kdot - roughK + DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
          (hamiltonKField (I := I) S (t : Real) x) RicEnd)
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
        hamiltonRmReactionComponent
          (fun i j k l => S.rm04 (t : Real) x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          a b d c := by
  classical
  dsimp only
  intro a b c d
  let R := fun i j k l => S.rm04 (t : Real) x
    (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))
  let Ric := metricRicci (I := I) (M := M)
    (S.metric (t : Real)) x
  let RicComp := fun i j => Ric (vec2 (I := I) (basis i) (basis j))
  let RicEnd := (ricciEndAt (I := I) (S.metric (t : Real)) Ric).toContinuousLinearMap
  let slots : Fin 4 -> Fin n := ![a, b, c, d]
  let rmSlots : Fin 4 -> Fin n := ![a, b, d, c]
  have hslots : (fun i => basis (slots i)) =
      vec4 (I := I) (basis a) (basis b) (basis c) (basis d) := by
    funext i
    fin_cases i <;> rfl
  have hswapSlots : (fun q : Fin 4 => slots (curvatureSlotSwap q)) = rmSlots := by
    funext q
    fin_cases q <;> rfl
  have hRfun :
      (fun q : Fin 4 -> Fin n =>
        S.rm04 (t : Real) x (fun p => basis (q p))) =
        fun q => R (q 0) (q 1) (q 2) (q 3) := by
    funext q
    apply congrArg (S.rm04 (t : Real) x)
    funext p
    fin_cases p <;> rfl
  have hrough :
      metricTrace0S2TensorInBasis (I := I) basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
          ((Coordinates.Field.Tensor0SField.domDomCongr ∞
            (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2)) x)
          (fun i => basis (slots i)) =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x))
          (fun i => basis i) rmSlots := by
    have : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
    have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      simpa using (inferInstance : IsManifold I ∞ M)
    have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) (S.metric (t : Real)) basis horth
    have hfield := congrArg (fun T => T x (fun i => basis (slots i)))
      (metricTraceFirstTwoField_domDomCongr_frontExtendEquiv
        (I := I) (M := M) (s := 4) (s' := 4)
        (S.metric (t : Real)) curvatureSlotSwap
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2))
    change metricTraceFirstTwo0STensor (I := I) (S.metric (t : Real))
        ((Coordinates.Field.Tensor0SField.domDomCongr ∞
          (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2)) x)
        (fun i => basis (slots i)) =
      metricTraceFirstTwo0STensor (I := I) (S.metric (t : Real))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x)
        ((fun i => basis (slots i)) ∘ curvatureSlotSwap) at hfield
    rw [metricTrace0S2TensorInBasis_apply]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_apply, metricTrace0S2TensorInBasis_apply]
    rw [← hswapSlots]
    calc
      metricTrace0S2InBasis (I := I) basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
          ((Coordinates.Field.Tensor0SField.domDomCongr ∞
            (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2)) x)
          (fun i => basis (slots i))
          = metricTraceFirstTwo0SAt (I := I) (S.metric (t : Real))
              ((Coordinates.Field.Tensor0SField.domDomCongr ∞
                (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2)) x)
              (fun i => basis (slots i)) := by
            exact (metricTraceFirstTwo0SAt_eq_sum_basis (I := I)
              (S.metric (t : Real)) basis
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) hinv
              (T := (Coordinates.Field.Tensor0SField.domDomCongr ∞
                (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2)) x)
              (tail := fun i => basis (slots i))).symm
      _ = metricTraceFirstTwo0SAt (I := I) (S.metric (t : Real))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x)
              ((fun i => basis (slots i)) ∘ curvatureSlotSwap) := by
            rw [← metricTraceFirstTwo0STensor_apply,
              ← metricTraceFirstTwo0STensor_apply]
            exact hfield
      _ = metricTrace0S2InBasis (I := I) basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x)
              ((fun i => basis (slots i)) ∘ curvatureSlotSwap) := by
            exact metricTraceFirstTwo0SAt_eq_sum_basis (I := I)
              (S.metric (t : Real)) basis
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) hinv
              (T := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x)
              (tail := (fun i => basis (slots i)) ∘ curvatureSlotSwap)
      _ = metricTrace0S2InBasis (I := I) basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x)
              (fun i => basis ((fun q => slots (curvatureSlotSwap q)) i)) := by
            rfl
  have haction :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
          (hamiltonKField (I := I) S (t : Real) x) RicEnd
          (fun i => basis (slots i)) =
        (∑ p, RicComp a p * R p b d c) +
        (∑ p, RicComp b p * R a p d c) +
        (∑ p, RicComp c p * R a b d p) +
        (∑ p, RicComp d p * R a b p c) := by
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
          (hamiltonKField (I := I) S (t : Real) x) RicEnd) basis slots = _
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_covariantEndomorphismAction0S]
    unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray
    rw [Fin.sum_univ_four]
    simp only [RicEnd, LinearMap.coe_toContinuousLinearMap']
    simp_rw [ricciEnd_repr_orthonormal_matrix
      (I := I) (S.metric (t : Real)) basis horth Ric]
    simp only [hamiltonKField, Coordinates.Field.Tensor0SField.domDomCongr_apply,
      Tensor0SSpace.domDomCongr_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_apply,
      Function.update_apply, slots, R, RicComp]
    congr 1
  rw [← hslots]
  rw [add_apply, Tensor0SSpace.sub_apply,
    hamiltonTensor0SOfComponents_apply, hrough, haction]
  rw [hswapSlots, hRfun]
  change _ = hamiltonRmReactionComponent R a b d c
  have hreaction := hamiltonRmReact_add_ricci_contractions
    R RicComp hRm hTrace a b d c
  change _ = hamiltonRmReactionComponent R a b d c at hreaction
  linear_combination hreaction

omit [SigmaCompactSpace M] in
private theorem hamiltonM_fixedHeat_component
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    let Mdot := hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 2 → Fin n =>
        deriv (fun r : Real =>
          hamiltonMFamilyField (I := I) clock.origin r
            (S.metric r) x (fun i => basis (slots i))) clock.time)
    let derivs := TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (metricCov (I := I) (M := M) (S.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
      (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.metric clock.time))
    let Ric := metricRicci (I := I) (M := M)
      (S.metric clock.time) x
    let RicEnd := (ricciEndAt (I := I)
      (S.metric clock.time) Ric).toContinuousLinearMap
    (Mdot - metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) (derivs.nabla2A x) +
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.metric clock.time) x) RicEnd)
        (vec2 (I := I) (basis a) (basis b)) =
      hamiltonMEvolutionReactionComponent clock
        (fun i j k l => S.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => Ric (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.metric clock.time) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField
          (I := I) (S.metric clock.time) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => hamiltonDivPAt
          (I := I) (S.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j))) a b := by
  classical
  dsimp only
  let g := S.metric clock.time
  let Mfield := hamiltonMOriginField (I := I) clock.origin clock.time g
  let Ric := metricRicci (I := I) (M := M) g x
  let RicEnd := (ricciEndAt (I := I) g Ric).toContinuousLinearMap
  let A := basis a
  let B := basis b
  let RA := RicEnd A
  let RB := RicEnd B
  let moving : Real → Real := fun r =>
    hamiltonMFamilyField (I := I) clock.origin r
      (S.metric r) x
      (vec2 (I := I) (A + (r - clock.time) • RA)
        (B + (r - clock.time) • RB))
  have hmove := hamiltonMAt_hasDerivWithinAt_of_ricci_flow
    (I := I) S hS clock ht x basis horth a b
  dsimp only at hmove
  have hmoveAt := hmove.hasDerivAt (D.regular_mem_nhds ht)
  have hfun : moving = fun r : Real =>
      hamiltonDivPAt (I := I) (S.metric r) x
          (vec2 (I := I)
            (oneTimeUhlenbeckVector (I := I) g clock.time r A)
            (oneTimeUhlenbeckVector (I := I) g clock.time r B)) +
        hamiltonCurvatureRicciAt (I := I) (S.metric r) x
          (vec2 (I := I)
            (oneTimeUhlenbeckVector (I := I) g clock.time r A)
            (oneTimeUhlenbeckVector (I := I) g clock.time r B)) +
        (1 / (2 * (r - clock.origin))) *
          metricRicci (I := I) (M := M) (S.metric r) x
            (vec2 (I := I)
              (oneTimeUhlenbeckVector (I := I) g clock.time r A)
              (oneTimeUhlenbeckVector (I := I) g clock.time r B)) := by
    funext r
    simp only [moving, hamiltonMFamilyField, hamiltonMOriginField_apply,
      add_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', A, B, RA, RB, RicEnd, Ric, g,
      oneTimeUhlenbeckVector]
  have hmoving : HasDerivAt moving (deriv moving clock.time) clock.time := by
    rw [hfun]
    exact hmoveAt.congr_deriv hmoveAt.deriv.symm
  have hmovingDeriv := hmoveAt.deriv
  rw [← hfun] at hmovingDeriv
  have hfixedWithin := tensor02At_hasDerivWithinAt_of_affine_slots
    (I := I) (s := Set.univ)
    (fun r : Real =>
      hamiltonMFamilyField (I := I) clock.origin r
        (S.metric r) x)
    A B RA RB (deriv moving clock.time)
    (fun X Y =>
      (hamiltonMFamilyField_eval_continuousAt
        (I := I) S hS clock ht x X Y).continuousWithinAt)
    hmoving.hasDerivWithinAt
  have hfixed := hfixedWithin.hasDerivAt Filter.univ_mem
  have hfixedDeriv := hfixed.deriv
  have hMdot :
      hamiltonTensor0SOfComponents (I := I) basis
          (fun slots : Fin 2 → Fin n =>
            deriv (fun r : Real =>
              hamiltonMFamilyField (I := I) clock.origin r
                (S.metric r) x (fun i => basis (slots i))) clock.time)
          (vec2 (I := I) A B) =
        deriv (fun r : Real =>
          hamiltonMFamilyField (I := I) clock.origin r
            (S.metric r) x (vec2 (I := I) A B)) clock.time := by
    let slots : Fin 2 → Fin n := ![a, b]
    have hslots : (fun i => basis (slots i)) = vec2 (I := I) A B := by
      funext i
      fin_cases i <;> rfl
    rw [show vec2 (I := I) A B = fun i => basis (slots i) from hslots.symm,
      hamiltonTensor0SOfComponents_apply]
  have hrough := hamiltonMOriginField_rough_laplacian_component
    (I := I) clock.origin clock.time g x basis horth a b
  dsimp only at hrough
  have haction :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (Mfield x) RicEnd
          (vec2 (I := I) A B) =
        Mfield x (vec2 (I := I) RA B) +
          Mfield x (vec2 (I := I) A RB) := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S_apply, Fin.sum_univ_two]
    congr 1
    · apply congrArg (Mfield x)
      funext i
      fin_cases i <;> simp [A, B, RA, vec2, Function.update]
    · apply congrArg (Mfield x)
      funext i
      fin_cases i <;> simp [A, B, RB, vec2, Function.update]
  change
    (hamiltonTensor0SOfComponents (I := I) basis _ - _ + _)
        (vec2 (I := I) A B) = _
  rw [add_apply, Tensor0SSpace.sub_apply, hMdot,
    hrough, haction, hfixedDeriv, hmovingDeriv]
  simp only [Mfield, g, Ric, A, B, RA, RB, RicEnd,
    hamiltonMFamilyField]
  have helapsed : clock.time - clock.origin ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt clock.origin_lt_time)
  rw [show clock.elapsed = clock.time - clock.origin by rfl]
  field_simp [helapsed]
  ring

omit [CompleteSpace E] [FiniteDimensional Real E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0SSpace_product_finAddFlip_two
    {x : M} (A B : Tensor0SSpace 2 I x) :
    (A.product B).domDomCongr (finAddFlip (m := 2) (n := 2)) =
      B.product A := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply,
    Tensor0SSpace.product_apply, Tensor0SSpace.product_apply]
  have hleft0 :
      (fun i => v ((finAddFlip (m := 2) (n := 2)) i)) ∘ Fin.castAdd 2 =
        vec2 (I := I) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  have hleft1 :
      (fun i => v ((finAddFlip (m := 2) (n := 2)) i)) ∘ Fin.natAdd 2 =
        vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  have hright0 : v ∘ Fin.castAdd 2 = vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  have hright1 : v ∘ Fin.natAdd 2 = vec2 (I := I) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft0, hleft1, hright0, hright1, mul_comm]

omit [CompleteSpace E] [FiniteDimensional Real E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0SSpace_product_finAddFlip_one
    {x : M} (A B : Tensor0SSpace 1 I x) :
    (A.product B).domDomCongr (finAddFlip (m := 1) (n := 1)) =
      B.product A := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply,
    Tensor0SSpace.product_apply, Tensor0SSpace.product_apply]
  have hleft0 :
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) ∘ Fin.castAdd 1 =
        (fun _ : Fin 1 => v 1) := by
    funext i
    fin_cases i
    rfl
  have hleft1 :
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) ∘ Fin.natAdd 1 =
        (fun _ : Fin 1 => v 0) := by
    funext i
    fin_cases i
    rfl
  have hright0 : v ∘ Fin.castAdd 1 = (fun _ : Fin 1 => v 0) := by
    funext i
    fin_cases i
    rfl
  have hright1 : v ∘ Fin.natAdd 1 = (fun _ : Fin 1 => v 1) := by
    funext i
    fin_cases i
    rfl
  rw [hleft0, hleft1, hright0, hright1, mul_comm]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem inner0S_product_comm_two_of_finAddFlip
    {x : M} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (T : Tensor0SSpace 4 I x) (A B : Tensor0SSpace 2 I x)
    (hT : T.domDomCongr (finAddFlip (m := 2) (n := 2)) = T) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 4 T (A.product B) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 4 T (B.product A) := by
  have h := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_domDomCongr
    (I := I) g x basis hinv (finAddFlip (m := 2) (n := 2))
      T (A.product B)
  rw [hT, tensor0SSpace_product_finAddFlip_two] at h
  exact h.symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem inner0S_product_comm_one_of_finAddFlip
    {x : M} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (T : Tensor0SSpace 2 I x) (A B : Tensor0SSpace 1 I x)
    (hT : T.domDomCongr (finAddFlip (m := 1) (n := 1)) = T) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 T (A.product B) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 T (B.product A) := by
  have h := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_domDomCongr
    (I := I) g x basis hinv (finAddFlip (m := 1) (n := 1))
      T (A.product B)
  rw [hT, tensor0SSpace_product_finAddFlip_one] at h
  exact h.symm

omit [SigmaCompactSpace M] in
private theorem hamiltonKField_nabla_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TensorNabla.Iterated.TotalNabla0SRealizes 4 (S.connection t)
      (hamiltonKField (I := I) S t)
      (Coordinates.Field.Tensor0SField.domDomCongr ∞ (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap)
        (nablaRm04Field (I := I) S t)) := by
  exact TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr
    (I := I) (S.connection t) curvatureSlotSwap
      (S.rm04 t) (nablaRm04Field (I := I) S t)
      (nablaRm04Field_realizes (I := I) S t)

omit [SigmaCompactSpace M] in
private theorem hamiltonKField_nabla2_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TensorNabla.Iterated.TotalNabla0SRealizes 5 (S.connection t)
      (Coordinates.Field.Tensor0SField.domDomCongr ∞ (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap)
        (nablaRm04Field (I := I) S t))
      (Coordinates.Field.Tensor0SField.domDomCongr ∞
        (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2)) := by
  have hbase : TensorNabla.Iterated.TotalNabla0SRealizes 5 (S.connection t)
      (nablaRm04Field (I := I) S t)
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2) := by
    simpa [nablaRm04Field, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field] using
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S t 1)
  exact TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr
    (I := I) (S.connection t) (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap)
      (nablaRm04Field (I := I) S t)
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2) hbase

omit [SigmaCompactSpace M] in
private theorem hamilton_bianchi_trace_at_orthonormal
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    SecondBianchiAt (I := I) (nablaRm04Field (I := I) S t x) ∧
      NablaRmSymmAt (I := I) (nablaRm04Field (I := I) S t x) ∧
        NablaRicTraceAt (I := I) basis
          (fun i j => if i = j then (1 : Real) else 0)
          (nablaRm04Field (I := I) S t x)
          (metricNablaRic (I := I) (M := M) (S.metric t) x) := by
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
    (I := I) (S.metric t) basis horth
  simpa [nablaRm04Field, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricNablaRic, metricCov, metricRm04, metricRicci,
    DifferentialGeometry.Geometry.Curvature.metricCov,
    DifferentialGeometry.Geometry.Curvature.metricRm04,
    DifferentialGeometry.Geometry.Curvature.metricRicci] using
    (DifferentialGeometry.Geometry.Curvature.Metric.levi_civita_bianchi_trace_identities
      (I := I) (M := M) (S.metric t) basis
        (fun i j => if i = j then (1 : Real) else 0) hinv)

omit [SigmaCompactSpace M] in
private theorem hamilton_nabla_rm_components_pair_symm
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    ∀ e, Rm04PairSymm (fun a b c d =>
      nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d))) := by
  have hSymm := (hamilton_bianchi_trace_at_orthonormal
    (I := I) S t x basis horth).2.1
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    simpa only [vec5] using
      hSymm.2.1 (basis e) (basis b) (basis a) (basis c) (basis d)
  · intro a b c d
    simpa only [vec5] using
      hSymm.1 (basis e) (basis a) (basis b) (basis c) (basis d)
  · intro a b c d
    simpa only [vec5] using
      hSymm.2.2 (basis e) (basis a) (basis b) (basis c) (basis d)

omit [SigmaCompactSpace M] in
private theorem hamilton_rm_components_symm
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Rm04Symm (fun a b c d => S.rm04 (t : Real) x
      (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) := by
  have hRm13 := fun tau : Analysis.TimeInterval.RealTimeInterval.RegularTime D =>
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S (tau : Real)
  have hLower := fun
      (tau : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (y : M) =>
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04LowersRm13At (I := I) S (tau : Real) y
  have hInput := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_input_skew_regular
    (I := I) S S.rm13 S.rm04 hRm13 hLower t x
  have hOutput := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_output_skew_regular
    (I := I) S S.rm13 S.rm04 hRm13 hLower t x
  have hPair := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_pair_symm_regular
    (I := I) S S.rm13 S.rm04 hRm13 hLower t x
  have hFirst := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_first_bianchi_regular
    (I := I) S S.rm13 S.rm04 hRm13 hLower t x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l
    simpa only [vec4] using
      hInput (basis j) (basis i) (basis k) (basis l)
  · intro i j k l
    simpa only [vec4] using
      hOutput (basis i) (basis j) (basis k) (basis l)
  · intro i j k l
    simpa only [vec4] using
      hPair (basis i) (basis j) (basis k) (basis l)
  · intro i j k l
    simpa only [vec4] using
      hFirst (basis i) (basis j) (basis k) (basis l)

omit [SigmaCompactSpace M] in
private theorem hamilton_curvature_ricci_trace_components
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    curvatureRicciTraceComponents
      (fun a b c d => S.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun a b => metricRicci (I := I) (M := M)
        (S.metric (t : Real)) x
          (vec2 (I := I) (basis a) (basis b))) := by
  intro i j
  symm
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci] using
    (ricci_apply_eq_sum_riemannCurvature_diag_of_orthonormal
      (I := I) (S.metric (t : Real)) basis
      (S.ricci (t : Real)) (S.rm13 (t : Real)) (S.rm04 (t : Real))
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciTensorRealizesRm13Trace (I := I) S (t : Real))
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04LowersRm13At (I := I) S (t : Real) x) horth i j)

omit [SigmaCompactSpace M] in
private theorem hamilton_contracted_curvature_derivative_components
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    contractedCurvatureDerivativeComponents
      (fun e a b c d => nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)))
      (fun a b c => metricNablaRic (I := I) (M := M)
        (S.metric t) x
          (vec3 (I := I) (basis a) (basis b) (basis c))) := by
  intro p q r
  have hcore := hamilton_bianchi_trace_at_orthonormal
    (I := I) S t x basis horth
  have hDiv := curvature_divergence_eq_hamiltonP (I := I) basis
    (fun i j => if i = j then (1 : Real) else 0)
    (nablaRm04Field (I := I) S t x)
    (metricNablaRic (I := I) (M := M) (S.metric t) x)
    hcore.1 hcore.2.1 hcore.2.2 (basis r) (basis q) (basis p)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hamiltonP_apply] at hDiv
  rw [metricNablaRic_last_two_symm (I := I) (M := M)
      (S.metric t) x (basis q) (basis r) (basis p),
    metricNablaRic_last_two_symm (I := I) (M := M)
      (S.metric t) x (basis r) (basis q) (basis p)] at hDiv
  simpa only [vec3, vec5] using hDiv

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonBlock_scalar_row_sum
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (qK qP qM : Real → M → Real)
    (aK aP aM : Real)
    (hKtime : HasDerivAt (fun r : Real => qK r x)
      (deriv (fun r : Real => qK r x) t) t)
    (hPtime : HasDerivAt (fun r : Real => qP r x)
      (deriv (fun r : Real => qP r x) t) t)
    (hMtime : HasDerivAt (fun r : Real => qM r x)
      (deriv (fun r : Real => qM r x) t) t)
    (hKSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qK t))
    (hPSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qP t))
    (hMSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qM t))
    (hKheat : deriv (fun r : Real => qK r x) t -
      Family.laplacianAt (I := I) G t (qK t) x = aK)
    (hPheat : deriv (fun r : Real => qP r x) t -
      Family.laplacianAt (I := I) G t (qP t) x = aP)
    (hMheat : deriv (fun r : Real => qM r x) t -
      Family.laplacianAt (I := I) G t (qM t) x = aM) :
    let q := fun r y => qK r y + 2 * qP r y + qM r y
    HasDerivAt (fun r : Real => q r x) (deriv (fun r : Real => q r x) t) t ∧
      deriv (fun r : Real => q r x) t -
          Family.laplacianAt (I := I) G t (q t) x =
        aK + 2 * aP + aM := by
  dsimp only
  let q := fun r y => qK r y + 2 * qP r y + qM r y
  have htimeRaw := (hKtime.add (hPtime.const_mul 2)).add hMtime
  have htime' : HasDerivAt (fun r : Real => q r x)
      (deriv (fun r : Real => qK r x) t +
        2 * deriv (fun r : Real => qP r x) t +
          deriv (fun r : Real => qM r x) t) t := by
    have hfun :
        ((fun r : Real => qK r x) + fun r : Real => 2 * qP r x) +
            (fun r : Real => qM r x) =
          fun r : Real => q r x := by
      rfl
    rw [hfun] at htimeRaw
    exact htimeRaw
  have htime : HasDerivAt (fun r : Real => q r x)
      (deriv (fun r : Real => q r x) t) t :=
    htime'.congr_deriv htime'.deriv.symm
  refine ⟨htime, ?_⟩
  have hPScaledSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => 2 * qP t y) := by
    exact (contMDiff_const : ContMDiff I _ ∞
      (fun _ : M => (2 : Real))).mul hPSmooth
  have hlapP := Family.laplacianAt_smul (I := I) G t 2
    (hPSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hPSmooth x)
  have hlapKP := Family.laplacianAt_add (I := I) G t
    (hKSmooth.mdifferentiable (by simp))
    (hPScaledSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hKSmooth x)
    (gradientFun_mdiffAt (I := I) (G.metric t) hPScaledSmooth x)
  have hKPSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => qK t y + 2 * qP t y) :=
    hKSmooth.add hPScaledSmooth
  have hlapQ := Family.laplacianAt_add (I := I) G t
    (hKPSmooth.mdifferentiable (by simp))
    (hMSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hKPSmooth x)
    (gradientFun_mdiffAt (I := I) (G.metric t) hMSmooth x)
  have hlap : Family.laplacianAt (I := I) G t (q t) x =
      Family.laplacianAt (I := I) G t (qK t) x +
        2 * Family.laplacianAt (I := I) G t (qP t) x +
          Family.laplacianAt (I := I) G t (qM t) x := by
    rw [show q t = fun y : M =>
      (qK t y + 2 * qP t y) + qM t y by rfl, hlapQ]
    rw [hlapKP]
    have hlapP' : Family.laplacianAt (I := I) G t
        (fun y : M => 2 * qP t y) x =
          2 * Family.laplacianAt (I := I) G t (qP t) x := by
      change Family.laplacianAt (I := I) G t
          (fun y : M => 2 * qP t y) x = _ at hlapP
      exact hlapP
    rw [hlapP']
  rw [htime'.deriv, hlap]
  linear_combination hKheat + 2 * hPheat + hMheat

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem roughLap0STensor_eq_metricTrace0S2TensorInBasis_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} {s : Nat}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (T : Tensor0SSpace (s + 2) I x) :
    Geometry.Operator.roughLap0STensor (I := I) g T =
      metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) T := by
  ext tail
  rw [Geometry.Operator.roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal
        (I := I) g basis horth),
    metricTrace0S2TensorInBasis_apply]

omit [SigmaCompactSpace M] in
theorem hamiltonKField_nabla_curry_finAddFlip
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (e : Fin n) :
    let nablaK := Coordinates.Field.Tensor0SField.domDomCongr ∞
      (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap) (nablaRm04Field (I := I) S t)
    (tensor0SCurry (I := I) (M := M) 4 x (nablaK x) (basis e)).domDomCongr
        (finAddFlip (m := 2) (n := 2)) =
      tensor0SCurry (I := I) (M := M) 4 x (nablaK x) (basis e) := by
  dsimp only
  have hSymm := (hamilton_bianchi_trace_at_orthonormal
    (I := I) S t x basis horth).2.1
  ext v
  rw [Tensor0SSpace.domDomCongr_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons,
    Coordinates.Field.Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons, Tensor0SSpace.domDomCongr_apply]
  have hleft :
      (fun i => (Fin.cons (basis e)
        (fun j => v ((finAddFlip (m := 2) (n := 2)) j)) :
          Fin 5 → TangentSpace I x)
          ((TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap) i)) =
        vec5 (I := I) (basis e) (v 2) (v 3) (v 1) (v 0) := by
    funext i
    fin_cases i <;> rfl
  have hright :
      (fun i => (Fin.cons (basis e) v : Fin 5 → TangentSpace I x)
        ((TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap) i)) =
        vec5 (I := I) (basis e) (v 0) (v 1) (v 3) (v 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft, hright]
  calc
    nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 2) (v 3) (v 1) (v 0)) =
      nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 1) (v 0) (v 2) (v 3)) :=
      hSymm.2.2 (basis e) (v 2) (v 3) (v 1) (v 0)
    _ = -nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 0) (v 1) (v 2) (v 3)) :=
      hSymm.2.1 (basis e) (v 0) (v 1) (v 2) (v 3)
    _ = nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 0) (v 1) (v 3) (v 2)) := by
      rw [hSymm.1 (basis e) (v 0) (v 1) (v 2) (v 3)]
      ring

omit [SigmaCompactSpace M] in
private theorem hamiltonMOriginField_finAddFlip
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.metric clock.time) x).domDomCongr
        (finAddFlip (m := 1) (n := 1)) =
      hamiltonMOriginField (I := I) clock.origin clock.time
        (S.metric clock.time) x := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply]
  have hM := hamiltonMAt_symm
    (I := I) S clock x (v 1) (v 0)
  have hfield := hamiltonMField_apply (I := I) S hS clock ht x
  change hamiltonMField (I := I) clock (S.metric clock.time) x
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) =
    hamiltonMField (I := I) clock (S.metric clock.time) x v
  rw [hfield]
  have hleft :
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) =
        vec2 (I := I) (v 1) (v 0) := by
    funext i
    fin_cases i <;> rfl
  have hright : v = vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft, hright]
  exact hM

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def inner0SSquareFixedHeatAt
    {Idx : Type*} [Fintype Idx]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (t : Real) (x : M) {s : Nat}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (fixedHeatT : Tensor0SSpace (s + s) I x)
    (nablaT : Tensor0SSpace (s + s + 1) I x)
    (T : Tensor0SSpace (s + s) I x)
    (nablaA : Tensor0SSpace (s + 1) I x)
    (A : Tensor0SSpace s I x) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (s + s) fixedHeatT (A.product A) -
    4 * ∑ e : Idx,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (s + s)
        (tensor0SCurry (I := I) (M := M) (s + s) x nablaT (basis e))
        ((tensor0SCurry (I := I) (M := M) s x nablaA (basis e)).product A) -
    2 * ∑ e : Idx,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (s + s) T
        ((tensor0SCurry (I := I) (M := M) s x nablaA (basis e)).product
          (tensor0SCurry (I := I) (M := M) s x nablaA (basis e)))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def inner0SProductFixedHeatAt
    {Idx : Type*} [Fintype Idx]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (t : Real) (x : M) {p q : Nat}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (fixedHeatT : Tensor0SSpace (p + q) I x)
    (T : Tensor0SSpace (p + q) I x)
    (nablaT : Tensor0SSpace (p + q + 1) I x)
    (fixedHeatA : Tensor0SSpace p I x)
    (A : Tensor0SSpace p I x) (nablaA : Tensor0SSpace (p + 1) I x)
    (fixedHeatB : Tensor0SSpace q I x)
    (B : Tensor0SSpace q I x) (nablaB : Tensor0SSpace (q + 1) I x) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (p + q) fixedHeatT (A.product B) +
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (p + q) T (fixedHeatA.product B) +
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (p + q) T (A.product fixedHeatB) -
    2 * ∑ e : Idx,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (p + q)
        (tensor0SCurry (I := I) (M := M) (p + q) x nablaT (basis e))
        ((tensor0SCurry (I := I) (M := M) p x nablaA (basis e)).product B +
          A.product (tensor0SCurry (I := I) (M := M) q x nablaB (basis e))) -
    2 * ∑ e : Idx,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (p + q) T
        ((tensor0SCurry (I := I) (M := M) p x nablaA (basis e)).product
          (tensor0SCurry (I := I) (M := M) q x nablaB (basis e)))

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem inner0S_product_time_deriv_sub_laplacianAt_of_fixed_heats
    {p q : Nat} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (Q : Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (T : Real → Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q))
    (nablaT : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q + 1))
    (nabla2T : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q + 2))
    (A : Real → Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ p)
    (nablaA : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + 1))
    (nabla2A : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + 2))
    (B : Real → Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ q)
    (nablaB : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (q + 1))
    (nabla2B : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (q + 2))
    (Tdot : Tensor0SSpace (p + q) I x)
    (Adot : Tensor0SSpace p I x) (Bdot : Tensor0SSpace q I x)
    (fixedHeatT : Tensor0SSpace (p + q) I x)
    (fixedHeatA : Tensor0SSpace p I x) (fixedHeatB : Tensor0SSpace q I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (vec2 (I := I) X Y) = Q (vec2 (I := I) Y X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y = Q (vec2 (I := I) X Y))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hTtime : ∀ v : Fin (p + q) → TangentSpace I x,
      HasDerivAt (fun r : Real => T r x v) (Tdot v) t)
    (hAtime : ∀ v : Fin p → TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hBtime : ∀ v : Fin q → TangentSpace I x,
      HasDerivAt (fun r : Real => B r x v) (Bdot v) t)
    (hTfirst : TensorNabla.Iterated.TotalNabla0SRealizes (p + q) (G.connection t) (T t) nablaT)
    (hTsecond : TensorNabla.Iterated.TotalNabla0SRealizes (p + q + 1)
      (G.connection t) nablaT nabla2T)
    (hAfirst : TensorNabla.Iterated.TotalNabla0SRealizes p (G.connection t) (A t) nablaA)
    (hAsecond : TensorNabla.Iterated.TotalNabla0SRealizes (p + 1)
      (G.connection t) nablaA nabla2A)
    (hBfirst : TensorNabla.Iterated.TotalNabla0SRealizes q (G.connection t) (B t) nablaB)
    (hBsecond : TensorNabla.Iterated.TotalNabla0SRealizes (q + 1)
      (G.connection t) nablaB nabla2B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (G.connection t) (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hTheat : Tdot - metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2T x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (T t x) L = fixedHeatT)
    (hAheat : Adot - metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (A t x) L = fixedHeatA)
    (hBheat : Bdot - metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (B t x) L = fixedHeatB) :
    ∃ d : Real,
      HasDerivAt (fun r : Real => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric r) x (p + q)
        (T r x) ((A r x).product (B r x))) d t ∧
      d - Family.laplacianAt (I := I) G t (fun y =>
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) y (p + q)
          (T t y) ((A t y).product (B t y))) x =
        inner0SProductFixedHeatAt (I := I) G t x basis fixedHeatT
          (T t x) (nablaT x) fixedHeatA (A t x) (nablaA x)
          fixedHeatB (B t x) (nablaB x) := by
  obtain ⟨htime, hevolution⟩ :=
    inner0S_product_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I) (G := G) (t := t) (x := x)
      Q L T nablaT nabla2T A nablaA nabla2A B nablaB nabla2B
      Tdot Adot Bdot hQ hL hg hTtime hAtime hBtime hTfirst hTsecond
      hAfirst hAsecond hBfirst hBsecond hcov basis horth
  rw [hTheat, hAheat, hBheat] at hevolution
  refine ⟨_, htime, ?_⟩
  unfold inner0SProductFixedHeatAt
  exact hevolution

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem inner0S_square_time_deriv_sub_laplacianAt_of_fixed_heat_zero
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M} {s : Nat}
    (Q : Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (T : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (s + s))
    (nablaT : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + s + 1))
    (nabla2T : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + s + 2))
    (A : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (nablaA : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 1))
    (nabla2A : Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 2))
    (Tdot : Tensor0SSpace (s + s) I x)
    (Adot : Tensor0SSpace s I x)
    (fixedHeatT : Tensor0SSpace (s + s) I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (vec2 (I := I) X Y) = Q (vec2 (I := I) Y X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y = Q (vec2 (I := I) X Y))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hTtime : ∀ v : Fin (s + s) → TangentSpace I x,
      HasDerivAt (fun r : Real => T r x v) (Tdot v) t)
    (hAtime : ∀ v : Fin s → TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hTfirst : TensorNabla.Iterated.TotalNabla0SRealizes (s + s) (G.connection t) (T t) nablaT)
    (hTsecond : TensorNabla.Iterated.TotalNabla0SRealizes (s + s + 1)
      (G.connection t) nablaT nabla2T)
    (hAfirst : TensorNabla.Iterated.TotalNabla0SRealizes s (G.connection t) (A t) nablaA)
    (hAsecond : TensorNabla.Iterated.TotalNabla0SRealizes (s + 1)
      (G.connection t) nablaA nabla2A)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (G.connection t) (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hAheat : Adot - metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (A t x) L = 0)
    (hTheat : Tdot - metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2T x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (T t x) L = fixedHeatT)
    (hTflip : ∀ e : Idx,
      (tensor0SCurry (I := I) (M := M) (s + s) x (nablaT x) (basis e)).domDomCongr
          (finAddFlip (m := s) (n := s)) =
        tensor0SCurry (I := I) (M := M) (s + s) x (nablaT x) (basis e)) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric r) x (s + s)
          (T r x) ((A r x).product (A r x))) d t ∧
        d - Family.laplacianAt (I := I) G t (fun y =>
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) y (s + s)
            (T t y) ((A t y).product (A t y))) x =
          inner0SSquareFixedHeatAt (I := I) G t x basis fixedHeatT
            (nablaT x) (T t x) (nablaA x) (A t x) := by
  obtain ⟨htime, hevolution⟩ :=
    inner0S_product_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I) (G := G) (t := t) (x := x)
      Q L T nablaT nabla2T A nablaA nabla2A A nablaA nabla2A
      Tdot Adot Adot hQ hL hg hTtime hAtime hAtime
      hTfirst hTsecond hAfirst hAsecond hAfirst hAsecond hcov basis horth
  rw [hAheat, hTheat] at hevolution
  have hzeroProductLeft :
      (0 : Tensor0SSpace s I x).product (A t x) = 0 := by
    ext v
    simp [Tensor0SSpace.product_apply]
  have hzeroProductRight :
      (A t x).product (0 : Tensor0SSpace s I x) = 0 := by
    ext v
    simp [Tensor0SSpace.product_apply]
  have hinnerZero (C : Tensor0SSpace (s + s) I x) :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (s + s) C 0 = 0 := by
    simp [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner]
  rw [hzeroProductLeft, hzeroProductRight] at hevolution
  simp only [hinnerZero, add_zero] at hevolution
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
    (I := I) (G.metric t) basis horth
  have hcomm : ∀ e : Idx,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (s + s)
          (tensor0SCurry (I := I) (M := M) (s + s) x
            (nablaT x) (basis e))
          ((A t x).product
            (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e))) =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (G.metric t) x (s + s)
          (tensor0SCurry (I := I) (M := M) (s + s) x
            (nablaT x) (basis e))
          ((tensor0SCurry (I := I) (M := M) s x
            (nablaA x) (basis e)).product (A t x)) := by
    intro e
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_domDomCongr
      (I := I) (G.metric t) x basis hinv (finAddFlip (m := s) (n := s))
      (tensor0SCurry (I := I) (M := M) (s + s) x (nablaT x) (basis e))
      ((tensor0SCurry (I := I) (M := M) s x
        (nablaA x) (basis e)).product (A t x))
    rw [hTflip e] at h
    have hproduct :
        ((tensor0SCurry (I := I) (M := M) s x
            (nablaA x) (basis e)).product (A t x)).domDomCongr
            (finAddFlip (m := s) (n := s)) =
          (A t x).product
            (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e)) := by
      ext v
      simp only [Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply]
      have hleft0 :
          (fun i => v ((finAddFlip (m := s) (n := s)) i)) ∘ Fin.castAdd s =
            v ∘ Fin.natAdd s := by
        funext i
        simp only [Function.comp_apply, finAddFlip_apply_castAdd]
      have hleft1 :
          (fun i => v ((finAddFlip (m := s) (n := s)) i)) ∘ Fin.natAdd s =
            v ∘ Fin.castAdd s := by
        funext i
        simp only [Function.comp_apply, finAddFlip_apply_natAdd]
      rw [hleft0, hleft1, mul_comm]
    rw [hproduct] at h
    exact h
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_add_right] at htime
  simp_rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_add_right, hcomm] at hevolution
  rw [Finset.sum_add_distrib] at hevolution
  refine ⟨_, htime, ?_⟩
  unfold inner0SSquareFixedHeatAt
  linear_combination hevolution

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonKTestScalar
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (r : Real) (y : M) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric r) y 4
    (hamiltonKField (I := I) S r y) ((U r y).product (U r y))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonKTimeDerivativeAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 4 I x :=
  hamiltonTensor0SOfComponents (I := I) basis
    (fun slots : Fin 4 → Fin n =>
      let rmSlots := fun q : Fin 4 => slots (curvatureSlotSwap q)
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 x))
          (fun i => basis i) rmSlots +
        DifferentialGeometry.Geometry.Connection.hamiltonRmReact
          (fun q : Fin 4 → Fin n =>
            S.rm04 t x (fun p => basis (q p))) rmSlots)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonKNablaField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 5 :=
  Coordinates.Field.Tensor0SField.domDomCongr ∞ (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap)
    (nablaRm04Field (I := I) S t)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonKNabla2Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 6 :=
  Coordinates.Field.Tensor0SField.domDomCongr ∞
    (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv curvatureSlotSwap))
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2)

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonTestUNablaField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (U : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric t))
    (metricCov_smooth (I := I) (M := M) (S.metric t)) (U t)).nablaA

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonTestUNabla2Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (U : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric t))
    (metricCov_smooth (I := I) (M := M) (S.metric t)) (U t)).nabla2A

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonTestRicciAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M) : Tensor0SSpace 2 I x :=
  metricRicci (I := I) (M := M) (S.metric clock.time) x

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonTestRicciEndAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M) :
    TangentSpace I x →L[Real] TangentSpace I x :=
  (ricciEndAt (I := I) (S.metric clock.time)
    (hamiltonTestRicciAt (I := I) S clock x)).toContinuousLinearMap

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonKFixedHeatAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 4 I x :=
  hamiltonKTimeDerivativeAt (I := I) S clock.time x basis -
      metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
        (hamiltonKNabla2Field (I := I) S clock.time x) +
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
      (hamiltonKField (I := I) S clock.time x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
private noncomputable def hamiltonKTestScalarHeatAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (U : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) : Real :=
  inner0SSquareFixedHeatAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time x basis
    (hamiltonKFixedHeatAt (I := I) S clock x basis)
    (hamiltonKNablaField (I := I) S clock.time x)
    (hamiltonKField (I := I) S clock.time x)
    (hamiltonTestUNablaField (I := I) S clock.time U x) (U clock.time x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonTestUTimeAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (U : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    Tensor0SSpace 2 I x :=
  let g := S.metric clock.time
  Geometry.Operator.roughLap0STensor (I := I) g
      (hamiltonTestUNabla2Field (I := I) S clock.time U x) -
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (U clock.time x)
      (ricciEndAt (I := I) g
        (metricRicci (I := I) (M := M) g x)).toContinuousLinearMap

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonPTimeDerivativeAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 3 I x :=
  hamiltonTensor0SOfComponents (I := I) basis
    (fun slots : Fin 3 → Fin n =>
      deriv (fun r : Real => hamiltonPField (I := I) (S.metric r) x
        (fun i => basis (slots i))) t)

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonPNablaField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric t))
    (metricCov_smooth (I := I) (M := M) (S.metric t))
    (hamiltonPField (I := I) (S.metric t))).nablaA

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonPNabla2Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 5 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric t))
    (metricCov_smooth (I := I) (M := M) (S.metric t))
    (hamiltonPField (I := I) (S.metric t))).nabla2A

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonMTimeDerivativeAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 2 I x :=
  hamiltonTensor0SOfComponents (I := I) basis
    (fun slots : Fin 2 → Fin n =>
      deriv (fun r : Real => hamiltonMFamilyField (I := I) clock.origin r
        (S.metric r) x (fun i => basis (slots i))) clock.time)

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonMNablaField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
    (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
    (hamiltonMOriginField (I := I) clock.origin clock.time
      (S.metric clock.time))).nablaA

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonMNabla2Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
    (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
    (hamiltonMOriginField (I := I) clock.origin clock.time
      (S.metric clock.time))).nabla2A

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonTestWNablaField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
    (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
    (W clock.time)).nablaA

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonTestWNabla2Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
    (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
    (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
    (W clock.time)).nabla2A

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonTestWTimeAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    Tensor0SSpace 1 I x :=
  Geometry.Operator.roughLap0STensor (I := I) (S.metric clock.time)
      (hamiltonTestWNabla2Field (I := I) S clock W x) +
    (1 / clock.elapsed : Real) • W clock.time x -
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (W clock.time x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonPFixedHeatAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 3 I x :=
  hamiltonPTimeDerivativeAt (I := I) S clock.time x basis -
      metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
        (hamiltonPNabla2Field (I := I) S clock.time x) +
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
      (hamiltonPField (I := I) (S.metric clock.time) x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonMFixedHeatAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 2 I x :=
  hamiltonMTimeDerivativeAt (I := I) S clock x basis -
      metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
        (hamiltonMNabla2Field (I := I) S clock x) +
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
      (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.metric clock.time) x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
noncomputable def hamiltonPTestScalar
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (U : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (r : Real) (y : M) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric r) y 3
    (hamiltonPField (I := I) (S.metric r) y)
    ((U r y).product (W r y))

omit [CompleteSpace E] [SigmaCompactSpace M] in
private noncomputable def hamiltonPTestScalarHeatAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (U : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) : Real :=
  inner0SProductFixedHeatAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time x basis
    (hamiltonPFixedHeatAt (I := I) S clock x basis)
    (hamiltonPField (I := I) (S.metric clock.time) x)
    (hamiltonPNablaField (I := I) S clock.time x) 0
    (U clock.time x) (hamiltonTestUNablaField (I := I) S clock.time U x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (W clock.time x) (hamiltonTestWNablaField (I := I) S clock W x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
noncomputable def hamiltonMTestScalar
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (r : Real) (y : M) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric r) y 2
    (hamiltonMFamilyField (I := I) clock.origin r (S.metric r) y)
    ((W r y).product (W r y))

omit [CompleteSpace E] [SigmaCompactSpace M] in
private noncomputable def hamiltonMTestScalarHeatAt
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) : Real :=
  inner0SProductFixedHeatAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time x basis
    (hamiltonMFixedHeatAt (I := I) S clock x basis)
    (hamiltonMOriginField (I := I) clock.origin clock.time
      (S.metric clock.time) x)
    (hamiltonMNablaField (I := I) S clock x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (W clock.time x) (hamiltonTestWNablaField (I := I) S clock W x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (W clock.time x) (hamiltonTestWNablaField (I := I) S clock W x)

omit [SigmaCompactSpace M] in
private theorem hamiltonKTimeDerivativeAt_realizes
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    ∀ v : Fin 4 → TangentSpace I x,
      HasDerivAt (fun r : Real => hamiltonKField (I := I) S r x v)
        (hamiltonKTimeDerivativeAt (I := I) S clock.time x basis v) clock.time := by
  simpa only [hamiltonKTimeDerivativeAt] using
    (hamiltonKField_hasDerivAt (I := I) S hS
      ⟨clock.time, ht⟩ x basis horth)

omit [SigmaCompactSpace M] in
private theorem hamiltonPTimeDerivativeAt_realizes
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    ∀ v : Fin 3 → TangentSpace I x,
      HasDerivAt
        (fun r : Real => hamiltonPField (I := I) (S.metric r) x v)
        (hamiltonPTimeDerivativeAt (I := I) S clock.time x basis v) clock.time := by
  simpa only [hamiltonPTimeDerivativeAt] using
    (hamiltonPField_hasDerivAt (I := I) S hS ⟨clock.time, ht⟩ x basis)

omit [SigmaCompactSpace M] in
private theorem hamiltonMTimeDerivativeAt_realizes
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => hamiltonMFamilyField (I := I) clock.origin r
        (S.metric r) x v)
        (hamiltonMTimeDerivativeAt (I := I) S clock x basis v) clock.time := by
  simpa only [hamiltonMTimeDerivativeAt] using
    (hamiltonMFamilyField_hasDerivAt (I := I) S hS clock ht x basis horth)

omit [SigmaCompactSpace M] in
private theorem hamiltonKNablaField_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TensorNabla.Iterated.TotalNabla0SRealizes 4 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection t)
      (hamiltonKField (I := I) S t)
      (hamiltonKNablaField (I := I) S t) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonKNablaField] using
    (hamiltonKField_nabla_realizes (I := I) S t)

omit [SigmaCompactSpace M] in
private theorem hamiltonKNabla2Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TensorNabla.Iterated.TotalNabla0SRealizes 5 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection t)
      (hamiltonKNablaField (I := I) S t)
      (hamiltonKNabla2Field (I := I) S t) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonKNablaField,
    hamiltonKNabla2Field] using
    (hamiltonKField_nabla2_realizes (I := I) S t)

omit [SigmaCompactSpace M] in
private theorem hamiltonKNablaField_curry_finAddFlip
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) (e : Fin n) :
    (tensor0SCurry (I := I) (M := M) 4 x
      (hamiltonKNablaField (I := I) S t x) (basis e)).domDomCongr
        (finAddFlip (m := 2) (n := 2)) =
      tensor0SCurry (I := I) (M := M) 4 x
        (hamiltonKNablaField (I := I) S t x) (basis e) := by
  simpa only [hamiltonKNablaField] using
    (hamiltonKField_nabla_curry_finAddFlip
      (I := I) S t x basis horth e)

omit [SigmaCompactSpace M] in
theorem hamiltonTestUNablaField_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (U : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    TensorNabla.Iterated.TotalNabla0SRealizes 2 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection t) (U t)
      (hamiltonTestUNablaField (I := I) S t U) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonTestUNablaField] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric t))
      (metricCov_smooth (I := I) (M := M) (S.metric t)) (U t)).first

omit [SigmaCompactSpace M] in
theorem hamiltonTestUNabla2Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (U : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    TensorNabla.Iterated.TotalNabla0SRealizes 3 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection t)
      (hamiltonTestUNablaField (I := I) S t U)
      (hamiltonTestUNabla2Field (I := I) S t U) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonTestUNablaField,
    hamiltonTestUNabla2Field] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric t))
      (metricCov_smooth (I := I) (M := M) (S.metric t)) (U t)).second

omit [SigmaCompactSpace M] in
private theorem hamiltonPNablaField_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TensorNabla.Iterated.TotalNabla0SRealizes 3 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection t)
      (hamiltonPField (I := I) (S.metric t))
      (hamiltonPNablaField (I := I) S t) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonPNablaField] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric t))
      (metricCov_smooth (I := I) (M := M) (S.metric t))
      (hamiltonPField (I := I) (S.metric t))).first

omit [SigmaCompactSpace M] in
private theorem hamiltonPNabla2Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TensorNabla.Iterated.TotalNabla0SRealizes 4 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection t)
      (hamiltonPNablaField (I := I) S t)
      (hamiltonPNabla2Field (I := I) S t) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonPNablaField,
    hamiltonPNabla2Field] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric t))
      (metricCov_smooth (I := I) (M := M) (S.metric t))
      (hamiltonPField (I := I) (S.metric t))).second

omit [SigmaCompactSpace M] in
private theorem hamiltonMNablaField_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) :
    TensorNabla.Iterated.TotalNabla0SRealizes 2 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection clock.time)
      (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.metric clock.time)) (hamiltonMNablaField (I := I) S clock) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonMNablaField] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
      (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.metric clock.time))).first

omit [SigmaCompactSpace M] in
private theorem hamiltonMNabla2Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock) :
    TensorNabla.Iterated.TotalNabla0SRealizes 3 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection clock.time)
      (hamiltonMNablaField (I := I) S clock)
      (hamiltonMNabla2Field (I := I) S clock) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonMNablaField,
    hamiltonMNabla2Field] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
      (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.metric clock.time))).second

omit [SigmaCompactSpace M] in
theorem hamiltonTestWNablaField_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    TensorNabla.Iterated.TotalNabla0SRealizes 1 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection clock.time)
      (W clock.time) (hamiltonTestWNablaField (I := I) S clock W) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonTestWNablaField] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
      (W clock.time)).first

omit [SigmaCompactSpace M] in
theorem hamiltonTestWNabla2Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (clock : Analysis.Multilinear.Alternating.HarnackClock)
    (W : Real → Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    TensorNabla.Iterated.TotalNabla0SRealizes 2 ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection clock.time)
      (hamiltonTestWNablaField (I := I) S clock W)
      (hamiltonTestWNabla2Field (I := I) S clock W) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, hamiltonTestWNablaField,
    hamiltonTestWNabla2Field] using
    (TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) (metricCov (I := I) (M := M) (S.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
      (W clock.time)).second

omit [SigmaCompactSpace M] in
theorem hamiltonTestU_fixed_heat_zero
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    hamiltonTestUTimeAt (I := I) S clock x U -
        metricTrace0S2TensorInBasis (I := I) basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
          (hamiltonTestUNabla2Field (I := I) S clock.time U x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (U clock.time x)
        (ricciEndAt (I := I) (S.metric clock.time)
          (metricRicci (I := I) (M := M)
            (S.metric clock.time) x)).toContinuousLinearMap = 0 := by
  rw [← roughLap0STensor_eq_metricTrace0S2TensorInBasis_orthonormal
    (I := I) (S.metric clock.time) basis horth
      (hamiltonTestUNabla2Field (I := I) S clock.time U x)]
  simp only [hamiltonTestUTimeAt]
  abel

omit [SigmaCompactSpace M] in
theorem hamiltonTestW_fixed_heat
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (W : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    hamiltonTestWTimeAt (I := I) S clock x W -
        metricTrace0S2TensorInBasis (I := I) basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
          (hamiltonTestWNabla2Field (I := I) S clock W x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (W clock.time x)
        (hamiltonTestRicciEndAt (I := I) S clock x) =
      (1 / clock.elapsed : Real) • W clock.time x := by
  rw [← roughLap0STensor_eq_metricTrace0S2TensorInBasis_orthonormal
    (I := I) (S.metric clock.time) basis horth
      (hamiltonTestWNabla2Field (I := I) S clock W x)]
  simp only [hamiltonTestWTimeAt]
  abel

omit [SigmaCompactSpace M] in
private theorem hamiltonPFixedHeatAt_component
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPFixedHeatAt (I := I) S clock x basis
        (vec3 (I := I) (basis a) (basis b) (basis c)) =
      hamiltonPEvolutionReactionComponent
        (fun i j k l => S.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.metric clock.time) x
            (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S clock.time x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l)
            (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.metric clock.time) x
            (vec3 (I := I) (basis i) (basis j) (basis k))) a b c := by
  let slots : Fin 3 → Fin n := ![a, b, c]
  have hslots : (fun i => basis (slots i)) =
      vec3 (I := I) (basis a) (basis b) (basis c) := by
    funext i
    fin_cases i <;> rfl
  have htime :
      hamiltonPTimeDerivativeAt (I := I) S clock.time x basis
          (vec3 (I := I) (basis a) (basis b) (basis c)) =
        deriv (fun r : Real => hamiltonPField (I := I)
          (S.metric r) x
            (vec3 (I := I) (basis a) (basis b) (basis c))) clock.time := by
    rw [show vec3 (I := I) (basis a) (basis b) (basis c) =
      fun i => basis (slots i) from hslots.symm,
      hamiltonPTimeDerivativeAt, hamiltonTensor0SOfComponents_apply]
  rw [hamiltonPFixedHeatAt, add_apply,
    Tensor0SSpace.sub_apply, htime]
  simpa only [hamiltonPNabla2Field, hamiltonTestRicciEndAt,
    hamiltonTestRicciAt] using
    (hamiltonP_fixed_heat_component_of_ricci_flow
      (I := I) S hS ⟨clock.time, ht⟩ x basis horth a b c)

omit [SigmaCompactSpace M] in
private theorem hamiltonMFixedHeatAt_component
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonMFixedHeatAt (I := I) S clock x basis
        (vec2 (I := I) (basis a) (basis b)) =
      hamiltonMEvolutionReactionComponent clock
        (fun i j k l => S.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.metric clock.time) x
            (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.metric clock.time) x
            (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField
          (I := I) (S.metric clock.time) x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => hamiltonDivPAt
          (I := I) (S.metric clock.time) x
            (vec2 (I := I) (basis i) (basis j))) a b := by
  simpa only [hamiltonMFixedHeatAt, hamiltonMTimeDerivativeAt,
    hamiltonMNabla2Field, hamiltonTestRicciEndAt, hamiltonTestRicciAt] using
    (hamiltonM_fixedHeat_component
      (I := I) S hS clock ht x basis horth a b)

omit [SigmaCompactSpace M] in
theorem hamiltonTestRicciAt_symm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M) :
    ∀ X Y : TangentSpace I x,
      hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) X Y) =
        hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) Y X) := by
  intro X Y
  exact metricRicciAt_symm (I := I) (S.metric clock.time) x X Y

omit [SigmaCompactSpace M] in
theorem hamiltonTestRicciEndAt_inner
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M) :
    ∀ X Y : TangentSpace I x,
      (S.metric clock.time).inner x
          (hamiltonTestRicciEndAt (I := I) S clock x X) Y =
        hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) X Y) := by
  intro X Y
  exact ricciEnd_inner (I := I) (S.metric clock.time)
    (hamiltonTestRicciAt (I := I) S clock x) X Y

omit [SigmaCompactSpace M] in
theorem flowMetric_inner_hasDerivAt
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (S.metric r).inner x X Y)
        ((-2 : Real) *
          hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) X Y))
        clock.time := by
  intro X Y
  have hwithin := hS.equation ⟨clock.time, ht⟩ x X Y
  have hat := hwithin.hasDerivAt (D.regular_mem_nhds ht)
  simpa [hamiltonTestRicciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci,
    metricRicciAt] using hat

omit [SigmaCompactSpace M] [T2Space M] in
theorem flowG_connection_smooth
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).connection t) (∞ : WithTop ℕ∞) := by
  simpa [DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
    metricCov_smooth (I := I) (M := M) (S.metric t)

omit [SigmaCompactSpace M] in
private theorem hamiltonKFixedHeatAt_realizes
    {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    hamiltonKTimeDerivativeAt (I := I) S clock.time x basis -
        metricTrace0S2TensorInBasis (I := I) basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n))
          (hamiltonKNabla2Field (I := I) S clock.time x) +
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
        (hamiltonKField (I := I) S clock.time x)
        (hamiltonTestRicciEndAt (I := I) S clock x) =
      hamiltonKFixedHeatAt (I := I) S clock x basis := by
  rfl

omit [SigmaCompactSpace M] in
private theorem hamiltonK_test_tensor_scalar_evolution
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U r x v)
        (hamiltonTestUTimeAt (I := I) S clock x U v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real => hamiltonKTestScalar (I := I) S U r x)
          d clock.time ∧
        d - Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time
            (fun y => hamiltonKTestScalar (I := I) S U clock.time y) x =
          hamiltonKTestScalarHeatAt (I := I) S clock x basis U := by
  classical
  exact inner0S_square_time_deriv_sub_laplacianAt_of_fixed_heat_zero
      (I := I) (Idx := Fin n) (s := 2) (G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      (t := clock.time) (x := x)
      (hamiltonTestRicciAt (I := I) S clock x)
      (hamiltonTestRicciEndAt (I := I) S clock x)
      (fun r => hamiltonKField (I := I) S r)
      (hamiltonKNablaField (I := I) S clock.time)
      (hamiltonKNabla2Field (I := I) S clock.time) U
      (hamiltonTestUNablaField (I := I) S clock.time U)
      (hamiltonTestUNabla2Field (I := I) S clock.time U)
      (hamiltonKTimeDerivativeAt (I := I) S clock.time x basis)
      (hamiltonTestUTimeAt (I := I) S clock x U)
      (hamiltonKFixedHeatAt (I := I) S clock x basis)
      (hamiltonTestRicciAt_symm (I := I) S clock x)
      (hamiltonTestRicciEndAt_inner (I := I) S clock x)
      (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x)
      (hamiltonKTimeDerivativeAt_realizes (I := I) S hS clock ht x basis horth)
      hUtime (hamiltonKNablaField_realizes (I := I) S clock.time)
      (hamiltonKNabla2Field_realizes (I := I) S clock.time)
      (hamiltonTestUNablaField_realizes (I := I) S clock.time U)
      (hamiltonTestUNabla2Field_realizes (I := I) S clock.time U)
      (flowG_connection_smooth (I := I) S clock.time) basis horth
      (hamiltonTestU_fixed_heat_zero (I := I) S clock x basis horth U)
      (hamiltonKFixedHeatAt_realizes (I := I) S clock x basis)
      (hamiltonKNablaField_curry_finAddFlip
        (I := I) S clock.time x basis horth)

omit [SigmaCompactSpace M] in
private theorem hamiltonP_test_tensor_scalar_evolution
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U r x v)
        (hamiltonTestUTimeAt (I := I) S clock x U v) clock.time)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        (hamiltonTestWTimeAt (I := I) S clock x W v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        hamiltonPTestScalar (I := I) S U W r x) d clock.time ∧
      d - Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time
          (fun y => hamiltonPTestScalar (I := I) S U W clock.time y) x =
        hamiltonPTestScalarHeatAt (I := I) S clock x basis U W := by
  classical
  exact inner0S_product_time_deriv_sub_laplacianAt_of_fixed_heats
    (I := I) (p := 2) (q := 1) (Idx := Fin n)
    (G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (t := clock.time) (x := x)
    (hamiltonTestRicciAt (I := I) S clock x)
    (hamiltonTestRicciEndAt (I := I) S clock x)
    (fun r => hamiltonPField (I := I) (S.metric r))
    (hamiltonPNablaField (I := I) S clock.time)
    (hamiltonPNabla2Field (I := I) S clock.time) U
    (hamiltonTestUNablaField (I := I) S clock.time U)
    (hamiltonTestUNabla2Field (I := I) S clock.time U) W
    (hamiltonTestWNablaField (I := I) S clock W)
    (hamiltonTestWNabla2Field (I := I) S clock W)
    (hamiltonPTimeDerivativeAt (I := I) S clock.time x basis)
    (hamiltonTestUTimeAt (I := I) S clock x U)
    (hamiltonTestWTimeAt (I := I) S clock x W)
    (hamiltonPFixedHeatAt (I := I) S clock x basis) 0
    ((1 / clock.elapsed : Real) • W clock.time x)
    (hamiltonTestRicciAt_symm (I := I) S clock x)
    (hamiltonTestRicciEndAt_inner (I := I) S clock x)
    (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x)
    (hamiltonPTimeDerivativeAt_realizes
      (I := I) S hS clock ht x basis) hUtime hWtime
    (hamiltonPNablaField_realizes (I := I) S clock.time)
    (hamiltonPNabla2Field_realizes (I := I) S clock.time)
    (hamiltonTestUNablaField_realizes (I := I) S clock.time U)
    (hamiltonTestUNabla2Field_realizes (I := I) S clock.time U)
    (hamiltonTestWNablaField_realizes (I := I) S clock W)
    (hamiltonTestWNabla2Field_realizes (I := I) S clock W)
    (flowG_connection_smooth (I := I) S clock.time) basis horth rfl
    (hamiltonTestU_fixed_heat_zero (I := I) S clock x basis horth U)
    (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)

omit [SigmaCompactSpace M] in
private theorem hamiltonM_test_tensor_scalar_evolution
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (W : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        (hamiltonTestWTimeAt (I := I) S clock x W v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        hamiltonMTestScalar (I := I) S clock W r x) d clock.time ∧
      d - Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time
          (fun y => hamiltonMTestScalar (I := I) S clock W clock.time y) x =
        hamiltonMTestScalarHeatAt (I := I) S clock x basis W := by
  classical
  exact inner0S_product_time_deriv_sub_laplacianAt_of_fixed_heats
    (I := I) (p := 1) (q := 1) (Idx := Fin n)
    (G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (t := clock.time) (x := x)
    (hamiltonTestRicciAt (I := I) S clock x)
    (hamiltonTestRicciEndAt (I := I) S clock x)
    (fun r => hamiltonMFamilyField (I := I) clock.origin r
      (S.metric r))
    (hamiltonMNablaField (I := I) S clock)
    (hamiltonMNabla2Field (I := I) S clock) W
    (hamiltonTestWNablaField (I := I) S clock W)
    (hamiltonTestWNabla2Field (I := I) S clock W) W
    (hamiltonTestWNablaField (I := I) S clock W)
    (hamiltonTestWNabla2Field (I := I) S clock W)
    (hamiltonMTimeDerivativeAt (I := I) S clock x basis)
    (hamiltonTestWTimeAt (I := I) S clock x W)
    (hamiltonTestWTimeAt (I := I) S clock x W)
    (hamiltonMFixedHeatAt (I := I) S clock x basis)
    ((1 / clock.elapsed : Real) • W clock.time x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (hamiltonTestRicciAt_symm (I := I) S clock x)
    (hamiltonTestRicciEndAt_inner (I := I) S clock x)
    (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x)
    (hamiltonMTimeDerivativeAt_realizes
      (I := I) S hS clock ht x basis horth) hWtime hWtime
    (hamiltonMNablaField_realizes (I := I) S clock)
    (hamiltonMNabla2Field_realizes (I := I) S clock)
    (hamiltonTestWNablaField_realizes (I := I) S clock W)
    (hamiltonTestWNabla2Field_realizes (I := I) S clock W)
    (hamiltonTestWNablaField_realizes (I := I) S clock W)
    (hamiltonTestWNabla2Field_realizes (I := I) S clock W)
    (flowG_connection_smooth (I := I) S clock.time) basis horth rfl
    (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)
    (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)

omit [SigmaCompactSpace M] in
theorem hamilton_harnack_block_exact_evolution_of_tensor_test_jet
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {n : Nat}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U_tensor : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hUskew : ∀ X Y : TangentSpace I x,
      U_tensor clock.time x ![X, Y] = -U_tensor clock.time x ![Y, X])
    (hDW : TensorNabla.Iterated.totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.metric clock.time))
      (W clock.time) x = 0)
    (hDU : ∀ X Y Z : TangentSpace I x,
      TensorNabla.Iterated.totalNabla0SFun (I := I) (M := M) 2
          (metricCov (I := I) (M := M) (S.metric clock.time))
          (U_tensor clock.time) x ![X, Y, Z] =
        (1 / 2 : Real) *
            (metricRicci (I := I) (M := M) (S.metric clock.time) x
                ![X, Y] * W clock.time x (fun _ : Fin 1 => Z) -
              metricRicci (I := I) (M := M) (S.metric clock.time) x
                ![X, Z] * W clock.time x (fun _ : Fin 1 => Y)) +
          (1 / (4 * clock.elapsed) : Real) *
            ((S.metric clock.time).inner x X Y *
                W clock.time x (fun _ : Fin 1 => Z) -
              (S.metric clock.time).inner x X Z *
                W clock.time x (fun _ : Fin 1 => Y)))
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U_tensor r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
            (S.metric clock.time)
            ((TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
              (I := I)
              (metricCov (I := I) (M := M) (S.metric clock.time))
              (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
              (U_tensor clock.time)).nabla2A x) -
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (U_tensor clock.time x)
            (ricciEndAt (I := I) (S.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
              (S.metric clock.time)
              ((TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
                (I := I)
                (metricCov (I := I) (M := M) (S.metric clock.time))
                (metricCov_smooth (I := I) (M := M) (S.metric clock.time))
                (W clock.time)).nabla2A x) +
            (1 / clock.elapsed : Real) • W clock.time x -
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) (W clock.time x)
            (ricciEndAt (I := I) (S.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time) :
    let q := fun r y =>
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric r) y 4
          (Coordinates.Field.Tensor0SField.domDomCongr ∞ curvatureSlotSwap
            (S.rm04 r) y)
          ((U_tensor r y).product (U_tensor r y)) +
        2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric r) y 3
          (hamiltonPField (I := I) (S.metric r) y)
          ((U_tensor r y).product (W r y)) +
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric r) y 2
          (hamiltonMOriginField (I := I) clock.origin r
            (S.metric r) y)
          ((W r y).product (W r y))
    HasDerivAt (fun r : Real => q r x)
        (deriv (fun r : Real => q r x) clock.time) clock.time ∧
      deriv (fun r : Real => q r x) clock.time -
          Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time
            (q clock.time) x =
        hamiltonBlockJ
            (fun a b c d => S.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
            (fun a b c => hamiltonPField (I := I)
              (S.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
              (S.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b)))
            (fun a b => U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)))
            (fun a => W clock.time x (fun _ : Fin 1 => basis a)) +
          hamiltonBlockSigmaSquare
            (fun a b c d => S.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
            (fun a b c => hamiltonPField (I := I)
              (S.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (fun a b => U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)))
            (fun a => W clock.time x (fun _ : Fin 1 => basis a)) := by
  classical
  dsimp only
  obtain ⟨dK, hKtimeRaw, hKheat⟩ :=
    hamiltonK_test_tensor_scalar_evolution
      (I := I) S hS clock ht x basis horth U_tensor hUtime
  have hKtime := hKtimeRaw.congr_deriv hKtimeRaw.deriv.symm
  rw [← hKtimeRaw.deriv] at hKheat
  obtain ⟨dP, hPtimeRaw, hPheat⟩ :=
    hamiltonP_test_tensor_scalar_evolution
      (I := I) S hS clock ht x basis horth U_tensor W hUtime hWtime
  have hPtime := hPtimeRaw.congr_deriv hPtimeRaw.deriv.symm
  rw [← hPtimeRaw.deriv] at hPheat
  obtain ⟨dM, hMtimeRaw, hMheat⟩ :=
    hamiltonM_test_tensor_scalar_evolution
      (I := I) S hS clock ht x basis horth W hWtime
  have hMtime := hMtimeRaw.congr_deriv hMtimeRaw.deriv.symm
  rw [← hMtimeRaw.deriv] at hMheat
  have hKSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (hamiltonKTestScalar (I := I) S U_tensor clock.time) := by
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric clock.time) y 4
        (hamiltonKField (I := I) S clock.time y)
        ((U_tensor clock.time y).product (U_tensor clock.time y)))
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.metric clock.time)
        (hamiltonKField (I := I) S clock.time)
        (U_tensor clock.time) (U_tensor clock.time))
  have hPSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (hamiltonPTestScalar (I := I) S U_tensor W clock.time) := by
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric clock.time) y 3
        (hamiltonPField (I := I) (S.metric clock.time) y)
        ((U_tensor clock.time y).product (W clock.time y)))
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.metric clock.time)
        (hamiltonPField (I := I) (S.metric clock.time))
        (U_tensor clock.time) (W clock.time))
  have hMSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (hamiltonMTestScalar (I := I) S clock W clock.time) := by
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric clock.time) y 2
        (hamiltonMOriginField (I := I) clock.origin clock.time
          (S.metric clock.time) y)
        ((W clock.time y).product (W clock.time y)))
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.metric clock.time)
        (hamiltonMOriginField (I := I) clock.origin clock.time
          (S.metric clock.time))
        (W clock.time) (W clock.time))
  have hrows := hamiltonBlock_scalar_row_sum
    (I := I) (G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (t := clock.time) (x := x)
    (hamiltonKTestScalar (I := I) S U_tensor)
    (hamiltonPTestScalar (I := I) S U_tensor W)
    (hamiltonMTestScalar (I := I) S clock W)
    (hamiltonKTestScalarHeatAt (I := I) S clock x basis U_tensor)
    (hamiltonPTestScalarHeatAt (I := I) S clock x basis U_tensor W)
    (hamiltonMTestScalarHeatAt (I := I) S clock x basis W)
    hKtime hPtime hMtime hKSmooth hPSmooth hMSmooth hKheat hPheat hMheat
  constructor
  · change HasDerivAt (fun r : Real =>
      hamiltonKTestScalar (I := I) S U_tensor r x +
        2 * hamiltonPTestScalar (I := I) S U_tensor W r x +
        hamiltonMTestScalar (I := I) S clock W r x)
      (deriv (fun r : Real =>
        hamiltonKTestScalar (I := I) S U_tensor r x +
          2 * hamiltonPTestScalar (I := I) S U_tensor W r x +
          hamiltonMTestScalar (I := I) S clock W r x) clock.time) clock.time
    exact hrows.1
  · change deriv (fun r : Real =>
        hamiltonKTestScalar (I := I) S U_tensor r x +
          2 * hamiltonPTestScalar (I := I) S U_tensor W r x +
          hamiltonMTestScalar (I := I) S clock W r x) clock.time -
        Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time
          (fun y =>
            hamiltonKTestScalar (I := I) S U_tensor clock.time y +
              2 * hamiltonPTestScalar (I := I) S U_tensor W clock.time y +
              hamiltonMTestScalar (I := I) S clock W clock.time y) x = _
    calc
      _ = hamiltonKTestScalarHeatAt (I := I) S clock x basis U_tensor +
          2 * hamiltonPTestScalarHeatAt
            (I := I) S clock x basis U_tensor W +
          hamiltonMTestScalarHeatAt (I := I) S clock x basis W := hrows.2
      _ = hamiltonBlockRawProduct
          (fun a b c d => hamiltonKField (I := I) S clock.time x
            (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
          (fun a b c => hamiltonPField (I := I)
            (S.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c)))
          (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
            (S.metric clock.time) x
              (vec2 (I := I) (basis a) (basis b)))
          (fun a b c d => hamiltonKFixedHeatAt (I := I) S clock x basis
            (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
          (fun a b c => hamiltonPFixedHeatAt (I := I) S clock x basis
            (vec3 (I := I) (basis a) (basis b) (basis c)))
          (fun a b => hamiltonMFixedHeatAt (I := I) S clock x basis
            (vec2 (I := I) (basis a) (basis b)))
          (fun e a b c d => hamiltonKNablaField (I := I) S clock.time x
            (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)))
          (fun e a b c => hamiltonPNablaField (I := I) S clock.time x
            (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)))
          (fun e a b => hamiltonTestUNablaField
            (I := I) S clock.time U_tensor x
              (vec3 (I := I) (basis e) (basis a) (basis b)))
          (fun a => ((1 / clock.elapsed : Real) • W clock.time x)
            (fun _ : Fin 1 => basis a))
          (fun a b => U_tensor clock.time x
            (vec2 (I := I) (basis a) (basis b)))
          (fun a => W clock.time x (fun _ : Fin 1 => basis a)) := by
        have hWNabla :
            hamiltonTestWNablaField (I := I) S clock W x = 0 := by
          simpa only [hamiltonTestWNablaField,
            TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection,
            TensorNabla.Iterated.totalNabla0S_apply] using hDW
        have hWcurry (e : Fin n) :
            tensor0SCurry (I := I) (M := M) 1 x
                (hamiltonTestWNablaField (I := I) S clock W x) (basis e) = 0 := by
          rw [hWNabla]
          ext v
          simp
        have hzeroProductLeft {p q : Nat}
            (A : Tensor0SSpace q I x) :
            (0 : Tensor0SSpace p I x).product A = 0 := by
          ext v
          simp [Tensor0SSpace.product_apply]
        have hzeroProductRight {p q : Nat}
            (A : Tensor0SSpace p I x) :
            A.product (0 : Tensor0SSpace q I x) = 0 := by
          ext v
          simp [Tensor0SSpace.product_apply]
        have hinnerZero {s : Nat} (A : Tensor0SSpace s I x) :
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric clock.time) x s A 0 = 0 := by
          simp [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner]
        have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
          (I := I) (S.metric clock.time) basis horth
        have hMcomm := inner0S_product_comm_one_of_finAddFlip
          (I := I) (S.metric clock.time) basis hinv
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.metric clock.time) x)
          ((1 / clock.elapsed : Real) • W clock.time x) (W clock.time x)
          (hamiltonMOriginField_finAddFlip
            (I := I) S hS clock ht x)
        rw [hamiltonBlockRawProduct_eq_inner0S
          (I := I) (S.metric clock.time) basis horth]
        unfold hamiltonKTestScalarHeatAt hamiltonPTestScalarHeatAt
          hamiltonMTestScalarHeatAt inner0SSquareFixedHeatAt
          inner0SProductFixedHeatAt
        simp only [DifferentialGeometry.Geometry.Metric.Family.flowG, Nat.reduceAdd]
        simp only [hWcurry, hzeroProductLeft, hzeroProductRight,
          add_zero, hinnerZero, Finset.sum_const_zero,
          mul_zero, sub_zero]
        rw [← hMcomm]
        ring
      _ = hamiltonBlockJ
            (fun a b c d => S.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
            (fun a b c => hamiltonPField (I := I)
              (S.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
              (S.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b)))
            (fun a b => U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)))
            (fun a => W clock.time x (fun _ : Fin 1 => basis a)) +
          hamiltonBlockSigmaSquare
            (fun a b c d => S.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
            (fun a b c => hamiltonPField (I := I)
              (S.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (fun a b => U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)))
            (fun a => W clock.time x (fun _ : Fin 1 => basis a)) := by
        let R : Fin n → Fin n → Fin n → Fin n → Real := fun a b c d =>
          S.rm04 clock.time x
            (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))
        let Ric : Fin n → Fin n → Real := fun a b =>
          metricRicci (I := I) (M := M) (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b))
        let nablaR : Fin n → Fin n → Fin n → Fin n → Fin n → Real :=
          fun e a b c d => nablaRm04Field (I := I) S clock.time x
            (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d))
        let nablaRic : Fin n → Fin n → Fin n → Real := fun a b c =>
          metricNablaRic (I := I) (M := M) (S.metric clock.time) x
            (vec3 (I := I) (basis a) (basis b) (basis c))
        let nablaP : Fin n → Fin n → Fin n → Fin n → Real := fun e a b c =>
          hamiltonNablaPField (I := I) (S.metric clock.time) x
            (vec4 (I := I) (basis e) (basis a) (basis b) (basis c))
        let nablaM : Fin n → Fin n → Fin n → Real := fun e a b =>
          hamiltonMNablaField (I := I) S clock x
            (vec3 (I := I) (basis e) (basis a) (basis b))
        let Uc : Fin n → Fin n → Real := fun a b =>
          U_tensor clock.time x (vec2 (I := I) (basis a) (basis b))
        let Wc : Fin n → Real := fun a =>
          W clock.time x (fun _ : Fin 1 => basis a)
        have hRm : Rm04Symm R := by
          simpa only [R] using
            (hamilton_rm_components_symm
              (I := I) S ⟨clock.time, ht⟩ x basis)
        have hNablaRm : ∀ e, Rm04PairSymm (nablaR e) := by
          simpa only [nablaR] using
            (hamilton_nabla_rm_components_pair_symm
              (I := I) S clock.time x basis horth)
        have hRic : ∀ a b, Ric a b = Ric b a := by
          intro a b
          exact metricRicciAt_symm (I := I) (S.metric clock.time) x
            (basis a) (basis b)
        have hNablaRic : ∀ a b c, nablaRic a b c = nablaRic a c b := by
          intro a b c
          exact metricNablaRic_last_two_symm
            (I := I) (M := M) (S.metric clock.time) x
              (basis a) (basis b) (basis c)
        have hTrace : curvatureRicciTraceComponents R Ric := by
          simpa only [R, Ric] using
            (hamilton_curvature_ricci_trace_components
              (I := I) S ⟨clock.time, ht⟩ x basis horth)
        have hContract :
            contractedCurvatureDerivativeComponents nablaR nablaRic := by
          simpa only [nablaR, nablaRic] using
            (hamilton_contracted_curvature_derivative_components
              (I := I) S clock.time x basis horth)
        have hNablaPSkew : ∀ e a b c,
            nablaP e a b c = -nablaP e b a c := by
          intro e a b c
          simp only [nablaP, hamiltonNablaPField_apply]
          ring
        have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
          (I := I) (S.metric clock.time) basis horth
        have hdiv (a b : Fin n) :
            hamiltonDivPAt (I := I) (S.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b)) =
              ∑ e, nablaP e e a b := by
          have h := hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
            (I := I) (S.metric clock.time) basis
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) hinv (basis a) (basis b)
          simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
          simpa only [nablaP] using h
        have hdivfun :
            (fun a b => ∑ e, nablaP e e a b) =
              fun a b => hamiltonDivPAt (I := I)
                (S.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b)) := by
          funext a b
          exact (hdiv a b).symm
        have hMfield :
            hamiltonMOriginField (I := I) clock.origin clock.time
                (S.metric clock.time) x =
              hamiltonMAt (I := I) clock (S.metric clock.time) x := by
          simpa only [hamiltonMField] using
            (hamiltonMField_apply (I := I) S hS clock ht x)
        have hMcomponent (a b : Fin n) :
            hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) a b =
              hamiltonMOriginField (I := I) clock.origin clock.time
                (S.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b)) := by
          rw [hdivfun]
          have hRmetric : R = fun i j k l =>
              metricRm04 (I := I) (M := M) (S.metric clock.time) x
                (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)) := by
            rfl
          have hRicmetric : Ric = fun i j =>
              metricRicci (I := I) (M := M) (S.metric clock.time) x
                (vec2 (I := I) (basis i) (basis j)) := by
            rfl
          have hDivmetric :
              (fun i j => hamiltonDivPAt (I := I)
                (S.metric clock.time) x
                  (vec2 (I := I) (basis i) (basis j))) =
                fun i j => hamiltonDivPAt (I := I)
                  (S.metric clock.time) x
                    (vec2 (I := I) (basis i) (basis j)) := by
            rfl
          have hcanon := hamiltonMComponent_eq_hamiltonMAt_orthonormal
            (I := I) S hS clock ht x basis horth a b
          have happ := congrArg (fun T : Tensor0SSpace 2 I x =>
            T (vec2 (I := I) (basis a) (basis b))) hMfield
          rw [hRmetric, hRicmetric, hDivmetric]
          exact hcanon.trans happ.symm
        have hM : ∀ a b,
            hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) a b =
              hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) b a := by
          intro a b
          rw [hMcomponent, hMcomponent]
          have hab := congrArg (fun T : Tensor0SSpace 2 I x =>
            T (vec2 (I := I) (basis a) (basis b))) hMfield
          have hba := congrArg (fun T : Tensor0SSpace 2 I x =>
            T (vec2 (I := I) (basis b) (basis a))) hMfield
          exact hab.trans ((hamiltonMAt_symm
            (I := I) S clock x (basis a) (basis b)).trans hba.symm)
        have hU : ∀ a b, Uc a b = -Uc b a := by
          intro a b
          change U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)) =
            -U_tensor clock.time x
              (vec2 (I := I) (basis b) (basis a))
          have hv (X Y : TangentSpace I x) :
              vec2 (I := I) X Y = ![X, Y] := by
            funext i
            fin_cases i <;> rfl
          simpa only [hv] using hUskew (basis a) (basis b)
        have hKcomp (a b c d : Fin n) :
            hamiltonKField (I := I) S clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
              R a b d c := by
          simp only [hamiltonKField, R, Coordinates.Field.Tensor0SField.domDomCongr_apply,
            Tensor0SSpace.domDomCongr_apply]
          congr 1
          funext i
          fin_cases i <;> rfl
        have hPcomp (a b c : Fin n) :
            hamiltonPField (I := I) (S.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)) =
              hamiltonPComponent nablaRic a b c := by
          simp only [hamiltonPField_apply, hamiltonPAt_apply,
            hamiltonPComponent, nablaRic]
        have hLKcomp (a b c d : Fin n) :
            hamiltonKFixedHeatAt (I := I) S clock x basis
                (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
              hamiltonRmReactionComponent R a b d c := by
          simpa only [hamiltonKFixedHeatAt, hamiltonKTimeDerivativeAt,
            hamiltonKNabla2Field, hamiltonTestRicciEndAt,
            hamiltonTestRicciAt, R] using
            (hamiltonK_fixedHeat_component
              (I := I) S ⟨clock.time, ht⟩ x basis horth hRm hTrace a b c d)
        have hLPcomp (a b c : Fin n) :
            hamiltonPFixedHeatAt (I := I) S clock x basis
                (vec3 (I := I) (basis a) (basis b) (basis c)) =
              hamiltonPEvolutionReactionComponent
                R Ric nablaR nablaRic a b c := by
          simpa only [R, Ric, nablaR, nablaRic] using
            (hamiltonPFixedHeatAt_component
              (I := I) S hS clock ht x basis horth a b c)
        have hLMcomp (a b : Fin n) :
            hamiltonMFixedHeatAt (I := I) S clock x basis
                (vec2 (I := I) (basis a) (basis b)) =
              hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
                (fun i j => ∑ e, nablaP e e i j) a b := by
          rw [hdivfun]
          simpa only [R, Ric, nablaRic, nablaP] using
            (hamiltonMFixedHeatAt_component
              (I := I) S hS clock ht x basis horth a b)
        have hDKcomp (e a b c d : Fin n) :
            hamiltonKNablaField (I := I) S clock.time x
                (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)) =
              nablaR e a b d c := by
          simp only [hamiltonKNablaField, nablaR,
            Coordinates.Field.Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
          congr 1
          funext i
          fin_cases i <;> rfl
        have hPNabla :
            hamiltonPNablaField (I := I) S clock.time =
              hamiltonNablaPField (I := I) (S.metric clock.time) := by
          rfl
        have hDPcomp (e a b c : Fin n) :
            hamiltonPNablaField (I := I) S clock.time x
                (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)) =
              nablaP e a b c := by
          rw [hPNabla]
        have hDUcomp (e a b : Fin n) :
            hamiltonTestUNablaField (I := I) S clock.time U_tensor x
                (vec3 (I := I) (basis e) (basis a) (basis b)) =
              hamiltonTestJetDerivU clock Ric
                (fun i j => if i = j then (1 : Real) else 0) Wc e a b := by
          change TensorNabla.Iterated.totalNabla0SFun (I := I) (M := M) 2
              (metricCov (I := I) (M := M) (S.metric clock.time))
              (U_tensor clock.time) x
                (vec3 (I := I) (basis e) (basis a) (basis b)) = _
          have hslots : vec3 (I := I) (basis e) (basis a) (basis b) =
              ![basis e, basis a, basis b] := by
            funext i
            fin_cases i <;> rfl
          rw [hslots]
          rw [hDU]
          simp only [hamiltonTestJetDerivU, Ric, Wc, horth]
          have hslotsEA : vec2 (I := I) (basis e) (basis a) =
              ![basis e, basis a] := by
            funext i
            fin_cases i <;> rfl
          have hslotsEB : vec2 (I := I) (basis e) (basis b) =
              ![basis e, basis b] := by
            funext i
            fin_cases i <;> rfl
          rw [← hslotsEA, ← hslotsEB]
        have hLWcomp (a : Fin n) :
            ((1 / clock.elapsed : Real) • W clock.time x)
                (fun _ : Fin 1 => basis a) =
              (1 / clock.elapsed) * Wc a := by
          simp only [Tensor0SSpace.smul_apply, smul_eq_mul, Wc]
        have hraw :
            hamiltonBlockRawProduct
                (fun a b c d => hamiltonKField (I := I) S clock.time x
                  (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
                (fun a b c => hamiltonPField (I := I)
                  (S.metric clock.time) x
                    (vec3 (I := I) (basis a) (basis b) (basis c)))
                (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
                  (S.metric clock.time) x
                    (vec2 (I := I) (basis a) (basis b)))
                (fun a b c d => hamiltonKFixedHeatAt
                  (I := I) S clock x basis
                    (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
                (fun a b c => hamiltonPFixedHeatAt (I := I) S clock x basis
                  (vec3 (I := I) (basis a) (basis b) (basis c)))
                (fun a b => hamiltonMFixedHeatAt (I := I) S clock x basis
                  (vec2 (I := I) (basis a) (basis b)))
                (fun e a b c d => hamiltonKNablaField
                  (I := I) S clock.time x
                    (vec5 (I := I) (basis e) (basis a) (basis b)
                      (basis c) (basis d)))
                (fun e a b c => hamiltonPNablaField
                  (I := I) S clock.time x
                    (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)))
                (fun e a b => hamiltonTestUNablaField
                  (I := I) S clock.time U_tensor x
                    (vec3 (I := I) (basis e) (basis a) (basis b)))
                (fun a => ((1 / clock.elapsed : Real) • W clock.time x)
                  (fun _ : Fin 1 => basis a)) Uc Wc =
              hamiltonBlockRawProduct
                (fun a b c d => R a b d c) (hamiltonPComponent nablaRic)
                (hamiltonMComponent clock R Ric
                  (fun i j => ∑ e, nablaP e e i j))
                (fun a b c d => hamiltonRmReactionComponent R a b d c)
                (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
                (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
                  (fun i j => ∑ e, nablaP e e i j))
                (fun e a b c d => nablaR e a b d c) nablaP
                (hamiltonTestJetDerivU clock Ric
                  (fun i j => if i = j then (1 : Real) else 0) Wc)
                (fun a => (1 / clock.elapsed) * Wc a) Uc Wc := by
          simp_rw [hKcomp, hPcomp, ← hMcomponent, hLKcomp, hLPcomp,
            hLMcomp, hDKcomp, hDPcomp, hDUcomp, hLWcomp]
        rw [hraw]
        have hheatRaw := hamiltonBlock_heat_product_eq_raw
          (fun a b c d => R a b d c) (hamiltonPComponent nablaRic)
          (hamiltonMComponent clock R Ric (fun i j => ∑ e, nablaP e e i j))
          (fun a b c d => hamiltonRmReactionComponent R a b d c)
          (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
          (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
            (fun i j => ∑ e, nablaP e e i j))
          (fun e a b c d => nablaR e a b d c) nablaP nablaM
          (hamiltonTestJetDerivU clock Ric
            (fun i j => if i = j then (1 : Real) else 0) Wc)
          (fun _ => 0) (fun _ _ => 0)
          (fun a => (1 / clock.elapsed) * Wc a) Uc Wc
          (by simp) (by simp) hM
        rw [← hheatRaw]
        have hblock := hamiltonBlock_heat_product_eq_j_add_sigma_square
          clock R Ric nablaR nablaRic nablaP nablaM Uc Wc hRm hNablaRm
          hRic hNablaRic hTrace hContract hNablaPSkew hM hU
        rw [hblock]
        have hPfun : hamiltonPComponent nablaRic = fun a b c =>
            hamiltonPField (I := I) (S.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c)) := by
          funext a b c
          exact (hPcomp a b c).symm
        have hMfun :
            hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) =
              fun a b => hamiltonMOriginField (I := I)
                clock.origin clock.time (S.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b)) := by
          funext a b
          exact hMcomponent a b
        rw [hPfun, hMfun]

omit [FiniteDimensional Real E] in
def tensor0SOneFormToStrongDual {x : M}
    (W : Tensor0SSpace 1 I x) : StrongDual Real (TangentSpace I x) :=
  (continuousMultilinearCurryFin0 Real (TangentSpace I x) Real).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (W.curryMid 0)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ M] in
private theorem hamiltonTensor0SOfSkewComponents_skew
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> A -> Real) :
    let U := hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 2 -> A =>
        (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2)
    forall X Y : TangentSpace I x, U ![X, Y] = -U ![Y, X] := by
  dsimp only
  let U := hamiltonTensor0SOfComponents (I := I) basis
    (fun slots : Fin 2 -> A =>
      (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2)
  have htensor : U.domDomCongr (Equiv.swap (0 : Fin 2) 1) = -U := by
    apply (Coordinates.tensor0SBasis (I := I) basis 2).repr.injective
    ext slots
    rw [Coordinates.tensor0SBasis_repr, Coordinates.tensor0SBasis_repr]
    rw [Coordinates.component0S_apply]
    change U ((fun i => basis (slots i)) ∘ (Equiv.swap (0 : Fin 2) 1)) =
      (-U) (fun i => basis (slots i))
    have hswap : ((fun i => basis (slots i)) ∘ (Equiv.swap (0 : Fin 2) 1)) =
        fun i => basis (![slots 1, slots 0] i) := by
      funext i
      fin_cases i <;> rfl
    rw [hswap, hamiltonTensor0SOfComponents_apply]
    change _ = -U (fun i => basis (slots i))
    rw [hamiltonTensor0SOfComponents_apply]
    simp
    ring
  intro X Y
  have h := congrArg (fun T : Tensor0SSpace 2 I x => T ![Y, X]) htensor
  have hswapXY : ![Y, X] ∘ (Equiv.swap (0 : Fin 2) 1) = ![X, Y] := by
    funext i
    fin_cases i <;> rfl
  change U (![Y, X] ∘ (Equiv.swap (0 : Fin 2) 1)) = (-U) ![Y, X] at h
  rw [hswapXY] at h
  simpa using h

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private noncomputable def hamiltonTwoFormOfComponents
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> A -> Real) : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x) :=
  Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.ofTensor0S (I := I)
    (hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 2 -> A =>
        (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2))
    (hamiltonTensor0SOfSkewComponents_skew (I := I) basis c)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonTwoFormOfComponents_apply
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> A -> Real) (a b : A) :
    hamiltonTwoFormOfComponents (I := I) basis c ![basis a, basis b] =
      (c a b - c b a) / 2 := by
  change (hamiltonTwoFormOfComponents (I := I) basis c).toTensor0S
      ![basis a, basis b] = _
  rw [hamiltonTwoFormOfComponents,
    Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_ofTensor0S]
  have h := hamiltonTensor0SOfComponents_apply (I := I) basis
    (fun slots : Fin 2 -> A =>
      (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2) ![a, b]
  calc
    (hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 2 -> A =>
        (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2))
        ![basis a, basis b] =
      (hamiltonTensor0SOfComponents (I := I) basis
        (fun slots : Fin 2 -> A =>
          (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2))
        (fun i => basis (![a, b] i)) := by
          congr 1
          funext i
          fin_cases i <;> rfl
    _ = (c a b - c b a) / 2 := by simpa using h

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ M] in
private theorem hamiltonTensor0SOfCovectorComponents_apply
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> Real) (a : A) :
    hamiltonTensor0SOfComponents (I := I) basis
        (fun slots : Fin 1 -> A => c (slots 0)) ![basis a] = c a := by
  have h := hamiltonTensor0SOfComponents_apply (I := I) basis
    (fun slots : Fin 1 -> A => c (slots 0)) ![a]
  calc
    hamiltonTensor0SOfComponents (I := I) basis
        (fun slots : Fin 1 -> A => c (slots 0)) ![basis a] =
      hamiltonTensor0SOfComponents (I := I) basis
        (fun slots : Fin 1 -> A => c (slots 0))
          (fun i => basis (![a] i)) := by
            congr 1
            funext i
            fin_cases i
            rfl
    _ = c a := by simpa using h

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_sum_mul_skew_projection
    {A : Type*} [Fintype A]
    (F U : A -> A -> Real)
    (hF : forall a b, F a b = -F b a) :
    (∑ a, ∑ b, F a b * U a b) =
      ∑ a, ∑ b, F a b * ((U a b - U b a) / 2) := by
  classical
  have hswap : (∑ a, ∑ b, F a b * U b a) =
      -(∑ a, ∑ b, F a b * U a b) := by
    calc
      (∑ a, ∑ b, F a b * U b a) =
          ∑ b, ∑ a, F a b * U b a := by rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, F b a * U a b := rfl
      _ = -(∑ a, ∑ b, F a b * U a b) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b _
        rw [hF b a]
        ring
  have hterm (a b : A) :
      F a b * ((U a b - U b a) / 2) =
        (F a b * U a b - F a b * U b a) / 2 := by
    ring
  rw [show (∑ a, ∑ b, F a b * ((U a b - U b a) / 2)) =
      ((∑ a, ∑ b, F a b * U a b) -
        (∑ a, ∑ b, F a b * U b a)) / 2 by
    simp_rw [hterm, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]]
  rw [hswap]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private noncomputable def hamiltonSkewProjection
    {A : Type*} (U : A -> A -> Real) : A -> A -> Real :=
  fun a b => (U a b - U b a) / 2

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_sum_four_mul_skew_projection_first
    {A : Type*} [Fintype A]
    (F : A -> A -> A -> A -> Real)
    (U V : A -> A -> Real)
    (hF : forall a b c d, F a b c d = -F b a c d) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * hamiltonSkewProjection U a b * V c d := by
  classical
  have hcoeff : forall a b,
      (∑ c, ∑ d, F a b c d * V c d) =
        -(∑ c, ∑ d, F b a c d * V c d) := by
    intro a b
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [hF a b c d]
    ring
  have h := hamilton_sum_mul_skew_projection
    (fun a b => ∑ c, ∑ d, F a b c d * V c d) U hcoeff
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
        ∑ a, ∑ b, (∑ c, ∑ d, F a b c d * V c d) * U a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ a, ∑ b,
        (∑ c, ∑ d, F a b c d * V c d) * hamiltonSkewProjection U a b := h
    _ = ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * hamiltonSkewProjection U a b * V c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_sum_four_mul_skew_projection_second
    {A : Type*} [Fintype A]
    (F : A -> A -> A -> A -> Real)
    (U V : A -> A -> Real)
    (hF : forall a b c d, F a b c d = -F a b d c) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * U a b * hamiltonSkewProjection V c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
        ∑ c, ∑ d, ∑ a, ∑ b, F a b c d * U a b * V c d :=
      sum_four_swap _
    _ = ∑ c, ∑ d, ∑ a, ∑ b,
        F a b c d * U a b * hamiltonSkewProjection V c d := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        hamilton_sum_four_mul_skew_projection_first
          (fun c d a b => F a b c d) V U (fun c d a b => hF a b c d)
    _ = ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * U a b * hamiltonSkewProjection V c d :=
      (sum_four_swap _).symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonBlockQuadratic_skew_projection
    {A : Type*} [Fintype A]
    (K : A -> A -> A -> A -> Real)
    (P : A -> A -> A -> Real)
    (M : A -> A -> Real)
    (U : A -> A -> Real) (W : A -> Real)
    (hKFirst : forall a b c d, K a b c d = -K b a c d)
    (hKLast : forall a b c d, K a b c d = -K a b d c)
    (hP : forall a b c, P a b c = -P b a c) :
    hamiltonBlockQuadratic K P M U W =
      hamiltonBlockQuadratic K P M (hamiltonSkewProjection U) W := by
  rw [hamiltonBlockQuadratic_eq_hamiltonQuadraticForm,
    hamiltonBlockQuadratic_eq_hamiltonQuadraticForm]
  unfold DifferentialGeometry.Analysis.Spectral.hamiltonQuadraticForm
  have hK1 := hamilton_sum_four_mul_skew_projection_first K U U hKFirst
  have hK2 := hamilton_sum_four_mul_skew_projection_second
    K (hamiltonSkewProjection U) U hKLast
  have hPcoeff : forall a b,
      (∑ c, P a b c * W c) = -(∑ c, P b a c * W c) := by
    intro a b
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [hP a b c]
    ring
  have hPsum := hamilton_sum_mul_skew_projection
    (fun a b => ∑ c, P a b c * W c) U hPcoeff
  have hPterm :
      (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) =
        ∑ a, ∑ b, ∑ c,
          P a b c * hamiltonSkewProjection U a b * W c := by
    calc
      (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) =
          ∑ a, ∑ b, (∑ c, P a b c * W c) * U a b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = ∑ a, ∑ b,
          (∑ c, P a b c * W c) * hamiltonSkewProjection U a b := hPsum
      _ = ∑ a, ∑ b, ∑ c,
          P a b c * hamiltonSkewProjection U a b * W c := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
  rw [hK1, hK2, hPterm]

omit [SigmaCompactSpace M] in
theorem hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M) {A : Type*}
    (basis : Module.Basis A Real (TangentSpace I x)) (psi : Real) :
    let K := hamiltonPerturbedCurvatureBlock
      (fun a b c d => tensor04StandardAt (I := I) (M := M)
        (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)) psi
    (forall a b c d, K a b c d = K c d a b) ∧
    (forall a b c d, K a b c d = -K b a c d) ∧
    (forall a b c d, K a b c d = -K a b d c) := by
  dsimp only
  classical
  let R := metricAlgebraicCurvatureTensorAt
    (I := I) (M := M) (S.metric clock.time) x
  have hR : IsAlgCurvForm (tensor04StandardAt (I := I) (M := M)
      (R : Tensor04At (I := I) (M := M) x)) := R.2
  have hfirst : forall a b c d,
      tensor04StandardAt (I := I) (M := M) (S.rm04 clock.time x)
        (basis a) (basis b) (basis d) (basis c) =
      -tensor04StandardAt (I := I) (M := M) (S.rm04 clock.time x)
        (basis b) (basis a) (basis d) (basis c) := by
    intro a b c d
    simpa only [R, metricAlgebraicCurvatureTensorAt_coe,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using
      hR.anti_first (basis a) (basis b) (basis d) (basis c)
  have hlast : forall a b c d,
      tensor04StandardAt (I := I) (M := M) (S.rm04 clock.time x)
        (basis a) (basis b) (basis d) (basis c) =
      -tensor04StandardAt (I := I) (M := M) (S.rm04 clock.time x)
        (basis a) (basis b) (basis c) (basis d) := by
    intro a b c d
    simpa only [R, metricAlgebraicCurvatureTensorAt_coe,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using
      hR.anti_last (basis a) (basis b) (basis d) (basis c)
  have hpair : forall a b c d,
      tensor04StandardAt (I := I) (M := M) (S.rm04 clock.time x)
        (basis a) (basis b) (basis d) (basis c) =
      tensor04StandardAt (I := I) (M := M) (S.rm04 clock.time x)
        (basis c) (basis d) (basis b) (basis a) := by
    intro a b c d
    have hp := hR.pair_swap (basis a) (basis b) (basis d) (basis c)
    have hf := hR.anti_first (basis d) (basis c) (basis a) (basis b)
    have hl := hR.anti_last (basis c) (basis d) (basis a) (basis b)
    dsimp [R] at hp hf hl
    have hmetric :
        tensor04StandardAt (I := I) (M := M)
            (metricRm04At (I := I) (M := M) (S.metric clock.time) x)
            (basis a) (basis b) (basis d) (basis c) =
          tensor04StandardAt (I := I) (M := M)
            (metricRm04At (I := I) (M := M) (S.metric clock.time) x)
            (basis c) (basis d) (basis b) (basis a) := by
      change metricRm04At (I := I) (M := M) (S.metric clock.time) x
          (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)) =
        metricRm04At (I := I) (M := M) (S.metric clock.time) x
          (vec4 (I := I) (basis c) (basis d) (basis b) (basis a))
      linarith
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using hmetric
  have hpfirst : forall a b c d : A,
      hamiltonMetricCurvatureBlockPerturbation psi a b c d =
        -hamiltonMetricCurvatureBlockPerturbation psi b a c d := by
    intro a b c d
    unfold hamiltonMetricCurvatureBlockPerturbation
    ring
  have hplast : forall a b c d : A,
      hamiltonMetricCurvatureBlockPerturbation psi a b c d =
        -hamiltonMetricCurvatureBlockPerturbation psi a b d c := by
    intro a b c d
    unfold hamiltonMetricCurvatureBlockPerturbation
    ring
  have hppair : forall a b c d : A,
      hamiltonMetricCurvatureBlockPerturbation psi a b c d =
        hamiltonMetricCurvatureBlockPerturbation psi c d a b := by
    intro a b c d
    have heq (i j : A) : (if i = j then (1 : Real) else 0) =
        if j = i then 1 else 0 := by
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · have h' : j ≠ i := fun hij : j = i => h hij.symm
        rw [ite_eq_right h, ite_eq_right h']
    unfold hamiltonMetricCurvatureBlockPerturbation
    rw [heq c a, heq d b, heq c b, heq d a]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    unfold hamiltonPerturbedCurvatureBlock
    dsimp only
    rw [hpair, hppair]
  · intro a b c d
    unfold hamiltonPerturbedCurvatureBlock
    dsimp only
    rw [hfirst, hpfirst]
    ring
  · intro a b c d
    unfold hamiltonPerturbedCurvatureBlock
    dsimp only
    rw [hlast, hplast]
    ring

omit [SigmaCompactSpace M] in
theorem hamiltonPerturbedMBlock_coordinates_symm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    {A : Type*}
    (basis : Module.Basis A Real (TangentSpace I x)) (phi : Real) :
    forall a b,
      hamiltonPerturbedMBlock clock
          (fun i j => hamiltonMAt (I := I) clock
            (S.metric clock.time) x ![basis i, basis j]) phi a b =
        hamiltonPerturbedMBlock clock
          (fun i j => hamiltonMAt (I := I) clock
            (S.metric clock.time) x ![basis i, basis j]) phi b a := by
  classical
  intro a b
  have hab : ![basis a, basis b] =
      vec2 (I := I) (basis a) (basis b) := by
    funext i
    fin_cases i <;> rfl
  have hba : ![basis b, basis a] =
      vec2 (I := I) (basis b) (basis a) := by
    funext i
    fin_cases i <;> rfl
  have hM := hamiltonMAt_symm (I := I) S clock x (basis a) (basis b)
  rw [← hab, ← hba] at hM
  change hamiltonMAt (I := I) clock (S.metric clock.time) x
      ![basis a, basis b] =
    hamiltonMAt (I := I) clock (S.metric clock.time) x
      ![basis b, basis a] at hM
  unfold hamiltonPerturbedMBlock
  dsimp only
  by_cases h : a = b
  · subst b
    rfl
  · have h' : b ≠ a := fun hba' : b = a => h hba'.symm
    rw [ite_eq_right h, ite_eq_right h', mul_zero, add_zero]
    simpa using hM

omit [SigmaCompactSpace M] in
theorem hamiltonPerturbedBlockPosSemidef_of_harnack_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (phi psi : Real) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
      (S.metric clock.time) x basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := A)))
    (hnonneg : forall
      (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
        0 <= hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi psi x U W) :
    hamiltonBlockPosSemidef
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => tensor04StandardAt (I := I) (M := M)
          (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
        psi)
      (fun a b c => hamiltonPAt (I := I)
        (S.metric clock.time) x ![basis a, basis b, basis c])
      (hamiltonPerturbedMBlock clock
        (fun a b => hamiltonMAt (I := I) clock
          (S.metric clock.time) x ![basis a, basis b]) phi) := by
  classical
  let K := hamiltonPerturbedCurvatureBlock
    (fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)) psi
  let P := fun a b c => hamiltonPAt (I := I)
    (S.metric clock.time) x ![basis a, basis b, basis c]
  let Mblock := hamiltonPerturbedMBlock clock
    (fun a b => hamiltonMAt (I := I) clock
      (S.metric clock.time) x ![basis a, basis b]) phi
  change hamiltonBlockPosSemidef K P Mblock
  intro U W
  have h := hnonneg
    (hamiltonTwoFormOfComponents (I := I) basis U)
    (hamiltonTensor0SOfComponents (I := I) basis
      (fun slots : Fin 1 -> A => W (slots 0)))
  rw [hamiltonPerturbedHarnackQuadraticAt_eq_block
    (I := I) S clock phi psi x
      (hamiltonTwoFormOfComponents (I := I) basis U)
      (hamiltonTensor0SOfComponents (I := I) basis
        (fun slots : Fin 1 -> A => W (slots 0))) basis hinv] at h
  have hskew : 0 <= hamiltonBlockQuadratic K P Mblock
      (fun a b => (U a b - U b a) / 2) W := by
    simpa only [K, P, Mblock,
      hamiltonTwoFormOfComponents_apply,
      hamiltonTensor0SOfCovectorComponents_apply] using h
  have hK := hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    (I := I) S clock x basis psi
  have hP := hamiltonP_coordinates_skew
    (I := I) (S.metric clock.time) x basis
  rw [hamiltonBlockQuadratic_skew_projection K P Mblock U W
    hK.2.1 hK.2.2 hP]
  change 0 <= hamiltonBlockQuadratic K P Mblock
    (fun a b => (U a b - U b a) / 2) W
  exact hskew

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedBlockJ_nonneg_of_harnack_nonneg_of_null
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock)
    (phi psi : Real) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
      (S.metric clock.time) x basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := A)))
    (hnonneg : forall
      (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
        0 <= hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi psi x U W)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (hzero : hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi psi x U W = 0) :
    0 <= hamiltonBlockJ
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => tensor04StandardAt (I := I) (M := M)
          (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
        psi)
      (fun a b c => hamiltonPAt (I := I)
        (S.metric clock.time) x ![basis a, basis b, basis c])
      (hamiltonPerturbedMBlock clock
        (fun a b => hamiltonMAt (I := I) clock
          (S.metric clock.time) x ![basis a, basis b]) phi)
      (fun a b => U ![basis a, basis b])
      (fun a => W ![basis a]) := by
  classical
  let K := hamiltonPerturbedCurvatureBlock
    (fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)) psi
  let P := fun a b c => hamiltonPAt (I := I)
    (S.metric clock.time) x ![basis a, basis b, basis c]
  let Mblock := hamiltonPerturbedMBlock clock
    (fun a b => hamiltonMAt (I := I) clock
      (S.metric clock.time) x ![basis a, basis b]) phi
  change 0 <= hamiltonBlockJ K P Mblock
    (fun a b => U ![basis a, basis b]) (fun a => W ![basis a])
  have hK := hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    (I := I) S clock x basis psi
  have hP := hamiltonP_coordinates_skew
    (I := I) (S.metric clock.time) x basis
  have hM := hamiltonPerturbedMBlock_coordinates_symm
    (I := I) S clock x basis phi
  have hPSD := hamiltonPerturbedBlockPosSemidef_of_harnack_nonneg
    (I := I) S clock phi psi x basis hinv hnonneg
  have hU : forall a b,
      U ![basis a, basis b] = -U ![basis b, basis a] := by
    intro a b
    calc
      U ![basis a, basis b] = U (fun i => basis (![a, b] i)) := by
        exact congrArg U (by funext i; fin_cases i <;> rfl)
      _ = -U (fun i => basis (![b, a] i)) := by
        simpa only [Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.component, Coordinates.component0S_apply,
          Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_apply] using
            Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.component_skew (I := I) basis U a b
      _ = -U ![basis b, basis a] := by
        congr 1
        exact congrArg U (by funext i; fin_cases i <;> rfl)
  have hzeroBlock : hamiltonBlockQuadratic K P Mblock
      (fun a b => U ![basis a, basis b]) (fun a => W ![basis a]) = 0 := by
    rw [← hamiltonPerturbedHarnackQuadraticAt_eq_block
      (I := I) S clock phi psi x U W basis hinv]
    exact hzero
  exact hamiltonBlockJ_nonneg_of_psd_quadratic_eq_zero
    K P Mblock (fun a b => U ![basis a, basis b])
      (fun a => W ![basis a]) hK.1 hK.2.1 hP hM hPSD hU hzeroBlock

omit [SigmaCompactSpace M] in
theorem hamiltonBlockJ_add_sigmaSquare_nonneg_of_harnack_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.metric clock.time).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (hnonneg : ∀ (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
      0 ≤ hamiltonHarnackQuadraticAt (I := I) S clock x U W)
    (U : A → A → ℝ) (W : A → ℝ) (hU : ∀ a b, U a b = -U b a) :
    let K := fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)
    let P := fun a b c => hamiltonPAt (I := I)
      (S.metric clock.time) x ![basis a, basis b, basis c]
    let Mbar := fun a b => hamiltonMAt (I := I) clock
      (S.metric clock.time) x ![basis a, basis b]
    0 ≤ hamiltonBlockJ K P Mbar U W + hamiltonBlockSigmaSquare K P U W := by
  dsimp only
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal
    (S.metric clock.time) basis horth
  have hK := hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    (I := I) S clock x basis 0
  have hM := hamiltonPerturbedMBlock_coordinates_symm
    (I := I) S clock x basis 0
  have hPSD := hamiltonPerturbedBlockPosSemidef_of_harnack_nonneg
    (I := I) S clock 0 0 x basis hinv (by
      simpa only [hamiltonPerturbedHarnackQuadraticAt, zero_div, zero_mul, add_zero]
        using hnonneg)
  simp only [hamiltonPerturbedCurvatureBlock, hamiltonMetricCurvatureBlockPerturbation,
    hamiltonPerturbedMBlock, zero_div, zero_mul, add_zero] at hK hM
  simp only [hamiltonBlockPosSemidef, hamiltonBlockQuadratic, hamiltonBlockPolarized,
    hamiltonPerturbedCurvatureBlock,
    hamiltonMetricCurvatureBlockPerturbation, hamiltonPerturbedMBlock,
    zero_div, zero_mul, add_zero] at hPSD
  rw [← hamiltonBlock_exact_evolution_eq_j_add_sigma_square]
  exact hamiltonBlock_exact_evolution_nonneg_of_psd _ _ _ U W
    hK.1 hK.2.1 (hamiltonP_coordinates_skew (S.metric clock.time) x basis)
    hM hPSD hU

omit [SigmaCompactSpace M] in
theorem hamilton_perturbed_harnack_exact_rhs_pos_of_null
    {D : Analysis.TimeInterval.RealTimeInterval} {n : Nat}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (K S0 B C phi Lphi psi psi' : Real)
    (hS0 : 0 ≤ S0) (helapsed : clock.elapsed ≤ S0)
    (hderiv : ∀ k : Nat, k ≤ 2 →
      nablaKRm04NormSqIntrinsic (I := I) S k clock.time x ≤ K)
    (hB : B = Real.sqrt K + (n : Real) * Real.sqrt K +
      (n : Real) * Real.sqrt K +
      S0 * ((n : Real) ^ 2 * Real.sqrt K +
        (n : Real) ^ 3 * (Real.sqrt K) ^ 2) +
      (n : Real) * Real.sqrt K / 2)
    (hCphi : 2 * (B + 1) * (n : Real) ^ 3 ≤ C)
    (hCpsiW : 2 * B * S0 * (n : Real) ^ 3 +
      4 * B * S0 ^ 2 * (n : Real) ^ 4 +
      B * S0 ^ 2 * (n : Real) ^ 2 +
      4 * B ^ 2 * S0 ^ 2 * (n : Real) ^ 2 +
      (n : Real) ^ 2 ≤ C)
    (hCpsiU : 4 * B * (n : Real) ^ 3 +
      (8 * B + 4) * (n : Real) ^ 4 + B * (n : Real) +
      2 * B * (n : Real) ^ 2 + 1 ≤ C)
    (hphi : 0 ≤ phi) (hpsi : 0 ≤ psi) (hpsi1 : psi ≤ 1)
    (hnonneg : ∀
      (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
        0 ≤ hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi psi x U W)
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (hzero : hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi psi x U W = 0)
    (hne : (U, W) ≠ 0)
    (hWcoefficient : 0 < Lphi / clock.elapsed + phi / clock.elapsed ^ 2 -
      C * psi / clock.elapsed ^ 2 - C * phi / clock.elapsed)
    (hUcoefficient : 0 < psi' - C * psi) :
    0 < hamiltonBlockJ
          (fun i j k l => S.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
          (fun i j k => hamiltonPField (I := I)
            (S.metric clock.time) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j => hamiltonMOriginField (I := I)
            clock.origin clock.time (S.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j)))
          (fun i j => U ![basis i, basis j])
          (fun i => W ![basis i]) +
        hamiltonBlockSigmaSquare
          (fun i j k l => S.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
          (fun i j k => hamiltonPField (I := I)
            (S.metric clock.time) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j => U ![basis i, basis j])
          (fun i => W ![basis i]) +
        (Lphi / clock.elapsed + phi / clock.elapsed ^ 2) *
          (∑ i : Fin n, (W ![basis i]) ^ 2) +
        psi' * (∑ i : Fin n, ∑ j : Fin n,
          (U ![basis i, basis j]) ^ 2) -
        2 * psi *
          (∑ e : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (hamiltonTestJetDerivU clock
              (fun p q => metricRicci (I := I) (M := M)
                (S.metric clock.time) x
                  (vec2 (I := I) (basis p) (basis q)))
              (fun p q => if p = q then (1 : Real) else 0)
              (fun p => W ![basis p]) e i j) ^ 2) := by
  classical
  let R : Fin n → Fin n → Fin n → Fin n → Real := fun a b c d =>
    S.rm04 clock.time x
      (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))
  let Ric : Fin n → Fin n → Real := fun a b =>
    metricRicci (I := I) (M := M) (S.metric clock.time) x
      (vec2 (I := I) (basis a) (basis b))
  let nablaR : Fin n → Fin n → Fin n → Fin n → Fin n → Real :=
    fun e a b c d => nablaRm04Field (I := I) S clock.time x
      (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d))
  let nablaRic : Fin n → Fin n → Fin n → Real := fun a b c =>
    metricNablaRic (I := I) (M := M) (S.metric clock.time) x
      (vec3 (I := I) (basis a) (basis b) (basis c))
  let nablaP : Fin n → Fin n → Fin n → Fin n → Real := fun e a b c =>
    metricNabla2Ric (I := I) (M := M) (S.metric clock.time) x
        (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)) -
      metricNabla2Ric (I := I) (M := M) (S.metric clock.time) x
        (vec4 (I := I) (basis e) (basis b) (basis a) (basis c))
  let Uc : Fin n → Fin n → Real := fun a b => U ![basis a, basis b]
  let Wc : Fin n → Real := fun a => W ![basis a]
  have hU : ∀ a b, Uc a b = -Uc b a := by
    intro a b
    dsimp only [Uc]
    calc
      U ![basis a, basis b] = U (fun i => basis (![a, b] i)) := by
        exact congrArg U (by funext i; fin_cases i <;> rfl)
      _ = -U (fun i => basis (![b, a] i)) := by
        simpa only [Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.component, Coordinates.component0S_apply,
          Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_apply] using
            Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.component_skew (I := I) basis U a b
      _ = -U ![basis b, basis a] := by
        congr 1
        exact congrArg U (by funext i; fin_cases i <;> rfl)
  have hdiv : ∀ a b, (∑ e, nablaP e e a b) =
      hamiltonDivPAt (I := I) (S.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b)) := by
    intro a b
    have hinvTrace := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) (S.metric clock.time) basis horth
    have htrace := hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
      (I := I) (S.metric clock.time) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) hinvTrace (basis a) (basis b)
    simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at htrace
    symm
    simpa only [nablaP, hamiltonNablaPField_apply] using htrace
  have hMcomp : hamiltonMComponent clock R Ric
      (fun i j => ∑ e, nablaP e e i j) = fun a b =>
        hamiltonMOriginField (I := I) clock.origin clock.time
          (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
    funext a b
    simp_rw [hdiv]
    calc
      hamiltonMComponent clock R Ric
          (fun i j => hamiltonDivPAt (I := I)
            (S.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j))) a b =
          hamiltonMAt (I := I) clock (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
        change hamiltonMComponent clock
            (fun i j k l => metricRm04 (I := I) (M := M)
              (S.metric clock.time) x
              (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
            (fun i j => metricRicci (I := I) (M := M)
              (S.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j)))
            (fun i j => hamiltonDivPAt (I := I)
              (S.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j))) a b = _
        exact hamiltonMComponent_eq_hamiltonMAt_orthonormal
          (I := I) S hS clock ht x basis horth a b
      _ = hamiltonMAt (I := I) clock (S.metric clock.time) x
          (vec2 (I := I) (basis a) (basis b)) := rfl
      _ = hamiltonMOriginField (I := I) clock.origin clock.time
          (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
        rw [← hamiltonMField_apply (I := I) S hS clock ht x]
        rfl
  have hM : ∀ a b,
      hamiltonMComponent clock R Ric
          (fun i j => ∑ e, nablaP e e i j) a b =
        hamiltonMComponent clock R Ric
          (fun i j => ∑ e, nablaP e e i j) b a := by
    intro a b
    rw [hMcomp]
    change hamiltonMField (I := I) clock (S.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b)) =
      hamiltonMField (I := I) clock (S.metric clock.time) x
        (vec2 (I := I) (basis b) (basis a))
    rw [hamiltonMField_apply (I := I) S hS clock ht x]
    exact hamiltonMAt_symm (I := I) S clock x (basis a) (basis b)
  have heq := hamiltonPerturbedBlock_heat_product_eq_j_add_sigma_square
    clock R Ric nablaR nablaRic nablaP (fun _ _ _ => 0)
      phi Lphi psi psi' Uc Wc
      (hamilton_rm_components_symm
        (I := I) S ⟨clock.time, ht⟩ x basis)
      (hamilton_nabla_rm_components_pair_symm
        (I := I) S clock.time x basis horth)
      (by
        intro a b
        exact metricRicciAt_symm (I := I) (S.metric clock.time) x
          (basis a) (basis b))
      (by
        intro a b c
        exact metricNablaRic_last_two_symm
          (I := I) (M := M) (S.metric clock.time) x
            (basis a) (basis b) (basis c))
      (hamilton_curvature_ricci_trace_components
        (I := I) S ⟨clock.time, ht⟩ x basis horth)
      (hamilton_contracted_curvature_derivative_components
        (I := I) S clock.time x basis horth)
      (by intro e a b c; dsimp only [nablaP]; ring)
      hM hU
  have hreaction := hamiltonPerturbedBlock_reaction_ge_of_curvature_derivative_bound
    (I := I) S hS clock ht x basis horth K S0 B C
      phi Lphi psi psi' hS0 helapsed hderiv hB hCphi hCpsiW hCpsiU
      Uc Wc hU hphi hpsi hpsi1
  dsimp only at hreaction
  rw [heq] at hreaction
  have hPcomp : hamiltonPComponent nablaRic = fun a b c =>
      hamiltonPField (I := I) (S.metric clock.time) x
        (vec3 (I := I) (basis a) (basis b) (basis c)) := by
    funext a b c
    simp only [nablaRic, hamiltonPComponent, hamiltonPField_apply,
      hamiltonPAt_apply]
  rw [hPcomp, hMcomp] at hreaction
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
      (S.metric clock.time) x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I)
      (S.metric clock.time) basis horth
  have hJ := hamiltonPerturbedBlockJ_nonneg_of_harnack_nonneg_of_null
    (I := I) S clock phi psi x basis hinv hnonneg U W hzero
  have hPAtcomp :
      (fun a b c => hamiltonPAt (I := I)
        (S.metric clock.time) x ![basis a, basis b, basis c]) =
        fun a b c => hamiltonPAt (I := I)
          (S.metric clock.time) x
            (vec3 (I := I) (basis a) (basis b) (basis c)) := by
    funext a b c
    congr 1
    funext i
    fin_cases i <;> rfl
  have hMAtcomp :
      (fun a b => hamiltonMAt (I := I) clock
        (S.metric clock.time) x ![basis a, basis b]) =
        fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
          (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
    funext a b
    calc
      hamiltonMAt (I := I) clock (S.metric clock.time) x
          ![basis a, basis b] =
          hamiltonMAt (I := I) clock (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
        congr 1
        funext i
        fin_cases i <;> rfl
      _ = hamiltonMField (I := I) clock (S.metric clock.time) x
          (vec2 (I := I) (basis a) (basis b)) := by
        rw [hamiltonMField_apply (I := I) S hS clock ht x]
      _ = hamiltonMOriginField (I := I) clock.origin clock.time
          (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := rfl
  have hJ' : 0 ≤ hamiltonBlockJ
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => S.rm04 clock.time x
          (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
      (fun a b c => hamiltonPField (I := I)
        (S.metric clock.time) x
          (vec3 (I := I) (basis a) (basis b) (basis c)))
      (hamiltonPerturbedMBlock clock
        (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
          (S.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b))) phi) Uc Wc := by
    rw [hPAtcomp, hMAtcomp] at hJ
    simpa only [Uc, Wc, DifferentialGeometry.Geometry.Curvature.tensor04StandardAt_apply, hamiltonPField_apply] using hJ
  have hSigma : 0 ≤ hamiltonBlockSigmaSquare
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => S.rm04 clock.time x
          (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
      (fun a b c => hamiltonPField (I := I)
        (S.metric clock.time) x
          (vec3 (I := I) (basis a) (basis b) (basis c))) Uc Wc := by
    unfold hamiltonBlockSigmaSquare
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let W2 := ∑ i : Fin n, (Wc i) ^ 2
  let U2 := ∑ i : Fin n, ∑ j : Fin n, (Uc i j) ^ 2
  have hW2 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU2 : 0 ≤ U2 := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcarrier : 0 <
      (Lphi / clock.elapsed + phi / clock.elapsed ^ 2 -
          C * psi / clock.elapsed ^ 2 - C * phi / clock.elapsed) * W2 +
        (psi' - C * psi) * U2 := by
    by_cases hUz : U = 0
    · have hWz : W ≠ 0 := by
        intro hW
        apply hne
        simp only [hUz, hW, Prod.zero_eq_mk]
      have hWnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 1 W = W2 := by
        calc
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 1 W =
              ∑ a : Fin n, (W (fun _ : Fin 1 => basis a)) ^ 2 :=
            DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_one_eq_sum_orthonormal
              (I := I) (S.metric clock.time) basis horth W
          _ = W2 := by
            dsimp only [W2, Wc]
            apply Finset.sum_congr rfl
            intro a _
            rw [show (fun _ : Fin 1 => basis a) = ![basis a] by
              funext i
              fin_cases i
              rfl]
      have hW2pos : 0 < W2 := by
        rw [← hWnorm]
        exact (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) (S.metric clock.time) x 1).inner_pos_of_ne_zero
          hWz
      exact add_pos_of_pos_of_nonneg (mul_pos hWcoefficient hW2pos)
        (mul_nonneg hUcoefficient.le hU2)
    · have hUtensor : U.toTensor0S ≠ 0 :=
        Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_ne_zero (I := I) hUz
      have hUnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2
          U.toTensor0S = U2 := by
        calc
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2 U.toTensor0S =
              ∑ a : Fin n, ∑ b : Fin n,
                (U.toTensor0S (vec2 (I := I) (basis a) (basis b))) ^ 2 :=
            DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_two_eq_sum_orthonormal
              (I := I) (S.metric clock.time) basis horth U.toTensor0S
          _ = U2 := by
            dsimp only [U2, Uc]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            simp only [Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm.toTensor0S_apply]
            rw [show vec2 (I := I) (basis a) (basis b) =
                ![basis a, basis b] by
              funext i
              fin_cases i <;> rfl]
      have hU2pos : 0 < U2 := by
        rw [← hUnorm]
        exact (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) (S.metric clock.time) x 2).inner_pos_of_ne_zero
          hUtensor
      exact add_pos_of_nonneg_of_pos (mul_nonneg hWcoefficient.le hW2)
        (mul_pos hUcoefficient hU2pos)
  have hlower : 0 <
      hamiltonBlockJ
          (hamiltonPerturbedCurvatureBlock
            (fun a b c d => S.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
          (fun a b c => hamiltonPField (I := I)
            (S.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c)))
          (hamiltonPerturbedMBlock clock
            (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
              (S.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b))) phi) Uc Wc +
        hamiltonBlockSigmaSquare
          (hamiltonPerturbedCurvatureBlock
            (fun a b c d => S.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
          (fun a b c => hamiltonPField (I := I)
            (S.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c))) Uc Wc +
        (Lphi / clock.elapsed + phi / clock.elapsed ^ 2 -
          C * psi / clock.elapsed ^ 2 - C * phi / clock.elapsed) * W2 +
        (psi' - C * psi) * U2 := by
    have hnonnegative : 0 ≤
        hamiltonBlockJ
            (hamiltonPerturbedCurvatureBlock
              (fun a b c d => S.rm04 clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
            (fun a b c => hamiltonPField (I := I)
              (S.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (hamiltonPerturbedMBlock clock
              (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
                (S.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b))) phi) Uc Wc +
          hamiltonBlockSigmaSquare
            (hamiltonPerturbedCurvatureBlock
              (fun a b c d => S.rm04 clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
            (fun a b c => hamiltonPField (I := I)
              (S.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c))) Uc Wc :=
      add_nonneg hJ' hSigma
    simpa only [add_assoc] using
      add_pos_of_nonneg_of_pos hnonnegative hcarrier
  apply hlower.trans_le
  simpa only [R, Ric, Uc, Wc, W2, U2] using hreaction

def hamiltonBarrierPhi
    (epsilon A origin : Real) (h : M -> Real) (t : Real) (x : M) : Real :=
  epsilon * Real.exp (A * (t - origin)) * h x

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackRayleigh_compact_representatives
    [NeZero (Module.finrank Real E)]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (origin stop eta : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (gRef : SmoothRiemannianMetric I M) (K : Set M)
    (heta : 0 < eta) (hK : IsCompact K)
    (hearly : forall clock : Analysis.Multilinear.Alternating.HarnackClock, clock.origin = origin ->
      clock.time ∈ Set.Ioc origin (origin + eta) -> forall x : M,
      forall U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
        0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi clock.time x) (psi clock.time) x U W)
    (htail : forall clock : Analysis.Multilinear.Alternating.HarnackClock, clock.origin = origin ->
      clock.time ∈ Set.Icc (origin + eta) stop -> forall x : M,
      x ∉ K -> forall U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
        0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi clock.time x) (psi clock.time) x U W) :
    let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
      {z | z.proj ∈ K ∧
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
    IsCompact L ∧
      (forall t, t ∈ Set.Ioc origin (origin + eta) -> forall x : M,
        forall z : HarnackCarrierFiber (E := E) (I := I) (M := M) x,
          0 < hamiltonPerturbedHarnackRayleigh
            (E := E) (I := I) (M := M) S origin phi psi gRef t x z) ∧
      (forall t, t ∈ Set.Icc (origin + eta) stop ->
        forall z : HarnackCarrierTotal (E := E) (I := I) (M := M),
          hamiltonPerturbedHarnackRayleigh
              (E := E) (I := I) (M := M) S origin phi psi gRef
                t z.proj z.2 <= 0 ->
            exists w, w ∈ L ∧
              hamiltonPerturbedHarnackRayleigh
                  (E := E) (I := I) (M := M) S origin phi psi gRef
                    t w.proj w.2 <= 0 ∧
                (hamiltonPerturbedHarnackRayleigh
                    (E := E) (I := I) (M := M) S origin phi psi gRef
                      t z.proj z.2 < 0 ->
                  hamiltonPerturbedHarnackRayleigh
                    (E := E) (I := I) (M := M) S origin phi psi gRef
                      t w.proj w.2 < 0)) := by
  dsimp only
  let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
    {z | z.proj ∈ K ∧
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
  have hL : IsCompact L := harnackCarrierNormSq_level_isCompact
    (E := E) (I := I) (M := M) gRef hK
  refine ⟨hL, ?_, ?_⟩
  · intro t ht x z
    by_cases hz : z = 0
    · subst z
      rw [hamiltonPerturbedHarnackRayleigh_zero]
      norm_num
    · let clock : Analysis.Multilinear.Alternating.HarnackClock := ⟨origin, t, ht.1⟩
      have hQ : 0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi t x) (psi t) x z.1 z.2 :=
        hearly clock rfl ht x z.1 z.2 hz
      have hnorm : 0 <
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
            (Bundle.TotalSpace.mk'
              (HarnackCarrierModel (E := E)) x z) :=
        harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef
          (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) hz
      classical
      simp only [hamiltonPerturbedHarnackRayleigh, dite_eq_left ht.1, ite_eq_right hz]
      exact div_pos hQ hnorm
  · intro t ht z hzq
    have horiginT : origin < t :=
      lt_of_lt_of_le (lt_add_of_pos_right origin heta) ht.1
    have hz : z.2 ≠ 0 := by
      intro hz0
      have hqone := hamiltonPerturbedHarnackRayleigh_zero
        (E := E) (I := I) (M := M) S origin phi psi gRef t z.proj
      rw [hz0, hqone] at hzq
      norm_num at hzq
    let clock : Analysis.Multilinear.Alternating.HarnackClock := ⟨origin, t, horiginT⟩
    have hzbase : z.proj ∈ K := by
      by_contra hzK
      have hQ : 0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi t z.proj) (psi t) z.proj z.2.1 z.2.2 :=
        htail clock rfl ht z.proj hzK z.2.1 z.2.2 hz
      have hnorm : 0 <
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z :=
        harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef z hz
      have hqpos : 0 < hamiltonPerturbedHarnackRayleigh
          (E := E) (I := I) (M := M) S origin phi psi gRef
            t z.proj z.2 := by
        classical
        simp only [hamiltonPerturbedHarnackRayleigh,
          dite_eq_left horiginT, ite_eq_right hz]
        exact div_pos hQ hnorm
      exact (not_lt_of_ge hzq) hqpos
    let zn := normalizeHarnackCarrier
      (E := E) (I := I) (M := M) gRef z.proj z.2
    let w : HarnackCarrierTotal (E := E) (I := I) (M := M) :=
      Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) z.proj zn
    have hwnorm : harnackCarrierNormSq
        (E := E) (I := I) (M := M) gRef w = 1 := by
      exact normalizeHarnackCarrier_normSq
        (E := E) (I := I) (M := M) gRef z.proj z.2 hz
    have hwL : w ∈ L := ⟨hzbase, hwnorm⟩
    have hqeq : hamiltonPerturbedHarnackRayleigh
          (E := E) (I := I) (M := M) S origin phi psi gRef
            t w.proj w.2 =
        hamiltonPerturbedHarnackRayleigh
          (E := E) (I := I) (M := M) S origin phi psi gRef
            t z.proj z.2 := by
      exact hamiltonPerturbedHarnackRayleigh_normalize
        (E := E) (I := I) (M := M) S origin phi psi gRef
          t horiginT z.proj z.2 hz
    refine ⟨w, hwL, ?_, ?_⟩
    · rwa [hqeq]
    · intro hstrict
      rwa [hqeq]

def hamiltonCoordinateQuadratic
    {Idx : Type*} [Fintype Idx]
    {P : Type*}
    (gInv : P → Idx → Idx → Real)
    (R : P → (Fin 4 → Idx) → Real)
    (Pterm : P → (Fin 3 → Idx) → Real)
    (Mterm : P → (Fin 2 → Idx) → Real)
    (U : P → (Fin 2 → Idx) → Real)
    (W : P → (Fin 1 → Idx) → Real)
    (q : P) : Real :=
  (∑ A : Fin 4 → Idx, ∑ B : Fin 4 → Idx,
    (∏ a : Fin 4, gInv q (A a) (B a)) *
      R q (fun a => A (curvatureSlotSwap a)) *
        (U q (fun a => B (Fin.castAdd 2 a)) *
          U q (fun a => B (Fin.natAdd 2 a)))) +
  2 * (∑ A : Fin 3 → Idx, ∑ B : Fin 3 → Idx,
    (∏ a : Fin 3, gInv q (A a) (B a)) * Pterm q A *
      (U q (fun a => B (Fin.castAdd 1 a)) *
        W q (fun a => B (Fin.natAdd 2 a)))) +
  ∑ A : Fin 2 → Idx, ∑ B : Fin 2 → Idx,
    (∏ a : Fin 2, gInv q (A a) (B a)) * Mterm q A *
      (W q (fun a => B (Fin.castAdd 1 a)) *
        W q (fun a => B (Fin.natAdd 1 a)))

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
noncomputable def restrictOpenTangentEquiv
    (O : TopologicalSpace.Opens M) (x : O) :
    TangentSpace I x ≃L[Real] TangentSpace I (x : M) :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) x).trans
    (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm

end DifferentialGeometry.RicciFlow
