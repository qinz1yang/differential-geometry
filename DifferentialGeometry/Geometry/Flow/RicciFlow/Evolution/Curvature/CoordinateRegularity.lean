module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartMetricJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.CovariantDerivativeFields
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.CurvatureRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.FamilyRegularity

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable [BoundarylessManifold I M]

omit [NeZero (Module.finrank Real E)] [CompleteSpace E] [I.Boundaryless]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma coordFrame_chartSum
    (x0 : M) {x : M} (hx : x ∈ DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x0)
    (i : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0 i x =
      ∑ j : Fin (Module.finrank Real E),
        (chartModelBasis E).repr ((Module.finBasis Real E) i) j •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x := by
  let e := trivializationAt E (TangentSpace I) x0
  change e.localFrame (Module.finBasis Real E) i x = _
  rw [e.localFrame_apply_of_mem_baseSet (b := Module.finBasis Real E) hx]
  calc
    e.basisAt (Module.finBasis Real E) hx i =
        e.symmL Real x ((Module.finBasis Real E) i) := by
      unfold Bundle.Trivialization.basisAt
      rw [Module.Basis.map_apply]
      change (e.linearEquivAt Real x hx).symm ((Module.finBasis Real E) i) =
        e.symmL Real x ((Module.finBasis Real E) i)
      rw [e.symmL_apply hx]
      rfl
    _ = e.symmL Real x
        (∑ j : Fin (Module.finrank Real E),
          (chartModelBasis E).repr ((Module.finBasis Real E) i) j •
            chartModelBasis E j) := by
      rw [(chartModelBasis E).sum_repr ((Module.finBasis Real E) i)]
    _ = ∑ j : Fin (Module.finrank Real E),
        (chartModelBasis E).repr ((Module.finBasis Real E) i) j •
          e.symmL Real x (chartModelBasis E j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
    _ = ∑ j : Fin (Module.finrank Real E),
        (chartModelBasis E).repr ((Module.finBasis Real E) i) j •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x := by
      rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem solutionChartGramSmooth
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (x0 : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (S.metric p.1) x0 p.2 i j)
      (Set.Ioo alpha omega ×ˢ
        (trivializationAt E (TangentSpace I) x0).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x0
  have hframe :
      IsLocalFrameOn I E (∞ : WithTop ℕ∞)
        (e.localFrame (chartModelBasis E)) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞)
      (chartModelBasis E)
  have hbridge : ∀ {x : M}, x ∈ e.baseSet ->
      ∀ k : Fin (Module.finrank Real E),
        e.localFrame (chartModelBasis E) k x =
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 k x := by
    intro x hx k
    rw [e.localFrame_apply_of_mem_baseSet (chartModelBasis E) hx]
    rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply]
    change (e.linearEquivAt Real x hx).symm (chartModelBasis E k) =
      e.symmL Real x (chartModelBasis E k)
    rw [e.symmL_apply hx]
    rfl
  have hcomp :=
    hS.smoothMetric.frameCompSmooth
      (e.localFrame (chartModelBasis E)) hframe i j
  refine hcomp.congr fun p hp => ?_
  simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, hbridge hp.2 i, hbridge hp.2 j
    ]

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem coordRmSmoothInf
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (x0 : M)
    (t : TimeInterval.RealTimeInterval.RegularTime
      (TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (x : M) (hx : x ∈ chartLeviCivitaGoodSet (I := I) x0)
    (idx : Fin 4 -> Fin (Module.finrank Real E)) :
    ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M => S.rm04 p.1 p.2
        (fun q : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 (idx q) p.2))
      ((t : Real), x) := by
  let y := extChartAt I x0 x
  have hy : y ∈ interior (extChartAt I x0).target :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx
  have hsmooth := fun z i j =>
    solutionChartGramSmooth (I := I) hS z i j
  have hLower : ContDiffAt Real ∞
      (fun q : Real × E =>
        ∑ l : Fin (Module.finrank Real E),
          chartRiemannTensor (I := I) (S.metric q.1) x0
              (idx 2) (idx 0) (idx 1) l q.2 *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric q.1) x0 (idx 3) l q.2)
      ((t : Real), y) := by
    refine ContDiffAt.sum fun l _ => (DifferentialGeometry.Geometry.Curvature.chartRiemannTensor_contDiffAt
      (I := I) S.metric alpha omega x0 hsmooth t.2 hy
      (idx 2) (idx 0) (idx 1) l).mul ?_
    exact (DifferentialGeometry.Geometry.Metric.chartGramOnE_jointContDiffOn
      (I := I) S.metric alpha omega x0 hsmooth (idx 3) l).contDiffAt
        ((isOpen_Ioo.prod isOpen_interior).mem_nhds ⟨t.2, hy⟩)
  have hxsrc : x ∈ (extChartAt I x0).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  have hxchart : x ∈ (chartAt H x0).source := by
    rw [← extChartAt_source_eq_chartAt_source (I := I)]
    exact hxsrc
  have hmap : ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real (Real × E)) ∞
      (fun p : Real × M => (p.1, extChartAt I x0 p.2))
      ((t : Real), x) := by
    have hfst : ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun p : Real × M => p.1) ((t : Real), x) :=
      contMDiffAt_fst
    have hsnd : ContMDiffAt ((modelWithCornersSelf Real Real).prod I) I ∞
        (fun p : Real × M => p.2) ((t : Real), x) :=
      contMDiffAt_snd
    have hchart : ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real E) ∞
        (fun p : Real × M => extChartAt I x0 p.2) ((t : Real), x) :=
      (contMDiffAt_extChartAt' (I := I) (n := ∞) hxchart).comp ((t : Real), x) hsnd
    rw [contMDiffAt_prod_module_iff]
    constructor
    · apply hfst.congr_of_eventuallyEq
      · exact Filter.Eventually.of_forall fun _ => rfl
    · apply hchart.congr_of_eventuallyEq
      · exact Filter.Eventually.of_forall fun _ => rfl
  have hLowerM : ContMDiffAt (modelWithCornersSelf Real (Real × E))
      (modelWithCornersSelf Real Real) ∞
      (fun q : Real × E =>
        ∑ l : Fin (Module.finrank Real E),
          chartRiemannTensor (I := I) (S.metric q.1) x0
              (idx 2) (idx 0) (idx 1) l q.2 *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric q.1) x0 (idx 3) l q.2)
      ((t : Real), y) :=
    contMDiffAt_iff_contDiffAt.mpr hLower
  have hcomp := hLowerM.comp ((t : Real), x) hmap
  refine hcomp.congr_of_eventuallyEq ?_
  have hgoodNhd :
      {p : Real × M | p.2 ∈ chartLeviCivitaGoodSet (I := I) x0} ∈
        nhds ((t : Real), x) :=
    ((chartLeviCivitaGoodSet_isOpen (I := I) x0).preimage continuous_snd).mem_nhds hx
  filter_upwards [hgoodNhd] with p hp
  change metricRm04 (I := I) (M := M) (S.metric p.1) p.2
      (fun q : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 (idx q) p.2) = _
  rw [metricRm04_apply,
    coord_eq (I := I) (S.metric p.1) x0 idx hp]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, (extChartAt I x0).left_inv
    (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hp)]

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem coordRmFinSmooth
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (x0 : M)
    (t : TimeInterval.RealTimeInterval.RegularTime
      (TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (x : M) (hx : x ∈ chartLeviCivitaGoodSet (I := I) x0)
    (idx : Fin 4 -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M => solutionCurvatureComponents (I := I) S x0 p.1 p.2 idx)
      ((t : Real), x) := by
  let coeff : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      Fin (Module.finrank Real E) -> Real :=
    fun i j => (chartModelBasis E).repr ((Module.finBasis Real E) i) j
  have hsum : ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        ∑ slots : Fin 4 -> Fin (Module.finrank Real E),
          (∏ q : Fin 4, coeff (idx q) (slots q)) *
            S.rm04 p.1 p.2
              (fun q : Fin 4 =>
                DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 (slots q) p.2))
      ((t : Real), x) := by
    refine ContMDiffAt.sum fun slots _ => contMDiffAt_const.mul ?_
    exact coordRmSmoothInf (I := I) hS x0 t x hx slots
  refine hsum.congr_of_eventuallyEq ?_
  have hxframe : x ∈ DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x0 :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hframeNhd :
      {p : Real × M | p.2 ∈ DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x0} ∈
        nhds ((t : Real), x) :=
    ((DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet_open (I := I) x0).preimage continuous_snd).mem_nhds hxframe
  filter_upwards [hframeNhd] with p hp
  simp only [solutionCurvatureComponents_apply]
  let A := S.rm04 p.1 p.2
  change A (fun q : Fin 4 => DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0 (idx q) p.2) = _
  calc
    A (fun q : Fin 4 => DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0 (idx q) p.2) =
        A (fun q : Fin 4 =>
          ∑ j : Fin (Module.finrank Real E),
            coeff (idx q) j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j p.2) := by
      congr 1
      funext q
      exact coordFrame_chartSum (I := I) x0 hp (idx q)
    _ = ∑ slots : Fin 4 -> Fin (Module.finrank Real E),
        A (fun q : Fin 4 => coeff (idx q) (slots q) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 (slots q) p.2) := by
      exact A.map_sum fun q j =>
        coeff (idx q) j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j p.2
    _ = ∑ slots : Fin 4 -> Fin (Module.finrank Real E),
        (∏ q : Fin 4, coeff (idx q) (slots q)) *
          A (fun q : Fin 4 =>
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 (slots q) p.2) := by
      refine Finset.sum_congr rfl fun slots _ => ?_
      rw [A.map_smul_univ, smul_eq_mul]

end DifferentialGeometry.RicciFlow
