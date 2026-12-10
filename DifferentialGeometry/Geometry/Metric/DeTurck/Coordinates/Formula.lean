module

public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartLeviCivitaParallelExtend
public import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Components
public import DifferentialGeometry.Geometry.Metric.DeTurck.VectorField

public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartBasisVecFiber_eq_chartParallelExtend_on_baseSet
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (j : Fin (Module.finrank ℝ E)) :
    ∀ b',
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b' =
        chartParallelExtend (I := I) α b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) b' := by
  intro b'
  unfold chartParallelExtend
  have hcoe : ∀ z, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j z =
      trivFromE (I := I) α z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
    intro z
    unfold DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber trivFromE
    rfl
  have hround : trivToE (I := I) α b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j := by
    rw [hcoe b]
    exact (trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) hb ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
  rw [hround]
  exact hcoe b'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartBasisVecFiber_eventuallyEq_chartParallelExtend
    (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (j : Fin (Module.finrank ℝ E)) :
    (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b') =ᶠ[𝓝 b]
      fun b' : M =>
        chartParallelExtend (I := I) α b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) b' := by
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hopen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hbase_nhds : (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 b :=
    hopen.mem_nhds hb_base
  refine Filter.eventually_of_mem hbase_nhds ?_
  intro b' hb'
  exact chartBasisVecFiber_eq_chartParallelExtend_on_baseSet (I := I) α hb_base j b'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartBasisVecFiber_mdifferentiableAt
    (α : M) (j : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDiffAt (T% (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b')) b := by
  classical
  have hcontMDiff_on := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α j
  have hopen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hcontMDiff_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec (I := I) α j) b :=
    (hcontMDiff_on b hb).contMDiffAt (hopen.mem_nhds hb)
  exact hcontMDiff_at.mdifferentiableAt (by norm_num)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma leviCivitaConnection_chartBasisVecFiber_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (j : Fin (Module.finrank ℝ E)) (v : TangentSpace I b) :
    (leviCivitaConnection (I := I) g).toFun
        (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b') b v =
      trivFromE (I := I) α b
        (christoffelCorrection (I := I) g α b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) v) := by
  classical
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsection_diff : MDiffAt
      (T% (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b')) b :=
    chartBasisVecFiber_mdifferentiableAt (I := I) α j
      (chartLeviCivitaGoodSet_mem_baseSet (I := I) hb)
  have hparallel_diff : MDiffAt
      (T% (fun b' : M => chartParallelExtend (I := I) α b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) b')) b :=
    chartParallelExtend_mdifferentiableAt (I := I) α hb
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)
  have heq : (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b') =ᶠ[𝓝 b]
      fun b' : M =>
        chartParallelExtend (I := I) α b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) b' :=
    chartBasisVecFiber_eventuallyEq_chartParallelExtend (I := I) α hb j
  have hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  have hgood_nhds : chartLeviCivitaGoodSet (I := I) α ∈ 𝓝 b :=
    hgood_open.mem_nhds hb
  have hcov_eq :
      (leviCivitaConnection (I := I) g).toFun
          (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b') b =
        (leviCivitaConnection (I := I) g).toFun
          (fun b' : M =>
            chartParallelExtend (I := I) α b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) b') b := by
    have hLC := (leviCivitaConnection (I := I) g).isCovariantDerivativeOnUniv
    exact hLC.congr_of_eventuallyEq hsection_diff hparallel_diff
      (Filter.univ_mem) heq
  rw [show
        (leviCivitaConnection (I := I) g).toFun
            (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b') b v
          = (leviCivitaConnection (I := I) g).toFun
              (fun b' : M =>
                chartParallelExtend (I := I) α b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) b') b v from by
          rw [hcov_eq]]
  rw [leviCivitaConnection_chart_apply (I := I) g α hb hparallel_diff v]
  have hcompute := chartLeviCivita_chartParallelExtend_symm (I := I) g α hb
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) (fun _ : M => v)
  rw [hcompute]
  congr 1
  have hcancel := christoffelCorrection_symm_cancel (I := I) g α b
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) v
  rw [hcancel]
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have htriv : trivToE (I := I) α b
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) = (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j := by
    change trivToE (I := I) α b
        (trivFromE (I := I) α b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) = (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j
    exact (trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) hb_base ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
  rw [htriv]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifference_chartBasis_pair_eq
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k : Fin (Module.finrank ℝ E)) :
    ConnectionDifference.connectionDifference (I := I) g g' x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) =
      trivFromE (I := I) α x
        (christoffelCorrection (I := I) g α x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)) -
      trivFromE (I := I) α x
        (christoffelCorrection (I := I) g' α x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)) := by
  classical
  have hsection_diff : MDiffAt
      (T% (fun b' : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b')) x :=
    chartBasisVecFiber_mdifferentiableAt (I := I) α j
      (chartLeviCivitaGoodSet_mem_baseSet (I := I) hx)
  rw [ConnectionDifference.connectionDifference_apply (I := I) g g' hsection_diff
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)]
  rw [leviCivitaConnection_chartBasisVecFiber_eq (I := I) g α hx j
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)]
  rw [leviCivitaConnection_chartBasisVecFiber_eq (I := I) g' α hx j
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma coord_christoffelCorrection_chartBasis_pair
    (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k p : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord p)
        (christoffelCorrection (I := I) g α x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)) =
      ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) := by
  classical
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  rw [christoffelCorrection_apply (I := I) g α x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)]
  have htriv : trivToE (I := I) α x
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) = (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
    change trivToE (I := I) α x
        (trivFromE (I := I) α x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) = (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k
    exact (trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) hx_base ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
  rw [htriv]
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · rw [map_sum]
    rw [Finset.sum_eq_single j]
    · rw [map_sum]
      rw [Finset.sum_eq_single p]
      · rw [LinearMap.map_smul, smul_eq_mul]
        simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ↓reduceIte]
        ring
      · intro k' _ hk'
        rw [LinearMap.map_smul, smul_eq_mul]
        simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ite_eq_right hk', mul_zero]
      · intro h
        exact absurd (Finset.mem_univ p) h
    · intro j' _ hj'
      rw [map_sum]
      refine Finset.sum_eq_zero (fun p' _ => ?_)
      rw [LinearMap.map_smul, smul_eq_mul]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (Ne.symm hj')]
      ring
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro k' _ hk'
    rw [map_sum]
    refine Finset.sum_eq_zero (fun j' _ => ?_)
    rw [map_sum]
    refine Finset.sum_eq_zero (fun p' _ => ?_)
    rw [LinearMap.map_smul, smul_eq_mul]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right (Ne.symm hk')]
    ring
  · intro h
    exact absurd (Finset.mem_univ k) h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma trivFromE_eq_chartBasisVecFiber_sum
    (α : M) (x : M) (y : E) :
    trivFromE (I := I) α x y =
      ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr y) p •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
  classical
  have hexp : y =
      ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr y) p • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) p := by
    exact ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_equivFun y).symm
  conv_lhs => rw [hexp]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [ContinuousLinearMap.map_smul]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifference_chartBasis_pair_eq_sum
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k : Fin (Module.finrank ℝ E)) :
    ConnectionDifference.connectionDifference (I := I) g g' x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) =
      ∑ p : Fin (Module.finrank ℝ E),
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
          ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x)) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
  classical
  rw [connectionDifference_chartBasis_pair_eq (I := I) g g' α hx j k]
  set Cg : E := christoffelCorrection (I := I) g α x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) with hCg_def
  set Cg' : E := christoffelCorrection (I := I) g' α x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) with hCg'_def
  rw [trivFromE_eq_chartBasisVecFiber_sum (I := I) α x Cg]
  rw [trivFromE_eq_chartBasisVecFiber_sum (I := I) α x Cg']
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← sub_smul]
  congr 1
  have hcoord_g : ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Cg) p =
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord p) Cg := rfl
  have hcoord_g' : ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Cg') p =
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord p) Cg' := rfl
  rw [hcoord_g, hcoord_g']
  rw [hCg_def, hCg'_def]
  rw [coord_christoffelCorrection_chartBasis_pair (I := I) g α hx j k p]
  rw [coord_christoffelCorrection_chartBasis_pair (I := I) g' α hx j k p]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckChartLocal_eq_chartDeTurckVFComp_sum
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    deTurckChartLocal (I := I) g g' α x =
      ∑ p : Fin (Module.finrank ℝ E),
        Coordinates.chartDeTurckVFComp (I := I) g g' α p (extChartAt I α x) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
  classical
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  rw [deTurckChartLocal_def]
  have hreplace :
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x j k •
          ConnectionDifference.connectionDifference (I := I) g g' x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x j k •
          ∑ p : Fin (Module.finrank ℝ E),
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
              ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x)) •
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [connectionDifference_chartBasis_pair_eq_sum (I := I) g g' α hx j k]
  rw [hreplace]
  have hpush :
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x j k •
          ∑ p : Fin (Module.finrank ℝ E),
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
              ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x)) •
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ∑ p : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) g α x j k *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
              ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [smul_smul]
  rw [hpush]
  have hcomm1 :
      ∀ j : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          ∑ p : Fin (Module.finrank ℝ E),
            (chartInvGramMatrix (I := I) g α x j k *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x =
        ∑ p : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (chartInvGramMatrix (I := I) g α x j k *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
    intro j
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun j _ => hcomm1 j)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  have hinner_pull :
      ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (chartInvGramMatrix (I := I) g α x j k *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x =
        ∑ j : Fin (Module.finrank ℝ E),
          (∑ k : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x j k *
                (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_smul]
  rw [hinner_pull]
  rw [← Finset.sum_smul]
  congr 1
  rw [Coordinates.chartDeTurckVFComp_def]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  have hinv_eq : chartInvGramMatrix (I := I) g α x a b =
      chartInvGramOnE (I := I) g α a b (extChartAt I α x) := by
    rw [chartInvGramOnE_def]
    have hsrc : x ∈ (extChartAt I α).source :=
      chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
    have hinv : (extChartAt I α).symm ((extChartAt I α) x) = x :=
      (extChartAt I α).left_inv hsrc
    rw [hinv]
  rw [hinv_eq]
  congr 1
  rw [ChartBridge.chartChristoffel_symm (I := I) g α b a p (extChartAt I α x)]
  rw [ChartBridge.chartChristoffel_symm (I := I) g' α b a p (extChartAt I α x)]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem deTurckVF_apply_eq_chartDeTurckVFComp_sum
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    (deTurckVF (I := I) g g' :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
      ∑ p : Fin (Module.finrank ℝ E),
        Coordinates.chartDeTurckVFComp (I := I) g g' α p (extChartAt I α x) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
  rw [deTurckVF_apply (I := I) g g' x]
  have hxα_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  rw [← deTurckChartLocal_eq_deTurckFun (I := I) g g' α hxα_base]
  exact deTurckChartLocal_eq_chartDeTurckVFComp_sum (I := I) g g' α hx

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckVF_apply_eq_chartDeTurckVFComp_sum_self
    (g g' : SmoothRiemannianMetric I M) (x : M) :
    (deTurckVF (I := I) g g' :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
      ∑ p : Fin (Module.finrank ℝ E),
        Coordinates.chartDeTurckVFComp (I := I) g g' x p (extChartAt I x x) •
          (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) p := by
  rw [deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) g g' x
    (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))]
  exact Finset.sum_congr rfl (fun p _ ↦ congrArg _ (chartBasisVecFiber_self (I := I) x p))


end DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates
