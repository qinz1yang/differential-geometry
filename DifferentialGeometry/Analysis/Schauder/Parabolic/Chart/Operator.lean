module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder
public import DifferentialGeometry.Analysis.Schauder.Parabolic.Chart.Basic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Analysis.Schauder.Holder.SecondOrderComposition

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Schauder

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
  [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev Operator.EuclN (E : Type*) [NormedAddCommGroup E] [NormedSpace Real E] :=
  EuclideanSpace Real (Fin (Module.finrank Real E))

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem parabolicGradientComponent_euclideanChartRepresentation
    (alpha : M) (u : Real → M → Real)
    (k : Fin (Module.finrank Real E)) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicGradientComponent
        (parabolicEuclideanChartRepresentation I alpha u) k p =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) alpha (u p.time))
        ((toEuclidean (E := E)).symm p.space) := by
  let w : Real → E → Real := fun t y ↦ scalarOnE (I := I) alpha (u t) y
  have hjet := parabolicSpatialJet_linearEquiv
    (toEuclidean (E := E)).symm w 1 p
  unfold parabolicGradientComponent
  rw [show parabolicSpatialJet 1
      (parabolicEuclideanChartRepresentation I alpha u) p =
        (parabolicSpatialJet 1 w
          (parabolicLinearMap
            ((toEuclidean (E := E)).symm : Operator.EuclN E →L[Real] E) p)).compContinuousLinearMap
              (fun _ ↦ ((toEuclidean (E := E)).symm : Operator.EuclN E →L[Real] E)) by
    exact hjet]
  simp only [continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc
    _ = (parabolicSpatialJet 1 w
          (parabolicLinearMap
            ((toEuclidean (E := E)).symm : Operator.EuclN E →L[Real] E) p))
        ![(toEuclidean (E := E)).symm
          (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real k)] := by
      congr 1
      funext q
      fin_cases q
      rfl
    _ = _ := by
      change iteratedFDeriv Real 1 (w p.time)
        ((toEuclidean (E := E)).symm p.space)
        ![(toEuclidean (E := E)).symm
          (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real k)] = _
      rw [show (toEuclidean (E := E)).symm
          (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real k) =
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k by
        rw [EuclideanSpace.basisFun_apply, DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]]
      exact (DifferentialGeometry.Analysis.Calculus.partialDeriv_eq_iteratedFDeriv_one
        (scalarOnE (I := I) alpha (u p.time)) k
          ((toEuclidean (E := E)).symm p.space)).symm

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem parabolicHessianComponent_euclideanChartRepresentation
    (alpha : M) (u : Real → M → Real)
    (i j : Fin (Module.finrank Real E)) (p : ParabolicPoint (Operator.EuclN E))
    (hu : ContDiffAt Real ∞ (scalarOnE (I := I) alpha (u p.time))
      ((toEuclidean (E := E)).symm p.space)) :
    parabolicHessianComponent
        (parabolicEuclideanChartRepresentation I alpha u) i j p =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) alpha (u p.time)))
        ((toEuclidean (E := E)).symm p.space) := by
  let e : Operator.EuclN E →L[Real] E := (toEuclidean (E := E)).symm
  let phi : Operator.EuclN E → E := fun x => e x
  let f : E → Real := scalarOnE (I := I) alpha (u p.time)
  have hf : ContDiffAt Real 2 f (phi p.space) := by
    change ContDiffAt Real 2 (scalarOnE (I := I) alpha (u p.time))
      ((toEuclidean (E := E)).symm p.space)
    exact hu.of_le (by norm_num)
  have hphi : ContDiffAt Real 2 phi p.space := by
    fun_prop
  have hchain := hessianCurryEquiv_iteratedFDeriv_two_comp
    (f := f) (phi := phi) hf hphi
  have hDphiFun : fderiv Real phi = fun _ => e := by
    funext x
    exact (e.hasFDerivAt (x := x)).fderiv
  have hDphi : fderiv Real phi p.space = e := by
    rw [hDphiFun]
  have hD2phi : hessianCurryEquiv (Operator.EuclN E) E
      (iteratedFDeriv Real 2 phi p.space) = 0 := by
    rw [hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv, hDphiFun]
    simp
  have hbasis (k : Fin (Module.finrank Real E)) :
      e (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real k) =
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k := by
    change (toEuclidean (E := E)).symm
        (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real k) =
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k
    rw [EuclideanSpace.basisFun_apply,
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]
  change hessianCurryEquiv (Operator.EuclN E) Real
      (iteratedFDeriv Real 2 (f ∘ phi) p.space)
      (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real i)
      (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real j) =
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (scalarOnE (I := I) alpha (u p.time)))
      ((toEuclidean (E := E)).symm p.space)
  rw [hchain, hDphi, hD2phi]
  simp only [c2PullbackHessian, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, zero_apply,
    ContinuousLinearMap.map_zero, zero_add]
  simp only [hessianCurryEquiv, LinearIsometryEquiv.trans_apply,
    continuousMultilinearCurryFin1_apply,
    continuousMultilinearCurryRightEquiv_apply']
  rw [hbasis i, hbasis j]
  rw [show (Fin.snoc (Fin.snoc 0
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i))
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j) : Fin 2 → E) =
      ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i,
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j] by
    funext k
    fin_cases k <;> rfl]
  rw [show phi p.space = (toEuclidean (E := E)).symm p.space by rfl]
  simpa only [f] using
    (DifferentialGeometry.Analysis.Calculus.partialDeriv_partialDeriv_eq_iteratedFDeriv_two
      f hu i j).symm

def euclideanChartPoint
    (alpha : M) (p : ParabolicPoint (Operator.EuclN E)) : M :=
  (extChartAt I alpha).symm ((toEuclidean (E := E)).symm p.space)

def parabolicChartPrincipalCoefficient
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j : Fin (Module.finrank Real E)) :
    ParabolicPoint (Operator.EuclN E) → Real :=
  fun p ↦ chartInvGramMatrix (I := I) (g p.time) alpha
    (euclideanChartPoint (I := I) alpha p) i j

def parabolicChartChristoffelCoefficient
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j k : Fin (Module.finrank Real E)) :
    ParabolicPoint (Operator.EuclN E) → Real :=
  fun p ↦ chartChristoffel (I := I) (g p.time) alpha i j k
    ((toEuclidean (E := E)).symm p.space)

def parabolicChartDriftCoefficient
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (k : Fin (Module.finrank Real E)) :
    ParabolicPoint (Operator.EuclN E) → Real :=
  fun p ↦ -∑ i, ∑ j,
    parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
      parabolicChartChristoffelCoefficient (I := I) g alpha i j k p

def parabolicChartPotentialCoefficient
    (V : Real → M → Real) (alpha : M) :
    ParabolicPoint (Operator.EuclN E) → Real :=
  fun p ↦ V p.time (euclideanChartPoint (I := I) alpha p)

def parabolicNondivergenceOperatorInEuclideanChart
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (alpha : M) (u : Real → M → Real) :
    ParabolicPoint (Operator.EuclN E) → Real :=
  parabolicNondivergenceOperator
    (parabolicChartPrincipalCoefficient (I := I) g alpha)
    (parabolicChartDriftCoefficient (I := I) g alpha)
    (parabolicChartPotentialCoefficient (I := I) V alpha)
    (parabolicEuclideanChartRepresentation I alpha u)

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
@[simp]
theorem euclideanChartPoint_apply
    (alpha : M) (p : ParabolicPoint (Operator.EuclN E)) :
    euclideanChartPoint (I := I) alpha p =
      (extChartAt I alpha).symm ((toEuclidean (E := E)).symm p.space) :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicChartPrincipalCoefficient_apply
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j : Fin (Module.finrank Real E)) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicChartPrincipalCoefficient (I := I) g alpha i j p =
      chartInvGramMatrix (I := I) (g p.time) alpha
        (euclideanChartPoint (I := I) alpha p) i j :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicChartChristoffelCoefficient_apply
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j k : Fin (Module.finrank Real E)) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicChartChristoffelCoefficient (I := I) g alpha i j k p =
      chartChristoffel (I := I) (g p.time) alpha i j k
        ((toEuclidean (E := E)).symm p.space) :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicChartDriftCoefficient_apply
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (k : Fin (Module.finrank Real E)) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicChartDriftCoefficient (I := I) g alpha k p =
      -∑ i, ∑ j,
        parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
          parabolicChartChristoffelCoefficient (I := I) g alpha i j k p :=
  rfl

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
@[simp]
theorem parabolicChartPotentialCoefficient_apply
    (V : Real → M → Real) (alpha : M) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicChartPotentialCoefficient (I := I) V alpha p =
      V p.time (euclideanChartPoint (I := I) alpha p) :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicNondivergenceOperatorInEuclideanChart_apply
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicNondivergenceOperatorInEuclideanChart (I := I)
        g V alpha u p =
      parabolicNondivergenceOperator
        (parabolicChartPrincipalCoefficient (I := I) g alpha)
        (parabolicChartDriftCoefficient (I := I) g alpha)
        (parabolicChartPotentialCoefficient (I := I) V alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p :=
  rfl

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem euclideanChartPoint_mem_source
    (alpha : M) (p : ParabolicPoint (Operator.EuclN E))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target) :
    euclideanChartPoint (I := I) alpha p ∈ (chartAt H alpha).source := by
  rw [← extChartAt_source (I := I) alpha]
  exact (extChartAt I alpha).map_target hp

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem extChartAt_euclideanChartPoint
    (alpha : M) (p : ParabolicPoint (Operator.EuclN E))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target) :
    extChartAt I alpha (euclideanChartPoint (I := I) alpha p) =
      (toEuclidean (E := E)).symm p.space := by
  exact (extChartAt I alpha).right_inv hp

omit [NeZero (Module.finrank Real E)] in
theorem parabolicVariableMatrixLap_euclideanChartRepresentation
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (u : Real → M → Real) (p : ParabolicPoint (Operator.EuclN E))
    (hu : ContDiffAt Real ∞ (scalarOnE (I := I) alpha (u p.time))
      ((toEuclidean (E := E)).symm p.space)) :
    parabolicVariableMatrixLap (parabolicChartPrincipalCoefficient (I := I) g alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      ∑ i, ∑ j, parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) alpha (u p.time)))
          ((toEuclidean (E := E)).symm p.space) := by
  classical
  unfold parabolicVariableMatrixLap matrixLap
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
      parabolicHessianComponent
        (parabolicEuclideanChartRepresentation I alpha u) i j p = _
  rw [parabolicHessianComponent_euclideanChartRepresentation (I := I) alpha u i j p hu]

omit [NeZero (Module.finrank Real E)] in
theorem parabolicDriftTerm_euclideanChartRepresentation
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (u : Real → M → Real) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicDriftTerm (parabolicChartDriftCoefficient (I := I) g alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      -∑ i, ∑ j,
        parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
          (∑ k, parabolicChartChristoffelCoefficient (I := I) g alpha i j k p *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) alpha (u p.time))
              ((toEuclidean (E := E)).symm p.space)) := by
  classical
  unfold parabolicDriftTerm parabolicChartDriftCoefficient
  simp_rw [parabolicGradientComponent_euclideanChartRepresentation (I := I) alpha u]
  simp only [smul_eq_mul, neg_mul]
  rw [Finset.sum_neg_distrib]
  apply neg_inj.mpr
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem parabolicTimeDerivative_euclideanChartRepresentation
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicTimeDerivative
        (parabolicEuclideanChartRepresentation I alpha u) p =
      fderiv Real (fun t ↦ u t (euclideanChartPoint (I := I) alpha p)) p.time 1 := by
  rfl

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem parabolicPotentialTerm_euclideanChartRepresentation
    (V : Real → M → Real) (alpha : M) (u : Real → M → Real)
    (p : ParabolicPoint (Operator.EuclN E)) :
    parabolicPotentialTerm (parabolicChartPotentialCoefficient (I := I) V alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      V p.time (euclideanChartPoint (I := I) alpha p) *
        u p.time (euclideanChartPoint (I := I) alpha p) := by
  rfl

omit [NeZero (Module.finrank Real E)] in
theorem parabolicVariableMatrixLap_add_driftTerm_eq_laplacian_in_euclideanChart
    [I.Boundaryless] [T2Space M]
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (u : Real → M → Real) (p : ParabolicPoint (Operator.EuclN E))
    (hu : ContMDiff I 𝓘(Real, Real) ∞ (u p.time))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target) :
    parabolicVariableMatrixLap (parabolicChartPrincipalCoefficient (I := I) g alpha)
          (parabolicEuclideanChartRepresentation I alpha u) p +
        parabolicDriftTerm (parabolicChartDriftCoefficient (I := I) g alpha)
          (parabolicEuclideanChartRepresentation I alpha u) p =
      laplacian (I := I) (leviCivitaConnection (I := I) (g p.time)) (g p.time)
        (u p.time) (euclideanChartPoint (I := I) alpha p) := by
  classical
  have hcoord : ContDiffAt Real ∞ (scalarOnE (I := I) alpha (u p.time))
      ((toEuclidean (E := E)).symm p.space) :=
    (scalarOnE_contDiffOn (I := I) alpha hu).contDiffAt
      ((isOpen_extChartAt_target (I := I) alpha).mem_nhds hp)
  have hlap := laplacian_eq_chart_hessian_trace (I := I) (g p.time) alpha hu
    (euclideanChartPoint_mem_source (I := I) alpha p hp)
  rw [LeviCivita_eq_leviCivitaConnection] at hlap
  rw [parabolicVariableMatrixLap_euclideanChartRepresentation (I := I) g alpha u p hcoord,
    parabolicDriftTerm_euclideanChartRepresentation (I := I) g alpha u p, hlap]
  simp_rw [chartHessianTensor_def, chartIteratedPartialDeriv_def,
    extChartAt_euclideanChartPoint (I := I) alpha p hp]
  unfold parabolicChartPrincipalCoefficient parabolicChartChristoffelCoefficient
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

omit [NeZero (Module.finrank Real E)] in
theorem parabolicNondivergenceOperator_eq_intrinsic_in_euclideanChart
    [I.Boundaryless] [T2Space M]
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Operator.EuclN E))
    (hu : ContMDiff I 𝓘(Real, Real) ∞ (u p.time))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target) :
    parabolicNondivergenceOperator
        (parabolicChartPrincipalCoefficient (I := I) g alpha)
        (parabolicChartDriftCoefficient (I := I) g alpha)
        (parabolicChartPotentialCoefficient (I := I) V alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      fderiv Real (fun t ↦ u t (euclideanChartPoint (I := I) alpha p)) p.time 1 -
        laplacian (I := I) (leviCivitaConnection (I := I) (g p.time)) (g p.time)
          (u p.time) (euclideanChartPoint (I := I) alpha p) -
        V p.time (euclideanChartPoint (I := I) alpha p) *
          u p.time (euclideanChartPoint (I := I) alpha p) := by
  rw [show parabolicNondivergenceOperator
      (parabolicChartPrincipalCoefficient (I := I) g alpha)
      (parabolicChartDriftCoefficient (I := I) g alpha)
      (parabolicChartPotentialCoefficient (I := I) V alpha)
      (parabolicEuclideanChartRepresentation I alpha u) p =
        parabolicTimeDerivative
            (parabolicEuclideanChartRepresentation I alpha u) p -
          (parabolicVariableMatrixLap (parabolicChartPrincipalCoefficient (I := I) g alpha)
              (parabolicEuclideanChartRepresentation I alpha u) p +
            parabolicDriftTerm (parabolicChartDriftCoefficient (I := I) g alpha)
              (parabolicEuclideanChartRepresentation I alpha u) p) -
          parabolicPotentialTerm (parabolicChartPotentialCoefficient (I := I) V alpha)
            (parabolicEuclideanChartRepresentation I alpha u) p by
    unfold parabolicNondivergenceOperator parabolicVariableMatrixOperator
      parabolicLowerOrderTerm
    simp only [Pi.sub_apply, Pi.add_apply]
    abel]
  rw [parabolicTimeDerivative_euclideanChartRepresentation (I := I) alpha u p,
    parabolicVariableMatrixLap_add_driftTerm_eq_laplacian_in_euclideanChart
      (I := I) g alpha u p hu hp,
    parabolicPotentialTerm_euclideanChartRepresentation (I := I) V alpha u p]

omit [NeZero (Module.finrank Real E)] in
theorem parabolicNondivergenceOperatorInEuclideanChart_eq_intrinsic
    [I.Boundaryless] [T2Space M]
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Operator.EuclN E))
    (hu : ContMDiff I 𝓘(Real, Real) ∞ (u p.time))
    (hp : (toEuclidean (E := E)).symm p.space ∈
      (extChartAt I alpha).target) :
    parabolicNondivergenceOperatorInEuclideanChart (I := I)
        g V alpha u p =
      fderiv Real (fun t ↦ u t (euclideanChartPoint (I := I) alpha p))
          p.time 1 -
        laplacian (I := I) (leviCivitaConnection (I := I) (g p.time)) (g p.time)
          (u p.time) (euclideanChartPoint (I := I) alpha p) -
        V p.time (euclideanChartPoint (I := I) alpha p) *
          u p.time (euclideanChartPoint (I := I) alpha p) := by
  exact parabolicNondivergenceOperator_eq_intrinsic_in_euclideanChart
    (I := I) g V alpha u p hu hp

omit [NeZero (Module.finrank Real E)] in
theorem parabolicNondivergenceOperator_euclideanChartRepresentation_eq_laplacianAt
    [I.Boundaryless] [T2Space M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (V : Real → M → Real) (alpha : M) (u : Real → M → Real)
    (p : ParabolicPoint (Operator.EuclN E))
    (hu : ContMDiff I 𝓘(Real, Real) ∞ (u p.time))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target)
    (hconn : G.connection p.time = leviCivitaConnection (I := I) (G.metric p.time)) :
    parabolicNondivergenceOperator
        (parabolicChartPrincipalCoefficient (I := I) G.metric alpha)
        (parabolicChartDriftCoefficient (I := I) G.metric alpha)
        (parabolicChartPotentialCoefficient (I := I) V alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      fderiv Real (fun t ↦ u t (euclideanChartPoint (I := I) alpha p)) p.time 1 -
        laplacianAt (I := I) G p.time (u p.time)
          (euclideanChartPoint (I := I) alpha p) -
        V p.time (euclideanChartPoint (I := I) alpha p) *
          u p.time (euclideanChartPoint (I := I) alpha p) := by
  rw [parabolicNondivergenceOperator_eq_intrinsic_in_euclideanChart
    (I := I) G.metric V alpha u p hu hp]
  unfold laplacianAt
  rw [hconn]

end DifferentialGeometry.Analysis.Schauder
