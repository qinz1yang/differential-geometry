module

public import DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.Ball
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder
public import DifferentialGeometry.Analysis.Schauder.Parabolic.Chart.Basic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Analysis.Schauder.Holder.SecondOrderComposition
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import DifferentialGeometry.Analysis.Schauder.Elliptic.CompactEllipticity
public import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn

@[expose] public section

noncomputable section

section

noncomputable section

open Real Set
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def parabolicBallCutoffExtension
    (center : V) (r R : Real)
    (f0 : F) (f : ParabolicPoint V → F) : ParabolicPoint V → F :=
  cutoffExtension (fun p ↦ ballCutoff center r R p.space) f0 f

def parabolicBallCutoffExtensionHolderConst
    (r R : Real) (Kf Mf : NNReal) (f0 : F) : NNReal :=
  Kf + (Mf + ‖f0‖₊) * ballCutoffHolderConst r R

def parabolicBallCutoffExtensionSupConst
    (Mf : NNReal) (f0 : F) : NNReal :=
  ‖f0‖₊ + (Mf + ‖f0‖₊)

omit [InnerProductSpace Real V] [FiniteDimensional Real V] in
theorem parabolicBallCutoffExtension_apply
    (center : V) (r R : Real)
    (f0 : F) (f : ParabolicPoint V → F) (p : ParabolicPoint V) :
    parabolicBallCutoffExtension center r R f0 f p =
      f0 + ballCutoff center r R p.space • (f p - f0) :=
  rfl

omit [InnerProductSpace Real V] [FiniteDimensional Real V] in
theorem parabolicBallCutoffExtension_eq_of_mem_closedBall
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (f0 : F) (f : ParabolicPoint V → F) (p : ParabolicPoint V)
    (hp : p.space ∈ Metric.closedBall center r) :
    parabolicBallCutoffExtension center r R f0 f p = f p := by
  apply cutoffExtension_eq_of_eq_one
  exact ballCutoff_eq_one_of_mem_closedBall hr hrR hp

omit [InnerProductSpace Real V] [FiniteDimensional Real V] in
theorem parabolicBallCutoffExtension_eq_of_not_mem_ball
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (f0 : F) (f : ParabolicPoint V → F) (p : ParabolicPoint V)
    (hp : p.space ∉ Metric.ball center R) :
    parabolicBallCutoffExtension center r R f0 f p = f0 := by
  apply cutoffExtension_eq_of_eq_zero
  exact ballCutoff_eq_zero_of_not_mem_ball hr hrR hp

omit [FiniteDimensional Real V] in
theorem parabolicBallCutoffExtension_holderWith
    {J : Set Real} {alpha Kf Mf : NNReal}
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1)
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (f0 : F) (f : ParabolicPoint V → F)
    (hf : HolderWith Kf alpha
      ((parabolicCylinder J (Metric.ball center R)).domRestrict f))
    (hfNorm : ∀ p, p ∈ parabolicCylinder J (Metric.ball center R) →
      ‖f p‖ ≤ Mf) :
    HolderWith (parabolicBallCutoffExtensionHolderConst r R Kf Mf f0)
      alpha ((parabolicCylinder J Set.univ).domRestrict
        (parabolicBallCutoffExtension center r R f0 f)) := by
  let Q := parabolicCylinder J (Set.univ : Set V)
  let U := parabolicCylinder J (Metric.ball center R)
  let chi : ParabolicPoint V → Real := fun p ↦ ballCutoff center r R p.space
  have hspace : LipschitzWith 1 (fun p : ParabolicPoint V ↦ p.space) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [NNReal.coe_one, one_mul]
    rw [← parabolicPoint_time_space p, ← parabolicPoint_time_space q,
      dist_parabolicPoint]
    exact le_max_right _ _
  have hchiGlobal : HolderWith (ballCutoffHolderConst r R) alpha chi := by
    have hcomp := (ballCutoff_holderWith (center := center)
      hr hrR halpha0 halpha1).comp
      hspace.holderWith
    intro p q
    simpa only [chi, NNReal.one_rpow, mul_one, Function.comp_apply] using hcomp p q
  have hchi : HolderWith (ballCutoffHolderConst r R) alpha
      (Q.domRestrict chi) := hchiGlobal.holderOnWith Q |>.holderWith
  have hQU : Q ∩ U = U := by
    apply Set.inter_eq_right.mpr
    intro p hp
    exact ⟨hp.1, Set.mem_univ p.space⟩
  have hf' : HolderWith Kf alpha ((Q ∩ U).domRestrict f) := by
    rw [hQU]
    exact hf
  have hchiNorm : ∀ p, p ∈ Q → p ∈ U → ‖chi p‖ ≤ (1 : NNReal) := by
    intro p _hpQ _hpU
    change ‖ballCutoff center r R p.space‖ ≤ (1 : NNReal)
    rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_mem_Icc center r R p.space).1]
    exact_mod_cast (ballCutoff_mem_Icc center r R p.space).2
  have hchiZero : ∀ p, p ∈ Q → p ∉ U → chi p = 0 := by
    intro p hpQ hpU
    apply ballCutoff_eq_zero_of_not_mem_ball hr hrR
    intro hpball
    exact hpU ⟨hpQ.1, hpball⟩
  simpa only [parabolicBallCutoffExtension,
    parabolicBallCutoffExtensionHolderConst, one_mul, Q, U, chi] using
    (cutoffExtension_holderWith chi f0 f hchi hf' hchiNorm
      (fun p _ hp ↦ hfNorm p hp) hchiZero)

omit [InnerProductSpace Real V] [FiniteDimensional Real V] in
theorem norm_parabolicBallCutoffExtension_le
    {J : Set Real} {Mf : NNReal}
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (f0 : F) (f : ParabolicPoint V → F)
    (hfNorm : ∀ p, p ∈ parabolicCylinder J (Metric.ball center R) →
      ‖f p‖ ≤ Mf) :
    ∀ p, p ∈ parabolicCylinder J Set.univ →
      ‖parabolicBallCutoffExtension center r R f0 f p‖ ≤
        parabolicBallCutoffExtensionSupConst Mf f0 := by
  let Q := parabolicCylinder J (Set.univ : Set V)
  let U := parabolicCylinder J (Metric.ball center R)
  let chi : ParabolicPoint V → Real := fun p ↦ ballCutoff center r R p.space
  have hchiNorm : ∀ p, p ∈ Q → p ∈ U → ‖chi p‖ ≤ (1 : NNReal) := by
    intro p _hpQ _hpU
    change ‖ballCutoff center r R p.space‖ ≤ (1 : NNReal)
    rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_mem_Icc center r R p.space).1]
    exact_mod_cast (ballCutoff_mem_Icc center r R p.space).2
  have hchiZero : ∀ p, p ∈ Q → p ∉ U → chi p = 0 := by
    intro p hpQ hpU
    apply ballCutoff_eq_zero_of_not_mem_ball hr hrR
    intro hpball
    exact hpU ⟨hpQ.1, hpball⟩
  simpa only [parabolicBallCutoffExtension,
    parabolicBallCutoffExtensionSupConst, one_mul, Q, U, chi,
    NNReal.coe_add, NNReal.coe_one] using
    (norm_cutoffExtension_le chi f0 f hchiNorm
      (fun p _ hp ↦ hfNorm p hp) hchiZero)

end DifferentialGeometry.Analysis.Schauder

end
end

section

noncomputable section

open Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Schauder

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
  [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev Parabolic.Chart.Extension.Operator.EuclN (E : Type*) [NormedAddCommGroup E] [NormedSpace Real E] :=
  EuclideanSpace Real (Fin (Module.finrank Real E))

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem parabolicGradientComponent_euclideanChartRepresentation
    (alpha : M) (u : Real → M → Real)
    (k : Fin (Module.finrank Real E)) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicGradientComponent
        (parabolicEuclideanChartRepresentation I alpha u) k p =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) alpha (u p.time))
        ((toEuclidean (E := E)).symm p.space) := by
  let w : Real → E → Real := fun t y ↦ scalarOnE (I := I) alpha (u t) y
  have hjet := parabolicSpatialJet_linearEquiv
    (toEuclidean (E := E)).symm w 1 p
  unfold parabolicGradientComponent
  rw [show parabolicSpatialJet 1
      (parabolicEuclideanChartRepresentation I alpha u) p =
        (parabolicSpatialJet 1 w
          (parabolicLinearMap
            ((toEuclidean (E := E)).symm : Parabolic.Chart.Extension.Operator.EuclN E →L[Real] E) p)).compContinuousLinearMap
              (fun _ ↦ ((toEuclidean (E := E)).symm : Parabolic.Chart.Extension.Operator.EuclN E →L[Real] E)) by
    exact hjet]
  simp only [continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc
    _ = (parabolicSpatialJet 1 w
          (parabolicLinearMap
            ((toEuclidean (E := E)).symm : Parabolic.Chart.Extension.Operator.EuclN E →L[Real] E) p))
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
            DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k by
        rw [EuclideanSpace.basisFun_apply, DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis_apply]]
      exact (DifferentialGeometry.Analysis.Calculus.partialDeriv_eq_iteratedFDeriv_one
        (scalarOnE (I := I) alpha (u p.time)) k
          ((toEuclidean (E := E)).symm p.space)).symm

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem parabolicHessianComponent_euclideanChartRepresentation
    (alpha : M) (u : Real → M → Real)
    (i j : Fin (Module.finrank Real E)) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
    (hu : ContDiffAt Real ∞ (scalarOnE (I := I) alpha (u p.time))
      ((toEuclidean (E := E)).symm p.space)) :
    parabolicHessianComponent
        (parabolicEuclideanChartRepresentation I alpha u) i j p =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) alpha (u p.time)))
        ((toEuclidean (E := E)).symm p.space) := by
  let e : Parabolic.Chart.Extension.Operator.EuclN E →L[Real] E := (toEuclidean (E := E)).symm
  let phi : Parabolic.Chart.Extension.Operator.EuclN E → E := fun x => e x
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
  have hD2phi : hessianCurryEquiv (Parabolic.Chart.Extension.Operator.EuclN E) E
      (iteratedFDeriv Real 2 phi p.space) = 0 := by
    rw [hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv, hDphiFun]
    simp
  have hbasis (k : Fin (Module.finrank Real E)) :
      e (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real k) =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
    change (toEuclidean (E := E)).symm
        (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real k) =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k
    rw [EuclideanSpace.basisFun_apply,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis_apply]
  change hessianCurryEquiv (Parabolic.Chart.Extension.Operator.EuclN E) Real
      (iteratedFDeriv Real 2 (f ∘ phi) p.space)
      (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real i)
      (EuclideanSpace.basisFun (Fin (Module.finrank Real E)) Real j) =
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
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
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i))
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j) : Fin 2 → E) =
      ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i,
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j] by
    funext k
    fin_cases k <;> rfl]
  rw [show phi p.space = (toEuclidean (E := E)).symm p.space by rfl]
  simpa only [f] using
    (DifferentialGeometry.Analysis.Calculus.partialDeriv_partialDeriv_eq_iteratedFDeriv_two
      f hu i j).symm

def euclideanChartPoint
    (alpha : M) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) : M :=
  (extChartAt I alpha).symm ((toEuclidean (E := E)).symm p.space)

def parabolicChartPrincipalCoefficient
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j : Fin (Module.finrank Real E)) :
    ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E) → Real :=
  fun p ↦ chartInvGramMatrix (I := I) (g p.time) alpha
    (euclideanChartPoint (I := I) alpha p) i j

def parabolicChartChristoffelCoefficient
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j k : Fin (Module.finrank Real E)) :
    ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E) → Real :=
  fun p ↦ ChartBridge.Christoffel.chartChristoffel (I := I) (g p.time) alpha i j k
    ((toEuclidean (E := E)).symm p.space)

def parabolicChartDriftCoefficient
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (k : Fin (Module.finrank Real E)) :
    ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E) → Real :=
  fun p ↦ -∑ i, ∑ j,
    parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
      parabolicChartChristoffelCoefficient (I := I) g alpha i j k p

def parabolicChartPotentialCoefficient
    (V : Real → M → Real) (alpha : M) :
    ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E) → Real :=
  fun p ↦ V p.time (euclideanChartPoint (I := I) alpha p)

def parabolicNondivergenceOperatorInEuclideanChart
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (alpha : M) (u : Real → M → Real) :
    ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E) → Real :=
  parabolicNondivergenceOperator
    (parabolicChartPrincipalCoefficient (I := I) g alpha)
    (parabolicChartDriftCoefficient (I := I) g alpha)
    (parabolicChartPotentialCoefficient (I := I) V alpha)
    (parabolicEuclideanChartRepresentation I alpha u)

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
@[simp]
theorem euclideanChartPoint_apply
    (alpha : M) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    euclideanChartPoint (I := I) alpha p =
      (extChartAt I alpha).symm ((toEuclidean (E := E)).symm p.space) :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicChartPrincipalCoefficient_apply
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j : Fin (Module.finrank Real E)) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicChartPrincipalCoefficient (I := I) g alpha i j p =
      chartInvGramMatrix (I := I) (g p.time) alpha
        (euclideanChartPoint (I := I) alpha p) i j :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicChartChristoffelCoefficient_apply
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (i j k : Fin (Module.finrank Real E)) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicChartChristoffelCoefficient (I := I) g alpha i j k p =
      ChartBridge.Christoffel.chartChristoffel (I := I) (g p.time) alpha i j k
        ((toEuclidean (E := E)).symm p.space) :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicChartDriftCoefficient_apply
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (k : Fin (Module.finrank Real E)) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicChartDriftCoefficient (I := I) g alpha k p =
      -∑ i, ∑ j,
        parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
          parabolicChartChristoffelCoefficient (I := I) g alpha i j k p :=
  rfl

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
@[simp]
theorem parabolicChartPotentialCoefficient_apply
    (V : Real → M → Real) (alpha : M) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicChartPotentialCoefficient (I := I) V alpha p =
      V p.time (euclideanChartPoint (I := I) alpha p) :=
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp]
theorem parabolicNondivergenceOperatorInEuclideanChart_apply
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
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
    (alpha : M) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target) :
    euclideanChartPoint (I := I) alpha p ∈ (chartAt H alpha).source := by
  rw [← extChartAt_source (I := I) alpha]
  exact (extChartAt I alpha).map_target hp

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem extChartAt_euclideanChartPoint
    (alpha : M) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target) :
    extChartAt I alpha (euclideanChartPoint (I := I) alpha p) =
      (toEuclidean (E := E)).symm p.space := by
  exact (extChartAt I alpha).right_inv hp

omit [NeZero (Module.finrank Real E)] in
theorem parabolicVariableMatrixLap_euclideanChartRepresentation
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
    (hu : ContDiffAt Real ∞ (scalarOnE (I := I) alpha (u p.time))
      ((toEuclidean (E := E)).symm p.space)) :
    parabolicVariableMatrixLap (parabolicChartPrincipalCoefficient (I := I) g alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      ∑ i, ∑ j, parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) alpha (u p.time)))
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
    (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicDriftTerm (parabolicChartDriftCoefficient (I := I) g alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      -∑ i, ∑ j,
        parabolicChartPrincipalCoefficient (I := I) g alpha i j p *
          (∑ k, parabolicChartChristoffelCoefficient (I := I) g alpha i j k p *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) alpha (u p.time))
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
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicTimeDerivative
        (parabolicEuclideanChartRepresentation I alpha u) p =
      fderiv Real (fun t ↦ u t (euclideanChartPoint (I := I) alpha p)) p.time 1 := by
  rfl

omit [NeZero (Module.finrank Real E)] [IsManifold I ∞ M] in
theorem parabolicPotentialTerm_euclideanChartRepresentation
    (V : Real → M → Real) (alpha : M) (u : Real → M → Real)
    (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E)) :
    parabolicPotentialTerm (parabolicChartPotentialCoefficient (I := I) V alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      V p.time (euclideanChartPoint (I := I) alpha p) *
        u p.time (euclideanChartPoint (I := I) alpha p) := by
  rfl

omit [NeZero (Module.finrank Real E)] in
theorem parabolicVariableMatrixLap_add_driftTerm_eq_laplacian_in_euclideanChart
    [I.Boundaryless] [T2Space M]
    (g : Real → SmoothRiemannianMetric I M) (alpha : M)
    (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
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
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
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
    (alpha : M) (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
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
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (V : Real → M → Real) (alpha : M) (u : Real → M → Real)
    (p : ParabolicPoint (Parabolic.Chart.Extension.Operator.EuclN E))
    (hu : ContMDiff I 𝓘(Real, Real) ∞ (u p.time))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I alpha).target)
    (hconn : G.connection p.time = leviCivitaConnection (I := I) (G.metric p.time)) :
    parabolicNondivergenceOperator
        (parabolicChartPrincipalCoefficient (I := I) G.metric alpha)
        (parabolicChartDriftCoefficient (I := I) G.metric alpha)
        (parabolicChartPotentialCoefficient (I := I) V alpha)
        (parabolicEuclideanChartRepresentation I alpha u) p =
      fderiv Real (fun t ↦ u t (euclideanChartPoint (I := I) alpha p)) p.time 1 -
        Family.laplacianAt (I := I) G p.time (u p.time)
          (euclideanChartPoint (I := I) alpha p) -
        V p.time (euclideanChartPoint (I := I) alpha p) *
          u p.time (euclideanChartPoint (I := I) alpha p) := by
  rw [parabolicNondivergenceOperator_eq_intrinsic_in_euclideanChart
    (I := I) G.metric V alpha u p hu hp]
  unfold Family.laplacianAt
  rw [hconn]

end DifferentialGeometry.Analysis.Schauder
end
end

section

noncomputable section

open Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

abbrev EuclN (E : Type uE) [NormedAddCommGroup E]
    [NormedSpace Real E] :=
  EuclideanSpace Real (Fin (Module.finrank Real E))

theorem exists_chartInvGramOnE_parabolic_schauder_bounds
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (a b : Real) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) {K : Set E} (hK : IsCompact K)
    (hKconv : Convex Real K)
    (hKchart : K ⊆ interior (extChartAt I chartCenter).target)
    (i j : Fin (Module.finrank Real E))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ C₀ Cα : NNReal,
      (∀ p ∈ parabolicCylinder (Set.Icc a b) K,
        ‖chartInvGramOnE (I := I) (G.metric p.time) chartCenter i j p.space‖ ≤ C₀) ∧
      HolderWith Cα alpha
        ((parabolicCylinder (Set.Icc a b) K).domRestrict
          (fun p => chartInvGramOnE (I := I)
            (G.metric p.time) chartCenter i j p.space)) := by
  let f : Real × E → Real := fun p =>
    chartInvGramOnE (I := I) (G.metric p.1) chartCenter i j p.2
  have hf : ContDiffOn Real 1 f (Set.Icc a b ×ˢ K) :=
    ((chartInvGramOnE_contDiffOn (I := I) hG habreg chartCenter i j).mono
      (Set.prod_mono Subset.rfl hKchart)).of_le (by simp)
  obtain ⟨C₀, Cα, hnorm, hholder⟩ :=
    exists_norm_bound_and_holderWith_restrict_parabolicCylinder_Icc_of_contDiffOn
      a b hK hKconv hf halpha
  refine ⟨C₀, Cα, ?_, ?_⟩
  · simpa only [f, Function.comp_apply, parabolicToProduct] using hnorm
  · have hfun : f ∘ parabolicToProduct = fun p =>
        chartInvGramOnE (I := I) (G.metric p.time) chartCenter i j p.space := by
      funext p
      rfl
    rw [← hfun]
    exact hholder

theorem exists_chartInvGramOnE_parabolic_schauder_coefficient_bounds
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (a b : Real) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) {K : Set E} (hK : IsCompact K)
    (hKconv : Convex Real K)
    (hKchart : K ⊆ interior (extChartAt I chartCenter).target)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ A Ka : Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → NNReal,
      (∀ i j p, p ∈ parabolicCylinder (Set.Icc a b) K →
        ‖chartInvGramOnE (I := I) (G.metric p.time)
          chartCenter i j p.space‖ ≤ A i j) ∧
      (∀ i j, HolderWith (Ka i j) alpha
        ((parabolicCylinder (Set.Icc a b) K).domRestrict
          (fun p => chartInvGramOnE (I := I)
            (G.metric p.time) chartCenter i j p.space))) ∧
      ∀ p, p ∈ parabolicCylinder (Set.Icc a b) K →
        (Matrix.of fun i j : Fin (Module.finrank Real E) =>
          chartInvGramOnE (I := I) (G.metric p.time)
            chartCenter i j p.space).PosDef := by
  have hentry : ∀ i j : Fin (Module.finrank Real E),
      ∃ C₀ Cα : NNReal,
        (∀ p ∈ parabolicCylinder (Set.Icc a b) K,
          ‖chartInvGramOnE (I := I) (G.metric p.time)
            chartCenter i j p.space‖ ≤ C₀) ∧
        HolderWith Cα alpha
          ((parabolicCylinder (Set.Icc a b) K).domRestrict
            (fun p => chartInvGramOnE (I := I)
              (G.metric p.time) chartCenter i j p.space)) := by
    intro i j
    exact exists_chartInvGramOnE_parabolic_schauder_bounds
      hG a b habreg chartCenter hK hKconv hKchart i j halpha
  choose A Ka hbounds using hentry
  refine ⟨A, Ka, ?_, ?_, ?_⟩
  · intro i j p hp
    exact (hbounds i j).1 p hp
  · intro i j
    exact (hbounds i j).2
  · intro p hp
    exact chartInvGramOnE_posDef (I := I) (G.metric p.time) chartCenter
      (interior_subset (hKchart hp.2))

theorem exists_chartChristoffelOnE_parabolic_schauder_bounds
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) {K : Set E} (hK : IsCompact K)
    (hKconv : Convex Real K)
    (hKchart : K ⊆ interior (extChartAt I chartCenter).target)
    (i j k : Fin (Module.finrank Real E))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ C₀ Cα : NNReal,
      (∀ p ∈ parabolicCylinder (Set.Icc a b) K,
        ‖Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.time)
          chartCenter i j k p.space‖ ≤ C₀) ∧
      HolderWith Cα alpha
        ((parabolicCylinder (Set.Icc a b) K).domRestrict
          (fun p => Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.time)
            chartCenter i j k p.space)) := by
  let f : Real × E → Real := fun p =>
    Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.1) chartCenter i j k p.2
  have hf : ContDiffOn Real 1 f (Set.Icc a b ×ˢ K) :=
    ((chartChristoffelOnE_contDiffOn (I := I) hG habreg
      (uniqueDiffOn_Icc hab) chartCenter i j k).mono
      (Set.prod_mono Subset.rfl hKchart)).of_le (by simp)
  obtain ⟨C₀, Cα, hnorm, hholder⟩ :=
    exists_norm_bound_and_holderWith_restrict_parabolicCylinder_Icc_of_contDiffOn
      a b hK hKconv hf halpha
  refine ⟨C₀, Cα, ?_, ?_⟩
  · simpa only [f, Function.comp_apply, parabolicToProduct] using hnorm
  · have hfun : f ∘ parabolicToProduct = fun p =>
        Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.time)
          chartCenter i j k p.space := by
      funext p
      rfl
    rw [← hfun]
    exact hholder

theorem exists_parabolicChartPrincipalCoefficient_schauder_bounds
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (a b : Real) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) {K : Set E} (hK : IsCompact K)
    (hKconv : Convex Real K)
    (hKchart : K ⊆ interior (extChartAt I chartCenter).target)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ A Ka : Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → NNReal,
      (∀ i j p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K) →
        ‖parabolicChartPrincipalCoefficient (I := I) G.metric
          chartCenter i j p‖ ≤ A i j) ∧
      (∀ i j, HolderWith (Ka i j) alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K)).domRestrict
            (parabolicChartPrincipalCoefficient (I := I) G.metric
              chartCenter i j))) ∧
      ∀ p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K) →
        (Matrix.of fun i j : Fin (Module.finrank Real E) =>
          parabolicChartPrincipalCoefficient (I := I) G.metric
            chartCenter i j p).PosDef := by
  obtain ⟨A, Ka, hnorm, hholder, hpos⟩ :=
    exists_chartInvGramOnE_parabolic_schauder_coefficient_bounds
      hG a b habreg chartCenter hK hKconv hKchart halpha
  let L := ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
  let Ka' : Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → NNReal :=
    fun i j ↦ Ka i j * (max 1 ‖L‖₊) ^ (alpha : Real)
  refine ⟨A, Ka', ?_, ?_, ?_⟩
  · intro i j p hp
    have h := hnorm i j (parabolicLinearMap L p) hp
    simpa [L, parabolicChartPrincipalCoefficient, euclideanChartPoint,
      chartInvGramOnE_def] using h
  · intro i j
    have h := parabolicHolder_linearMap L (hholder i j)
    have hfun : parabolicChartPrincipalCoefficient (I := I) G.metric chartCenter i j =
        fun x => chartInvGramMatrix (I := I) (G.metric x.time) chartCenter
          ((extChartAt I chartCenter).symm
            ((toEuclidean (E := E)).symm x.space)) i j := by
      funext p
      rfl
    rw [hfun]
    simpa [L, Ka', parabolicChartPrincipalCoefficient, euclideanChartPoint,
      chartInvGramOnE_def, Function.comp_def] using h
  · intro p hp
    have h := hpos (parabolicLinearMap L p) hp
    simpa [L, parabolicChartPrincipalCoefficient, euclideanChartPoint,
      chartInvGramOnE_def] using h

theorem exists_parabolicChartChristoffelCoefficient_schauder_bounds
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) {K : Set E} (hK : IsCompact K)
    (hKconv : Convex Real K)
    (hKchart : K ⊆ interior (extChartAt I chartCenter).target)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ B KGamma : Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → NNReal,
      (∀ i j k p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K) →
        ‖parabolicChartChristoffelCoefficient (I := I) G.metric
          chartCenter i j k p‖ ≤ B i j k) ∧
      ∀ i j k, HolderWith (KGamma i j k) alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K)).domRestrict
            (parabolicChartChristoffelCoefficient (I := I) G.metric
              chartCenter i j k)) := by
  have hentry : ∀ i j k : Fin (Module.finrank Real E),
      ∃ C₀ Cα : NNReal,
        (∀ p ∈ parabolicCylinder (Set.Icc a b) K,
          ‖Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.time)
            chartCenter i j k p.space‖ ≤ C₀) ∧
        HolderWith Cα alpha
          ((parabolicCylinder (Set.Icc a b) K).domRestrict
            (fun p => Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.time)
              chartCenter i j k p.space)) := by
    intro i j k
    exact exists_chartChristoffelOnE_parabolic_schauder_bounds
      hG hab habreg chartCenter hK hKconv hKchart i j k halpha
  choose B KGamma hbounds using hentry
  let L := ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
  let KGamma' : Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → NNReal :=
    fun i j k ↦ KGamma i j k * (max 1 ‖L‖₊) ^ (alpha : Real)
  refine ⟨B, KGamma', ?_, ?_⟩
  · intro i j k p hp
    have h := (hbounds i j k).1 (parabolicLinearMap L p) hp
    change ‖Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.time) chartCenter i j k
      (L p.space)‖ ≤ B i j k
    exact h
  · intro i j k
    have h := parabolicHolder_linearMap L (hbounds i j k).2
    change HolderWith (KGamma' i j k) alpha
      ((parabolicLinearPreimage L (parabolicCylinder (Set.Icc a b) K)).domRestrict
        (parabolicChartChristoffelCoefficient (I := I) G.metric chartCenter i j k))
    have hfun : parabolicChartChristoffelCoefficient (I := I) G.metric chartCenter i j k =
        (fun p => Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G.metric p.time)
          chartCenter i j k p.space) ∘ parabolicLinearMap L := by
      funext p
      rfl
    rw [hfun]
    simpa only [KGamma'] using h

theorem exists_parabolicChartDriftCoefficient_schauder_bounds
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) {K : Set E} (hK : IsCompact K)
    (hKconv : Convex Real K)
    (hKchart : K ⊆ interior (extChartAt I chartCenter).target)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
      (∀ k p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K) →
        ‖parabolicChartDriftCoefficient (I := I) G.metric
          chartCenter k p‖ ≤ Bb k) ∧
      ∀ k, HolderWith (Kb k) alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K)).domRestrict
            (parabolicChartDriftCoefficient (I := I) G.metric
              chartCenter k)) := by
  obtain ⟨A, Ka, hAnorm, ha, _hpos⟩ :=
    exists_parabolicChartPrincipalCoefficient_schauder_bounds
      hG a b habreg chartCenter hK hKconv hKchart halpha
  obtain ⟨BGamma, KGamma, hGammaNorm, hGamma⟩ :=
    exists_parabolicChartChristoffelCoefficient_schauder_bounds
      hG hab habreg chartCenter hK hKconv hKchart halpha
  let Q := parabolicLinearPreimage
    ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
    (parabolicCylinder (Set.Icc a b) K)
  let Bb : Fin (Module.finrank Real E) → NNReal := fun k ↦
    ∑ i, ∑ j, A i j * BGamma i j k
  let Kb : Fin (Module.finrank Real E) → NNReal := fun k ↦
    ∑ i, ∑ j, (A i j * KGamma i j k + BGamma i j k * Ka i j)
  refine ⟨Bb, Kb, ?_, ?_⟩
  · intro k p hp
    rw [parabolicChartDriftCoefficient_apply, norm_neg]
    calc
      ‖∑ i, ∑ j,
          parabolicChartPrincipalCoefficient (I := I) G.metric
              chartCenter i j p *
            parabolicChartChristoffelCoefficient (I := I) G.metric
              chartCenter i j k p‖ ≤
          ∑ i, ‖∑ j,
            parabolicChartPrincipalCoefficient (I := I) G.metric
                chartCenter i j p *
              parabolicChartChristoffelCoefficient (I := I) G.metric
                chartCenter i j k p‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖parabolicChartPrincipalCoefficient (I := I) G.metric
              chartCenter i j p *
            parabolicChartChristoffelCoefficient (I := I) G.metric
              chartCenter i j k p‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, (A i j : Real) * BGamma i j k := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (hAnorm i j p hp) (hGammaNorm i j k p hp)
          (norm_nonneg _) (by positivity)
      _ = (Bb k : Real) := by
        simp only [Bb, NNReal.coe_sum, NNReal.coe_mul]
  · intro k
    have hproduct : ∀ i j,
        HolderWith (A i j * KGamma i j k + BGamma i j k * Ka i j) alpha
          (fun p : Q ↦
            parabolicChartPrincipalCoefficient (I := I) G.metric
                chartCenter i j p.1 *
              parabolicChartChristoffelCoefficient (I := I) G.metric
                chartCenter i j k p.1) := by
      intro i j
      have h := holderWith_smul_of_norm_le (ha i j) (hGamma i j k)
        (fun p : Q ↦ hAnorm i j p.1 p.2)
        (fun p : Q ↦ hGammaNorm i j k p.1 p.2)
      change HolderWith (A i j * KGamma i j k + BGamma i j k * Ka i j) alpha
        (((Q.domRestrict
            (parabolicChartPrincipalCoefficient (I := I) G.metric chartCenter i j)) *
          Q.domRestrict
            (parabolicChartChristoffelCoefficient (I := I) G.metric chartCenter i j k)))
      exact h
    have hj : ∀ i, HolderWith
        (∑ j, (A i j * KGamma i j k + BGamma i j k * Ka i j)) alpha
          (fun p : Q ↦ ∑ j,
            parabolicChartPrincipalCoefficient (I := I) G.metric
                chartCenter i j p.1 *
              parabolicChartChristoffelCoefficient (I := I) G.metric
                chartCenter i j k p.1) := by
      intro i
      exact holderWith_finset_sum (Finset.univ)
        (fun j _ ↦ hproduct i j)
    have hi := holderWith_finset_sum (Finset.univ)
      (fun i _ ↦ hj i)
    have hneg : HolderWith
        (∑ i, ∑ j, (A i j * KGamma i j k + BGamma i j k * Ka i j)) alpha
          (-(fun p : Q ↦ ∑ i, ∑ j,
            parabolicChartPrincipalCoefficient (I := I) G.metric
                chartCenter i j p.1 *
              parabolicChartChristoffelCoefficient (I := I) G.metric
                chartCenter i j k p.1)) := by
      intro p q
      simpa only [Pi.neg_apply, edist_neg_neg] using hi p q
    change HolderWith (Kb k) alpha
      (Q.domRestrict (parabolicChartDriftCoefficient (I := I) G.metric chartCenter k))
    have hfun : Q.domRestrict
          (parabolicChartDriftCoefficient (I := I) G.metric chartCenter k) =
        -(fun p : Q ↦ ∑ i, ∑ j,
          parabolicChartPrincipalCoefficient (I := I) G.metric chartCenter i j p.1 *
            parabolicChartChristoffelCoefficient (I := I) G.metric chartCenter i j k p.1) := by
      funext p
      rfl
    rw [hfun]
    simpa only [Kb] using hneg

theorem exists_uniform_parabolic_chart_operator_coefficient_schauder_bounds_of_finite
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    {Achart : Type*} [Finite Achart]
    (chartCenter : Achart → M) (K : Achart → Set E)
    (hK : ∀ r, IsCompact (K r))
    (hKconv : ∀ r, Convex Real (K r))
    (hKchart : ∀ r, K r ⊆ interior (extChartAt I (chartCenter r)).target)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ Apr Ka : Fin (Module.finrank Real E) →
          Fin (Module.finrank Real E) → NNReal,
      ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
      (∀ r i j p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        ‖parabolicChartPrincipalCoefficient (I := I) G.metric
          (chartCenter r) i j p‖ ≤ Apr i j) ∧
      (∀ r i j, HolderWith (Ka i j) alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
            (parabolicChartPrincipalCoefficient (I := I) G.metric
              (chartCenter r) i j))) ∧
      (∀ r p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        (Matrix.of fun i j : Fin (Module.finrank Real E) =>
          parabolicChartPrincipalCoefficient (I := I) G.metric
            (chartCenter r) i j p).PosDef) ∧
      (∀ r k p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        ‖parabolicChartDriftCoefficient (I := I) G.metric
          (chartCenter r) k p‖ ≤ Bb k) ∧
      ∀ r k, HolderWith (Kb k) alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
            (parabolicChartDriftCoefficient (I := I) G.metric
              (chartCenter r) k)) := by
  classical
  let := Fintype.ofFinite Achart
  have hpkg : ∀ r : Achart,
      ∃ Ar Kar : Fin (Module.finrank Real E) →
            Fin (Module.finrank Real E) → NNReal,
        ∃ Bbr Kbr : Fin (Module.finrank Real E) → NNReal,
        (∀ i j p, p ∈ parabolicLinearPreimage
            ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
            (parabolicCylinder (Set.Icc a b) (K r)) →
          ‖parabolicChartPrincipalCoefficient (I := I) G.metric
            (chartCenter r) i j p‖ ≤ Ar i j) ∧
        (∀ i j, HolderWith (Kar i j) alpha
          ((parabolicLinearPreimage
            ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
            (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
              (parabolicChartPrincipalCoefficient (I := I) G.metric
                (chartCenter r) i j))) ∧
        (∀ p, p ∈ parabolicLinearPreimage
            ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
            (parabolicCylinder (Set.Icc a b) (K r)) →
          (Matrix.of fun i j : Fin (Module.finrank Real E) =>
            parabolicChartPrincipalCoefficient (I := I) G.metric
              (chartCenter r) i j p).PosDef) ∧
        (∀ k p, p ∈ parabolicLinearPreimage
            ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
            (parabolicCylinder (Set.Icc a b) (K r)) →
          ‖parabolicChartDriftCoefficient (I := I) G.metric
            (chartCenter r) k p‖ ≤ Bbr k) ∧
        ∀ k, HolderWith (Kbr k) alpha
          ((parabolicLinearPreimage
            ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
            (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
              (parabolicChartDriftCoefficient (I := I) G.metric
                (chartCenter r) k)) := by
    intro r
    obtain ⟨Ar, Kar, hAnorm, ha, hpos⟩ :=
      exists_parabolicChartPrincipalCoefficient_schauder_bounds
        hG a b habreg (chartCenter r) (hK r) (hKconv r) (hKchart r) halpha
    obtain ⟨Bbr, Kbr, hbnorm, hb⟩ :=
      exists_parabolicChartDriftCoefficient_schauder_bounds
        hG hab habreg (chartCenter r) (hK r) (hKconv r) (hKchart r) halpha
    exact ⟨Ar, Kar, Bbr, Kbr, hAnorm, ha, hpos, hbnorm, hb⟩
  choose Ar Kar Bbr Kbr hpkg using hpkg
  let Apr : Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → NNReal := fun i j ↦ ∑ r, Ar r i j
  let Ka : Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → NNReal := fun i j ↦ ∑ r, Kar r i j
  let Bb : Fin (Module.finrank Real E) → NNReal := fun k ↦ ∑ r, Bbr r k
  let Kb : Fin (Module.finrank Real E) → NNReal := fun k ↦ ∑ r, Kbr r k
  refine ⟨Apr, Ka, Bb, Kb, ?_, ?_, ?_, ?_, ?_⟩
  · intro r i j p hp
    exact (hpkg r).1 i j p hp |>.trans
      (Finset.single_le_sum (fun s _ ↦ (zero_le : 0 ≤ Ar s i j)) (Finset.mem_univ r))
  · intro r i j
    exact (hpkg r).2.1 i j |>.mono
      (Finset.single_le_sum (fun s _ ↦ (zero_le : 0 ≤ Kar s i j)) (Finset.mem_univ r))
  · intro r p hp
    exact (hpkg r).2.2.1 p hp
  · intro r k p hp
    exact (hpkg r).2.2.2.1 k p hp |>.trans
      (Finset.single_le_sum (fun s _ ↦ (zero_le : 0 ≤ Bbr s k)) (Finset.mem_univ r))
  · intro r k
    exact (hpkg r).2.2.2.2 k |>.mono
      (Finset.single_le_sum (fun s _ ↦ (zero_le : 0 ≤ Kbr s k)) (Finset.mem_univ r))

theorem exists_uniform_parabolic_chart_principal_coefficient_quadratic_lower_bound_of_finite
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    {Achart : Type*} [Finite Achart]
    (chartCenter : Achart → M) (K : Achart → Set E)
    (hK : ∀ r, IsCompact (K r))
    (hKconv : ∀ r, Convex Real (K r))
    (hKchart : ∀ r, K r ⊆ interior (extChartAt I (chartCenter r)).target) :
    ∃ c : Real, 0 < c ∧ ∀ r p,
      p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        ∀ v : EuclN E,
          c * ‖v‖ ^ 2 ≤ star v ⬝ᵥ
            (Matrix.of fun i j : Fin (Module.finrank Real E) =>
              parabolicChartPrincipalCoefficient (I := I) G.metric
                (chartCenter r) i j p) *ᵥ v := by
  classical
  obtain ⟨_, _, _, _, _, ha, hpos, _, _⟩ :=
    exists_uniform_parabolic_chart_operator_coefficient_schauder_bounds_of_finite
      hG hab habreg chartCenter K hK hKconv hKchart
        (alpha := (1 : NNReal)) (by norm_num)
  let e := (toEuclidean (E := E)).symm
  let Q : Achart → Set (ParabolicPoint (EuclN E)) := fun r ↦
    parabolicLinearPreimage (e : EuclN E →L[Real] E)
      (parabolicCylinder (Set.Icc a b) (K r))
  have hQeq : ∀ r,
      Q r = parabolicCylinder (Set.Icc a b) (toEuclidean '' K r) := by
    intro r
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, ⟨e p.space, hp.2, by simp [e]⟩⟩
    · intro hp
      rcases hp.2 with ⟨y, hy, hyperbolic⟩
      have hey : e p.space = y := by
        rw [← hyperbolic]
        simp [e]
      refine ⟨hp.1, ?_⟩
      change e p.space ∈ K r
      rw [hey]
      exact hy
  have hQcompact : ∀ r, IsCompact (Q r) := by
    intro r
    rw [hQeq r]
    exact isCompact_parabolicCylinder_Icc a b
      ((hK r).image (toEuclidean (E := E)).continuous)
  let A : Achart → ParabolicPoint (EuclN E) →
      Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    fun r p ↦ Matrix.of fun i j ↦
      parabolicChartPrincipalCoefficient (I := I) G.metric (chartCenter r) i j p
  have hAcont : ∀ r i j, ContinuousOn (fun p ↦ A r p i j) (Q r) := by
    intro r i j
    exact (HolderWith.restrict_iff.mp (ha r i j)).continuousOn zero_lt_one
  have hApos : ∀ r p, p ∈ Q r → (A r p).PosDef := by
    intro r p hp
    exact hpos r p hp
  simpa only [Q, A] using
    exists_uniform_matrix_quadratic_lower_bound_of_finite Q hQcompact A hAcont hApos

theorem exists_finite_buffered_chart_cover_with_uniform_parabolic_operator_coefficient_schauder_bounds
    [I.Boundaryless] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ s : Finset M, ∃ r R Rext : M → Real,
      (∀ x ∈ s, 0 < r x ∧ r x < R x ∧ R x < Rext x) ∧
      (∀ x ∈ s,
        (toEuclidean (E := E)).symm ''
            Metric.closedBall (toEuclidean (extChartAt I x x)) (Rext x) ⊆
          (extChartAt I x).target) ∧
      (∀ y : M, ∃ x ∈ s,
        y ∈ (extChartAt I x).source ∧
          toEuclidean (extChartAt I x y) ∈
            Metric.ball (toEuclidean (extChartAt I x x)) (r x)) ∧
      ∃ Apr Ka : Fin (Module.finrank Real E) →
            Fin (Module.finrank Real E) → NNReal,
        ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
        (∀ x : ↥s, ∀ i j p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j p‖ ≤
              Apr i j) ∧
        (∀ x : ↥s, ∀ i j, HolderWith (Ka i j) alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j))) ∧
        (∀ x : ↥s, ∀ p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            (Matrix.of fun i j : Fin (Module.finrank Real E) =>
              parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j p).PosDef) ∧
        (∀ x : ↥s, ∀ k p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartDriftCoefficient (I := I) G.metric x.1 k p‖ ≤ Bb k) ∧
        ∀ x : ↥s, ∀ k, HolderWith (Kb k) alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartDriftCoefficient (I := I) G.metric x.1 k)) := by
  classical
  obtain ⟨s, r, R, Rext, hradii, hchart, hcover⟩ :=
    exists_finite_buffered_euclidean_chart_cover (E := E) (I := I) (M := M)
  let center : ↥s → M := fun x ↦ x.1
  let K : ↥s → Set E := fun x ↦
    (toEuclidean (E := E)).symm ''
      Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)
  have hK : ∀ x : ↥s, IsCompact (K x) := by
    intro x
    exact (isCompact_closedBall _ _).image (toEuclidean (E := E)).symm.continuous
  have hKconv : ∀ x : ↥s, Convex Real (K x) := by
    intro x
    exact (convex_closedBall _ _).linear_image
      (toEuclidean (E := E)).symm.toLinearEquiv.toLinearMap
  have hKchart : ∀ x : ↥s,
      K x ⊆ interior (extChartAt I (center x)).target := by
    intro x
    rw [(isOpen_extChartAt_target x.1).interior_eq]
    exact hchart x.1 x.2
  obtain ⟨Apr, Ka, Bb, Kb, hAnorm, ha, hpos, hbnorm, hb⟩ :=
    exists_uniform_parabolic_chart_operator_coefficient_schauder_bounds_of_finite
      hG hab habreg center K hK hKconv hKchart halpha
  let e := (toEuclidean (E := E)).symm
  have hpreimage : ∀ x : ↥s,
      parabolicLinearPreimage (e : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K x)) =
        parabolicCylinder (Set.Icc a b)
          (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) := by
    intro x
    ext p
    constructor
    · intro hp
      rcases hp.2 with ⟨z, hz, hzp⟩
      have hzp' : e z = e p.space := hzp
      exact ⟨hp.1, e.injective hzp' ▸ hz⟩
    · intro hp
      exact ⟨hp.1, ⟨p.space, hp.2, rfl⟩⟩
  refine ⟨s, r, R, Rext, hradii, hchart, hcover,
    Apr, Ka, Bb, Kb, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i j p hp
    exact hAnorm x i j p (by rw [hpreimage x]; exact hp)
  · intro x i j
    rw [← hpreimage x]
    exact ha x i j
  · intro x p hp
    exact hpos x p (by rw [hpreimage x]; exact hp)
  · intro x k p hp
    exact hbnorm x k p (by rw [hpreimage x]; exact hp)
  · intro x k
    rw [← hpreimage x]
    exact hb x k

end DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

end
end

section

noncomputable section

open Matrix Set
open scoped ContDiff ENNReal Manifold NNReal

namespace DifferentialGeometry.Analysis.Schauder

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

abbrev EuclN (E : Type uE) [NormedAddCommGroup E]
    [NormedSpace Real E] :=
  EuclideanSpace Real (Fin (Module.finrank Real E))

omit [FiniteDimensional Real E] in
theorem contDiffOn_potential_in_extChart_of_contMDiffOn
    (V : Real → M → Real) (J : Set Real) (chartCenter : M)
    (hV : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
      (fun p : Real × M ↦ V p.1 p.2) (J ×ˢ Set.univ)) :
    ContDiffOn Real 1
      (fun p : Real × E ↦ V p.1 ((extChartAt I chartCenter).symm p.2))
      (J ×ˢ interior (extChartAt I chartCenter).target) := by
  let Ψ : Real × E → Real × M :=
    fun p ↦ (p.1, (extChartAt I chartCenter).symm p.2)
  have hΨ : ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E))
      (𝓘(Real, Real).prod I) 1 Ψ
      (J ×ˢ interior (extChartAt I chartCenter).target) := by
    refine ContMDiffOn.prodMk contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt_symm (I := I) (n := 1) chartCenter).comp
      contMDiffOn_snd ?_
    intro p hp
    exact Set.mem_preimage.mpr (interior_subset hp.2)
  have hmaps : Set.MapsTo Ψ
      (J ×ˢ interior (extChartAt I chartCenter).target)
      (J ×ˢ (Set.univ : Set M)) := by
    intro p hp
    exact ⟨hp.1, Set.mem_univ _⟩
  have hcomp := hV.comp hΨ hmaps
  have hcomp' : ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E))
      𝓘(Real, Real) 1
      (fun p : Real × E ↦ V p.1 ((extChartAt I chartCenter).symm p.2))
      (J ×ˢ interior (extChartAt I chartCenter).target) := by
    exact hcomp.congr (fun _ _ => rfl)
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact hcomp'

omit [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
theorem exists_parabolicChartPotentialCoefficient_schauder_bounds
    (V : Real → M → Real) (a b : Real) (chartCenter : M)
    {K : Set E} (hK : IsCompact K) (hKconv : Convex Real K)
    (hV : ContDiffOn Real 1
      (fun p : Real × E ↦ V p.1 ((extChartAt I chartCenter).symm p.2))
      (Set.Icc a b ×ˢ K))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ Bc Kc : NNReal,
      (∀ p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K) →
        ‖parabolicChartPotentialCoefficient (I := I) V chartCenter p‖ ≤ Bc) ∧
      HolderWith Kc alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) K)).domRestrict
            (parabolicChartPotentialCoefficient (I := I) V chartCenter)) := by
  obtain ⟨Bc, Kc, hnorm, hholder⟩ :=
    exists_norm_bound_and_holderWith_restrict_parabolicCylinder_Icc_of_contDiffOn
      a b hK hKconv hV halpha
  let L := ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
  let Kc' : NNReal := Kc * (max 1 ‖L‖₊) ^ (alpha : Real)
  refine ⟨Bc, Kc', ?_, ?_⟩
  · intro p hp
    have h := hnorm (parabolicLinearMap L p) hp
    change ‖V p.time ((extChartAt I chartCenter).symm
      ((toEuclidean (E := E)).symm p.space))‖ ≤ Bc
    exact h
  · have h := parabolicHolder_linearMap L hholder
    change HolderWith Kc' alpha
      ((parabolicLinearPreimage
        ((toEuclidean (E := E)).symm : EuclN E →L[Real] E)
        (parabolicCylinder (Set.Icc a b) K)).domRestrict
          (parabolicChartPotentialCoefficient (I := I) V chartCenter))
    refine holderWith_congr h ?_
    intro p
    rfl

end DifferentialGeometry.Analysis.Schauder

namespace DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

open DifferentialGeometry.Analysis.Schauder

universe v vE vH

variable {E : Type vE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type vH} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

abbrev Regularity.EuclM (E : Type vE) [NormedAddCommGroup E]
    [NormedSpace Real E] :=
  EuclideanSpace Real (Fin (Module.finrank Real E))

theorem exists_uniform_parabolic_chart_nondivergence_operator_coefficient_schauder_bounds_of_finite
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    {Achart : Type*} [Finite Achart]
    (chartCenter : Achart → M) (K : Achart → Set E)
    (hK : ∀ r, IsCompact (K r))
    (hKconv : ∀ r, Convex Real (K r))
    (hKchart : ∀ r, K r ⊆ interior (extChartAt I (chartCenter r)).target)
    (V : Real → M → Real)
    (hV : ∀ r, ContDiffOn Real 1
      (fun p : Real × E ↦ V p.1 ((extChartAt I (chartCenter r)).symm p.2))
      (Set.Icc a b ×ˢ K r))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ Apr Ka : Fin (Module.finrank Real E) →
          Fin (Module.finrank Real E) → NNReal,
      ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
      ∃ Bc Kc : NNReal,
      (∀ r i j p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        ‖parabolicChartPrincipalCoefficient (I := I) G.metric
          (chartCenter r) i j p‖ ≤ Apr i j) ∧
      (∀ r i j, HolderWith (Ka i j) alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
            (parabolicChartPrincipalCoefficient (I := I) G.metric
              (chartCenter r) i j))) ∧
      (∀ r p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        (Matrix.of fun i j : Fin (Module.finrank Real E) =>
          parabolicChartPrincipalCoefficient (I := I) G.metric
            (chartCenter r) i j p).PosDef) ∧
      (∀ r k p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        ‖parabolicChartDriftCoefficient (I := I) G.metric
          (chartCenter r) k p‖ ≤ Bb k) ∧
      (∀ r k, HolderWith (Kb k) alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
            (parabolicChartDriftCoefficient (I := I) G.metric
              (chartCenter r) k))) ∧
      (∀ r p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        ‖parabolicChartPotentialCoefficient (I := I) V
          (chartCenter r) p‖ ≤ Bc) ∧
      ∀ r, HolderWith Kc alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
            (parabolicChartPotentialCoefficient (I := I) V
              (chartCenter r))) := by
  classical
  let := Fintype.ofFinite Achart
  obtain ⟨Apr, Ka, Bb, Kb, hAnorm, ha, hpos, hbnorm, hb⟩ :=
    exists_uniform_parabolic_chart_operator_coefficient_schauder_bounds_of_finite
      hG hab habreg chartCenter K hK hKconv hKchart halpha
  have hpotential : ∀ r : Achart, ∃ Bcr Kcr : NNReal,
      (∀ p, p ∈ parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r)) →
        ‖parabolicChartPotentialCoefficient (I := I) V
          (chartCenter r) p‖ ≤ Bcr) ∧
      HolderWith Kcr alpha
        ((parabolicLinearPreimage
          ((toEuclidean (E := E)).symm : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K r))).domRestrict
            (parabolicChartPotentialCoefficient (I := I) V
              (chartCenter r))) := by
    intro r
    exact DifferentialGeometry.Analysis.Schauder.exists_parabolicChartPotentialCoefficient_schauder_bounds
      V a b (chartCenter r) (hK r) (hKconv r) (hV r) halpha
  choose Bcr Kcr hpotential using hpotential
  let Bc : NNReal := ∑ r, Bcr r
  let Kc : NNReal := ∑ r, Kcr r
  refine ⟨Apr, Ka, Bb, Kb, Bc, Kc, hAnorm, ha, hpos, hbnorm, hb, ?_, ?_⟩
  · intro r p hp
    exact (hpotential r).1 p hp |>.trans
      (Finset.single_le_sum (fun s _ ↦ (zero_le : 0 ≤ Bcr s)) (Finset.mem_univ r))
  · intro r
    exact (hpotential r).2.mono
      (Finset.single_le_sum (fun s _ ↦ (zero_le : 0 ≤ Kcr s)) (Finset.mem_univ r))

theorem exists_parabolic_chart_nondivergence_operator_coefficient_schauder_bounds_on_closedBall
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) (center : Regularity.EuclM E) (R : Real)
    (hchart : ((toEuclidean (E := E)).symm : Regularity.EuclM E → E) ''
      Metric.closedBall center R ⊆ interior (extChartAt I chartCenter).target)
    (V : Real → M → Real)
    (hV : ContDiffOn Real 1
      (fun p : Real × E ↦ V p.1 ((extChartAt I chartCenter).symm p.2))
      (Set.Icc a b ×ˢ
        (((toEuclidean (E := E)).symm : Regularity.EuclM E → E) ''
          Metric.closedBall center R)))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ Apr Ka : Fin (Module.finrank Real E) →
          Fin (Module.finrank Real E) → NNReal,
      ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
      ∃ Bc Kc : NNReal,
      (∀ i j p, p ∈ parabolicCylinder (Set.Icc a b)
          (Metric.closedBall center R) →
        ‖parabolicChartPrincipalCoefficient (I := I) G.metric
          chartCenter i j p‖ ≤ Apr i j) ∧
      (∀ i j, HolderWith (Ka i j) alpha
        ((parabolicCylinder (Set.Icc a b)
          (Metric.closedBall center R)).domRestrict
            (parabolicChartPrincipalCoefficient (I := I) G.metric
              chartCenter i j))) ∧
      (∀ p, p ∈ parabolicCylinder (Set.Icc a b)
          (Metric.closedBall center R) →
        (Matrix.of fun i j : Fin (Module.finrank Real E) =>
          parabolicChartPrincipalCoefficient (I := I) G.metric
            chartCenter i j p).PosDef) ∧
      (∀ k p, p ∈ parabolicCylinder (Set.Icc a b)
          (Metric.closedBall center R) →
        ‖parabolicChartDriftCoefficient (I := I) G.metric
          chartCenter k p‖ ≤ Bb k) ∧
      (∀ k, HolderWith (Kb k) alpha
        ((parabolicCylinder (Set.Icc a b)
          (Metric.closedBall center R)).domRestrict
            (parabolicChartDriftCoefficient (I := I) G.metric
              chartCenter k))) ∧
      (∀ p, p ∈ parabolicCylinder (Set.Icc a b)
          (Metric.closedBall center R) →
        ‖parabolicChartPotentialCoefficient (I := I) V
          chartCenter p‖ ≤ Bc) ∧
      HolderWith Kc alpha
        ((parabolicCylinder (Set.Icc a b)
          (Metric.closedBall center R)).domRestrict
            (parabolicChartPotentialCoefficient (I := I) V chartCenter)) := by
  let e := (toEuclidean (E := E)).symm
  let K := e '' Metric.closedBall center R
  have hK : IsCompact K := (isCompact_closedBall center R).image e.continuous
  have hKconv : Convex Real K :=
    (convex_closedBall center R).linear_image e.toLinearEquiv.toLinearMap
  have hpreimage : parabolicLinearPreimage
      (e : Regularity.EuclM E →L[Real] E)
      (parabolicCylinder (Set.Icc a b) K) =
        parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) := by
    ext p
    constructor
    · intro hp
      rcases hp.2 with ⟨x, hx, hxp⟩
      have hxp' : e x = e p.space := hxp
      exact ⟨hp.1, e.injective hxp' ▸ hx⟩
    · intro hp
      exact ⟨hp.1, ⟨p.space, hp.2, rfl⟩⟩
  obtain ⟨Apr, Ka, hAnorm, ha, hpos⟩ :=
    exists_parabolicChartPrincipalCoefficient_schauder_bounds
      hG a b habreg chartCenter hK hKconv (by simpa only [K, e] using hchart)
        halpha
  obtain ⟨Bb, Kb, hbnorm, hb⟩ :=
    exists_parabolicChartDriftCoefficient_schauder_bounds
      hG hab habreg chartCenter hK hKconv (by simpa only [K, e] using hchart)
        halpha
  obtain ⟨Bc, Kc, hcnorm, hc⟩ :=
    DifferentialGeometry.Analysis.Schauder.exists_parabolicChartPotentialCoefficient_schauder_bounds
      V a b chartCenter hK hKconv (by simpa only [K, e] using hV) halpha
  refine ⟨Apr, Ka, Bb, Kb, Bc, Kc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [e, hpreimage] using hAnorm
  · intro i j
    rw [← hpreimage]
    simpa only [e] using ha i j
  · simpa only [e, hpreimage] using hpos
  · simpa only [e, hpreimage] using hbnorm
  · intro k
    rw [← hpreimage]
    simpa only [e] using hb k
  · simpa only [e, hpreimage] using hcnorm
  · rw [← hpreimage]
    simpa only [e] using hc

theorem exists_finite_chart_cover_with_parabolic_coefficient_holder_bounds
    [I.Boundaryless] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    (V : Real → M → Real)
    (hV : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
      (fun p : Real × M ↦ V p.1 p.2) (Set.Icc a b ×ˢ Set.univ))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ s : Finset M, ∃ r R Rext : M → Real,
      (∀ x ∈ s, 0 < r x ∧ r x < R x ∧ R x < Rext x) ∧
      (∀ x ∈ s,
        (toEuclidean (E := E)).symm ''
            Metric.closedBall (toEuclidean (extChartAt I x x)) (Rext x) ⊆
          (extChartAt I x).target) ∧
      (∀ y : M, ∃ x ∈ s,
        y ∈ (extChartAt I x).source ∧
          toEuclidean (extChartAt I x y) ∈
            Metric.ball (toEuclidean (extChartAt I x x)) (r x)) ∧
      ∃ Apr Ka : Fin (Module.finrank Real E) →
            Fin (Module.finrank Real E) → NNReal,
        ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
        ∃ Bc Kc : NNReal,
        (∀ x : ↥s, ∀ i j p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j p‖ ≤
              Apr i j) ∧
        (∀ x : ↥s, ∀ i j, HolderWith (Ka i j) alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j))) ∧
        (∀ x : ↥s, ∀ p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            (Matrix.of fun i j : Fin (Module.finrank Real E) ↦
              parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j p).PosDef) ∧
        (∀ x : ↥s, ∀ k p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartDriftCoefficient (I := I) G.metric x.1 k p‖ ≤ Bb k) ∧
        (∀ x : ↥s, ∀ k, HolderWith (Kb k) alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartDriftCoefficient (I := I) G.metric x.1 k))) ∧
        (∀ x : ↥s, ∀ p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartPotentialCoefficient (I := I) V x.1 p‖ ≤ Bc) ∧
        ∀ x : ↥s, HolderWith Kc alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartPotentialCoefficient (I := I) V x.1)) := by
  classical
  obtain ⟨s, r, R, Rext, hradii, hchart, hcover,
      Apr, Ka, Bb, Kb, hAnorm, ha, hpos, hbnorm, hb⟩ :=
    exists_finite_buffered_chart_cover_with_uniform_parabolic_operator_coefficient_schauder_bounds
      hG hab habreg halpha
  let e := (toEuclidean (E := E)).symm
  let K : ↥s → Set E := fun x ↦ e ''
    Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)
  have hK : ∀ x : ↥s, IsCompact (K x) := by
    intro x
    exact (isCompact_closedBall _ _).image e.continuous
  have hKconv : ∀ x : ↥s, Convex Real (K x) := by
    intro x
    exact (convex_closedBall _ _).linear_image e.toLinearEquiv.toLinearMap
  have hKinterior : ∀ x : ↥s,
      K x ⊆ interior (extChartAt I x.1).target := by
    intro x
    rw [(isOpen_extChartAt_target x.1).interior_eq]
    exact hchart x.1 x.2
  have hpotential : ∀ x : ↥s, ∃ Bcx Kcx : NNReal,
      (∀ p, p ∈ parabolicLinearPreimage
          (e : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K x)) →
        ‖parabolicChartPotentialCoefficient (I := I) V x.1 p‖ ≤ Bcx) ∧
      HolderWith Kcx alpha
        ((parabolicLinearPreimage (e : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K x))).domRestrict
            (parabolicChartPotentialCoefficient (I := I) V x.1)) := by
    intro x
    have hVchart :=
      DifferentialGeometry.Analysis.Schauder.contDiffOn_potential_in_extChart_of_contMDiffOn
        V (Set.Icc a b) x.1 hV
    exact
      DifferentialGeometry.Analysis.Schauder.exists_parabolicChartPotentialCoefficient_schauder_bounds
        V a b x.1 (hK x) (hKconv x)
          (hVchart.mono (Set.prod_mono Set.Subset.rfl (hKinterior x))) halpha
  choose Bcx Kcx hpotential using hpotential
  let Bc : NNReal := ∑ x, Bcx x
  let Kc : NNReal := ∑ x, Kcx x
  have hpreimage : ∀ x : ↥s,
      parabolicLinearPreimage (e : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K x)) =
        parabolicCylinder (Set.Icc a b)
          (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) := by
    intro x
    ext p
    constructor
    · intro hp
      rcases hp.2 with ⟨z, hz, hzp⟩
      have hzp' : e z = e p.space := hzp
      exact ⟨hp.1, e.injective hzp' ▸ hz⟩
    · intro hp
      exact ⟨hp.1, ⟨p.space, hp.2, rfl⟩⟩
  refine ⟨s, r, R, Rext, hradii, hchart, hcover,
    Apr, Ka, Bb, Kb, Bc, Kc, hAnorm, ha, hpos, hbnorm, hb, ?_, ?_⟩
  · intro x p hp
    exact (hpotential x).1 p (by rw [hpreimage x]; exact hp) |>.trans
      (Finset.single_le_sum (fun y _ ↦ (zero_le : 0 ≤ Bcx y)) (Finset.mem_univ x))
  · intro x
    rw [← hpreimage x]
    exact (hpotential x).2.mono
      (Finset.single_le_sum (fun y _ ↦ (zero_le : 0 ≤ Kcx y)) (Finset.mem_univ x))

theorem exists_finite_chart_cover_with_holder_coefficients_and_uniform_ellipticity
    [I.Boundaryless] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    (V : Real → M → Real)
    (hV : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) 1
      (fun p : Real × M ↦ V p.1 p.2) (Set.Icc a b ×ˢ Set.univ))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ s : Finset M, ∃ r R Rext : M → Real,
      (∀ x ∈ s, 0 < r x ∧ r x < R x ∧ R x < Rext x) ∧
      (∀ x ∈ s,
        (toEuclidean (E := E)).symm ''
            Metric.closedBall (toEuclidean (extChartAt I x x)) (Rext x) ⊆
          (extChartAt I x).target) ∧
      (∀ y : M, ∃ x ∈ s,
        y ∈ (extChartAt I x).source ∧
          toEuclidean (extChartAt I x y) ∈
            Metric.ball (toEuclidean (extChartAt I x x)) (r x)) ∧
      ∃ Apr Ka : Fin (Module.finrank Real E) →
            Fin (Module.finrank Real E) → NNReal,
        ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
        ∃ Bc Kc : NNReal, ∃ c : Real, 0 < c ∧
        (∀ x : ↥s, ∀ i j p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j p‖ ≤
              Apr i j) ∧
        (∀ x : ↥s, ∀ i j, HolderWith (Ka i j) alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j))) ∧
        (∀ x : ↥s, ∀ p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            (Matrix.of fun i j : Fin (Module.finrank Real E) ↦
              parabolicChartPrincipalCoefficient (I := I) G.metric x.1 i j p).PosDef) ∧
        (∀ x : ↥s, ∀ p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ∀ v : Regularity.EuclM E,
              c * ‖v‖ ^ 2 ≤ star v ⬝ᵥ
                ((Matrix.of fun i j : Fin (Module.finrank Real E) ↦
                  parabolicChartPrincipalCoefficient (I := I)
                    G.metric x.1 i j p) *ᵥ v)) ∧
        (∀ x : ↥s, ∀ k p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartDriftCoefficient (I := I) G.metric x.1 k p‖ ≤ Bb k) ∧
        (∀ x : ↥s, ∀ k, HolderWith (Kb k) alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartDriftCoefficient (I := I) G.metric x.1 k))) ∧
        (∀ x : ↥s, ∀ p,
          p ∈ parabolicCylinder (Set.Icc a b)
              (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) →
            ‖parabolicChartPotentialCoefficient (I := I) V x.1 p‖ ≤ Bc) ∧
        ∀ x : ↥s, HolderWith Kc alpha
          ((parabolicCylinder (Set.Icc a b)
            (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1))).domRestrict
              (parabolicChartPotentialCoefficient (I := I) V x.1)) := by
  classical
  obtain ⟨s, r, R, Rext, hradii, hchart, hcover,
      Apr, Ka, Bb, Kb, Bc, Kc, hAnorm, ha, hpos, hbnorm, hb, hcnorm, hc⟩ :=
    exists_finite_chart_cover_with_parabolic_coefficient_holder_bounds
      hG hab habreg V hV halpha
  let e := (toEuclidean (E := E)).symm
  let center : ↥s → M := fun x ↦ x.1
  let K : ↥s → Set E := fun x ↦ e ''
    Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)
  have hK : ∀ x : ↥s, IsCompact (K x) := by
    intro x
    exact (isCompact_closedBall _ _).image e.continuous
  have hKconv : ∀ x : ↥s, Convex Real (K x) := by
    intro x
    exact (convex_closedBall _ _).linear_image e.toLinearEquiv.toLinearMap
  have hKchart : ∀ x : ↥s,
      K x ⊆ interior (extChartAt I (center x)).target := by
    intro x
    rw [(isOpen_extChartAt_target x.1).interior_eq]
    exact hchart x.1 x.2
  obtain ⟨c, hcpos, hlower⟩ :=
    exists_uniform_parabolic_chart_principal_coefficient_quadratic_lower_bound_of_finite
      hG hab habreg center K hK hKconv hKchart
  have hpreimage : ∀ x : ↥s,
      parabolicLinearPreimage (e : Regularity.EuclM E →L[Real] E)
          (parabolicCylinder (Set.Icc a b) (K x)) =
        parabolicCylinder (Set.Icc a b)
          (Metric.closedBall (toEuclidean (extChartAt I x.1 x.1)) (Rext x.1)) := by
    intro x
    ext p
    constructor
    · intro hp
      rcases hp.2 with ⟨z, hz, hzp⟩
      have hzp' : e z = e p.space := hzp
      exact ⟨hp.1, e.injective hzp' ▸ hz⟩
    · intro hp
      exact ⟨hp.1, ⟨p.space, hp.2, rfl⟩⟩
  refine ⟨s, r, R, Rext, hradii, hchart, hcover,
    Apr, Ka, Bb, Kb, Bc, Kc, c, hcpos, hAnorm, ha, hpos, ?_,
      hbnorm, hb, hcnorm, hc⟩
  intro x p hp v
  exact hlower x p (by rw [hpreimage x]; exact hp) v

end DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

end
end

section

open Matrix Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Analysis.Schauder

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.Euclidean

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

abbrev Parabolic.Chart.Extension.EuclN (E : Type uE) [NormedAddCommGroup E]
    [NormedSpace Real E] :=
  EuclideanSpace Real (Fin (Module.finrank Real E))

def parabolicChartPrincipalCoefficientExtension
    (center : Parabolic.Chart.Extension.EuclN E) (r R : Real)
    (g : Real → SmoothRiemannianMetric I M) (chartCenter : M)
    (p0 : ParabolicPoint (Parabolic.Chart.Extension.EuclN E))
    (i j : Fin (Module.finrank Real E)) :
    ParabolicPoint (Parabolic.Chart.Extension.EuclN E) → Real :=
  parabolicBallCutoffExtension center r R
    (parabolicChartPrincipalCoefficient (I := I) g chartCenter i j p0)
    (parabolicChartPrincipalCoefficient (I := I) g chartCenter i j)

def parabolicChartDriftCoefficientExtension
    (center : Parabolic.Chart.Extension.EuclN E) (r R : Real)
    (g : Real → SmoothRiemannianMetric I M) (chartCenter : M)
    (p0 : ParabolicPoint (Parabolic.Chart.Extension.EuclN E))
    (k : Fin (Module.finrank Real E)) :
    ParabolicPoint (Parabolic.Chart.Extension.EuclN E) → Real :=
  parabolicBallCutoffExtension center r R
    (parabolicChartDriftCoefficient (I := I) g chartCenter k p0)
    (parabolicChartDriftCoefficient (I := I) g chartCenter k)

def parabolicChartPotentialCoefficientExtension
    (center : Parabolic.Chart.Extension.EuclN E) (r R : Real)
    (V : Real → M → Real) (chartCenter : M)
    (p0 : ParabolicPoint (Parabolic.Chart.Extension.EuclN E)) :
    ParabolicPoint (Parabolic.Chart.Extension.EuclN E) → Real :=
  parabolicBallCutoffExtension center r R
    (parabolicChartPotentialCoefficient (I := I) V chartCenter p0)
    (parabolicChartPotentialCoefficient (I := I) V chartCenter)

theorem parabolicNondivergenceOperator_coefficientExtension_eq
    (center : Parabolic.Chart.Extension.EuclN E) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (chartCenter : M) (p0 : ParabolicPoint (Parabolic.Chart.Extension.EuclN E))
    (u : Real → Parabolic.Chart.Extension.EuclN E → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.EuclN E))
    (hpSpace : p.space ∈ Metric.closedBall center r) :
    parabolicNondivergenceOperator
        (parabolicChartPrincipalCoefficientExtension (I := I)
          center r R g chartCenter p0)
        (parabolicChartDriftCoefficientExtension (I := I)
          center r R g chartCenter p0)
        (parabolicChartPotentialCoefficientExtension (I := I)
          center r R V chartCenter p0) u p =
      parabolicNondivergenceOperator
        (parabolicChartPrincipalCoefficient (I := I) g chartCenter)
        (parabolicChartDriftCoefficient (I := I) g chartCenter)
        (parabolicChartPotentialCoefficient (I := I) V chartCenter) u p := by
  have ha : ∀ i j,
      parabolicChartPrincipalCoefficientExtension (I := I)
          center r R g chartCenter p0 i j p =
        parabolicChartPrincipalCoefficient (I := I) g chartCenter i j p := by
    intro i j
    exact parabolicBallCutoffExtension_eq_of_mem_closedBall
      center hr hrR _ _ p hpSpace
  have hb : ∀ k,
      parabolicChartDriftCoefficientExtension (I := I)
          center r R g chartCenter p0 k p =
        parabolicChartDriftCoefficient (I := I) g chartCenter k p := by
    intro k
    exact parabolicBallCutoffExtension_eq_of_mem_closedBall
      center hr hrR _ _ p hpSpace
  have hc : parabolicChartPotentialCoefficientExtension (I := I)
        center r R V chartCenter p0 p =
      parabolicChartPotentialCoefficient (I := I) V chartCenter p :=
    parabolicBallCutoffExtension_eq_of_mem_closedBall
      center hr hrR _ _ p hpSpace
  have haAt : (fun i j ↦
      parabolicChartPrincipalCoefficientExtension (I := I)
        center r R g chartCenter p0 i j p) =
      fun i j ↦ parabolicChartPrincipalCoefficient (I := I)
        g chartCenter i j p := by
    funext i j
    exact ha i j
  unfold parabolicNondivergenceOperator parabolicVariableMatrixOperator
    parabolicVariableMatrixLap parabolicLowerOrderTerm
    parabolicDriftTerm parabolicPotentialTerm
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [haAt]
  simp_rw [hb, hc]

theorem parabolicNondivergenceOperator_coefficientExtension_eq_intrinsic_in_euclideanChart
    [I.Boundaryless] [T2Space M]
    (center : Parabolic.Chart.Extension.EuclN E) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (g : Real → SmoothRiemannianMetric I M) (V : Real → M → Real)
    (chartCenter : M) (p0 : ParabolicPoint (Parabolic.Chart.Extension.EuclN E))
    (u : Real → M → Real) (p : ParabolicPoint (Parabolic.Chart.Extension.EuclN E))
    (hu : ContMDiff I 𝓘(Real, Real) ∞ (u p.time))
    (hpSpace : p.space ∈ Metric.closedBall center r)
    (hpChart : (toEuclidean (E := E)).symm p.space ∈
      (extChartAt I chartCenter).target) :
    parabolicNondivergenceOperator
        (parabolicChartPrincipalCoefficientExtension (I := I)
          center r R g chartCenter p0)
        (parabolicChartDriftCoefficientExtension (I := I)
          center r R g chartCenter p0)
        (parabolicChartPotentialCoefficientExtension (I := I)
          center r R V chartCenter p0)
        (parabolicEuclideanChartRepresentation I chartCenter u) p =
      fderiv Real (fun t ↦
          u t (euclideanChartPoint (I := I) chartCenter p)) p.time 1 -
        laplacian (I := I) (leviCivitaConnection (I := I) (g p.time)) (g p.time)
          (u p.time) (euclideanChartPoint (I := I) chartCenter p) -
        V p.time (euclideanChartPoint (I := I) chartCenter p) *
          u p.time (euclideanChartPoint (I := I) chartCenter p) := by
  rw [parabolicNondivergenceOperator_coefficientExtension_eq
    (I := I) center hr hrR g V chartCenter p0
      (parabolicEuclideanChartRepresentation I chartCenter u) p hpSpace]
  exact parabolicNondivergenceOperator_eq_intrinsic_in_euclideanChart
    (I := I) g V chartCenter u p hu hpChart

end DifferentialGeometry.Analysis.Schauder

namespace DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

open DifferentialGeometry.Analysis.Schauder

universe v vE vH

variable {E : Type vE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  {H : Type vH} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

abbrev Extension.EuclM (E : Type vE) [NormedAddCommGroup E]
    [NormedSpace Real E] :=
  EuclideanSpace Real (Fin (Module.finrank Real E))

theorem exists_parabolic_chart_nondivergence_operator_coefficient_extension_schauder_bounds
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {a b : Real} (hab : a < b) (habreg : Set.Icc a b ⊆ D.regular)
    (chartCenter : M) (center : Extension.EuclM E) {R Rext : Real}
    (hR : 0 ≤ R) (hRRext : R < Rext)
    (hchart : ((toEuclidean (E := E)).symm : Extension.EuclM E → E) ''
      Metric.closedBall center Rext ⊆
        interior (extChartAt I chartCenter).target)
    (V : Real → M → Real)
    (hV : ContDiffOn Real 1
      (fun p : Real × E ↦ V p.1 ((extChartAt I chartCenter).symm p.2))
      (Set.Icc a b ×ˢ
        (((toEuclidean (E := E)).symm : Extension.EuclM E → E) ''
          Metric.closedBall center Rext)))
    {alpha : NNReal} (halpha : alpha ≤ 1)
    (p0 : ParabolicPoint (Extension.EuclM E))
    (hp0Time : p0.time ∈ Set.Icc a b)
    (hp0Space : p0.space ∈ Metric.closedBall center R) :
    ∃ A Ka : Fin (Module.finrank Real E) →
          Fin (Module.finrank Real E) → NNReal,
      ∃ Bb Kb : Fin (Module.finrank Real E) → NNReal,
      ∃ Bc Kc : NNReal,
      (∀ i j p, p ∈ parabolicCylinder (Set.Icc a b) Set.univ →
        ‖parabolicChartPrincipalCoefficientExtension (I := I)
          center R Rext G.metric chartCenter p0 i j p‖ ≤ A i j) ∧
      (∀ i j, HolderWith (Ka i j) alpha
        ((parabolicCylinder (Set.Icc a b) Set.univ).domRestrict
          (parabolicChartPrincipalCoefficientExtension (I := I)
            center R Rext G.metric chartCenter p0 i j))) ∧
      (Matrix.of fun i j : Fin (Module.finrank Real E) =>
        parabolicChartPrincipalCoefficientExtension (I := I)
          center R Rext G.metric chartCenter p0 i j p0).PosDef ∧
      (∀ i j p, p ∈ parabolicCylinder (Set.Icc a b) Set.univ →
        ‖parabolicChartPrincipalCoefficientExtension (I := I)
            center R Rext G.metric chartCenter p0 i j p0 -
          parabolicChartPrincipalCoefficientExtension (I := I)
            center R Rext G.metric chartCenter p0 i j p‖ ≤
          A i j + A i j) ∧
      (∀ i j p, p.space ∈ Metric.closedBall center R →
        parabolicChartPrincipalCoefficientExtension (I := I)
            center R Rext G.metric chartCenter p0 i j p =
          parabolicChartPrincipalCoefficient (I := I) G.metric
            chartCenter i j p) ∧
      (∀ k p, p ∈ parabolicCylinder (Set.Icc a b) Set.univ →
        ‖parabolicChartDriftCoefficientExtension (I := I)
          center R Rext G.metric chartCenter p0 k p‖ ≤ Bb k) ∧
      (∀ k, HolderWith (Kb k) alpha
        ((parabolicCylinder (Set.Icc a b) Set.univ).domRestrict
          (parabolicChartDriftCoefficientExtension (I := I)
            center R Rext G.metric chartCenter p0 k))) ∧
      (∀ k p, p.space ∈ Metric.closedBall center R →
        parabolicChartDriftCoefficientExtension (I := I)
            center R Rext G.metric chartCenter p0 k p =
          parabolicChartDriftCoefficient (I := I) G.metric
            chartCenter k p) ∧
      (∀ p, p ∈ parabolicCylinder (Set.Icc a b) Set.univ →
        ‖parabolicChartPotentialCoefficientExtension (I := I)
          center R Rext V chartCenter p0 p‖ ≤ Bc) ∧
      HolderWith Kc alpha
        ((parabolicCylinder (Set.Icc a b) Set.univ).domRestrict
          (parabolicChartPotentialCoefficientExtension (I := I)
            center R Rext V chartCenter p0)) ∧
      ∀ p, p.space ∈ Metric.closedBall center R →
        parabolicChartPotentialCoefficientExtension (I := I)
            center R Rext V chartCenter p0 p =
          parabolicChartPotentialCoefficient (I := I) V chartCenter p := by
  obtain ⟨Apr, Kapr, Bbpr, Kbpr, Bcpr, Kcpr,
      hAnorm, ha, hpos, hbnorm, hb, hcnorm, hc⟩ :=
    exists_parabolic_chart_nondivergence_operator_coefficient_schauder_bounds_on_closedBall
      hG hab habreg chartCenter center Rext hchart V hV halpha
  let apr : Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → ParabolicPoint (Extension.EuclM E) → Real :=
    parabolicChartPrincipalCoefficient (I := I) G.metric chartCenter
  let bpr : Fin (Module.finrank Real E) →
      ParabolicPoint (Extension.EuclM E) → Real :=
    parabolicChartDriftCoefficient (I := I) G.metric chartCenter
  let cpr : ParabolicPoint (Extension.EuclM E) → Real :=
    parabolicChartPotentialCoefficient (I := I) V chartCenter
  let A : Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → NNReal := fun i j ↦
    parabolicBallCutoffExtensionSupConst (Apr i j) (apr i j p0)
  let Ka : Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → NNReal := fun i j ↦
    parabolicBallCutoffExtensionHolderConst R Rext
      (Kapr i j) (Apr i j) (apr i j p0)
  let Bb : Fin (Module.finrank Real E) → NNReal := fun k ↦
    parabolicBallCutoffExtensionSupConst (Bbpr k) (bpr k p0)
  let Kb : Fin (Module.finrank Real E) → NNReal := fun k ↦
    parabolicBallCutoffExtensionHolderConst R Rext
      (Kbpr k) (Bbpr k) (bpr k p0)
  let Bc : NNReal := parabolicBallCutoffExtensionSupConst Bcpr (cpr p0)
  let Kc : NNReal := parabolicBallCutoffExtensionHolderConst R Rext
    Kcpr Bcpr (cpr p0)
  have hball : parabolicCylinder (Set.Icc a b) (Metric.ball center Rext) ⊆
      parabolicCylinder (Set.Icc a b) (Metric.closedBall center Rext) :=
    fun _p hp ↦ ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩
  have hglobalA : ∀ i j p,
      p ∈ parabolicCylinder (Set.Icc a b) Set.univ →
      ‖parabolicBallCutoffExtension center R Rext
        (apr i j p0) (apr i j) p‖ ≤ A i j :=
    fun i j ↦ norm_parabolicBallCutoffExtension_le center hR hRRext
      (apr i j p0) (apr i j)
        (fun p hp ↦ hAnorm i j p (hball hp))
  have hglobalB : ∀ k p,
      p ∈ parabolicCylinder (Set.Icc a b) Set.univ →
      ‖parabolicBallCutoffExtension center R Rext
        (bpr k p0) (bpr k) p‖ ≤ Bb k :=
    fun k ↦ norm_parabolicBallCutoffExtension_le center hR hRRext
      (bpr k p0) (bpr k)
        (fun p hp ↦ hbnorm k p (hball hp))
  have hglobalC : ∀ p,
      p ∈ parabolicCylinder (Set.Icc a b) Set.univ →
      ‖parabolicBallCutoffExtension center R Rext
        (cpr p0) cpr p‖ ≤ Bc :=
    norm_parabolicBallCutoffExtension_le center hR hRRext
      (cpr p0) cpr (fun p hp ↦ hcnorm p (hball hp))
  refine ⟨A, Ka, Bb, Kb, Bc, Kc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hglobalA
  · intro i j
    exact parabolicBallCutoffExtension_holderWith (alpha := alpha)
      (zero_le : 0 ≤ alpha) halpha center hR hRRext (apr i j p0) (apr i j)
      (((HolderWith.restrict_iff.mp (ha i j)).mono hball).holderWith)
      (fun p hp ↦ hAnorm i j p (hball hp))
  · have hp0Outer : p0 ∈ parabolicCylinder (Set.Icc a b)
        (Metric.closedBall center Rext) :=
      ⟨hp0Time, _root_.Metric.closedBall_subset_closedBall hRRext.le hp0Space⟩
    have hfun : (fun i j ↦
        parabolicChartPrincipalCoefficientExtension (I := I)
          center R Rext G.metric chartCenter p0 i j p0) =
        fun i j ↦ parabolicChartPrincipalCoefficient (I := I)
          G.metric chartCenter i j p0 := by
      funext i j
      exact parabolicBallCutoffExtension_eq_of_mem_closedBall
        center hR hRRext _ _ p0 hp0Space
    rw [hfun]
    exact hpos p0 hp0Outer
  · intro i j p hp
    exact (norm_sub_le _ _).trans
      (add_le_add (hglobalA i j p0 ⟨hp0Time, Set.mem_univ p0.space⟩)
        (hglobalA i j p hp))
  · intro i j p hp
    exact parabolicBallCutoffExtension_eq_of_mem_closedBall
      center hR hRRext (apr i j p0) (apr i j) p hp
  · exact hglobalB
  · intro k
    exact parabolicBallCutoffExtension_holderWith (alpha := alpha)
      (zero_le : 0 ≤ alpha) halpha center hR hRRext (bpr k p0) (bpr k)
      (((HolderWith.restrict_iff.mp (hb k)).mono hball).holderWith)
      (fun p hp ↦ hbnorm k p (hball hp))
  · intro k p hp
    exact parabolicBallCutoffExtension_eq_of_mem_closedBall
      center hR hRRext (bpr k p0) (bpr k) p hp
  · exact hglobalC
  · have hKc : Kc = parabolicBallCutoffExtensionHolderConst R Rext
        Kcpr Bcpr (cpr p0) := rfl
    rw [hKc]
    exact parabolicBallCutoffExtension_holderWith (alpha := alpha)
      (zero_le : 0 ≤ alpha) halpha center hR hRRext (cpr p0) cpr
      (((HolderWith.restrict_iff.mp hc).mono hball).holderWith)
      (fun p hp ↦ hcnorm p (hball hp))
  · intro p hp
    exact parabolicBallCutoffExtension_eq_of_mem_closedBall
      center hR hRRext (cpr p0) cpr p hp

end DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

end
end
