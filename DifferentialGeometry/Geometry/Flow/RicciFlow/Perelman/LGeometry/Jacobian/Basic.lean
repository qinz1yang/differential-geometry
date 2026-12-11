module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobi.ExponentialMap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.HamiltonBound

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle _root_.Matrix Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField

universe u uE uH

variable {E : Type uE}
variable {H : Type uH} [TopologicalSpace H]

private theorem trace_mul_trans
    {ι : Type*} [Fintype ι]
    (G A : Matrix ι ι Real) (hG : ∀ i j, G i j = G j i) :
    trace (G * A.transpose) = trace (G * A) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  calc
    (∑ i : ι, ∑ j : ι, G i j * A i j) =
      ∑ j : ι, ∑ i : ι, G i j * A i j := Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, G i j * A j i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG j i]

section Gram

variable [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def lGram
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (gamma : Real → M) (Y : ι → ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) : Matrix ι ι Real :=
  Matrix.of fun i j =>
    (S.metric (T - tau)).inner (gamma tau) (Y i tau) (Y j tau)

noncomputable def lGramDeriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (gamma : Real → M) (Y : ι → ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) : Matrix ι ι Real :=
  Matrix.of fun i j =>
    (S.metric (T - tau)).inner (gamma tau)
        (covDerivAlong (I := I) (S.metric (T - tau)) gamma (Y i) tau)
        (Y j tau) +
      (S.metric (T - tau)).inner (gamma tau) (Y i tau)
        (covDerivAlong (I := I) (S.metric (T - tau)) gamma (Y j) tau) +
      2 * S.ricciAt (T - tau) (gamma tau) (vec2 (Y i tau) (Y j tau))

noncomputable def lJacobianDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (gamma : Real → M) (Y : ι → ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) : Real :=
  Real.sqrt (lGram S T gamma Y tau).det

omit [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] [Fintype ι] [DecidableEq ι] in
theorem lGram_hasDeriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (gamma : Real → M)
    (Y : ι → ∀ tau, TangentSpace I (gamma tau)) (tau : Real)
    (ht : T - tau ∈ D.regular)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma tau)
    (hY : ∀ i, DifferentiableAt Real
      (chartRepAt (I := I) gamma (Y i) tau) tau)
    (i j : ι) :
    HasDerivAt (fun r => lGram S T gamma Y r i j)
      (lGramDeriv S T gamma Y tau i j) tau := by
  simpa only [lGram, lGramDeriv, Matrix.of_apply, add_assoc] using
    lInner_deriv S hS T gamma (Y i) (Y j) tau ht hgamma (hY i) (hY j)

omit [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lJacobianDen_hasDeriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (gamma : Real → M)
    (Y : ι → ∀ tau, TangentSpace I (gamma tau)) (tau : Real)
    (ht : T - tau ∈ D.regular)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma tau)
    (hY : ∀ i, DifferentiableAt Real
      (chartRepAt (I := I) gamma (Y i) tau) tau)
    (hpos : 0 < (lGram S T gamma Y tau).det) :
    HasDerivAt (lJacobianDensity S T gamma Y)
      ((1 / 2) * trace
          ((lGram S T gamma Y tau)⁻¹ * lGramDeriv S T gamma Y tau) *
        lJacobianDensity S T gamma Y tau) tau := by
  with_unfolding_all
    exact DifferentialGeometry.Analysis.Integration.Measure.Jacobian.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
      (lGram S T gamma Y) (lGramDeriv S T gamma Y tau) tau
      (lGram_hasDeriv S hS T gamma Y tau ht hgamma hY) hpos

omit [NeZero (Module.finrank Real E)]
  [FiniteDimensional Real E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lGram_det_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (gamma : Real → M) (Y : ι → ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) (hY : LinearIndependent Real fun i => Y i tau) :
    0 < (lGram S T gamma Y tau).det := by
  simpa only [lGram, DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram.curveGram,
    Matrix.of_apply] using
    DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.curveGram_det_pos
      (I := I) (S.metric (T - tau)) gamma Y tau hY

omit [NeZero (Module.finrank Real E)]
  [FiniteDimensional Real E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lJacobianDensity_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (gamma : Real → M) (Y : ι → ∀ tau, TangentSpace I (gamma tau))
    (tau : Real) (hY : LinearIndependent Real fun i => Y i tau) :
    0 < lJacobianDensity S T gamma Y tau := by
  exact Real.sqrt_pos.mpr (lGram_det_pos S T gamma Y tau hY)

end Gram

section Exp

variable [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

noncomputable def lExpField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real) :
    TangentSpace I (lExp S D T x Z tau) :=
  mfderiv 𝓘(Real, E) I (fun W : E => lExp S D T x W tau) Z V

noncomputable def lRegularizedFieldVelocity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real) :
    TangentSpace I (lRegularizedCurve S D T x Z (Real.sqrt tau)) :=
  covDerivAlong (I := I) (S.metric (T - tau))
    (lRegularizedCurve S D T x Z) (lRegularizedJacobiField S D T x Z V) (Real.sqrt tau)

noncomputable def lExpFieldVelocity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real) :
    TangentSpace I (lExp S D T x Z tau) :=
  lJacobiVelocity S T (fun q => lExp S D T x Z q)
    (fun q => lExpField S D T x Z V q) tau

noncomputable def lExpSqVelocity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real) :
    TangentSpace I (lExp S D T x Z ((Real.sqrt tau) ^ 2)) :=
  covDerivAlong (I := I) (S.metric (T - tau))
    (fun r : Real => lExp S D T x Z (r ^ 2))
    (fun r => lExpField S D T x Z V (r ^ 2)) (Real.sqrt tau)

omit [NeZero (Module.finrank Real E)] [CompactSpace M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularizedSq_pair
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real)
    (htau : 0 < tau)
    (Q : TangentSpace I (lExp S D T x Z tau)) :
    (S.metric (T - tau)).inner (lExp S D T x Z tau)
      (lRegularizedFieldVelocity S D T x Z V tau : E) (Q : E) =
      (S.metric (T - tau)).inner (lExp S D T x Z tau)
        (lExpSqVelocity S D T x Z V tau : E) (Q : E) := by
  let b : Real := Real.sqrt tau
  let gamma : Real → M := fun q => lExp S D T x Z q
  let Y : ∀ q, TangentSpace I (gamma q) := fun q =>
    lExpField S D T x Z V q
  have hb : 0 < b := by
    exact Real.sqrt_pos.2 htau
  have hcurve : (fun r : Real => gamma (r ^ 2)) =ᶠ[nhds b]
      lRegularizedCurve S D T x Z := by
    filter_upwards [Ioi_mem_nhds hb] with r hr
    simp only [gamma, lExp]
    rw [Real.sqrt_sq hr.le]
  have hfield : ∀ᶠ r in nhds b,
      (Y (r ^ 2) : E) = (lRegularizedJacobiField S D T x Z V r : E) := by
    filter_upwards [Ioi_mem_nhds hb] with r hr
    simp only [Y, lExpField, lExpJacobi_eq]
    rw [Real.sqrt_sq hr.le]
  have hcongr :=
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve
      (I := I) (S.metric (T - tau))
      (fun r : Real => Y (r ^ 2)) (lRegularizedJacobiField S D T x Z V)
      hcurve hfield
  have hleft := congrArg
    (fun W : E => (S.metric (T - tau)).inner
      (lExp S D T x Z tau) W Q) hcongr.symm
  simpa only [lRegularizedFieldVelocity, lExpSqVelocity, b, gamma, Y] using hleft

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem sqVelocity_pair
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) (Y : ∀ q, TangentSpace I (gamma q))
    (tau : Real) (htau : 0 < tau)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma tau)
    (hY : DifferentiableAt Real
      (chartRepAt (I := I) gamma Y tau) tau)
    (Q : TangentSpace I (gamma tau)) :
    g.inner (gamma tau)
        ((covDerivAlong (I := I) g
          (fun r : Real => gamma (r ^ 2)) (fun r => Y (r ^ 2))
          (Real.sqrt tau) : TangentSpace I
            (gamma ((Real.sqrt tau) ^ 2))) : E) Q =
      (2 * Real.sqrt tau) * g.inner (gamma tau)
        ((covDerivAlong (I := I) g gamma Y tau :
          TangentSpace I (gamma tau)) : E) Q := by
  let b : Real := Real.sqrt tau
  have hsq : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hdiff : DifferentiableAt Real (fun r : Real => r ^ 2) b :=
    differentiableAt_id.pow 2
  have hcomp := ParallelTransport.Derivative.covDerivAlong_comp (I := I) g gamma Y
    (fun r : Real => r ^ 2) b
      (by simpa only [hsq] using hgamma)
      (by simpa only [hsq] using hY) hdiff
  have hderiv : deriv (fun r : Real => r ^ 2) b = 2 * b := by
    rw [deriv_pow_field]
    norm_num
  rw [hderiv] at hcomp
  change covDerivAlong (I := I) g
      (fun r : Real => gamma (r ^ 2)) (fun r => Y (r ^ 2)) b =
    (2 * b) • covDerivAlong (I := I) g gamma Y (b ^ 2) at hcomp
  rw [hsq] at hcomp
  have hright := congrArg (fun W : E => g.inner (gamma tau) W Q) hcomp
  calc
    _ = g.inner (gamma tau)
        ((2 * b) • covDerivAlong (I := I) g gamma Y tau) Q := by
      simpa only [b] using hright
    _ = _ := by
      rw [map_smul (g.inner (gamma tau)),
        _root_.smul_apply, smul_eq_mul]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem lExpSq_pair
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real)
    (hpos : (Z, tau) ∈ lExpPosDom (E := E) (I := I) S D T x)
    (Q : TangentSpace I (lExp S D T x Z tau)) :
    (S.metric (T - tau)).inner (lExp S D T x Z tau)
        (lExpSqVelocity S D T x Z V tau : E) (Q : E) =
      (2 * Real.sqrt tau) *
        (S.metric (T - tau)).inner (lExp S D T x Z tau)
          (lExpFieldVelocity S D T x Z V tau : E) (Q : E) := by
  let gamma : Real → M := fun q => lExp S D T x Z q
  let Y : ∀ q, TangentSpace I (gamma q) := fun q =>
    lExpField S D T x Z V q
  have hJacobian : HasLJacobiAt S T gamma Y tau := by
    simpa only [gamma, Y, lExpField] using
      hasLJacobiAt_lExp S hS T x Z V tau hpos
  with_unfolding_all
    exact sqVelocity_pair (I := I) (S.metric (T - tau)) gamma Y tau
      ((mem_lExpPosDom S T x Z tau).1 hpos).1 hJacobian.1 hJacobian.2.1 Q

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem lRegularizedJacobi_pair
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    (Z V : TangentSpace I x) (tau : Real)
    (hpos : (Z, tau) ∈ lExpPosDom (E := E) (I := I) S D T x)
    (Q : TangentSpace I (lExp S D T x Z tau)) :
    (S.metric (T - tau)).inner (lExp S D T x Z tau)
      (lRegularizedFieldVelocity S D T x Z V tau : E) (Q : E) =
      (2 * Real.sqrt tau) *
        (S.metric (T - tau)).inner (lExp S D T x Z tau)
          (lExpFieldVelocity S D T x Z V tau : E) (Q : E) := by
  exact (lRegularizedSq_pair S T x Z V tau
    ((mem_lExpPosDom S T x Z tau).1 hpos).1 Q).trans
      (lExpSq_pair S hS T x Z V tau hpos Q)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem redHess_lJacobian
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau)
    (V W : TangentSpace I x) :
    hessFun (I := I) (S.metric (T - tau))
        (fun y : M => redLength S T x y tau)
        (lExp S D T x Z tau) (lExpField S D T x Z V tau)
          (lExpField S D T x Z W tau) =
      (S.metric (T - tau)).inner (lExp S D T x Z tau)
        (lExpFieldVelocity S D T x Z V tau)
          (lExpField S D T x Z W tau) := by
  let zE : E := show E from Z
  let : NormedAddCommGroup (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
      (I := 𝓘(Real, E)) (M := E) zE
  let : NormedSpace Real (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
      (I := 𝓘(Real, E)) (M := E) zE
  have hZinj := hZ
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  have hminTau : (Z, tau) ∈ lMinDomain S D T x :=
    lMinDomain_down S hS T x Z hmin htau hsigma.le
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have hconj : ¬ IsLConjugate S D T x Z tau :=
    lMinimizingVector_nconj_lt S hS T x hmin hsigma
  have hdomE : (zE, tau) ∈ lExpPosDom S D T x := by
    exact hdom
  have hconjE : ¬ IsLConjugate S D T x zE tau := by
    exact hconj
  let y : M := lExp S D T x Z tau
  let g := S.metric (T - tau)
  let endMap : E → M := fun Q => lExp S D T x Q tau
  let hloc := lExp_localDiffeo S hS T x zE tau hdomE hconjE
  let YV : TangentSpace I y := lExpField S D T x Z V tau
  let YW : TangentSpace I y := lExpField S D T x Z W tau
  have hInv : mfderiv I 𝓘(Real, E) hloc.localInverse y YV = V := by
    have hleft := by
      with_unfolding_all
        exact (hloc.mfderivToContinuousLinearEquiv (by simp)).left_inv V
    change mfderiv I 𝓘(Real, E) hloc.localInverse y
      (mfderiv 𝓘(Real, E) I endMap zE V) = V at hleft
    simpa only [YV, lExpField, endMap, zE] using hleft
  have hcostBranch :
      hessFun (I := I) g (fun q : M => lCost S T x q tau) y YV YW =
        hessFun (I := I) g
          (lActBranch S hS T x Z tau hdom hconj) y YV YW := by
    exact congrArg (fun A => A YV YW)
      (hessFun_congr (I := I) g
        (lCost_eq_branch S hS T x hZinj hdom hconj))
  have hbranch :
      hessFun (I := I) g
          (lActBranch S hS T x Z tau hdom hconj) y YV YW =
        g.inner y (lRegularizedFieldVelocity S D T x Z V tau) YW := by
    have hout := lActBranch_hess S hS T x Z tau hdom hconj YV YW
    simpa only [y, g, YV, YW, hloc, hInv, lRegularizedFieldVelocity] using hout
  let c : Real := (2 * Real.sqrt tau)⁻¹
  have hfun :
      (fun q : M => redLength S T x q tau) =
        c • (fun q : M => lCost S T x q tau) := by
    funext q
    simp only [redLength, c, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hfun, hessFun_smul]
  change c * hessFun (I := I) g (fun q : M => lCost S T x q tau)
      y YV YW = g.inner y (lExpFieldVelocity S D T x Z V tau) YW
  rw [hcostBranch, hbranch]
  rw [lRegularizedJacobi_pair S hS T x Z V tau hdom YW]
  have hb : 2 * Real.sqrt tau ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.2 htau).ne'
  dsimp only [c]
  field_simp
  rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem trace_invGram
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {y : M}
    (basis : Module.Basis ι Real (TangentSpace I y))
    (B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 y)
    (hdet : IsUnit (Matrix.of fun i j =>
      g.inner y (basis i) (basis j)).det) :
    trace ((Matrix.of fun i j => g.inner y (basis i) (basis j))⁻¹ *
        Matrix.of fun i j => B (vec2 (I := I) (basis i) (basis j))) =
      metricTracePair0SAt (I := I) g B := by
  classical
  let G : Matrix ι ι Real :=
    Matrix.of fun i j => g.inner y (basis i) (basis j)
  have hGherm : G.IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    simp only [star_trivial, G, Matrix.of_apply]
    exact g.symm y (basis j) (basis i)
  have hGinv : ∀ i j, G⁻¹ i j = G⁻¹ j i := by
    intro i j
    simpa only [star_trivial] using hGherm.inv.apply j i
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g y basis
      (fun i j => G⁻¹ i j) := by
    intro i j
    constructor
    · have hmat := congrArg (fun A : Matrix ι ι Real => A i j)
        (Matrix.nonsing_inv_mul G hdet)
      simpa only [Matrix.mul_apply, Matrix.one_apply, G, Matrix.of_apply] using hmat
    · have hmat := congrArg (fun A : Matrix ι ι Real => A i j)
        (Matrix.mul_nonsing_inv G hdet)
      simpa only [Matrix.mul_apply, Matrix.one_apply, G, Matrix.of_apply] using hmat
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
    (fun i j => G⁻¹ i j) hinv B]
  change trace (G⁻¹ * Matrix.of fun i j =>
      B (vec2 (I := I) (basis i) (basis j))) = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  calc
    (∑ i : ι, ∑ j : ι,
        G⁻¹ i j * B (vec2 (I := I) (basis j) (basis i))) =
      ∑ j : ι, ∑ i : ι,
        G⁻¹ i j * B (vec2 (I := I) (basis j) (basis i)) :=
      Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι,
        G⁻¹ i j * B (vec2 (I := I) (basis i) (basis j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hGinv j i]

noncomputable def lExpGram
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau : Real) :
    Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
  lGram S T (fun q => lExp S D T x Z q)
    (fun i q => lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) q) tau

noncomputable def lExpGramDeriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau : Real) :
    Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
  lGramDeriv S T (fun q => lExp S D T x Z q)
    (fun i q => lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) q) tau

noncomputable def lExpHess
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau : Real) :
    Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
  Matrix.of fun i j =>
    hessFun (I := I) (S.metric (T - tau))
      (fun y : M => redLength S T x y tau) (lExp S D T x Z tau)
      (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau)
      (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) tau)

noncomputable def lExpRicci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau : Real) :
    Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
  Matrix.of fun i j =>
    S.ricciAt (T - tau) (lExp S D T x Z tau)
      (vec2
        (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau)
        (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) tau))

noncomputable def lExpVelocityGram
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau : Real) :
    Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
  Matrix.of fun i j =>
    (S.metric (T - tau)).inner (lExp S D T x Z tau)
      (lExpFieldVelocity S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau)
      (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) tau)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExpVelocity_eq_hess
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    lExpVelocityGram S D T x Z tau = lExpHess S D T x Z tau := by
  ext i j
  exact (redHess_lJacobian S hS T x htau hZ
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)).symm

omit [NeZero (Module.finrank Real E)] [CompactSpace M] in
theorem lExpGramDeriv_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (x : M) (Z : TangentSpace I x) (tau : Real) :
    lExpGramDeriv S D T x Z tau =
      lExpVelocityGram S D T x Z tau + (lExpVelocityGram S D T x Z tau).transpose +
        2 • lExpRicci S D T x Z tau := by
  ext i j
  simp only [lExpGramDeriv, lGramDeriv, lExpVelocityGram, lExpRicci,
    Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.smul_apply, lExpFieldVelocity, lJacobiVelocity]
  rw [(S.metric (T - tau)).symm (lExp S D T x Z tau)
    (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau)
    (covDerivAlong (I := I) (S.metric (T - tau))
      (fun q => lExp S D T x Z q)
      (fun q => lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) q) tau)]
  ring

noncomputable def lExpDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau : Real) : Real :=
  Real.sqrt (lExpGram S D T x Z tau).det

noncomputable def lSourceGram
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) :
    Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
  Matrix.of fun i j =>
    (S.metric T).inner x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)

noncomputable def lSourceDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) : Real :=
  Real.sqrt (lSourceGram S T x).det

noncomputable def lExpJacobian
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau : Real) : Real :=
  lExpDensity S D T x Z tau / lSourceDensity S T x

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExpGram_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    0 < (lExpGram S D T x Z tau).det := by
  let zE : E := show E from Z
  let : NormedAddCommGroup (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
      (I := 𝓘(Real, E)) (M := E) zE
  let : NormedSpace Real (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
      (I := 𝓘(Real, E)) (M := E) zE
  have hZE : zE ∈ lInjDomain S D T x tau := by
    exact hZ
  let f : E → M := fun W => lExp S D T x W tau
  let L := mfderiv 𝓘(Real, E) I f zE
  have hinj : Function.Injective L := by
    with_unfolding_all
      exact
        ((lInj_local (E := E) (I := I) S hS T x tau htau hZE).mfderivToContinuousLinearEquiv
          (by simp)).injective
  have hker : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hLI : LinearIndependent Real
      (fun i : Fin (Module.finrank Real E) => L ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) := by
    with_unfolding_all
      exact (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).linearIndependent.map' L.toLinearMap hker
  simpa only [lExpGram, lExpField, f, L, zE] using
    lGram_det_pos S T (fun q => lExp S D T x Z q)
      (fun i q => lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) q) tau hLI

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExpTrace_hess
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    trace ((lExpGram S D T x Z tau)⁻¹ * lExpHess S D T x Z tau) =
      laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - tau))) (S.metric (T - tau))
        (fun y : M => redLength S T x y tau) (lExp S D T x Z tau) := by
  classical
  let zE : E := show E from Z
  let : NormedAddCommGroup (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
      (I := 𝓘(Real, E)) (M := E) zE
  let : NormedSpace Real (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
      (I := 𝓘(Real, E)) (M := E) zE
  have hZE : zE ∈ lInjDomain S D T x tau := by
    exact hZ
  let y : M := lExp S D T x Z tau
  let g := S.metric (T - tau)
  let L :=
    (lInj_local (E := E) (I := I) S hS T x tau htau hZE)
      |>.mfderivToContinuousLinearEquiv (by simp)
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real
      (TangentSpace I y) := by
    with_unfolding_all
      exact (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).map L.toLinearEquiv
  have hbasis (i : Fin (Module.finrank Real E)) :
      basis i = lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau := by
    simp only [basis, L, lExpField, zE]
    rfl
  have hGram : (Matrix.of fun i j => g.inner y (basis i) (basis j)) =
      lExpGram S D T x Z tau := by
    ext i j
    simp only [lExpGram, lGram, Matrix.of_apply, g, y, hbasis]
  have hunit : IsUnit (lExpGram S D T x Z tau).det :=
    (ne_of_gt (lExpGram_pos S hS T x htau hZ)).isUnit
  have htrace := trace_invGram (I := I) g basis
    (hessTensorAt (I := I) g
      (fun q : M => redLength S T x q tau) y)
    (by simpa only [hGram] using hunit)
  rw [hGram] at htrace
  have htrace' :
      trace ((lExpGram S D T x Z tau)⁻¹ * lExpHess S D T x Z tau) =
        metricTracePair0SAt (I := I) g
          (hessTensorAt (I := I) g
            (fun q : M => redLength S T x q tau) y) := by
    simpa only [lExpHess, Matrix.of_apply, hbasis,
      hessTensorAt_apply, g, y] using htrace
  obtain ⟨U, hUopen, hyU, hsmooth⟩ :=
    redLength_smooth S hS T x htau hZ
  have hlap := lap_eq_hess_on (I := I) g hUopen hsmooth hyU
  exact htrace'.trans (by simpa only [g, y] using hlap.symm)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExpTrace_ricci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    trace ((lExpGram S D T x Z tau)⁻¹ * lExpRicci S D T x Z tau) =
      S.scalar (T - tau) (lExp S D T x Z tau) := by
  classical
  let zE : E := show E from Z
  let : NormedAddCommGroup (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
      (I := 𝓘(Real, E)) (M := E) zE
  let : NormedSpace Real (TangentSpace 𝓘(Real, E) zE) :=
    DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
      (I := 𝓘(Real, E)) (M := E) zE
  have hZE : zE ∈ lInjDomain S D T x tau := by
    exact hZ
  let y : M := lExp S D T x Z tau
  let g := S.metric (T - tau)
  let L :=
    (lInj_local (E := E) (I := I) S hS T x tau htau hZE)
      |>.mfderivToContinuousLinearEquiv (by simp)
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real
      (TangentSpace I y) := by
    with_unfolding_all
      exact (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).map L.toLinearEquiv
  have hbasis (i : Fin (Module.finrank Real E)) :
      basis i = lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau := by
    simp only [basis, L, lExpField, zE]
    rfl
  have hGram : (Matrix.of fun i j => g.inner y (basis i) (basis j)) =
      lExpGram S D T x Z tau := by
    ext i j
    simp only [lExpGram, lGram, Matrix.of_apply, g, y, hbasis]
  have hunit : IsUnit (lExpGram S D T x Z tau).det :=
    (ne_of_gt (lExpGram_pos S hS T x htau hZ)).isUnit
  have htrace := trace_invGram (I := I) g basis
    (S.ricciAt (T - tau) y) (by simpa only [hGram] using hunit)
  rw [hGram] at htrace
  have htrace' :
      trace ((lExpGram S D T x Z tau)⁻¹ * lExpRicci S D T x Z tau) =
        metricTracePair0SAt (I := I) g (S.ricciAt (T - tau) y) := by
    simpa only [lExpRicci, Matrix.of_apply, hbasis, g, y] using htrace
  have hscalar := S.scalar_apply (I := I) (T - tau) y
  exact htrace'.trans (by
    simpa only [g, y, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hscalar.symm)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExpTrace_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    (1 / 2) * trace
        ((lExpGram S D T x Z tau)⁻¹ * lExpGramDeriv S D T x Z tau) =
      laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - tau))) (S.metric (T - tau))
        (fun y : M => redLength S T x y tau) (lExp S D T x Z tau) +
      S.scalar (T - tau) (lExp S D T x Z tau) := by
  classical
  let G := lExpGram S D T x Z tau
  let Hm := lExpHess S D T x Z tau
  have hGherm : G.IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    simp only [star_trivial, G, lExpGram, lGram, Matrix.of_apply]
    exact (S.metric (T - tau)).symm (lExp S D T x Z tau)
      (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) tau)
      (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau)
  have hGinv : ∀ i j, G⁻¹ i j = G⁻¹ j i := by
    intro i j
    simpa only [star_trivial] using hGherm.inv.apply j i
  have htrans : trace (G⁻¹ * Hm.transpose) = trace (G⁻¹ * Hm) :=
    trace_mul_trans G⁻¹ Hm hGinv
  rw [lExpGramDeriv_eq, lExpVelocity_eq_hess S hS T x htau hZ]
  change (1 / 2) * trace (G⁻¹ * (Hm + Hm.transpose +
    2 • lExpRicci S D T x Z tau)) = _
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.trace_smul]
  rw [htrans, lExpTrace_hess S hS T x htau hZ,
    lExpTrace_ricci S hS T x htau hZ]
  ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExpDensity_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    0 < lExpDensity S D T x Z tau := by
  exact Real.sqrt_pos.mpr (lExpGram_pos S hS T x htau hZ)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
theorem lSourceDensity_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M) :
    0 < lSourceDensity S T x := by
  let gamma : Real → M := fun _ => x
  let V : Fin (Module.finrank Real E) →
      ∀ _ : Real, TangentSpace I x := fun i _ => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i
  have hLI : LinearIndependent Real (fun i => V i 0) := by
    with_unfolding_all
      exact (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).linearIndependent
  have hdet : 0 <
      (DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram.curveGram
        (I := I) (S.metric T) gamma V 0).det :=
    DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.curveGram_det_pos
      (I := I) (S.metric T) gamma V 0
        hLI
  exact Real.sqrt_pos.mpr (by
    simpa only [lSourceGram,
      DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram.curveGram,
      Matrix.of_apply, gamma, V] using hdet)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExpJacobian_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    0 < lExpJacobian S D T x Z tau := by
  exact div_pos (lExpDensity_pos S hS T x htau hZ)
    (lSourceDensity_pos S T x)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExpDen_hasDeriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    HasDerivAt (lExpDensity S D T x Z)
      ((1 / 2) * trace
      ((lExpGram S D T x Z tau)⁻¹ * lExpGramDeriv S D T x Z tau) *
        lExpDensity S D T x Z tau) tau := by
  have hZinj := hZ
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  have hminTau : (Z, tau) ∈ lMinDomain S D T x :=
    lMinDomain_down S hS T x Z hmin htau hsigma.le
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have ht : T - tau ∈ D.regular := by
    have hreg := lExpPosDom_regularity S T x Z hdom
      (show Real.sqrt tau ∈ Set.Icc (0 : Real) (Real.sqrt tau) from
        ⟨Real.sqrt_nonneg tau, le_rfl⟩)
    simpa only [Real.sq_sqrt htau.le] using hreg
  let gamma : Real → M := fun q => lExp S D T x Z q
  let Y : Fin (Module.finrank Real E) →
      ∀ q, TangentSpace I (gamma q) := fun i q =>
    lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) q
  have hJacobian (i : Fin (Module.finrank Real E)) :
      HasLJacobiAt S T gamma (Y i) tau := by
    simpa only [gamma, Y, lExpField] using
      hasLJacobiAt_lExp S hS T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau hdom
  have hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma tau :=
    (hJacobian (Classical.choice inferInstance)).1
  have hY : ∀ i, DifferentiableAt Real
      (chartRepAt (I := I) gamma (Y i) tau) tau := fun i => (hJacobian i).2.1
  have hout := lJacobianDen_hasDeriv S hS T gamma Y tau ht hgamma hY
    (by simpa only [lExpGram, gamma, Y] using
      lExpGram_pos S hS T x htau hZinj)
  with_unfolding_all
    exact hout

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExpJacobian_hasDeriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    HasDerivAt (lExpJacobian S D T x Z)
      ((laplacian (I := I) (leviCivitaConnection (I := I)
          (S.metric (T - tau))) (S.metric (T - tau))
          (fun y : M => redLength S T x y tau) (lExp S D T x Z tau) +
        S.scalar (T - tau) (lExp S D T x Z tau)) *
        lExpJacobian S D T x Z tau) tau := by
  have hout :=
    (lExpDen_hasDeriv S hS T x htau hZ).div_const (lSourceDensity S T x)
  rw [lExpTrace_eq S hS T x htau hZ] at hout
  have hfun :
      (fun q => lExpDensity S D T x Z q / lSourceDensity S T x) =
        lExpJacobian S D T x Z := rfl
  rw [hfun] at hout
  have hcoef :
      ((laplacian (I := I) (leviCivitaConnection (I := I)
          (S.metric (T - tau))) (S.metric (T - tau))
          (fun y : M => redLength S T x y tau) (lExp S D T x Z tau) +
        S.scalar (T - tau) (lExp S D T x Z tau)) *
        lExpDensity S D T x Z tau / lSourceDensity S T x) =
      ((laplacian (I := I) (leviCivitaConnection (I := I)
          (S.metric (T - tau))) (S.metric (T - tau))
          (fun y : M => redLength S T x y tau) (lExp S D T x Z tau) +
        S.scalar (T - tau) (lExp S D T x Z tau)) *
        lExpJacobian S D T x Z tau) := by
    rw [lExpJacobian]
    ring
  rw [hcoef] at hout
  with_unfolding_all exact hout

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExpLog_hasDeriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau) :
    HasDerivAt (fun q => Real.log (lExpJacobian S D T x Z q))
      (laplacian (I := I) (leviCivitaConnection (I := I)
          (S.metric (T - tau))) (S.metric (T - tau))
          (fun y : M => redLength S T x y tau) (lExp S D T x Z tau) +
        S.scalar (T - tau) (lExp S D T x Z tau)) tau := by
  have hpos := lExpJacobian_pos S hS T x htau hZ
  have hout := (lExpJacobian_hasDeriv S hS T x htau hZ).log hpos.ne'
  convert hout using 1
  field_simp

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExpLog_deriv_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    {Ω : Set Real} (hΩ : IsOpen Ω)
    (hΩsegment : Set.Icc (0 : Real) (Real.sqrt tau) ⊆ Ω)
    (hW : ∀ i, ContMDiffOn (modelWithCornersSelf Real Real) I.tangent
      (8 : Nat)
      (fun s : Real ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _))
        (lRegularizedCurve S D T x Z s) ((s / Real.sqrt tau) • P i s) :
          TangentBundle I M)) Ω)
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - tau)).inner (lExp S D T x Z tau)
          (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) =
        if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / Real.sqrt tau) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 (Real.sqrt tau))
    (hRint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
        S.ricciAt (T - s ^ 2) (lRegularizedCurve S D T x Z s)
          (vec2 (P i s) (P i s)))
      MeasureTheory.volume 0 (Real.sqrt tau)) :
    deriv (fun q ↦ Real.log (lExpJacobian S D T x Z q)) tau ≤
      (Module.finrank Real E : Real) / (2 * tau) -
        lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
          (2 * tau * Real.sqrt tau) := by
  rw [(lExpLog_hasDeriv S hS T x htau hZ).deriv]
  calc
    _ ≤ ((Module.finrank Real E : Real) / (2 * tau) -
          S.scalar (T - tau) (lExp S D T x Z tau) -
          lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
            (2 * tau * Real.sqrt tau)) +
        S.scalar (T - tau) (lExp S D T x Z tau) :=
      by
        simpa only [add_comm] using
          add_le_add_right
            (redLength_lap_K S hS T x htau hZ P hΩ hΩsegment hW hP hDP
              hON hIint hRint)
            (S.scalar (T - tau) (lExp S D T x Z tau))
    _ = _ := by ring

end Exp

end DifferentialGeometry.RicciFlow.Perelman

end
