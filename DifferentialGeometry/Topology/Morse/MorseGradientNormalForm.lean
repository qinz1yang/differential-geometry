module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Topology.Morse.Defs
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Matrix MeasureTheory Set
open scoped Manifold Matrix Topology ContDiff ENNReal

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_gradChartCoeffOnE_at_critical_of_hessFun_eq_smul_metric
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : ℝ}
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w)
    (k i : Fin (Module.finrank ℝ E)) :
    Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (gradChartCoeffOnE (I := I) g p f i)
        (extChartAt I p p) = if i = k then c else 0 := by
  let y := extChartAt I p p
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hytarget : y ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hyint : y ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hytarget
  have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hpartial : ∀ j : Fin (Module.finrank ℝ E),
      Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) p f) y = 0 := by
    intro j
    have hbridge :=
      mfderiv_scalar_eq_chart_fderiv
        (I := I) p f hpsource hyint
          (f.contMDiff.mdifferentiable (by simp) p)
          (centeredChartTangentBasis (I := I) p j)
    have hzero : mvfderiv (I := I) f p
        (centeredChartTangentBasis (I := I) p j) = 0 := by
      change (mfderiv I 𝓘(ℝ, ℝ) f p) (centeredChartTangentBasis (I := I) p j) = 0
      rw [hcrit]
      rfl
    rw [hzero, trivToE_self_apply, centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hbridge
    unfold Analysis.Multilinear.Coordinates.partialDeriv scalarOnE
    simpa [Function.comp_def, y] using hbridge.symm
  have hiter : ∀ a b : Fin (Module.finrank ℝ E),
      chartIteratedPartialDeriv (I := I) p f a b y =
        c * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g p p a b := by
    intro a b
    have hab := hhess (centeredChartTangentBasis (I := I) p a)
      (centeredChartTangentBasis (I := I) p b)
    rw [hessFun_basis_apply, chartHessianTensor_def] at hab
    have hgram :
        g.inner p (centeredChartTangentBasis (I := I) p a)
            (centeredChartTangentBasis (I := I) p b) =
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g p p a b := by
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, chartBasisVecFiber_self, chartBasisVecFiber_self]
    rw [hgram] at hab
    simpa only [y, hpartial, mul_zero, Finset.sum_const_zero, sub_zero] using hab
  rw [partialDeriv_gradChartCoeffOnE (I := I) g p f.contMDiff k i hyint]
  simp only [hpartial, mul_zero, zero_add, hiter, ← mul_assoc]
  have hsymmy : (extChartAt I p).symm y = p := (extChartAt I p).left_inv hpsource_ext
  simp only [chartInvGramOnE, hsymmy]
  have hmul := chartInvGramMatrix_mul_chartGramMatrix (I := I) g p hbase
  have hentry := congrFun (congrFun hmul i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  have hsymm : ∀ j, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g p p k j =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g p p j k := by
    intro j
    exact g.symm p _ _
  calc
    (∑ j, chartInvGramMatrix (I := I) g p p i j * c *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g p p k j) =
        c * (∑ j, chartInvGramMatrix (I := I) g p p i j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g p p j k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [← hsymm j]; ring
    _ = c * (if i = k then 1 else 0) := by rw [hentry]
    _ = if i = k then c else 0 := by split_ifs <;> simp

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates.Frame

variable (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M)

private noncomputable def gradientCoordinates :
    E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  fun z => WithLp.toLp 2 fun i => gradChartCoeffOnE (I := I) g p f i z

omit [NeZero (Module.finrank ℝ E)] in
private lemma gradientCoordinates_hasFDerivAt
    (hcrit : IsCriticalPointAt I f p) {c : ℝ}
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    HasFDerivAt (gradientCoordinates (I := I) g f p)
      (c • (toEuclidean (E := E) : E →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (extChartAt I p p) := by
  let coord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E)
  let y₀ : E := extChartAt I p p
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hy₀target : y₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hy₀int : y₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hy₀target
  have hcoeffSmooth : ∀ i : Fin (Module.finrank ℝ E), ContDiffAt ℝ ∞
      (fun z : E => gradChartCoeffOnE (I := I) g p f i z) y₀ := by
    intro i
    exact (gradChartCoeffOnE_contDiffOn_interior (I := I) g p f.contMDiff i).contDiffAt
      (isOpen_interior.mem_nhds hy₀int)
  have hsmooth : ContDiffAt ℝ ∞ (gradientCoordinates (I := I) g f p) y₀ := by
    apply contDiffAt_piLp'
    intro i
    simpa only [gradientCoordinates] using hcoeffSmooth i
  have hdiff : DifferentiableAt ℝ (gradientCoordinates (I := I) g f p) y₀ :=
    hsmooth.differentiableAt (by simp)
  have hfd : fderiv ℝ (gradientCoordinates (I := I) g f p) y₀ =
      c • (coord : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
    apply ContinuousLinearMap.ext
    intro v
    have hlin : (fderiv ℝ (gradientCoordinates (I := I) g f p) y₀).toLinearMap =
        (c • (coord : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toLinearMap := by
      apply (Analysis.Multilinear.Coordinates.chartModelBasis E).ext
      intro k
      ext i
      let proj : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ :=
        PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ) i
      have hproj := fderiv_comp y₀ proj.differentiableAt hdiff
      have hprojApply := congrArg
        (fun L : E →L[ℝ] ℝ => L (Analysis.Multilinear.Coordinates.chartModelBasis E k)) hproj
      have hcoeffDiff : DifferentiableAt ℝ
          (fun z : E => gradChartCoeffOnE (I := I) g p f i z) y₀ :=
        (hcoeffSmooth i).differentiableAt (by simp)
      have hpartial :=
        partialDeriv_gradChartCoeffOnE_at_critical_of_hessFun_eq_smul_metric
          (I := I) g f p hcrit hhess k i
      simp only [Function.comp_def, gradientCoordinates, proj, PiLp.proj_apply,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply] at hprojApply
      change Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (gradChartCoeffOnE (I := I) g p f i) y₀ =
          ((fderiv ℝ (gradientCoordinates (I := I) g f p) y₀)
            (Analysis.Multilinear.Coordinates.chartModelBasis E k)).ofLp i at hprojApply
      rw [hpartial] at hprojApply
      change ((fderiv ℝ (gradientCoordinates (I := I) g f p) y₀)
          (Analysis.Multilinear.Coordinates.chartModelBasis E k)).ofLp i =
        ((c • (coord : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
          (Analysis.Multilinear.Coordinates.chartModelBasis E k)).ofLp i
      rw [← hprojApply]
      simp [coord, Analysis.Multilinear.Coordinates.chartModelBasis_apply]
    exact DFunLike.congr_fun hlin v
  change HasFDerivAt (gradientCoordinates (I := I) g f p)
    (c • (coord : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) y₀
  rw [← hfd]
  exact hdiff.hasFDerivAt

private noncomputable def frameMatrix
    (g : SmoothRiemannianMetric I M) (p : M) (z : E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  fun i j =>
    g.inner ((extChartAt I p).symm z)
      (chartFrameNorm (I := I) g p i ((extChartAt I p).symm z))
      (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm z))

private lemma frameMatrix_contDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (fun z : E => frameMatrix (I := I) g p z i j)
      (extChartAt I p p) := by
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hframe : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => (⟨y, chartFrameNorm (I := I) g p i y⟩ : TotalSpace E (TangentSpace I))) p :=
    (chartFrameNorm_contMDiffOn (I := I) g p i).contMDiffAt
      ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds hbase)
  have hbasis : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => (⟨y, chartBasisVecFiber (I := I) p j y⟩ :
        TotalSpace E (TangentSpace I))) p :=
    (chartBasisVec_contMDiffOn (I := I) p j).contMDiffAt
      ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds hbase)
  have hinner : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y : M => g.inner y (chartFrameNorm (I := I) g p i y)
        (chartBasisVecFiber (I := I) p j y)) p :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g hframe hbasis (by simp)
  have hchart : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm (I := I) p).contMDiffAt
      ((isOpen_extChartAt_target (I := I) p).mem_nhds
        ((extChartAt I p).map_source hpsource_ext))
  have hsymm : (extChartAt I p).symm (extChartAt I p p) = p :=
    (extChartAt I p).left_inv hpsource_ext
  simpa only [frameMatrix, Function.comp_def] using
    (hinner.comp_of_eq hchart hsymm).contDiffAt

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma inner_self_eq_sum_sq_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    {B : Fin (Module.finrank ℝ E) → TangentSpace I x}
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (u : TangentSpace I x) :
    g.inner x u u = ∑ i, (g.inner x (B i) u) ^ 2 := by
  rw [DifferentialGeometry.Geometry.Curvature.g_inner_eq_orthonormal_parseval_sum
    (I := I) g x u u B hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.symm x u (B i), pow_two]

private noncomputable def matrixToEuclideanCLM
    (A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Matrix.toLpLin 2 2 A).toContinuousLinearMap

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma matrixToEuclideanCLM_apply
    (A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    matrixToEuclideanCLM (E := E) A v =
      WithLp.toLp 2 (fun i => ∑ j, A i j * v.ofLp j) := by
  change (Matrix.toLpLin 2 2 A) v = _
  rw [Matrix.toLpLin_apply]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma matrixToEuclideanCLM_det
    (A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) :
    (matrixToEuclideanCLM (E := E) A).det = A.det := by
  rw [ContinuousLinearMap.det]
  change LinearMap.det (Matrix.toLpLin 2 2 A) = A.det
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma det_smul_matrixToEuclideanCLM
    (c : ℝ) (A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) :
    (c • matrixToEuclideanCLM (E := E) A).det =
      c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) * A.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show LinearMap.det ((matrixToEuclideanCLM (E := E) A).toLinearMap) = A.det by
    simpa only [ContinuousLinearMap.det] using matrixToEuclideanCLM_det (E := E) A]

private noncomputable def normalCoordinatesAux
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  WithLp.toLp 2 fun i =>
    ∑ j, gradChartCoeffOnE (I := I) g p f j
        ((toEuclidean (E := E)).symm w) *
      frameMatrix (I := I) g p ((toEuclidean (E := E)).symm w) i j

omit [NeZero (Module.finrank ℝ E)] in
private lemma gradientCoeff_at_critical
    (hcrit : IsCriticalPointAt I f p) (j : Fin (Module.finrank ℝ E)) :
    gradChartCoeffOnE (I := I) g p f j (extChartAt I p p) = 0 := by
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hytarget : extChartAt I p p ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hyint : extChartAt I p p ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hytarget
  have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hrepr := chartBasisFamily_repr_gradFun (I := I) g p
    (f.contMDiff.mdifferentiable (by simp) p) hbase hyint j
  have hcoeff : gradChartCoeff (I := I) g p f j p = 0 := by
    rw [show gradFun (I := I) g f p = 0 from
      gradFun_eq_zero_of_mfderiv_eq_zero (I := I) g f hcrit] at hrepr
    simpa using hrepr.symm
  have hleft : (extChartAt I p).symm (extChartAt I p p) = p :=
    (extChartAt I p).left_inv hpsource_ext
  simpa only [gradChartCoeffOnE, gradChartCoeff, chartInvGramOnE, hleft] using hcoeff

omit [I.Boundaryless] in
private lemma frameMatrix_det_ne_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    (frameMatrix (I := I) g p (extChartAt I p p)).det ≠ 0 := by
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  let B : Fin (Module.finrank ℝ E) → TangentSpace I p :=
    fun i => chartFrameNorm (I := I) g p i p
  have hB : ∀ i j, g.inner p (B i) (B j) = if i = j then (1 : ℝ) else 0 :=
    chartFrameNorm_orthonormal (I := I) g p hbase
  let e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p) :=
    chartBasisFamily (I := I) p hbase
  have he : ∀ i, e i = chartBasisVecFiber (I := I) p i p :=
    chartBasisFamily_apply (I := I) p hbase
  by_contra hdet
  obtain ⟨v, hvne, hvzero⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := frameMatrix (I := I) g p (extChartAt I p p))).mpr hdet
  let w : TangentSpace I p := ∑ j, v j • e j
  have hwne : w ≠ 0 := by
    intro hw
    have hv0 : v = 0 := by
      funext j
      exact (Fintype.linearIndependent_iff.mp e.linearIndependent) v (by
        simpa only [w, he] using hw) j
    exact hvne hv0
  have hinner0 : ∀ i, g.inner p (B i) w = 0 := by
    intro i
    have h := congrFun hvzero i
    rw [Matrix.mulVec, dotProduct] at h
    have hleft : (extChartAt I p).symm (extChartAt I p p) = p :=
      (extChartAt I p).left_inv hpsource_ext
    rw [show w = ∑ j, v j • e j from rfl, map_sum]
    simp only [map_smul, smul_eq_mul]
    calc
      ∑ j, v j * g.inner p (B i) (e j) =
          ∑ j, g.inner ((extChartAt I p).symm (extChartAt I p p))
            (chartFrameNorm (I := I) g p i ((extChartAt I p).symm (extChartAt I p p)))
            (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm (extChartAt I p p))) *
            v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [B]
        rw [he j, hleft]
        ring
      _ = 0 := h
  have hzero : g.inner p w w = 0 := by
    rw [inner_self_eq_sum_sq_of_orthonormal (I := I) g p hB w]
    simp [hinner0]
  exact (ne_of_gt (g.pos p w hwne)) hzero

omit [NeZero (Module.finrank ℝ E)] in
private lemma gradientCoeff_hasFDerivAt
    (hcrit : IsCriticalPointAt I f p) {c : ℝ}
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w)
    (j : Fin (Module.finrank ℝ E)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        gradChartCoeffOnE (I := I) g p f j
          ((toEuclidean (E := E)).symm w))
      (c • (PiLp.proj (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) => ℝ) (𝕜 := ℝ) j))
      (toEuclidean (E := E) (extChartAt I p p)) := by
  let coord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E)
  let y₀ : E := extChartAt I p p
  let w₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := coord y₀
  let proj : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ :=
    (PiLp.proj (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) => ℝ) (𝕜 := ℝ) j)
  have hg : HasFDerivAt (gradientCoordinates (I := I) g f p)
      (c • (coord : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (coord.symm w₀) := by
    simpa only [w₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using
      gradientCoordinates_hasFDerivAt (I := I) g f p hcrit hhess
  have hcoord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      coord.symm w) (coord.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) w₀ :=
    coord.symm.hasFDerivAt
  have hcomp := hg.comp w₀ hcoord
  have hproj := proj.hasFDerivAt.comp w₀ hcomp
  have hderiv : proj.comp
      ((c • (coord : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).comp
        (coord.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)) =
      c • proj := by
    ext v
    simp [proj]
  convert hproj using 1
  · ext w
    simp [Function.comp_def, gradientCoordinates, proj, coord]
  · rw [hderiv]

private lemma frameMatrix_coord_contDiffAt
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        frameMatrix (I := I) g p
          ((toEuclidean (E := E)).symm w) i j)
      (toEuclidean (E := E) (extChartAt I p p)) := by
  let coord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E)
  let y₀ : E := extChartAt I p p
  let w₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := coord y₀
  have h1 : ContDiffAt ℝ ∞ (fun z : E => frameMatrix (I := I) g p z i j) y₀ :=
    frameMatrix_contDiffAt (I := I) g p i j
  have h1' : ContDiffAt ℝ ∞ (fun z : E => frameMatrix (I := I) g p z i j)
      (coord.symm w₀) := by
    simpa only [w₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using h1
  simpa only [w₀, y₀, ContinuousLinearEquiv.symm_apply_apply, coord,
    Function.comp_def] using h1'.comp w₀ (coord.symm.contDiff.contDiffAt)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma normalCoordinatesAux_eq_inner
    {x : M} (hxsource : x ∈ (extChartAt I p).source)
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hxint : extChartAt I p x ∈ interior (extChartAt I p).target) :
    normalCoordinatesAux (I := I) g f p
        (toEuclidean (E := E) (extChartAt I p x)) =
      WithLp.toLp 2 (fun i =>
        g.inner x (gradFun (I := I) g f x)
          (chartFrameNorm (I := I) g p i x)) := by
  ext i
  simp only [normalCoordinatesAux, WithLp.ofLp_toLp,
    ContinuousLinearEquiv.symm_apply_apply]
  have hgrad := gradChartLocal_eq_gradFun (I := I) g p
    (f.contMDiff.mdifferentiable (by simp) x) hxbase hxint
  conv_rhs => rw [← hgrad, gradChartLocal, map_sum]
  simp only [map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  change (∑ j, gradChartCoeffOnE (I := I) g p f j (extChartAt I p x) *
      frameMatrix (I := I) g p (extChartAt I p x) i j) =
    ∑ j, gradChartCoeff (I := I) g p f j x *
      ((g.inner x) (chartBasisVecFiber (I := I) p j x))
        (chartFrameNorm (I := I) g p i x)
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [frameMatrix]
  rw [show gradChartCoeffOnE (I := I) g p f j (extChartAt I p x) =
      gradChartCoeff (I := I) g p f j x from by
    simp only [gradChartCoeffOnE, gradChartCoeff, chartInvGramOnE]
    rw [(extChartAt I p).left_inv hxsource]]
  rw [g.symm x (chartBasisVecFiber (I := I) p j x)
    (chartFrameNorm (I := I) g p i x)]
  rw [(extChartAt I p).left_inv hxsource]

private lemma normalCoordinatesAux_hasFDerivAt
    (hcrit : IsCriticalPointAt I f p) {c : ℝ}
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    HasFDerivAt (normalCoordinatesAux (I := I) g f p)
      (c • matrixToEuclideanCLM (E := E)
        (frameMatrix (I := I) g p (extChartAt I p p)))
      (toEuclidean (E := E) (extChartAt I p p)) := by
  let coord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E)
  let y₀ : E := extChartAt I p p
  let w₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := coord y₀
  let M₀ : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    frameMatrix (I := I) g p y₀
  have hcoeff (j : Fin (Module.finrank ℝ E)) : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        gradChartCoeffOnE (I := I) g p f j (coord.symm w))
      (c • (PiLp.proj (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) => ℝ) (𝕜 := ℝ) j)) w₀ := by
    simpa only [w₀, y₀, coord] using gradientCoeff_hasFDerivAt
      (I := I) g f p hcrit hhess j
  have hMdiff (i j : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        frameMatrix (I := I) g p (coord.symm w) i j) w₀ := by
    exact (frameMatrix_coord_contDiffAt (I := I) g p i j).differentiableAt (by simp)
  have hprod (i j : Fin (Module.finrank ℝ E)) : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        gradChartCoeffOnE (I := I) g p f j (coord.symm w) *
          frameMatrix (I := I) g p (coord.symm w) i j)
      (M₀ i j • (c • (PiLp.proj (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) => ℝ) (𝕜 := ℝ) j))) w₀ := by
    have hp := (hcoeff j).mul (hMdiff i j).hasFDerivAt
    have hz : gradChartCoeffOnE (I := I) g p f j (coord.symm w₀) = 0 := by
      simpa only [w₀, y₀, coord, ContinuousLinearEquiv.symm_apply_apply] using
        gradientCoeff_at_critical (I := I) g f p hcrit j
    convert hp using 1
    rw [hz]
    simp [M₀, w₀, y₀, ContinuousLinearEquiv.symm_apply_apply, coord]
  have hsum (i : Fin (Module.finrank ℝ E)) : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ j, gradChartCoeffOnE (I := I) g p f j (coord.symm w) *
          frameMatrix (I := I) g p (coord.symm w) i j)
      (∑ j, M₀ i j • (c • (PiLp.proj (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) => ℝ) (𝕜 := ℝ) j))) w₀ :=
    by
      have h := HasFDerivAt.sum (u := Finset.univ) fun j _ => hprod i j
      convert h using 1
      ext w
      simp
  have hpi : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        fun i => ∑ j, gradChartCoeffOnE (I := I) g p f j (coord.symm w) *
          frameMatrix (I := I) g p (coord.symm w) i j)
      (ContinuousLinearMap.pi fun i =>
        ∑ j, M₀ i j • (c • (PiLp.proj (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) => ℝ) (𝕜 := ℝ) j))) w₀ :=
    hasFDerivAt_pi.2 fun i => hsum i
  have hder : (((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm :
          (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ]
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).comp
      (ContinuousLinearMap.pi fun i =>
        ∑ j, M₀ i j • (c • (PiLp.proj (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) => ℝ) (𝕜 := ℝ) j)))) =
      c • matrixToEuclideanCLM (E := E) M₀ := by
    ext v i
    simp [matrixToEuclideanCLM_apply, PiLp.proj_apply, Finset.mul_sum,
      mul_assoc, mul_comm]
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm.hasFDerivAt.comp w₀ hpi
  rw [hder] at hcomp
  convert hcomp using 1
  ext w
  simp only [normalCoordinatesAux, Function.comp_def, PiLp.coe_symm_continuousLinearEquiv,
    WithLp.ofLp_toLp, coord]

private lemma normalCoordinatesAux_contDiffAt
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M) :
    ContDiffAt ℝ ∞ (normalCoordinatesAux (I := I) g f p)
      (toEuclidean (E := E) (extChartAt I p p)) := by
  let coord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E)
  let y₀ : E := extChartAt I p p
  let w₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := coord y₀
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hy₀target : y₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hy₀int : y₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hy₀target
  have hcoeffSmooth : ∀ j : Fin (Module.finrank ℝ E), ContDiffAt ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        gradChartCoeffOnE (I := I) g p f j (coord.symm w)) w₀ := by
    intro j
    have h1 : ContDiffAt ℝ ∞ (fun z : E => gradChartCoeffOnE (I := I) g p f j z) y₀ :=
      (gradChartCoeffOnE_contDiffOn_interior (I := I) g p f.contMDiff j).contDiffAt
        (isOpen_interior.mem_nhds hy₀int)
    have h1' : ContDiffAt ℝ ∞ (fun z : E => gradChartCoeffOnE (I := I) g p f j z)
        (coord.symm w₀) := by
      simpa only [w₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using h1
    exact h1'.comp w₀ (coord.symm.contDiff.contDiffAt)
  have hframeSmooth : ∀ i j : Fin (Module.finrank ℝ E), ContDiffAt ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        frameMatrix (I := I) g p (coord.symm w) i j) w₀ := by
    intro i j
    have h1 : ContDiffAt ℝ ∞ (fun z : E => frameMatrix (I := I) g p z i j) y₀ :=
      frameMatrix_contDiffAt (I := I) g p i j
    have h1' : ContDiffAt ℝ ∞ (fun z : E => frameMatrix (I := I) g p z i j)
        (coord.symm w₀) := by
      simpa only [w₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using h1
    exact h1'.comp w₀ (coord.symm.contDiff.contDiffAt)
  apply contDiffAt_piLp'
  intro i
  have hsum : ContDiffAt ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ j, gradChartCoeffOnE (I := I) g p f j (coord.symm w) *
          frameMatrix (I := I) g p (coord.symm w) i j) w₀ :=
    ContDiffAt.sum (s := Finset.univ) fun j _ =>
      (hcoeffSmooth j).mul (hframeSmooth i j)
  simpa only [normalCoordinatesAux, WithLp.ofLp_toLp] using hsum

theorem exists_openPartialHomeomorph_norm_sq_eq_normGradSq
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : ℝ} (hc : c ≠ 0)
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    ∃ e : OpenPartialHomeomorph M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      p ∈ e.source ∧ e p = 0 ∧
      ∀ x ∈ e.source, ‖e x‖ ^ 2 = normGradSqFun (I := I) g f x := by
  let coord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E)
  let y₀ : E := extChartAt I p p
  let w₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := coord y₀
  let M₀ : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    frameMatrix (I := I) g p y₀
  let Dclm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    c • matrixToEuclideanCLM (E := E) M₀
  have hdet : Dclm.det ≠ 0 := by
    rw [show Dclm.det = c ^ Module.finrank ℝ
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) * M₀.det from by
      simpa only [Dclm, matrixToEuclideanCLM_det (E := E) M₀] using
        det_smul_matrixToEuclideanCLM (E := E) c M₀]
    exact mul_ne_zero (pow_ne_zero _ hc) (by
      simpa only [M₀, y₀] using frameMatrix_det_ne_zero (I := I) g p)
  let D : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    Dclm.toContinuousLinearEquivOfDetNeZero hdet
  have hcont : ContDiffAt ℝ ∞ (normalCoordinatesAux (I := I) g f p) w₀ := by
    simpa only [w₀, y₀, coord] using normalCoordinatesAux_contDiffAt (I := I) g f p
  have hder : HasFDerivAt (normalCoordinatesAux (I := I) g f p)
      (D : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) w₀ := by
    simpa only [w₀, y₀, coord, Dclm, D,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      normalCoordinatesAux_hasFDerivAt (I := I) g f p hcrit hhess
  let eE : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    hcont.toOpenPartialHomeomorph (normalCoordinatesAux (I := I) g f p) hder (by simp)
  have hw₀source : w₀ ∈ eE.source :=
    hcont.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hw₀zero : normalCoordinatesAux (I := I) g f p w₀ = 0 := by
    ext i
    simp only [normalCoordinatesAux, WithLp.ofLp_toLp, w₀, y₀, coord,
      ContinuousLinearEquiv.symm_apply_apply]
    simp only [gradientCoeff_at_critical (I := I) g f p hcrit, zero_mul,
      Finset.sum_const_zero]
    rfl
  have heEzero : eE w₀ = 0 := by
    change normalCoordinatesAux (I := I) g f p w₀ = 0
    exact hw₀zero
  let χ : OpenPartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I p
      open_source := isOpen_extChartAt_source p
      open_target := isOpen_extChartAt_target p
      continuousOn_toFun := continuousOn_extChartAt p
      continuousOn_invFun := continuousOn_extChartAt_symm p }
  let η : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    coord.toHomeomorph.toOpenPartialHomeomorph
  let e₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    χ.trans (η.trans eE)
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hp_e₀ : p ∈ e₀.source := by
    rw [show e₀.source = χ.source ∩ χ ⁻¹' (η.trans eE).source from
      OpenPartialHomeomorph.trans_source ..]
    refine ⟨hpsource_ext, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · simp [η]
    · change coord (extChartAt I p p) ∈ eE.source
      simpa only [w₀] using hw₀source
  refine ⟨e₀, hp_e₀, ?_, ?_⟩
  · have hηp : η (χ p) = w₀ := by
      simp [η, χ, coord, w₀, y₀]
    calc
      e₀ p = eE (η (χ p)) := rfl
      _ = eE w₀ := by rw [hηp]
      _ = 0 := heEzero
  · intro x hx
    have hxe₀ : x ∈ e₀.source := hx
    have hxχ : x ∈ χ.source := by
      rw [show e₀.source = χ.source ∩ χ ⁻¹' (η.trans eE).source from
        OpenPartialHomeomorph.trans_source ..] at hxe₀
      exact hxe₀.1
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      rwa [extChartAt_source_eq_chartAt_source] at hxχ
    have hxint : extChartAt I p x ∈ interior (extChartAt I p).target := by
      have htarget : extChartAt I p x ∈ (extChartAt I p).target :=
        (extChartAt I p).map_source hxχ
      exact extChartAt_target_subset_interior_of_boundaryless (I := I) p htarget
    have hxB : ∀ i j, g.inner x (chartFrameNorm (I := I) g p i x)
        (chartFrameNorm (I := I) g p j x) = if i = j then (1 : ℝ) else 0 :=
      chartFrameNorm_orthonormal (I := I) g p hxbase
    have heqx := normalCoordinatesAux_eq_inner (I := I) (g := g) (f := f) (p := p)
      hxχ hxbase hxint
    have hex : e₀ x = WithLp.toLp 2 (fun i =>
        g.inner x (gradFun (I := I) g f x)
          (chartFrameNorm (I := I) g p i x)) := by
      have htrans : e₀ x = normalCoordinatesAux (I := I) g f p
          (coord (extChartAt I p x)) := by
        simp only [e₀, OpenPartialHomeomorph.trans_apply, η, χ]
        rfl
      rw [htrans]
      simpa only [coord] using heqx
    rw [hex, EuclideanSpace.real_norm_sq_eq, normGradSqFun_def]
    rw [inner_self_eq_sum_sq_of_orthonormal (I := I) g x hxB
      (gradFun (I := I) g f x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [g.symm x (chartFrameNorm (I := I) g p i x) (gradFun (I := I) g f x)]

end DifferentialGeometry.Topology.Morse

end
