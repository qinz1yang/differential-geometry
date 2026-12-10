module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.HaarBasis
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Density
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
public import DifferentialGeometry.Geometry.Exponential.Variation.Radial
public import DifferentialGeometry.Geometry.Metric.OrthogonalComplement
public import DifferentialGeometry.Analysis.InnerProductSpace.GramDeterminant
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.VolumePushforward

@[expose] public section

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Exponential

open DifferentialGeometry.Geometry.Exponential.Smoothness DifferentialGeometry.Geometry.Exponential.NormalCoordinates DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Fiber

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

theorem paramDensity_expMap_eq_curveDensity
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    (hv : (show TangentSpace I p from v) ∈ expDomain (I := I) g p) :
    paramDensity (I := I) g
        (fun b : E => expMap (I := I) g p (show TangentSpace I p from b)) v =
      curveDensity (I := I) g (radialCurve (I := I) g p v)
        (fun i => Variation.radialJacobiField (I := I) g p v (chartModelBasis E i)) 1 := by
  unfold paramDensity curveDensity
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  simp only [paramGramMatrix_apply, curveGram, Matrix.of_apply]
  rw [Variation.radialJacobiField_one (I := I) g p v _ hv,
    Variation.radialJacobiField_one (I := I) g p v _ hv]
  exact congrArg (fun y : M => g.inner y
    (show TangentSpace I y from
      (mfderiv 𝓘(ℝ, E) I
        (fun b : E => expMap (I := I) g p (show TangentSpace I p from b)) v
        (chartModelBasis E i) : E))
    (show TangentSpace I y from
      (mfderiv 𝓘(ℝ, E) I
        (fun b : E => expMap (I := I) g p (show TangentSpace I p from b)) v
        (chartModelBasis E j) : E))) (radialCurve_one (I := I) g p v).symm

theorem curveDensity_radialJacobiField_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    (hv : (show TangentSpace I p from v) ∈ expDomain (I := I) g p)
    (B B' : Module.Basis ι ℝ E) :
    curveDensity (I := I) g (radialCurve (I := I) g p v)
        (fun i => Variation.radialJacobiField (I := I) g p v (B' i)) 1 =
      |B.det B'| *
        curveDensity (I := I) g (radialCurve (I := I) g p v)
          (fun i => Variation.radialJacobiField (I := I) g p v (B i)) 1 := by
  classical
  let F : E → M := fun w =>
    expMap (I := I) g p (show TangentSpace I p from w)
  let L : E →L[ℝ] TangentSpace I (radialCurve (I := I) g p v 1) :=
    mfderiv 𝓘(ℝ, E) I F v
  let C : Matrix ι ι ℝ := B.toMatrix B'
  have hcoord (i : ι) : B' i = ∑ k, C k i • B k := by
    simpa only [C, Module.Basis.toMatrix_apply] using (B.sum_repr (B' i)).symm
  have hcol (w : E) : Variation.radialJacobiField (I := I) g p v w 1 = L w := by
    exact Variation.radialJacobiField_one (I := I) g p v w hv
  have hjac : ∀ i, Variation.radialJacobiField (I := I) g p v (B' i) 1 =
      ∑ k, C k i • Variation.radialJacobiField (I := I) g p v (B k) 1 := by
    intro i
    rw [hcol, hcoord i, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcol]
    exact L.map_smul (C k i) (B k)
  simpa only [C, Module.Basis.det_apply] using
    Comparison.Variation.Jacobi.curveDensity_recomb (I := I) g (radialCurve (I := I) g p v)
      (fun i => Variation.radialJacobiField (I := I) g p v (B i))
      (fun i => Variation.radialJacobiField (I := I) g p v (B' i)) 1 C hjac

private theorem inner_radialJacobiField_self
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {t : ℝ}
    (ht : (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p) :
    g.inner (radialCurve (I := I) g p x t)
      (Variation.radialJacobiField (I := I) g p x x t)
      (Variation.radialJacobiField (I := I) g p x w t) = t ^ 2 * g.inner p x w := by
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner (radialCurve (I := I) g p x t)
  have hJ := Variation.radialJacobiField_self (I := I) g p x ht
  have hpair : G
      (Connection.ParallelTransport.curveVelocity (I := I) (radialCurve (I := I) g p x) t)
      (Variation.radialJacobiField (I := I) g p x w t) = t * g.inner p x w :=
    Variation.inner_curveVelocity_radialJacobiField (I := I) g p x w ht
  let v : E := Connection.ParallelTransport.curveVelocity (I := I) (radialCurve (I := I) g p x) t
  let z : E := Variation.radialJacobiField (I := I) g p x w t
  have hJ' : (Variation.radialJacobiField (I := I) g p x x t : E) = t • v := hJ
  change G (Variation.radialJacobiField (I := I) g p x x t) z = _
  rw [hJ', G.map_smul, _root_.smul_apply, smul_eq_mul]
  rw [show G v z = t * g.inner p x w from hpair]
  ring

omit [I.Boundaryless] [T2Space (TangentBundle I M)] in
private theorem curveGram_eq_gram
    {ι : Type*}
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    letI : InnerProductSpace.Core ℝ (TangentSpace I (γ t)) :=
      (tangentMetricData (I := I) g (γ t)).metric.toCore
    letI : NormedAddCommGroup (TangentSpace I (γ t)) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I (γ t)) _ _ _
        (tangentMetricData (I := I) g (γ t)).metric.toCore
    letI : InnerProductSpace ℝ (TangentSpace I (γ t)) :=
      @InnerProductSpace.ofCore ℝ (TangentSpace I (γ t)) _ _ _
        (tangentMetricData (I := I) g (γ t)).metric.toCore.toCore
    curveGram (I := I) g γ V t = Matrix.gram ℝ (fun i => V i t) := by
  let D := (tangentMetricData (I := I) g (γ t)).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I (γ t)) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I (γ t)) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I (γ t)) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I (γ t)) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I (γ t)) _ _ _ D.toCore.toCore
  ext i j
  change (g.inner (γ t)) (V i t) (V j t) = inner ℝ (V i t) (V j t)
  rw [← MetricData.TangentMetricData.realizes_inner (tangentMetricData (I := I) g (γ t))]
  exact (DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (V i t) (V j t)).symm

theorem curveGram_det_radialJacobiField_option
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (w : ι → E) {t : ℝ}
    (ht : (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p)
    (hperp : ∀ i, g.inner p x (w i) = 0) :
    (curveGram (I := I) g (radialCurve (I := I) g p x)
      (fun o => Variation.radialJacobiField (I := I) g p x (Option.elim o x w)) t).det =
      t ^ 2 * g.inner p x x *
        (curveGram (I := I) g (radialCurve (I := I) g p x)
          (fun i => Variation.radialJacobiField (I := I) g p x (w i)) t).det := by
  classical
  let Vfun : Option ι → ∀ s, TangentSpace I (radialCurve (I := I) g p x s) :=
    fun o => Variation.radialJacobiField (I := I) g p x (Option.elim o x w)
  let Wfun : ι → ∀ s, TangentSpace I (radialCurve (I := I) g p x s) :=
    fun i => Variation.radialJacobiField (I := I) g p x (w i)
  let v : TangentSpace I (radialCurve (I := I) g p x t) := Vfun none t
  let W : ι → TangentSpace I (radialCurve (I := I) g p x t) := fun i => Wfun i t
  let D := (tangentMetricData (I := I) g (radialCurve (I := I) g p x t)).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I (radialCurve (I := I) g p x t)) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I (radialCurve (I := I) g p x t)) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ
      (TangentSpace I (radialCurve (I := I) g p x t)) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I (radialCurve (I := I) g p x t)) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I (radialCurve (I := I) g p x t)) _ _ _
      D.toCore.toCore
  have hVt : (fun o : Option ι => Vfun o t) =
      (fun o : Option ι => Option.elim o v W) := by
    funext o
    cases o <;> rfl
  have hgramV :
      curveGram (I := I) g (radialCurve (I := I) g p x) Vfun t =
        Matrix.gram ℝ (fun o : Option ι => Option.elim o v W) := by
    rw [← hVt]
    exact curveGram_eq_gram (I := I) g (radialCurve (I := I) g p x) Vfun t
  have hgramW :
      curveGram (I := I) g (radialCurve (I := I) g p x) Wfun t =
        Matrix.gram ℝ W := by
    change curveGram (I := I) g (radialCurve (I := I) g p x) Wfun t =
      Matrix.gram ℝ (fun i => Wfun i t)
    exact curveGram_eq_gram (I := I) g (radialCurve (I := I) g p x) Wfun t
  have horth : ∀ i, inner ℝ v (W i) = 0 := by
    intro i
    have h := inner_radialJacobiField_self (I := I) g p x (w i) ht
    have hinner : inner ℝ v (W i) = D.inner v (W i) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D v (W i)
    rw [hinner]
    have hD : D.inner v (W i) =
        g.inner (radialCurve (I := I) g p x t) v (W i) :=
      MetricData.TangentMetricData.realizes_inner (tangentMetricData (I := I) g (radialCurve (I := I) g p x t))
        v (W i)
    rw [hD]
    simpa [v, W, Vfun, Wfun, hperp i] using h
  have hnorm : ‖v‖ ^ 2 = t ^ 2 * g.inner p x x := by
    rw [← real_inner_self_eq_norm_sq v]
    have hinner : inner ℝ v v = D.inner v v :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D v v
    rw [hinner]
    have hD : D.inner v v =
        g.inner (radialCurve (I := I) g p x t) v v :=
      MetricData.TangentMetricData.realizes_inner (tangentMetricData (I := I) g (radialCurve (I := I) g p x t)) v v
    rw [hD]
    simpa [v, Vfun] using inner_radialJacobiField_self (I := I) g p x x ht
  have hmain := Matrix.det_gram_option_of_orthogonal (v := v) (w := W) horth
  change (curveGram (I := I) g (radialCurve (I := I) g p x) Vfun t).det =
    t ^ 2 * g.inner p x x *
      (curveGram (I := I) g (radialCurve (I := I) g p x) Wfun t).det
  rw [hgramV, hgramW, hmain, hnorm]

theorem curveDensity_radialJacobiField_option
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (w : ι → E) {t : ℝ}
    (ht : (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p)
    (hperp : ∀ i, g.inner p x (w i) = 0) :
    curveDensity (I := I) g (radialCurve (I := I) g p x)
      (fun o => Variation.radialJacobiField (I := I) g p x (Option.elim o x w)) t =
      |t| * Real.sqrt (g.inner p x x) *
        curveDensity (I := I) g (radialCurve (I := I) g p x)
          (fun i => Variation.radialJacobiField (I := I) g p x (w i)) t := by
  unfold curveDensity
  rw [curveGram_det_radialJacobiField_option (I := I) g p x w ht hperp,
    Real.sqrt_mul (mul_nonneg (sq_nonneg t) (metric_inner_self_nonneg (I := I) g p x)),
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem curveDensity_radialJacobiField_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (w : ι → E) (t : ℝ)
    (ht : (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p) :
    curveDensity (I := I) g (radialCurve (I := I) g p x)
      (fun i => Variation.radialJacobiField (I := I) g p x (w i)) t =
      |t| ^ Fintype.card ι *
        curveDensity (I := I) g (radialCurve (I := I) g p (t • x))
          (fun i => Variation.radialJacobiField (I := I) g p (t • x) (w i)) 1 := by
  let γ := radialCurve (I := I) g p (t • x)
  let V : ι → ∀ s, TangentSpace I (γ s) :=
    fun i => Variation.radialJacobiField (I := I) g p (t • x) (w i)
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I
    (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (t • x)
  have hcol (i : ι) : (Variation.radialJacobiField (I := I) g p x (w i) t : E) =
      t • (V i 1 : E) := by
    have hJ : (Variation.radialJacobiField (I := I) g p x (w i) t : E) = A (t • w i) :=
      Variation.radialJacobiField_eq_mfderiv_expMap (I := I) g p x (w i) t ht
    have hV : (V i 1 : E) = A (w i) :=
      Variation.radialJacobiField_one (I := I) g p (t • x) (w i) ht
    exact hJ.trans ((A.map_smul t (w i)).trans
      (congrArg (fun v : E => t • v) hV.symm))
  have hbridge :
      curveDensity (I := I) g (radialCurve (I := I) g p x)
        (fun i => Variation.radialJacobiField (I := I) g p x (w i)) t =
      curveDensity (I := I) g γ (fun i => t • V i) 1 := by
    unfold curveDensity curveGram
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply]
    have hbase : γ 1 = radialCurve (I := I) g p x t := by
      simp only [γ, radialCurve, one_smul]
    rw [hbase]
    change g.inner (radialCurve (I := I) g p x t)
      (Variation.radialJacobiField (I := I) g p x (w i) t)
      (Variation.radialJacobiField (I := I) g p x (w j) t) =
      g.inner (radialCurve (I := I) g p x t) (t • (V i 1 : E)) (t • (V j 1 : E))
    rw [hcol, hcol]
  rw [hbridge, Comparison.Variation.Jacobi.curveDensity_smul]

private theorem curveDensity_radialJacobiField_zero_launch
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (v : ι → E) :
    curveDensity (I := I) g (radialCurve (I := I) g p 0)
        (fun i => Variation.radialJacobiField (I := I) g p 0 (v i)) 1 =
      curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from v i) 0 := by
  have hcol (i : ι) : (Variation.radialJacobiField (I := I) g p 0 (v i) 1 : E) = v i := by
    have hJ := Variation.radialJacobiField_one (I := I) g p 0 (v i)
      (zero_mem_expDomain (I := I) g p)
    have hD : (mfderiv 𝓘(ℝ, E) I
        (fun z : E => expMap (I := I) g p (show TangentSpace I p from z))
        (0 : E) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
      AtZero.mfderiv_expMap_at_zero (I := I) g p
    exact hJ.trans (congrArg (fun A : E →L[ℝ] E => A (v i)) hD)
  unfold curveDensity curveGram
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply]
  have hbase : radialCurve (I := I) g p (0 : E) 1 = p := by
    exact (radialCurve_one (I := I) g p 0).trans (expMap_zero (I := I) g p)
  rw [hbase]
  exact congrArg₂ (fun a b : E => g.inner p a b) (hcol i) (hcol j)

theorem paramDensity_expMap_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 =
      curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from chartModelBasis E i) 0 := by
  rw [paramDensity_expMap_eq_curveDensity (I := I) g p 0
    (zero_mem_expDomain (I := I) g p)]
  exact curveDensity_radialJacobiField_zero_launch (I := I) g p (chartModelBasis E)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space (TangentBundle I M)] in
private theorem curveDensity_const_of_orthonormal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (w : ι → E)
    (hON : ∀ i j, g.inner p (w i) (w j) = if i = j then 1 else 0) :
    curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from w i) 0 = 1 := by
  have hG : curveGram (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from w i) 0 = 1 := by
    ext i j
    exact hON i j
  unfold curveDensity
  rw [hG, Matrix.det_one, Real.sqrt_one]

theorem curveDensity_radialJacobiField_eq_mul_of_orthonormal
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (B : Module.Basis κ ℝ E)
    (w : Fin (Module.finrank ℝ E - 1) → E)
    (hON : ∀ i j, g.inner p (w i) (w j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p x (w i) = 0) :
    curveDensity (I := I) g (radialCurve (I := I) g p x)
        (fun i => Variation.radialJacobiField (I := I) g p x (B i)) 1 =
      curveDensity (I := I) g (fun _ : ℝ => p)
          (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 *
        curveDensity (I := I) g (radialCurve (I := I) g p x)
          (fun i => Variation.radialJacobiField (I := I) g p x (w i)) 1 := by
  classical
  by_cases hx0 : x = 0
  · subst x
    rw [curveDensity_radialJacobiField_zero_launch,
      curveDensity_radialJacobiField_zero_launch,
      curveDensity_const_of_orthonormal (I := I) g p w hON, mul_one]
  have hLI : LinearIndependent ℝ w := by
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
    let Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      (ContinuousLinearMap.coeLM ℝ).comp G.toLinearMap
    apply LinearMap.linearIndependent_of_isOrthoᵢ (B := Q)
    · rw [LinearMap.isOrthoᵢ_def]
      intro i j hij
      change g.inner p (w i) (w j) = 0
      rw [hON, ite_eq_right hij]
    · intro i
      change g.inner p (w i) (w i) ≠ 0
      rw [hON, ite_eq_left rfl]
      exact one_ne_zero
  obtain ⟨A, hA0, hAw⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_perp_basis (I := I) g p x w hLI hperp (g.pos p x hx0)
  let e : Option (Fin (Module.finrank ℝ E - 1)) ≃ κ :=
    Fintype.equivOfCardEq
      ((Module.finrank_eq_card_basis A).symm.trans (Module.finrank_eq_card_basis B))
  let C : Module.Basis (Option (Fin (Module.finrank ℝ E - 1))) ℝ E := B.reindex e.symm
  have hC (i) : C i = B (e i) := by
    exact Module.Basis.reindex_apply B e.symm i
  have hA (o) : A o = Option.elim o x w := by
    cases o with
    | none => exact hA0
    | some i => exact hAw i
  have hJreindex :
      curveDensity (I := I) g (radialCurve (I := I) g p x)
        (fun i => Variation.radialJacobiField (I := I) g p x (C i)) 1 =
      curveDensity (I := I) g (radialCurve (I := I) g p x)
        (fun i => Variation.radialJacobiField (I := I) g p x (B i)) 1 := by
    simpa only [hC] using!
      Comparison.Variation.Jacobi.curveDensity_reindex (I := I) g (radialCurve (I := I) g p x)
        (fun i => Variation.radialJacobiField (I := I) g p x (B i)) 1 e
  have h0reindex :
      curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from C i) 0 =
      curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 := by
    simpa only [hC] using!
      Comparison.Variation.Jacobi.curveDensity_reindex (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 e
  have hJchange := curveDensity_radialJacobiField_basis (I := I) g p x hx C A
  rw [hJreindex] at hJchange
  have h0change := curveDensity_radialJacobiField_basis (I := I) g p 0
    (zero_mem_expDomain (I := I) g p) C A
  rw [curveDensity_radialJacobiField_zero_launch,
    curveDensity_radialJacobiField_zero_launch, h0reindex] at h0change
  have hJsplit :
      curveDensity (I := I) g (radialCurve (I := I) g p x)
          (fun i => Variation.radialJacobiField (I := I) g p x (A i)) 1 =
        Real.sqrt (g.inner p x x) *
          curveDensity (I := I) g (radialCurve (I := I) g p x)
            (fun i => Variation.radialJacobiField (I := I) g p x (w i)) 1 := by
    simp_rw [hA]
    simpa only [abs_one, one_mul] using!
      curveDensity_radialJacobiField_option (I := I) g p x w
        (t := 1) (by simpa only [one_smul] using! hx) hperp
  have h0split :
      curveDensity (I := I) g (fun _ : ℝ => p)
          (fun i (_ : ℝ) => show TangentSpace I p from A i) 0 =
        Real.sqrt (g.inner p x x) := by
    rw [Comparison.Variation.Jacobi.curveDensity_option (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from A i) 0
      (fun i => by simpa only [hA0, hAw] using! hperp i)]
    simp_rw [hA0, hAw]
    rw [curveDensity_const_of_orthonormal (I := I) g p w hON, mul_one]
  apply mul_left_cancel₀ (abs_ne_zero.mpr (C.isUnit_det A).ne_zero)
  rw [← hJchange, hJsplit, ← mul_assoc, ← h0change, h0split]

theorem paramDensity_expMap_eq_mul_curveDensity_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (w : Fin (Module.finrank ℝ E - 1) → E)
    (hON : ∀ i j, g.inner p (w i) (w j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p x (w i) = 0) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x =
      paramDensity (I := I) g
          (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 *
        curveDensity (I := I) g (radialCurve (I := I) g p x)
          (fun i => Variation.radialJacobiField (I := I) g p x (w i)) 1 := by
  rw [paramDensity_expMap_eq_curveDensity (I := I) g p x hx,
    paramDensity_expMap_zero]
  exact curveDensity_radialJacobiField_eq_mul_of_orthonormal
    (I := I) g p x hx (chartModelBasis E) w hON hperp

theorem paramDensity_expMap_smul_mul_pow_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (w : Fin (Module.finrank ℝ E - 1) → E)
    (hON : ∀ i j, g.inner p (w i) (w j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p x (w i) = 0) (t : ℝ)
    (ht : (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (t • x) *
        |t| ^ (Module.finrank ℝ E - 1) =
      paramDensity (I := I) g
          (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 *
        curveDensity (I := I) g (radialCurve (I := I) g p x)
          (fun i => Variation.radialJacobiField (I := I) g p x (w i)) t := by
  have hperpt (i) : g.inner p (t • x) (w i) = 0 := by
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
    change G (t • x) (w i) = 0
    rw [G.map_smul, _root_.smul_apply, smul_eq_mul,
      show G x (w i) = 0 from hperp i, mul_zero]
  rw [paramDensity_expMap_eq_mul_curveDensity_of_orthonormal
    (I := I) g p (t • x) ht w hON hperpt,
    curveDensity_radialJacobiField_smul (I := I) g p x w t ht,
    Fintype.card_fin]
  ring

theorem continuousOn_curveDensity_radialJacobiField_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (b : Module.Basis ι ℝ E) :
    ContinuousOn (fun v : E =>
      curveDensity (I := I) g (radialCurve (I := I) g p v)
        (fun i => Variation.radialJacobiField (I := I) g p v (b i)) 1) (expDomain (I := I) g p) := by
  let e : Fin (Module.finrank ℝ E) ≃ ι :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (Module.finrank_eq_card_basis b))
  let B := b.reindex e.symm
  let F : E → M := fun v => expMap (I := I) g p (show TangentSpace I p from v)
  have hparam : ContinuousOn (paramDensity (I := I) g F) (expDomain (I := I) g p) :=
    continuousOn_paramDensity (I := I) g (isOpen_expDomain (I := I) g p)
      ((contMDiffOn_expMap (I := I) g p).of_le (by norm_num))
  have heq (v : E) (hv : v ∈ expDomain (I := I) g p) :
      curveDensity (I := I) g (radialCurve (I := I) g p v)
        (fun i => Variation.radialJacobiField (I := I) g p v (B i)) 1 =
      |(chartModelBasis E).det B| * paramDensity (I := I) g F v := by
    rw [curveDensity_radialJacobiField_basis (I := I) g p v hv (chartModelBasis E) B,
      paramDensity_expMap_eq_curveDensity (I := I) g p v hv]
  have hcont : ContinuousOn (fun v : E =>
      curveDensity (I := I) g (radialCurve (I := I) g p v)
        (fun i => Variation.radialJacobiField (I := I) g p v (B i)) 1) (expDomain (I := I) g p) :=
    (continuousOn_const.mul hparam).congr heq
  exact hcont.congr (fun v _ => by
    simpa only [B, Module.Basis.reindex_apply, Equiv.symm_symm] using
      (Comparison.Variation.Jacobi.curveDensity_reindex (I := I) g (radialCurve (I := I) g p v)
        (fun i => Variation.radialJacobiField (I := I) g p v (b i)) 1 e).symm)

theorem lintegral_paramDensity_expMap_eq_lintegral_curveDensity_addHaar
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis ι ℝ E) {K : Set E}
    (hK : MeasurableSet K) (hKdom : K ⊆ expDomain (I := I) g p) :
    (∫⁻ v in K, ENNReal.ofReal (paramDensity (I := I) g
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) v)
      ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E))) =
    ∫⁻ v in K, ENNReal.ofReal (curveDensity (I := I) g (radialCurve (I := I) g p v)
      (fun i => Variation.radialJacobiField (I := I) g p v (b i)) 1) ∂b.addHaar := by
  borelize E
  let e : Fin (Module.finrank ℝ E) ≃ ι :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (Module.finrank_eq_card_basis b))
  let b₀ := (chartModelBasis E).reindex e
  let F : E → M := fun v => expMap (I := I) g p (show TangentSpace I p from v)
  let Dn : E → ℝ := fun v => curveDensity (I := I) g (radialCurve (I := I) g p v)
    (fun i => Variation.radialJacobiField (I := I) g p v (b i)) 1
  have hD (v : E) (hv : v ∈ K) :
      ENNReal.ofReal |b₀.det b| * ENNReal.ofReal (paramDensity (I := I) g F v) =
        ENNReal.ofReal (Dn v) := by
    have hdensity : paramDensity (I := I) g F v =
        curveDensity (I := I) g (radialCurve (I := I) g p v)
          (fun i => Variation.radialJacobiField (I := I) g p v (b₀ i)) 1 := by
      refine (paramDensity_expMap_eq_curveDensity (I := I) g p v (hKdom hv)).trans ?_
      simpa only [b₀, Module.Basis.reindex_apply] using
        (Comparison.Variation.Jacobi.curveDensity_reindex (I := I) g (radialCurve (I := I) g p v)
          (fun i => Variation.radialJacobiField (I := I) g p v (chartModelBasis E i)) 1 e.symm).symm
    rw [← ENNReal.ofReal_mul (abs_nonneg (b₀.det b))]
    congr 1
    rw [hdensity]
    exact (curveDensity_radialJacobiField_basis (I := I) g p v (hKdom hv) b₀ b).symm
  calc
    _ = ∫⁻ v in K, ENNReal.ofReal (paramDensity (I := I) g F v) ∂b₀.addHaar := by
      simp only [b₀, Module.Basis.addHaar_reindex]
      rfl
    _ = ∫⁻ v in K, ENNReal.ofReal |b₀.det b| *
        ENNReal.ofReal (paramDensity (I := I) g F v) ∂b.addHaar := by
      rw [← Module.Basis.det_smul_addHaar b₀ b, setLIntegral_smul_measure]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = _ := setLIntegral_congr_fun hK hD

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

attribute [local instance] Analysis.Integration.Measure.Riemannian.borelMeasurableSpace
local instance instBorelSpace_differentialGeometry : BorelSpace E := ⟨rfl⟩

theorem lintegral_paramDensity_expMap_eq_lintegral_curveDensity
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : MeasurableSet K)
    (hKdom : K ⊆ expDomain (I := I) g p) :
    (∫⁻ v in K,
        ENNReal.ofReal
          (paramDensity (I := I) g
            (fun b : E => expMap (I := I) g p
              (show TangentSpace I p from b)) v)
        ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E))) =
      ∫⁻ w in (normalFrame (I := I) (E := E) g p) ⁻¹' K,
        ENNReal.ofReal
          (curveDensity (I := I) g
            (radialCurve (I := I) g p
              (normalFrame (I := I) (E := E) g p w))
            (fun i => Variation.radialJacobiField (I := I) g p
              (normalFrame (I := I) (E := E) g p w)
              (normalBasis (I := I) g p i)) 1)
        ∂(volume : Measure E) := by
  classical
  let b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := normalBasis (I := I) g p
  let L : E ≃L[ℝ] E := normalFrame (I := I) (E := E) g p
  let Dn : E → ℝ := fun v =>
    curveDensity (I := I) g (radialCurve (I := I) g p v)
      (fun i => Variation.radialJacobiField (I := I) g p v (b' i)) 1
  have hbmap :
      (stdOrthonormalBasis ℝ E).toBasis.map L.toLinearEquiv = b' := by
    ext i
    change normalFrame (I := I) (E := E) g p
        ((stdOrthonormalBasis ℝ E) i) = normalBasis (I := I) g p i
    exact normalFrame_basis (I := I) g p i
  have hmap : Measure.map L (volume : Measure E) = b'.addHaar := by
    calc
      _ = Measure.map L (stdOrthonormalBasis ℝ E).toBasis.addHaar := by
            rw [(stdOrthonormalBasis ℝ E).addHaar_eq_volume]
      _ = ((stdOrthonormalBasis ℝ E).toBasis.map
          L.toLinearEquiv).addHaar := Module.Basis.map_addHaar _ _
      _ = b'.addHaar := congrArg Module.Basis.addHaar hbmap
  have hmp : MeasurePreserving L (volume : Measure E) b'.addHaar :=
    ⟨L.continuous.measurable, hmap⟩
  rw [lintegral_paramDensity_expMap_eq_lintegral_curveDensity_addHaar
    (I := I) g p b' hK hKdom]
  exact
    (hmp.setLIntegral_comp_preimage_emb
      L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun v => ENNReal.ofReal (Dn v)) K).symm

end InnerProduct

end DifferentialGeometry.Geometry.Exponential
