module

public import Mathlib.Algebra.Order.Field.Pi
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Shape
public import DifferentialGeometry.Geometry.Comparison.Volume.HyperbolicModel
public import DifferentialGeometry.Geometry.Comparison.Volume.NormalChartMeasure

@[expose] public section

section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati




open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Radial

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_li
    {ι : Type*} {v : ι → E}
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {t : ℝ}
    (hv : LinearIndependent ℝ v) (ht : t ≠ 0)
    (htx_source : t • x ∈ (expMapDiffeo (I := I) g p).source)
    (htx_rad : ‖t • x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    LinearIndependent ℝ fun i ↦
      Variation.radialJacobiField (I := I) g p x (v i) t := by
  let L := mfderiv 𝓘(ℝ, E) I
    (fun b : E ↦ (expMap (I := I) g p
      (show TangentSpace I p from b) : M)) (t • x)
  have hlocal := PartialDiffeomorph.isLocalDiffeomorphAt
    (I := 𝓘(ℝ, E)) (J := I) (n := 1) (expMapDiffeo (I := I) g p) htx_source
  have hLinj : Function.Injective L := by
    dsimp only [L]
    rw [← expDiffeo_mfderiv (I := I) g p htx_source]
    exact (hlocal.mfderivToContinuousLinearEquiv (by norm_num)).injective
  exact Variation.linearIndependent_radialJacobiField (I := I) g p x hv ht
    (GaussLemma.mem_expDomain_of_norm_lt_radius (I := I) g p htx_rad) hLinj

end Radial

section PolarDensity

variable [I.Boundaryless] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def basisGram
    {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (f : κ → V) : Matrix κ κ ℝ :=
  Matrix.of fun i j => β (f i) (f j)

private lemma gram_basis_change
    {U V κ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (L : U →L[ℝ] V)
    (e B : Module.Basis κ ℝ U) :
    basisGram β (fun i => L (B i)) =
      (e.toMatrix B).transpose * basisGram β (fun i => L (e i)) * e.toMatrix B := by
  classical
  ext i j
  change β (L (B i)) (L (B j)) = _
  rw [show B i = ∑ k, (e.repr (B i)) k • e k from (e.sum_repr (B i)).symm]
  rw [show B j = ∑ l, (e.repr (B j)) l • e l from (e.sum_repr (B j)).symm]
  simp only [basisGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Module.Basis.toMatrix_apply, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring_nf

private lemma gram_det_change
    {U V κ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] [DecidableEq κ]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (L : U →L[ℝ] V)
    (e B : Module.Basis κ ℝ U) :
    (basisGram β (fun i => L (B i))).det =
      (e.det B) ^ 2 * (basisGram β (fun i => L (e i))).det := by
  rw [gram_basis_change β L e B, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Module.Basis.det_apply]
  ring

noncomputable def basisIndexEquiv
    (B : Module.Basis (Option ι) ℝ E) :
    Option ι ≃ Fin (Module.finrank ℝ E) :=
  Fintype.equivOfCardEq (by
    simpa using (Module.finrank_eq_card_basis B).symm)

noncomputable def modelBasisFor
    (B : Module.Basis (Option ι) ℝ E) : Module.Basis (Option ι) ℝ E :=
  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).reindex (basisIndexEquiv B).symm

private noncomputable def endpointGram
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {κ : Type*} (v : κ → E) : Matrix κ κ ℝ :=
  Matrix.of fun i j =>
    g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x (v i) 1)
      (Variation.radialJacobiField (I := I) g p x (v j) 1)

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma endpoint_det_basis
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    (endpointGram (I := I) g p x B).det =
      ((modelBasisFor B).det B) ^ 2 *
        (radialJacobiGram (I := I) g p x).det := by
  let q : M := expMap (I := I) g p (show TangentSpace I p from x)
  let L : E →L[ℝ] TangentSpace I q := mfderiv 𝓘(ℝ, E) I
    (fun z : E => (expMap (I := I) g p
      (show TangentSpace I p from z) : M)) x
  have hB : endpointGram (I := I) g p x B =
      basisGram (g.inner q) (fun i => L (B i)) := by
    ext i j
    simp only [endpointGram, basisGram, Matrix.of_apply]
    rw [radialJacobi_one (I := I) g p x (B i) hxrad,
      radialJacobi_one (I := I) g p x (B j) hxrad]
    rfl
  have hmodel : endpointGram (I := I) g p x (modelBasisFor B) =
      Matrix.reindex (basisIndexEquiv B).symm (basisIndexEquiv B).symm
        (radialJacobiGram (I := I) g p x) := by
    ext i j
    simp only [endpointGram, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, radialJacobiGram_apply, modelBasisFor,
      Module.Basis.reindex_apply, Equiv.symm_symm]
  have hmodelDet : (endpointGram (I := I) g p x (modelBasisFor B)).det =
      (radialJacobiGram (I := I) g p x).det := by
    rw [hmodel, Matrix.det_reindex_self]
  have hmodelGram :
      basisGram (g.inner q) (fun i => L ((modelBasisFor B) i)) =
        endpointGram (I := I) g p x (modelBasisFor B) := by
    ext i j
    simp only [basisGram, endpointGram, Matrix.of_apply]
    rw [radialJacobi_one (I := I) g p x ((modelBasisFor B) i) hxrad,
      radialJacobi_one (I := I) g p x ((modelBasisFor B) j) hxrad]
    rfl
  rw [hB]
  rw [gram_det_change (g.inner q) L (modelBasisFor B) B]
  rw [hmodelGram, hmodelDet]

private noncomputable def transverseEndGram
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (r : ℝ)
    (B : Module.Basis (Option ι) ℝ E) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    g.inner (radialCurve (I := I) g p u r)
      (Variation.radialJacobiField (I := I) g p (r • u) (B (some i)) 1)
      (Variation.radialJacobiField (I := I) g p (r • u) (B (some j)) 1)

lemma bilin_smul_left
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (a : ℝ) (x y : V) :
    β (a • x) y = a * β x y := by
  have h := congrArg (fun A : V →L[ℝ] ℝ => A y) (β.map_smul a x)
  simpa only [smul_apply, smul_eq_mul] using h

private lemma bilin_smul_both
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (a : ℝ) (x y : V) :
    β (a • x) (a • y) = a ^ 2 * β x y := by
  rw [bilin_smul_left, (β x).map_smul]
  simp only [smul_eq_mul, pow_two]
  ring

open scoped Matrix in
open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis) in
private lemma curveGram_radialJacobiField_eq_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [J.Boundaryless] [T2Space (TangentBundle J N)]
    {κ : Type*}
    (g : SmoothRiemannianMetric J N) (p : N) (u : V) (v : κ → V)
    (C : Matrix (Fin (Module.finrank ℝ V)) κ ℝ)
    (hv : ∀ i, v i = ∑ k, C k i • (chartModelBasis V) k)
    {t : ℝ}
    (hsrc : t • u ∈ (expMapDiffeo (I := J) g p).source)
    (hrad : ‖(t • u : V)‖ < GaussLemma.expMapC2Radius (I := J) g p) :
    Gram.curveGram (I := J) g (radialCurve (I := J) g p u)
        (fun i => Variation.radialJacobiField (I := J) g p u (v i)) t =
      (t ^ 2) • (Cᵀ * normalGramMatrix (I := J) g p (t • u) * C) := by
  classical
  have hrecomb (i : κ) :
      Variation.radialJacobiField (I := J) g p (t • u) (v i) 1 =
        ∑ k, C k i • Variation.radialJacobiField (I := J) g p (t • u)
          ((chartModelBasis V) k) 1 :=
    (congrArg (fun w : V => Variation.radialJacobiField (I := J) g p (t • u) w 1)
      (hv i)).trans (radialJacobi_sum (I := J) g p (t • u)
        (chartModelBasis V) (fun k => C k i) hrad)
  have hbase :
      Gram.curveGram (I := J) g (radialCurve (I := J) g p u)
          (fun k t => Variation.radialJacobiField (I := J) g p (t • u)
            ((chartModelBasis V) k) 1) t =
        normalGramMatrix (I := J) g p (t • u) := by
    rw [normalGram_radialMat (I := J) g p hsrc hrad]
    rfl
  have hrect :
      Gram.curveGram (I := J) g (radialCurve (I := J) g p u)
          (fun i t => Variation.radialJacobiField (I := J) g p (t • u) (v i) 1) t =
        (Cᵀ * normalGramMatrix (I := J) g p (t • u) * C) :=
    (curveGram_rect (I := J) g (radialCurve (I := J) g p u)
      (fun k t => Variation.radialJacobiField (I := J) g p (t • u)
        ((chartModelBasis V) k) 1)
      (fun i t => Variation.radialJacobiField (I := J) g p (t • u) (v i) 1)
      t C hrecomb).trans (congrArg (fun G => Cᵀ * G * C) hbase)
  have hfield (i : κ) :
      Variation.radialJacobiField (I := J) g p u (v i) t =
        t • Variation.radialJacobiField (I := J) g p (t • u) (v i) 1 :=
    (radialJacobi_scale (I := J) g p u (v i) t).trans
      (radialJacobi_one_smul (I := J) g p (t • u) (v i) t hrad)
  calc
    Gram.curveGram (I := J) g (radialCurve (I := J) g p u)
        (fun i => Variation.radialJacobiField (I := J) g p u (v i)) t =
        (t ^ 2) •
          Gram.curveGram (I := J) g (radialCurve (I := J) g p u)
            (fun i t => Variation.radialJacobiField (I := J) g p (t • u) (v i) 1) t := by
      ext i j
      simp only [Gram.curveGram, Matrix.of_apply, Matrix.smul_apply]
      rw [hfield i, hfield j]
      exact bilin_smul_both
        (g.inner (radialCurve (I := J) g p u t)) t
        (Variation.radialJacobiField (I := J) g p (t • u) (v i) 1)
        (Variation.radialJacobiField (I := J) g p (t • u) (v j) 1)
    _ = (t ^ 2) • (Cᵀ * normalGramMatrix (I := J) g p (t • u) * C) :=
      congrArg ((t ^ 2) • ·) hrect

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
open scoped Matrix in
open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis) in
theorem tendsto_curveDensity_radialJacobiField_div_abs_pow
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) :
    Tendsto
      (fun t => Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t /
        |t| ^ Fintype.card ι)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Gram.curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0)) := by
  classical
  let D : Matrix ι ι ℝ := Gram.curveGram (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0
  let C : Matrix (Fin (Module.finrank ℝ E)) ι ℝ :=
    fun k i => (chartModelBasis E).repr (v i) k
  let A : ℝ → Matrix ι ι ℝ :=
    fun t => Cᵀ * normalGramMatrix (I := I) g p (t • u) * C
  have hv (i : ι) :
      v i = ∑ k, C k i • (chartModelBasis E) k := by
    dsimp only [C]
    exact ((chartModelBasis E).sum_repr (v i)).symm
  have hG0 (k l : Fin (Module.finrank ℝ E)) :
      normalGramMatrix (I := I) g p (0 : E) k l =
        g.inner p ((chartModelBasis E) k) ((chartModelBasis E) l) := by
    rw [normalGram_apply, expMapDiffeo_zero]
    change
      g.inner p
          (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((chartModelBasis E) k))
          (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((chartModelBasis E) l)) =
        g.inner p ((chartModelBasis E) k) ((chartModelBasis E) l)
    exact normalChartAt_metric_pullback_at_origin (I := I) g p
      ((chartModelBasis E) k) ((chartModelBasis E) l)
  have hC0 :
      Cᵀ * normalGramMatrix (I := I) g p (0 : E) * C =
        D := by
    have hbase0 :
        Gram.curveGram (I := I) g (fun _ : ℝ => p)
            (fun k (_ : ℝ) => (show TangentSpace I p from (chartModelBasis E) k)) 0 =
          normalGramMatrix (I := I) g p (0 : E) := by
      ext k l
      simpa only [Gram.curveGram, Matrix.of_apply] using (hG0 k l).symm
    have hrect0 :=
      curveGram_rect (I := I) g (fun _ : ℝ => p)
        (fun k (_ : ℝ) => (show TangentSpace I p from (chartModelBasis E) k))
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 C hv
    rw [← hbase0, ← hrect0]
  have hA0 : A 0 = D := by
    simpa only [A, zero_smul] using hC0
  have htx : Tendsto (fun t : ℝ => t • u) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hcont : Continuous fun t : ℝ => t • u :=
      continuous_id.smul continuous_const
    have hzero : Tendsto (fun t : ℝ => t • u) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact hzero.mono_left inf_le_left
  have hnormal :
      Tendsto
        (fun t : ℝ => normalGramMatrix (I := I) g p (t • u))
        (𝓝[≠] (0 : ℝ))
        (𝓝 (normalGramMatrix (I := I) g p (0 : E))) :=
    (normalGram_contAt (I := I) g p).tendsto.comp htx
  have hA : Tendsto A (𝓝[≠] (0 : ℝ)) (𝓝 D) := by
    rw [← hA0]
    have hmul : ContinuousAt
        (fun G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ =>
          Cᵀ * G * C)
        (normalGramMatrix (I := I) g p (0 : E)) := by
      have hleft : Continuous
          (fun G : Matrix (Fin (Module.finrank ℝ E))
              (Fin (Module.finrank ℝ E)) ℝ => Cᵀ * G) :=
        continuous_const.matrix_mul continuous_id
      have hright : Continuous
          (fun _ : Matrix (Fin (Module.finrank ℝ E))
              (Fin (Module.finrank ℝ E)) ℝ => C) :=
        continuous_const
      exact (hleft.matrix_mul hright).continuousAt
    simpa only [A, Function.comp_def, zero_smul] using hmul.tendsto.comp hnormal
  have hsrc : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t • u ∈ (expMapDiffeo (I := I) g p).source :=
    htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖(t • u : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (GaussLemma.expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hgram : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Gram.curveGram (I := I) g (radialCurve (I := I) g p u)
          (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t =
        (t ^ 2) • A t := by
    filter_upwards [hsrc, hrad] with t hsrct hradt
    exact curveGram_radialJacobiField_eq_smul (J := I) g p u v C hv hsrct hradt
  have hdet : Tendsto (fun t => (A t).det) (𝓝[≠] (0 : ℝ)) (𝓝 D.det) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_id.matrix_det.continuousAt.tendsto.comp hA)
  have hsqrt : Tendsto (fun t => Real.sqrt (A t).det) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt D.det)) := by
    simpa only [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hdet)
  refine hsqrt.congr' ?_
  filter_upwards [hgram, self_mem_nhdsWithin] with t hgramt ht
  have ht0 : t ≠ 0 := ht
  have htpow : 0 < |t| ^ Fintype.card ι := pow_pos (abs_pos.mpr ht0) _
  simp only [Gram.curveDensity]
  rw [hgramt, Matrix.det_smul]
  have hpow : (t ^ 2) ^ Fintype.card ι = (t ^ Fintype.card ι) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [hpow, Real.sqrt_mul (sq_nonneg (t ^ Fintype.card ι)),
    Real.sqrt_sq_eq_abs, abs_pow, mul_div_cancel_left₀ _ htpow.ne']

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_pow
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (v : ι → E) :
    Tendsto (fun t => Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t / t ^ Fintype.card ι)
      (𝓝[>] (0 : ℝ)) (𝓝 (Gram.curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0)) := by
  apply ((tendsto_curveDensity_radialJacobiField_div_abs_pow (I := I) g p u v).mono_left
    (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_of_pos (show 0 < t from ht)]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) (q : ℝ) :
    Tendsto (fun t => Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Gram.curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0)) := by
  have hcd := tendsto_curveDensity_radialJacobiField_div_pow (I := I) g p u v
  have hmd := (tendsto_hyperbolicDensity_div_pow q (Fintype.card ι)).mono_left
    (nhdsGT_le_nhdsNE 0)
  have hcombine := hcd.div hmd one_ne_zero
  rw [div_one] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (show 0 < t from ht).ne') _ _

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) (q : ℝ) (hv : LinearIndependent ℝ v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
            (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t := by
  let D : ℝ := Gram.curveDensity (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0
  have hD : 0 < D := curveDensity_pos (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 hv
  refine ⟨D / 2, half_pos hD, ?_⟩
  filter_upwards [(tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity
    (I := I) g p u v q).eventually (Ioi_mem_nhds (half_lt_self hD))] with t ht
  exact le_of_lt ht

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_abs_pow_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto
      (fun t => Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t /
        |t| ^ Fintype.card ι)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hG : Gram.curveGram (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 = (1 : Matrix ι ι ℝ) := by
    ext i j
    simpa only [Gram.curveGram, Matrix.of_apply, Matrix.one_apply] using hON i j
  have hD : Gram.curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 = 1 := by
    rw [Gram.curveDensity, hG, Matrix.det_one, Real.sqrt_one]
  simpa only [hD] using
    (tendsto_curveDensity_radialJacobiField_div_abs_pow (I := I) g p u v)

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_pow_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (v : ι → E)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto (fun t => Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t / t ^ Fintype.card ι)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply ((tendsto_curveDensity_radialJacobiField_div_abs_pow_of_orthonormal (I := I) g p u v hON).mono_left
    (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_of_pos (show 0 < t from ht)]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) (q : ℝ)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto (fun t => Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => Variation.radialJacobiField (I := I) g p u (v i)) t /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcd := tendsto_curveDensity_radialJacobiField_div_pow_of_orthonormal (I := I) g p u v hON
  have hmd := (tendsto_hyperbolicDensity_div_pow q (Fintype.card ι)).mono_left
    (nhdsGT_le_nhdsNE 0)
  have hcombine := hcd.div hmd one_ne_zero
  rw [div_one] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (show 0 < t from ht).ne') _ _

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma endpoint_det_split
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u) (hperp : ∀ i, g.inner p u (B (some i)) = 0)
    {r : ℝ} (hr : 0 < r)
    (hrad : ‖r • u‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    (endpointGram (I := I) g p (r • u) B).det =
      g.inner p u u * (transverseEndGram (I := I) g p u r B).det := by
  let q : M := expMap (I := I) g p (show TangentSpace I p from r • u)
  let L := mfderiv 𝓘(ℝ, E) I
    (fun z : E => (expMap (I := I) g p
      (show TangentSpace I p from z) : M)) (r • u)
  have hfield : ∀ o : Option ι,
      Variation.radialJacobiField (I := I) g p (r • u) (B o) 1 = L (B o) := by
    intro o
    simpa only [L, tangentSpaceModelContinuousLinearEquiv_symm_apply] using
      radialJacobi_one (I := I) g p (r • u) (B o) hrad
  have hgauss := GaussLemma.gauss_lemma_pullback (I := I) g p hrad
  have hLru : L (r • u) = r • L u := L.map_smul r u
  have hdiagRaw : g.inner q (L (r • u)) (L (r • u)) =
      g.inner p (r • u) (r • u) := by
    simpa only [q, L] using hgauss.1
  have hdiagScaled : r ^ 2 * g.inner q (L u) (L u) =
      r ^ 2 * g.inner p u u := by
    rw [hLru] at hdiagRaw
    rw [bilin_smul_both] at hdiagRaw
    have hbaseScale : g.inner p (r • u) (r • u) =
        r ^ 2 * g.inner p u u :=
      bilin_smul_both (g.inner p) r u u
    rw [hbaseScale] at hdiagRaw
    exact hdiagRaw
  have hdiag : g.inner q (L u) (L u) = g.inner p u u := by
    nlinarith [sq_pos_of_pos hr]
  have hcross : ∀ i, g.inner q (L u) (L (B (some i))) = 0 := by
    intro i
    have horth : g.inner p (r • u) (B (some i)) = 0 := by
      calc
        g.inner p (r • u) (B (some i)) =
            r * g.inner p u (B (some i)) :=
          bilin_smul_left (g.inner p) r u (B (some i))
        _ = 0 := by rw [hperp i, mul_zero]
    have hs := hgauss.2 horth
    have hsRaw : g.inner q (L (r • u)) (L (B (some i))) = 0 := by
      simpa only [q, L] using hs
    have hs' : r * g.inner q (L u) (L (B (some i))) = 0 := by
      rw [hLru] at hsRaw
      rw [bilin_smul_left] at hsRaw
      exact hsRaw
    exact (mul_eq_zero.mp hs').resolve_left hr.ne'
  let e : Option ι ≃ ι ⊕ PUnit.{1} :=
    Equiv.optionEquivSumPUnit.{0} ι
  let D : Matrix PUnit.{1} PUnit.{1} ℝ :=
    Matrix.of fun _ _ => g.inner p u u
  have hblock :
      Matrix.reindex e e (endpointGram (I := I) g p (r • u) B) =
        Matrix.fromBlocks (transverseEndGram (I := I) g p u r B)
          0 0 D := by
    ext a b
    rcases a with i | a
    · rcases b with j | b
      · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          endpointGram, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          transverseEndGram, radialCurve]
        rfl
      · cases b
        simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.optionEquivSumPUnit_symm_inl,
          Equiv.optionEquivSumPUnit_symm_inr, endpointGram, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₂, hfield, hBu]
        rw [g.symm]
        exact hcross i
    · cases a
      rcases b with j | b
      · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.optionEquivSumPUnit_symm_inr,
          Equiv.optionEquivSumPUnit_symm_inl, endpointGram, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₁, hfield, hBu]
        exact hcross j
      · cases b
        simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.optionEquivSumPUnit_symm_inr, endpointGram, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₂, D, hfield, hBu]
        exact hdiag
  have hreindexDet :
      (Matrix.reindex e e (endpointGram (I := I) g p (r • u) B)).det =
        (endpointGram (I := I) g p (r • u) B).det :=
    Matrix.det_reindex_self e _
  have hDdet : D.det = g.inner p u u := by
    rw [Matrix.det_unique]
    rfl
  have hdet : (endpointGram (I := I) g p (r • u) B).det =
      (transverseEndGram (I := I) g p u r B).det * D.det := by
    rw [← hreindexDet, hblock, Matrix.det_fromBlocks_zero₂₁]
  rw [hDdet] at hdet
  simpa only [mul_comm] using hdet

omit [Fintype ι] [DecidableEq ι] in
omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma curveGram_end
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E) {r : ℝ}
    (hrad : ‖r • u‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Gram.curveGram (I := I) g (radialCurve (I := I) g p u)
        (fun i => Variation.radialJacobiField (I := I) g p u (B (some i))) r =
      (r ^ 2) • transverseEndGram (I := I) g p u r B := by
  ext i j
  have hi : Variation.radialJacobiField (I := I) g p u (B (some i)) r =
      r • Variation.radialJacobiField (I := I) g p (r • u) (B (some i)) 1 := by
    rw [radialJacobi_scale (I := I) g p u (B (some i)) r]
    convert radialJacobi_one_smul
      (I := I) g p (r • u) (B (some i)) r hrad using 1
    rfl
  have hj : Variation.radialJacobiField (I := I) g p u (B (some j)) r =
      r • Variation.radialJacobiField (I := I) g p (r • u) (B (some j)) 1 := by
    rw [radialJacobi_scale (I := I) g p u (B (some j)) r]
    convert radialJacobi_one_smul
      (I := I) g p (r • u) (B (some j)) r hrad using 1
    rfl
  simp only [Gram.curveGram, Matrix.of_apply, Matrix.smul_apply, transverseEndGram]
  rw [hi, hj]
  convert bilin_smul_both
      (g.inner (radialCurve (I := I) g p u r)) r
      (Variation.radialJacobiField (I := I) g p (r • u) (B (some i)) 1)
      (Variation.radialJacobiField (I := I) g p (r • u) (B (some j)) 1) using 1
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma curveGram_det_scale
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E) {r : ℝ}
    (hrad : ‖r • u‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    (Gram.curveGram (I := I) g (radialCurve (I := I) g p u)
      (fun i => Variation.radialJacobiField (I := I) g p u (B (some i))) r).det =
        r ^ (2 * Fintype.card ι) *
          (transverseEndGram (I := I) g p u r B).det := by
  rw [curveGram_end (I := I) g p u B hrad, Matrix.det_smul]
  rw [← pow_mul]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma model_det_ne
    (B : Module.Basis (Option ι) ℝ E) :
    (modelBasisFor B).det B ≠ 0 :=
  ((modelBasisFor B).isUnit_det B).ne_zero

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_det_eq
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u) (hperp : ∀ i, g.inner p u (B (some i)) = 0)
    {r : ℝ} (hr : 0 < r)
    (hrad : ‖r • u‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    r ^ (2 * Fintype.card ι) * ((modelBasisFor B).det B) ^ 2 *
        (radialJacobiGram (I := I) g p (r • u)).det =
      g.inner p u u *
        (Gram.curveGram (I := I) g (radialCurve (I := I) g p u)
          (fun i => Variation.radialJacobiField (I := I) g p u (B (some i))) r).det := by
  have hbasis := endpoint_det_basis (I := I) g p (r • u) B hrad
  have hsplit := endpoint_det_split (I := I) g p u B hBu hperp hr hrad
  have hcurve := curveGram_det_scale (I := I) g p u B hrad
  calc
    r ^ (2 * Fintype.card ι) * ((modelBasisFor B).det B) ^ 2 *
          (radialJacobiGram (I := I) g p (r • u)).det =
        r ^ (2 * Fintype.card ι) *
          (endpointGram (I := I) g p (r • u) B).det := by
      rw [hbasis]
      ring
    _ = r ^ (2 * Fintype.card ι) *
          (g.inner p u u * (transverseEndGram (I := I) g p u r B).det) := by
      rw [hsplit]
    _ = g.inner p u u *
          (r ^ (2 * Fintype.card ι) *
            (transverseEndGram (I := I) g p u r B).det) := by ring
    _ = g.inner p u u *
        (Gram.curveGram (I := I) g (radialCurve (I := I) g p u)
          (fun i => Variation.radialJacobiField (I := I) g p u (B (some i))) r).det := by
      rw [hcurve]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem normalDensity_curve
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u)
    (hperp : ∀ i : ι, g.inner p u (B (some i)) = 0)
    {b : ℝ}
    (hsrc : MapsTo (fun r : ℝ => r • u) (Ioo (0 : ℝ) b)
      (expMapDiffeo (I := I) g p).source)
    (hrad : ∀ r ∈ Ioo (0 : ℝ) b,
      ‖r • u‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    ∃ c : ℝ, 0 < c ∧
      c = Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B| ∧
      ∀ r ∈ Ioo (0 : ℝ) b,
        r ^ Fintype.card ι * normalChartDensity (I := I) g p (r • u) =
          c * Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
            (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r := by
  let a : ℝ := |(modelBasisFor B).det B|
  let s : ℝ := Real.sqrt (g.inner p u u)
  have hu : u ≠ 0 := by
    rw [← hBu]
    exact B.ne_zero none
  have hguu : 0 < g.inner p u u := g.pos p u hu
  have ha : 0 < a := by
    simpa only [a, abs_pos] using model_det_ne (B := B)
  have hs : 0 < s := Real.sqrt_pos.2 hguu
  refine ⟨s / a, div_pos hs ha, rfl, ?_⟩
  intro r hrIoo
  have hr : 0 < r := hrIoo.1
  have hxsrc : r • u ∈ (expMapDiffeo (I := I) g p).source := hsrc hrIoo
  have hxrad : ‖r • u‖ < GaussLemma.expMapC2Radius (I := I) g p := hrad r hrIoo
  have htransLI : LinearIndependent ℝ fun i : ι => B (some i) :=
    B.linearIndependent.comp (fun i : ι => some i) (Option.some_injective ι)
  have hcurveLI : LinearIndependent ℝ fun i : ι =>
      Variation.radialJacobiField (I := I) g p u (B (some i)) r :=
    radialJacobi_li (I := I) g p u htransLI hr.ne' hxsrc hxrad
  have hcurvePos : 0 <
      (Gram.curveGram (I := I) g (radialCurve (I := I) g p u)
        (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r).det :=
    curveGram_det_pos (I := I) g (radialCurve (I := I) g p u)
      (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r hcurveLI
  have hnormalPos : 0 < (normalGramMatrix (I := I) g p (r • u)).det := by
    simpa only [normalGramMatrix] using
      paramGramMatrix_det_pos (I := I) g (expMapDiffeo (I := I) g p) hxsrc
  have hradialPos : 0 < (radialJacobiGram (I := I) g p (r • u)).det := by
    rw [← normalGram_radialMat (I := I) g p hxsrc hxrad]
    exact hnormalPos
  have hdet := density_det_eq (I := I) g p u B hBu hperp hr hxrad
  have hrpowSq : (r ^ Fintype.card ι) ^ 2 =
      r ^ (2 * Fintype.card ι) := by
    rw [← pow_mul]
    congr 1
    omega
  have haSq : a ^ 2 = ((modelBasisFor B).det B) ^ 2 := by
    simp only [a, sq_abs]
  have hsquares :
      (r ^ Fintype.card ι * a *
          Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det) ^ 2 =
        (s * Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r) ^ 2 := by
    calc
      (r ^ Fintype.card ι * a *
          Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det) ^ 2 =
          r ^ (2 * Fintype.card ι) * ((modelBasisFor B).det B) ^ 2 *
            (radialJacobiGram (I := I) g p (r • u)).det := by
        rw [mul_pow, mul_pow, hrpowSq, haSq, Real.sq_sqrt hradialPos.le]
      _ = g.inner p u u *
          (Gram.curveGram (I := I) g (radialCurve (I := I) g p u)
            (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r).det :=
        hdet
      _ = (s * Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r) ^ 2 := by
        simp only [s, Gram.curveDensity]
        rw [mul_pow, Real.sq_sqrt hguu.le, Real.sq_sqrt hcurvePos.le]
  have hleftNonneg : 0 ≤ r ^ Fintype.card ι * a *
      Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det :=
    mul_nonneg (mul_nonneg (pow_nonneg hr.le _) ha.le) (Real.sqrt_nonneg _)
  have hrightNonneg : 0 ≤ s *
      Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r :=
    mul_nonneg hs.le (Real.sqrt_nonneg _)
  have hroot : r ^ Fintype.card ι * a *
        Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det =
      s * Gram.curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i : ι => Variation.radialJacobiField (I := I) g p u (B (some i))) r :=
    (sq_eq_sq₀ hleftNonneg hrightNonneg).1 hsquares
  rw [normalDensity_radial (I := I) g p hxsrc hxrad]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ha.ne').2
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hroot

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem normalChartDensity_zero_of_perpOrthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u)
    (hperp : ∀ i, g.inner p u (B (some i)) = 0)
    (hON : ∀ i j, g.inner p (B (some i)) (B (some j)) = if i = j then 1 else 0) :
    normalChartDensity (I := I) g p 0 =
      Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B| := by
  classical
  have hguu_nonneg : 0 ≤ g.inner p u u := by
    rcases eq_or_ne u 0 with hu | hu
    · rw [hu]
      change 0 ≤ g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p)
      have hz : (g.inner p) (0 : TangentSpace I p) = 0 := map_zero (g.inner p)
      rw [hz]
      rfl
    · exact (g.pos p u hu).le
  have ha_ne : (modelBasisFor B).det B ≠ 0 := model_det_ne (B := B)
  have hmfd0 : mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) (0 : E) =
      ContinuousLinearMap.id ℝ E := by
    have h_eventually : expMapDiffeo (I := I) g p =ᶠ[nhds (0 : E)]
        (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) := by
      refine Filter.eventuallyEq_of_mem
        ((expMapDiffeo (I := I) g p).open_source.mem_nhds
          (zero_mem_expMapDiffeo_source (I := I) g p)) ?_
      intro v hv
      exact expMapDiffeo_apply_eq (I := I) g p hv
    rw [h_eventually.mfderiv_eq]
    exact Smoothness.AtZero.mfderiv_expMap_at_zero (I := I) g p
  have hparam0 :
      paramGramMatrix (I := I) g (expMapDiffeo (I := I) g p) 0 =
        Matrix.reindex (basisIndexEquiv B) (basisIndexEquiv B)
          (basisGram (g.inner p) (modelBasisFor B)) := by
    ext i j
    simp only [paramGramMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      basisGram, Matrix.of_apply]
    rw [hmfd0, expMapDiffeo_zero]
    rw [show modelBasisFor B ((basisIndexEquiv B).symm i) = DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i by
      dsimp [modelBasisFor]
      rw [Module.Basis.reindex_apply]
      simp]
    rw [show modelBasisFor B ((basisIndexEquiv B).symm j) = DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j by
      dsimp [modelBasisFor]
      rw [Module.Basis.reindex_apply]
      simp]
    rfl
  have hdet0 :
      (paramGramMatrix (I := I) g (expMapDiffeo (I := I) g p) 0).det =
        (basisGram (g.inner p) (modelBasisFor B)).det := by
    rw [hparam0, Matrix.det_reindex_self]
  have hGramB : (basisGram (g.inner p) B).det = g.inner p u u := by
    let e : Option ι ≃ ι ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit.{0} ι
    let D : Matrix PUnit.{1} PUnit.{1} ℝ := Matrix.of fun _ _ => g.inner p u u
    have hblock :
        Matrix.reindex e e (basisGram (g.inner p) B) =
          Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 D := by
      ext a b
      rcases a with i | a
      · rcases b with j | b
        · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
            basisGram, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
          exact hON i j
        · cases b
          simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr,
            basisGram, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, hBu, D]
          rw [g.symm p (B (some i)) u]
          exact hperp i
      · cases a
        rcases b with j | b
        · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.optionEquivSumPUnit_symm_inr, Equiv.optionEquivSumPUnit_symm_inl,
            basisGram, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, hBu]
          exact hperp j
        · cases b
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
          change g.inner p (B none) (B none) = D PUnit.unit PUnit.unit
          rw [hBu]
          rfl
    have hreindexDet : (Matrix.reindex e e (basisGram (g.inner p) B)).det =
        (basisGram (g.inner p) B).det := Matrix.det_reindex_self e _
    have hDdet : D.det = g.inner p u u := by
      rw [Matrix.det_unique]
      rfl
    rw [← hreindexDet, hblock, Matrix.det_fromBlocks_zero₂₁]
    simp
    rfl
  have hdetrel : (basisGram (g.inner p) B).det =
      ((modelBasisFor B).det B) ^ 2 * (basisGram (g.inner p) (modelBasisFor B)).det := by
    have h := gram_det_change (β := g.inner p) (L := ContinuousLinearMap.id ℝ E)
      (e := modelBasisFor B) (B := B)
    have hleft : basisGram (g.inner p) (fun i => (ContinuousLinearMap.id ℝ E) (B i)) =
        basisGram (g.inner p) B := by
      ext i j
      rfl
    have hright : basisGram (g.inner p)
        (fun i => (ContinuousLinearMap.id ℝ E) ((modelBasisFor B) i)) =
        basisGram (g.inner p) (modelBasisFor B) := by
      ext i j
      rfl
    exact (congrArg Matrix.det hleft).symm.trans
      (h.trans (congrArg (fun A => ((modelBasisFor B).det B) ^ 2 * A.det) hright))
  have hXeq : (basisGram (g.inner p) (modelBasisFor B)).det =
      g.inner p u u / ((modelBasisFor B).det B) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ha_ne)]
    rw [mul_comm]
    exact ((hGramB.symm).trans hdetrel).symm
  have hXnonneg : 0 ≤ (basisGram (g.inner p) (modelBasisFor B)).det := by
    rw [hXeq]
    exact div_nonneg hguu_nonneg (sq_nonneg _)
  have hmain :
      Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B| =
        Real.sqrt ((basisGram (g.inner p) (modelBasisFor B)).det) := by
    have hsq :
        (Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B|) ^ 2 =
          (Real.sqrt ((basisGram (g.inner p) (modelBasisFor B)).det)) ^ 2 := by
      calc
        (Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B|) ^ 2 =
            g.inner p u u / ((modelBasisFor B).det B) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hguu_nonneg, sq_abs]
        _ = (basisGram (g.inner p) (modelBasisFor B)).det := hXeq.symm
        _ = (Real.sqrt ((basisGram (g.inner p) (modelBasisFor B)).det)) ^ 2 :=
          (Real.sq_sqrt hXnonneg).symm
    exact (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (Real.sqrt_nonneg _)).1 hsq
  rw [normalChartDensity_apply, paramDensity_apply, hdet0]
  exact hmain.symm

end PolarDensity




end DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati

end
end

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Matrix Set
open scoped Matrix Manifold ContDiff Topology Matrix.Norms.Operator

namespace DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati




open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem map_sum_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ]
  (B : F →L[ℝ] F →L[ℝ] ℝ) (v : κ → F) (w : F) :
    B (∑ i, v i) w = ∑ i, B (v i) w := by
  rw [map_sum, _root_.sum_apply]

omit [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem linIndep_of_ortho
    {κ : Type*} [Finite κ] [DecidableEq κ]
    (g : SmoothRiemannianMetric I M) (x : M) (e : κ → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent ℝ e := by
  classical
  let _ := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hpair := congrArg (fun z : TangentSpace I x => g.inner x z (e j)) hc
  change g.inner x (∑ i, c i • e i) (e j) = g.inner x 0 (e j) at hpair
  rw [map_sum_apply, map_zero, _root_.zero_apply] at hpair
  rw [Finset.sum_eq_single j] at hpair
  · calc
      c j = c j * 1 := by rw [mul_one]
      _ = c j * g.inner x (e j) (e j) := by rw [hON j j, ite_eq_left rfl]
      _ = g.inner x (c j • e j) (e j) :=
        (JacobiRiccati.bilin_smul_left (g.inner x) (c j) (e j) (e j)).symm
      _ = 0 := hpair
  · intro i _ hij
    calc
      g.inner x (c i • e i) (e j) = c i * g.inner x (e i) (e j) :=
        JacobiRiccati.bilin_smul_left (g.inner x) (c i) (e i) (e j)
      _ = c i * (if i = j then 1 else 0) := by rw [hON i j]
      _ = c i * 0 := by rw [ite_eq_right (by simpa using hij)]
      _ = 0 := mul_zero _
  · intro hj
    exact absurd (Finset.mem_univ j) hj

omit [SigmaCompactSpace M] in
theorem curvTrace_eq_ricci
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (u : TangentSpace I (γ t))
    (huvel : ParallelTransport.curveVelocity (I := I) γ t = u)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hu : 0 < g.inner (γ t) u u)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0) :
    trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t) =
      ricciTensor (I := I) g (γ t) u u := by
  classical
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ :=
    (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g)
  let φ : TangentSpace I (γ t) →ₗ[ℝ] ℝ := (g.inner (γ t) u).toLinearMap
  let W : Submodule ℝ (TangentSpace I (γ t)) := LinearMap.ker φ
  have hφu : 0 < φ u := hu
  have hφsurj : Function.Surjective φ := by
    intro c
    refine ⟨(c / φ u) • u, ?_⟩
    calc
      φ ((c / φ u) • u) = (c / φ u) • φ u := φ.map_smul (c / φ u) u
      _ = c := by
        rw [smul_eq_mul]
        exact div_mul_cancel₀ c hφu.ne'
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφsurj
  have hfrange : Module.finrank ℝ ↥(LinearMap.range φ) = 1 := by
    rw [hrange]
    simp
  have hfinrankW : Module.finrank ℝ ↥W = Module.finrank ℝ E - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfrange] at hsum
    have htangent : Module.finrank ℝ (TangentSpace I (γ t)) = Module.finrank ℝ E := rfl
    rw [htangent] at hsum
    have : Module.finrank ℝ ↥W = Module.finrank ℝ ↥(LinearMap.ker φ) := rfl
    rw [this]
    omega
  have hRuu : riemannOp (leviCivitaConnection (I := I) g) (γ t) u u u = 0 := by
    have h := riemannOp_swap (leviCivitaConnection (I := I) g) (γ t) u u u
    have hsum : riemannOp (leviCivitaConnection (I := I) g) (γ t) u u u +
        riemannOp (leviCivitaConnection (I := I) g) (γ t) u u u = 0 := by
      rw [eq_neg_iff_add_eq_zero] at h
      exact h
    have htwo : (2 : ℝ) • riemannOp (leviCivitaConnection (I := I) g) (γ t) u u u = 0 := by
      rw [two_smul]
      exact hsum
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hRperp (z : TangentSpace I (γ t)) :
      g.inner (γ t) u (riemannOp (leviCivitaConnection (I := I) g) (γ t) z u u) = 0 := by
    calc
      g.inner (γ t) u (riemannOp (leviCivitaConnection (I := I) g) (γ t) z u u) =
          g.inner (γ t) (riemannOp (leviCivitaConnection (I := I) g) (γ t) z u u) u :=
        g.symm (γ t) _ _
      _ = g.inner (γ t) z
          (riemannOp (leviCivitaConnection (I := I) g) (γ t) u u u) :=
        by
          simpa only [riemannOp_apply_fun] using
            riemannOp_diag_symm (I := I) g (γ t) u z u
      _ = 0 := by rw [hRuu, map_zero]
  let T : W →ₗ[ℝ] W :=
    { toFun := fun z =>
        ⟨riemannOp (leviCivitaConnection (I := I) g) (γ t) (z : TangentSpace I (γ t)) u u,
          hRperp z⟩
      map_add' := fun z w => by
        apply Subtype.ext
        change (riemannOp (leviCivitaConnection (I := I) g) (γ t)
            ((z : TangentSpace I (γ t)) + (w : TangentSpace I (γ t))) u u) =
          riemannOp (leviCivitaConnection (I := I) g) (γ t) (z : TangentSpace I (γ t)) u u +
            riemannOp (leviCivitaConnection (I := I) g) (γ t) (w : TangentSpace I (γ t)) u u
        have hadd := (riemannOp (leviCivitaConnection (I := I) g) (γ t)).map_add
          (z : TangentSpace I (γ t)) (w : TangentSpace I (γ t))
        have happ := congrArg
          (fun L : TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t) →L[ℝ]
              TangentSpace I (γ t) => L u u) hadd
        simpa only [_root_.add_apply] using happ
      map_smul' := fun c z => by
        apply Subtype.ext
        change (riemannOp (leviCivitaConnection (I := I) g) (γ t)
            (c • (z : TangentSpace I (γ t))) u u) =
          c • riemannOp (leviCivitaConnection (I := I) g) (γ t)
            (z : TangentSpace I (γ t)) u u
        have hsmul := (riemannOp (leviCivitaConnection (I := I) g) (γ t)).map_smul c
          (z : TangentSpace I (γ t))
        have happ := congrArg
          (fun L : TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t) →L[ℝ]
              TangentSpace I (γ t) => L u u) hsmul
        simpa only [_root_.smul_apply] using happ }
  let vW : ι → W := fun i => ⟨V i t, hVperp i⟩
  have hLIW : LinearIndependent ℝ vW := by
    apply LinearIndependent.of_comp W.subtype
    change LinearIndependent ℝ (fun i => V i t)
    exact hLI
  have hcardW : Fintype.card ι = Module.finrank ℝ W :=
    hcard.trans hfinrankW.symm
  have hspanV : Submodule.span ℝ (Set.range vW) = ⊤ :=
    hLIW.span_eq_top_of_card_eq_finrank' hcardW
  let bV : Module.Basis ι ℝ W := Module.Basis.mk hLIW hspanV.ge
  have hbV (i : ι) : bV i = vW i := by
    simp only [bV, Module.Basis.coe_mk]
  let a : Matrix ι ι ℝ := fun i k => bV.repr (T (bV i)) k
  have hTexp (i : ι) :
      riemannOpFun (leviCivitaConnection (I := I) g) (γ t) (V i t) u u =
        ∑ k, a i k • V k t := by
    have hsum := bV.sum_repr (T (bV i))
    have hco := congrArg (fun z : W => (z : TangentSpace I (γ t))) hsum
    symm at hco
    calc
      riemannOpFun (leviCivitaConnection (I := I) g) (γ t) (V i t) u u =
          (T (bV i) : TangentSpace I (γ t)) := by rw [hbV]; rfl
      _ = ∑ k, bV.repr (T (bV i)) k • (bV k : TangentSpace I (γ t)) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hco
      _ = ∑ k, a i k • V k t := by simp only [a, hbV, vW]
  let G := Gram.curveGram (I := I) g γ V t
  have hC : curveCurvGram (I := I) g γ V t = a * G := by
    ext i j
    simp only [curveCurvGram, G, Gram.curveGram, Matrix.of_apply, Matrix.mul_apply]
    simp only [DifferentialGeometry.Geometry.Curvature.riemannOp_apply_fun]
    rw [huvel, hTexp i, map_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [JacobiRiccati.bilin_smul_left]
  have hdet : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (curveGram_det_pos (I := I) g γ V t hLI))
  have hmatV : LinearMap.toMatrix bV bV T = aᵀ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply]
  have htraceA : trace a = LinearMap.trace ℝ W T := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bV T, hmatV, Matrix.trace_transpose]
  have hEperp' (i : Fin (Module.finrank ℝ E - 1)) : g.inner (γ t) u (e i) = 0 := by
    rw [g.symm (γ t) u (e i)]
    exact hEperp i
  let eW : Fin (Module.finrank ℝ E - 1) → W := fun i => ⟨e i, hEperp' i⟩
  have hLIe : LinearIndependent ℝ e := linIndep_of_ortho (I := I) g (γ t) e hON
  have hLIeW : LinearIndependent ℝ eW := by
    apply LinearIndependent.of_comp W.subtype
    change LinearIndependent ℝ e
    exact hLIe
  have hcardE : Fintype.card (Fin (Module.finrank ℝ E - 1)) =
      Module.finrank ℝ W := by
    rw [Fintype.card_fin, hfinrankW]
  have hspanE : Submodule.span ℝ (Set.range eW) = ⊤ :=
    hLIeW.span_eq_top_of_card_eq_finrank' hcardE
  let bE : Module.Basis (Fin (Module.finrank ℝ E - 1)) ℝ W :=
    Module.Basis.mk hLIeW hspanE.ge
  have hbE (i : Fin (Module.finrank ℝ E - 1)) : bE i = eW i := by
    simp only [bE, Module.Basis.coe_mk]
  have hrepr (z : W) (i : Fin (Module.finrank ℝ E - 1)) :
      bE.repr z i = g.inner (γ t) (z : TangentSpace I (γ t)) (e i) := by
    have hsum := bE.sum_repr z
    have hsumE := congrArg (fun q : W => (q : TangentSpace I (γ t))) hsum
    have hsumE' : ∑ j, bE.repr z j • (bE j : TangentSpace I (γ t)) =
        (z : TangentSpace I (γ t)) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hsumE
    have hpair := congrArg
      (fun q : TangentSpace I (γ t) => g.inner (γ t) q (e i)) hsumE'
    change g.inner (γ t)
        (∑ j, bE.repr z j • (bE j : TangentSpace I (γ t))) (e i) =
      g.inner (γ t) (z : TangentSpace I (γ t)) (e i) at hpair
    rw [map_sum_apply] at hpair
    rw [Finset.sum_eq_single i] at hpair
    · rw [hbE i] at hpair
      change g.inner (γ t) (bE.repr z i • e i) (e i) =
        g.inner (γ t) (z : TangentSpace I (γ t)) (e i) at hpair
      rw [JacobiRiccati.bilin_smul_left (β := g.inner (γ t)), hON i i,
        ite_eq_left rfl, mul_one] at hpair
      exact hpair
    · intro j _ hji
      rw [hbE j]
      change g.inner (γ t) (bE.repr z j • e j) (e i) = 0
      rw [JacobiRiccati.bilin_smul_left (β := g.inner (γ t)), hON j i,
        ite_eq_right (by simpa using hji), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have htraceE : LinearMap.trace ℝ W T =
      ∑ i : Fin (Module.finrank ℝ E - 1),
        g.inner (γ t)
          (riemannOp (leviCivitaConnection (I := I) g) (γ t) (e i) u u) (e i) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bE T]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, hbE]
    rfl
  calc
    trace (G⁻¹ * curveCurvGram (I := I) g γ V t) = trace a := by
      rw [hC]
      exact DifferentialGeometry.Analysis.trace_inv_mul_conj G a hdet
    _ = LinearMap.trace ℝ W T := htraceA
    _ = ∑ i : Fin (Module.finrank ℝ E - 1),
        g.inner (γ t)
          (riemannOp (leviCivitaConnection (I := I) g) (γ t) (e i) u u) (e i) := htraceE
    _ = ricciTensor (I := I) g (γ t) u u :=
      by
        simpa only [riemannOp_apply_fun] using
          BonnetMyers.ricci_eq_sum_perp
            (I := I) g (γ t) u hu e hON hEperp

omit [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem shape_trace_model
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (u : TangentSpace I (γ t))
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hu : 0 < g.inner (γ t) u u)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0) :
    ∃ B : Matrix (Fin (Module.finrank ℝ E - 1))
        (Fin (Module.finrank ℝ E - 1)) ℝ,
      B.IsSymm ∧
      curveMean (I := I) g γ V t = trace B ∧
      trace ((curveShape (I := I) g γ V t) ^ 2) = trace (B ^ 2) ∧
      ∀ c : ℝ, (B = c • (1 : Matrix (Fin (Module.finrank ℝ E - 1))
          (Fin (Module.finrank ℝ E - 1)) ℝ) ↔
        curveShape (I := I) g γ V t = c • (1 : Matrix ι ι ℝ)) := by
  classical
  obtain ⟨a, hDV⟩ := exists_deriv_coeff (I := I) g γ V t u hcard hu
    hVperp hDVperp hLI
  have hshape := shape_eq_coeff (I := I) g γ V t a hDV hLI hW
  let φ : TangentSpace I (γ t) →ₗ[ℝ] ℝ := (g.inner (γ t) u).toLinearMap
  let W : Submodule ℝ (TangentSpace I (γ t)) := LinearMap.ker φ
  have hφu : 0 < φ u := hu
  have hφsurj : Function.Surjective φ := by
    intro c
    refine ⟨(c / φ u) • u, ?_⟩
    calc
      φ ((c / φ u) • u) = (c / φ u) • φ u := φ.map_smul (c / φ u) u
      _ = c := by
        rw [smul_eq_mul]
        exact div_mul_cancel₀ c hφu.ne'
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφsurj
  have hfrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [hrange]
    simp
  have hfinrankW : Module.finrank ℝ W = Module.finrank ℝ E - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfrange] at hsum
    have htangent : Module.finrank ℝ (TangentSpace I (γ t)) = Module.finrank ℝ E := rfl
    rw [htangent] at hsum
    have : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.ker φ) := rfl
    rw [this]
    omega
  let vW : ι → W := fun i => ⟨V i t, hVperp i⟩
  let dW : ι → W := fun i =>
    ⟨covDerivAlong (I := I) g γ (V i) t, hDVperp i⟩
  have hLIW : LinearIndependent ℝ vW := by
    apply LinearIndependent.of_comp W.subtype
    change LinearIndependent ℝ (fun i => V i t)
    exact hLI
  have hcardW : Fintype.card ι = Module.finrank ℝ W :=
    hcard.trans hfinrankW.symm
  have hspanV : Submodule.span ℝ (Set.range vW) = ⊤ :=
    hLIW.span_eq_top_of_card_eq_finrank' hcardW
  let bV : Module.Basis ι ℝ W := Module.Basis.mk hLIW hspanV.ge
  have hbV (i : ι) : bV i = vW i := by
    simp only [bV, Module.Basis.coe_mk]
  let A : W →ₗ[ℝ] W := bV.constr ℝ dW
  have hAbV (i : ι) : A (bV i) = dW i := by
    simp only [A, Module.Basis.constr_basis]
  have hdW (i : ι) : dW i = ∑ k, a i k • bV k := by
    apply Subtype.ext
    simpa only [dW, hbV, vW, Submodule.coe_sum,
      Submodule.coe_smul_of_tower] using hDV i
  have hmatV : LinearMap.toMatrix bV bV A = aᵀ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hAbV, hdW]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Matrix.transpose_apply]
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · change a j i * (Finsupp.single i (1 : ℝ)) i = a j i
      rw [Finsupp.single_eq_same, mul_one]
    · intro k _ hki
      change a j k * (Finsupp.single k (1 : ℝ)) i = 0
      rw [Finsupp.single_eq_of_ne hki.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun z =>
        { toFun := fun w => g.inner (γ t) (z : TangentSpace I (γ t))
            (w : TangentSpace I (γ t))
          map_add' := fun w w' => (g.inner (γ t) (z : TangentSpace I (γ t))).map_add
            (w : TangentSpace I (γ t)) (w' : TangentSpace I (γ t))
          map_smul' := fun c w => (g.inner (γ t) (z : TangentSpace I (γ t))).map_smul c
            (w : TangentSpace I (γ t)) }
      map_add' := fun z z' => by
        ext w
        change g.inner (γ t)
            ((z : TangentSpace I (γ t)) + (z' : TangentSpace I (γ t)))
            (w : TangentSpace I (γ t)) =
          g.inner (γ t) (z : TangentSpace I (γ t)) (w : TangentSpace I (γ t)) +
            g.inner (γ t) (z' : TangentSpace I (γ t)) (w : TangentSpace I (γ t))
        have hadd := (g.inner (γ t)).map_add
          (z : TangentSpace I (γ t)) (z' : TangentSpace I (γ t))
        have happ := congrArg
          (fun L : TangentSpace I (γ t) →L[ℝ] ℝ => L (w : TangentSpace I (γ t))) hadd
        simpa only [_root_.add_apply] using happ
      map_smul' := fun c z => by
        ext w
        change g.inner (γ t) (c • (z : TangentSpace I (γ t)))
            (w : TangentSpace I (γ t)) =
          c • g.inner (γ t) (z : TangentSpace I (γ t)) (w : TangentSpace I (γ t))
        have hsmul := (g.inner (γ t)).map_smul c (z : TangentSpace I (γ t))
        have happ := congrArg
          (fun L : TangentSpace I (γ t) →L[ℝ] ℝ => L (w : TangentSpace I (γ t))) hsmul
        simpa only [_root_.smul_apply] using happ }
  have hq (z w : W) : q z w =
      g.inner (γ t) (z : TangentSpace I (γ t)) (w : TangentSpace I (γ t)) := rfl
  let qA : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun z => (q z).comp A
      map_add' := fun z z' => by
        ext w
        exact congrArg (fun L : W →ₗ[ℝ] ℝ => L (A w)) (q.map_add z z')
      map_smul' := fun c z => by
        ext w
        exact congrArg (fun L : W →ₗ[ℝ] ℝ => L (A w)) (q.map_smul c z) }
  have hself : q.comp A = qA := by
    apply bV.ext
    intro i
    apply bV.ext
    intro j
    change q (A (bV i)) (bV j) = q (bV i) (A (bV j))
    rw [hAbV i, hAbV j]
    rw [hq, hq, hbV, hbV]
    change g.inner (γ t) (covDerivAlong (I := I) g γ (V i) t) (V j t) =
      g.inner (γ t) (V i t) (covDerivAlong (I := I) g γ (V j) t)
    exact sub_eq_zero.mp (hW i j)
  have hsymm (z w : W) : q (A z) w = q z (A w) := by
    have h := congrArg (fun L : W →ₗ[ℝ] W →ₗ[ℝ] ℝ => L z w) hself
    exact h
  have hEperp' (i : Fin (Module.finrank ℝ E - 1)) :
      g.inner (γ t) u (e i) = 0 := by
    rw [g.symm (γ t) u (e i)]
    exact hEperp i
  let eW : Fin (Module.finrank ℝ E - 1) → W := fun i => ⟨e i, hEperp' i⟩
  have hLIe : LinearIndependent ℝ e := linIndep_of_ortho (I := I) g (γ t) e hON
  have hLIeW : LinearIndependent ℝ eW := by
    apply LinearIndependent.of_comp W.subtype
    change LinearIndependent ℝ e
    exact hLIe
  have hcardE : Fintype.card (Fin (Module.finrank ℝ E - 1)) =
      Module.finrank ℝ W := by
    rw [Fintype.card_fin, hfinrankW]
  have hspanE : Submodule.span ℝ (Set.range eW) = ⊤ :=
    hLIeW.span_eq_top_of_card_eq_finrank' hcardE
  let bE : Module.Basis (Fin (Module.finrank ℝ E - 1)) ℝ W :=
    Module.Basis.mk hLIeW hspanE.ge
  have hbE (i : Fin (Module.finrank ℝ E - 1)) : bE i = eW i := by
    simp only [bE, Module.Basis.coe_mk]
  have hrepr (z : W) (i : Fin (Module.finrank ℝ E - 1)) :
      bE.repr z i = g.inner (γ t) (z : TangentSpace I (γ t)) (e i) := by
    have hsum := bE.sum_repr z
    have hsumE := congrArg (fun w : W => (w : TangentSpace I (γ t))) hsum
    have hsumE' : ∑ j, bE.repr z j • (bE j : TangentSpace I (γ t)) =
        (z : TangentSpace I (γ t)) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hsumE
    have hpair := congrArg
      (fun w : TangentSpace I (γ t) => g.inner (γ t) w (e i)) hsumE'
    change g.inner (γ t)
        (∑ j, bE.repr z j • (bE j : TangentSpace I (γ t))) (e i) =
      g.inner (γ t) (z : TangentSpace I (γ t)) (e i) at hpair
    rw [map_sum_apply] at hpair
    rw [Finset.sum_eq_single i] at hpair
    · rw [hbE i] at hpair
      change g.inner (γ t) (bE.repr z i • e i) (e i) =
        g.inner (γ t) (z : TangentSpace I (γ t)) (e i) at hpair
      rw [JacobiRiccati.bilin_smul_left (β := g.inner (γ t)), hON i i,
        ite_eq_left rfl, mul_one] at hpair
      exact hpair
    · intro j _ hji
      rw [hbE j]
      change g.inner (γ t) (bE.repr z j • e j) (e i) = 0
      rw [JacobiRiccati.bilin_smul_left (β := g.inner (γ t)), hON j i,
        ite_eq_right (by simpa using hji), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let B : Matrix (Fin (Module.finrank ℝ E - 1))
      (Fin (Module.finrank ℝ E - 1)) ℝ := LinearMap.toMatrix bE bE A
  have hBsymm : B.IsSymm := by
    rw [Matrix.IsSymm.ext_iff]
    intro i j
    simp only [B, LinearMap.toMatrix_apply]
    rw [hrepr, hrepr, hbE i, hbE j]
    calc
      g.inner (γ t) (A (eW i) : TangentSpace I (γ t)) (e j) =
          g.inner (γ t) (e i) (A (eW j) : TangentSpace I (γ t)) := by
        have h := hsymm (eW i) (eW j)
        rw [hq, hq] at h
        change g.inner (γ t) (A (eW i) : TangentSpace I (γ t))
            (eW j : TangentSpace I (γ t)) =
          g.inner (γ t) (eW i : TangentSpace I (γ t))
            (A (eW j) : TangentSpace I (γ t)) at h
        exact h
      _ = g.inner (γ t) (A (eW j) : TangentSpace I (γ t)) (e i) :=
        g.symm (γ t) _ _
  have hshapeM : curveShape (I := I) g γ V t = LinearMap.toMatrix bV bV A := by
    rw [hshape, hmatV]
  have hmean : curveMean (I := I) g γ V t = trace B := by
    calc
      curveMean (I := I) g γ V t = trace (LinearMap.toMatrix bV bV A) := by
        rw [curveMean, hshapeM]
      _ = LinearMap.trace ℝ W A :=
        (LinearMap.trace_eq_matrix_trace ℝ bV A).symm
      _ = trace (LinearMap.toMatrix bE bE A) :=
        LinearMap.trace_eq_matrix_trace ℝ bE A
      _ = trace B := rfl
  have hsq : trace ((curveShape (I := I) g γ V t) ^ 2) = trace (B ^ 2) := by
    calc
      trace ((curveShape (I := I) g γ V t) ^ 2) =
          trace (LinearMap.toMatrix bV bV (A.comp A)) := by
        rw [hshapeM, pow_two, LinearMap.toMatrix_comp bV bV bV A A]
      _ = LinearMap.trace ℝ W (A.comp A) :=
        (LinearMap.trace_eq_matrix_trace ℝ bV (A.comp A)).symm
      _ = trace (LinearMap.toMatrix bE bE (A.comp A)) :=
        LinearMap.trace_eq_matrix_trace ℝ bE (A.comp A)
      _ = trace (B ^ 2) := by
        simp only [B, pow_two, LinearMap.toMatrix_comp bE bE bE A A]
  refine ⟨B, hBsymm, hmean, hsq, fun c => ?_⟩
  constructor
  · intro hB
    have hA : A = c • (1 : W →ₗ[ℝ] W) := by
      apply (LinearMap.toMatrix bE bE).injective
      simpa only [B, map_smul, LinearMap.toMatrix_one] using hB
    rw [hshapeM, hA]
    simp only [map_smul, LinearMap.toMatrix_one]
  · intro hshapeC
    have hA : A = c • (1 : W →ₗ[ℝ] W) := by
      apply (LinearMap.toMatrix bV bV).injective
      rw [← hshapeM]
      simpa only [map_smul, LinearMap.toMatrix_one] using hshapeC
    simp only [B, hA, map_smul, LinearMap.toMatrix_one]

omit [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem mean_sq_le_shape
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (u : TangentSpace I (γ t))
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hu : 0 < g.inner (γ t) u u)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0) :
    (curveMean (I := I) g γ V t) ^ 2 ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        trace ((curveShape (I := I) g γ V t) ^ 2) := by
  obtain ⟨B, hBsymm, hmean, hsq, _⟩ := shape_trace_model
    (I := I) g γ V t u hcard hu hVperp hDVperp hLI hW e hON hEperp
  have hineq := DifferentialGeometry.Analysis.trace_sq_le_mul B hBsymm
  rw [hmean, hsq]
  simpa only [Fintype.card_fin] using hineq

omit [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem mean_sq_eq_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (u : TangentSpace I (γ t))
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hu : 0 < g.inner (γ t) u u)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0) :
    (curveMean (I := I) g γ V t) ^ 2 =
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
          trace ((curveShape (I := I) g γ V t) ^ 2) ↔
      curveShape (I := I) g γ V t =
        (curveMean (I := I) g γ V t /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) • (1 : Matrix ι ι ℝ) := by
  let : Nonempty (Fin (Module.finrank ℝ E - 1)) := ⟨⟨0, hd⟩⟩
  obtain ⟨B, hBsymm, hmean, hsq, hscalar⟩ := shape_trace_model
    (I := I) g γ V t u hcard hu hVperp hDVperp hLI hW e hON hEperp
  constructor
  · intro heq
    have hBeq : (trace B) ^ 2 =
        (Fintype.card (Fin (Module.finrank ℝ E - 1)) : ℝ) * trace (B ^ 2) := by
      simpa only [hmean, hsq, Fintype.card_fin] using heq
    have hBscalar :=
      (DifferentialGeometry.Analysis.trace_sq_eq_iff B hBsymm).mp hBeq
    apply (hscalar (curveMean (I := I) g γ V t /
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ))).mp
    simpa only [hmean, Fintype.card_fin] using hBscalar
  · intro hshapeScalar
    have hBscalar := (hscalar (curveMean (I := I) g γ V t /
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ))).mpr hshapeScalar
    have hBeq :=
      (DifferentialGeometry.Analysis.trace_sq_eq_iff B hBsymm).mpr (by
        simpa only [hmean, Fintype.card_fin] using hBscalar)
    simpa only [hmean, hsq, Fintype.card_fin] using hBeq

omit [SigmaCompactSpace M] in
theorem mean_riccati_le
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t q a : ℝ)
    (u : TangentSpace I (γ t))
    (huvel : ParallelTransport.curveVelocity (I := I) γ t = u)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (ha : 0 < a)
    (hu : g.inner (γ t) u u = a ^ 2)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    HasDerivAt (curveMean (I := I) g γ V)
        (-trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
            curveCurvGram (I := I) g γ V t) -
          trace ((curveShape (I := I) g γ V t) ^ 2)) t ∧
      -trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
          curveCurvGram (I := I) g γ V t) -
        trace ((curveShape (I := I) g γ V t) ^ 2) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (q * a) ^ 2 -
        (curveMean (I := I) g γ V t) ^ 2 /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
  have hupos : 0 < g.inner (γ t) u u := by
    rw [hu]
    positivity
  have hderiv := hasDerivAt_mean_perp (I := I) hn g γ V t u hcard hupos
    hVperp hDVperp hγ hVdiff hDVdiff hLI hW hJ
  refine ⟨hderiv, ?_⟩
  have hcurv := curvTrace_eq_ricci (I := I) g γ V t u huvel hcard hupos
    hVperp hLI e hON hEperp
  have hshape := mean_sq_le_shape (I := I) g γ V t u hcard hupos hVperp
    hDVperp hLI hW e hON hEperp
  have hric := hRic (γ t) u
  rw [hu] at hric
  have hdR : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hshapeDiv :
      (curveMean (I := I) g γ V t) ^ 2 /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≤
        trace ((curveShape (I := I) g γ V t) ^ 2) := by
    rw [div_le_iff₀ hdR]
    simpa only [mul_comm] using hshape
  rw [hcurv]
  nlinarith

omit [SigmaCompactSpace M] in
theorem mean_riccati_eq_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t q a : ℝ)
    (u : TangentSpace I (γ t))
    (huvel : ParallelTransport.curveVelocity (I := I) γ t = u)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (ha : 0 < a)
    (hu : g.inner (γ t) u u = a ^ 2)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    -trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t) -
          trace ((curveShape (I := I) g γ V t) ^ 2) =
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (q * a) ^ 2 -
          (curveMean (I := I) g γ V t) ^ 2 /
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) ↔
      ricciTensor (I := I) g (γ t) u u =
          -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (q * a) ^ 2) ∧
        curveShape (I := I) g γ V t =
          (curveMean (I := I) g γ V t /
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) • (1 : Matrix ι ι ℝ) := by
  have hupos : 0 < g.inner (γ t) u u := by
    rw [hu]
    positivity
  have hcurv := curvTrace_eq_ricci (I := I) g γ V t u huvel hcard hupos
    hVperp hLI e hON hEperp
  have hshape := mean_sq_le_shape (I := I) g γ V t u hcard hupos hVperp
    hDVperp hLI hW e hON hEperp
  have hshapeEq := mean_sq_eq_iff (I := I) g γ V t u hcard hd hupos hVperp
    hDVperp hLI hW e hON hEperp
  have hric := hRic (γ t) u
  rw [hu] at hric
  have hdR : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hshapeDiv :
      (curveMean (I := I) g γ V t) ^ 2 /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≤
        trace ((curveShape (I := I) g γ V t) ^ 2) := by
    rw [div_le_iff₀ hdR]
    simpa only [mul_comm] using hshape
  constructor
  · intro heq
    rw [hcurv] at heq
    have hricEq : ricciTensor (I := I) g (γ t) u u =
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (q * a) ^ 2) := by
      nlinarith
    have hshapeDivEq :
        (curveMean (I := I) g γ V t) ^ 2 /
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) =
          trace ((curveShape (I := I) g γ V t) ^ 2) := by
      nlinarith
    have hshapeEq' :
        (curveMean (I := I) g γ V t) ^ 2 =
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
            trace ((curveShape (I := I) g γ V t) ^ 2) := by
      rw [div_eq_iff hdR.ne'] at hshapeDivEq
      simpa only [mul_comm] using hshapeDivEq
    exact ⟨hricEq, hshapeEq.mp hshapeEq'⟩
  · rintro ⟨hricEq, hshapeScalar⟩
    have hshapeEq' := hshapeEq.mpr hshapeScalar
    have hshapeDivEq :
        (curveMean (I := I) g γ V t) ^ 2 /
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) =
          trace ((curveShape (I := I) g γ V t) ^ 2) := by
      rw [div_eq_iff hdR.ne']
      simpa only [mul_comm] using hshapeEq'
    rw [hcurv, hricEq, hshapeDivEq]
    ring




end DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati

end
