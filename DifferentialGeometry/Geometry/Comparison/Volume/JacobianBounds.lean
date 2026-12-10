module

public import DifferentialGeometry.Analysis.Matrix.RayleighDeterminant
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import DifferentialGeometry.Geometry.Comparison.Volume.Radial.JacobiScaling
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

@[expose] public section


noncomputable section

open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume




open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.Integration.Measure.Chart

section MatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sqrt_det_le_of_entry_bound
    {A : Matrix ι ι ℝ} {C : ℝ}
    (hdet_nonneg : 0 ≤ A.det)
    (hentry : ∀ i j, |A i j| ≤ C) :
    Real.sqrt A.det ≤
      Real.sqrt (((Fintype.card ι).factorial : ℝ) * C ^ Fintype.card ι) := by
  have hdet_abs :
      AbsoluteValue.abs A.det ≤
        (Fintype.card ι).factorial • C ^ Fintype.card ι :=
    Matrix.det_le (abv := AbsoluteValue.abs) (x := C) hentry
  have hdet_le :
      A.det ≤ ((Fintype.card ι).factorial : ℝ) * C ^ Fintype.card ι := by
    rw [AbsoluteValue.abs_apply, abs_of_nonneg hdet_nonneg, nsmul_eq_mul] at hdet_abs
    exact hdet_abs
  exact Real.sqrt_le_sqrt hdet_le

end MatrixBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance JacobianBounds.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section NormalChart

variable [I.Boundaryless] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
lemma radialEntry_le_of_length_bound
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {B : ℝ}
    (hB : 0 ≤ B)
    (hJ : ∀ i : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) ≤ B) :
    ∀ i j : Fin (Module.finrank ℝ E),
      |radialJacobiGram (I := I) g p x i j| ≤ B * B := by
  intro i j
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := I) g
    (expMap (I := I) g p (show TangentSpace I p from x))
    (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
    (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1)
  rw [radialJacobiGram_apply]
  exact hcs.trans (mul_le_mul (hJ i) (hJ j) (Real.sqrt_nonneg _) hB)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
lemma radialJacobiGram_quadratic
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (v : Fin (Module.finrank ℝ E) → ℝ) :
    dotProduct v (Matrix.mulVec (radialJacobiGram (I := I) g p x) v) =
      g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (∑ i, v i • Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (∑ i, v i • Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) := by
  let q : M := expMap (I := I) g p (show TangentSpace I p from x)
  let J : Fin (Module.finrank ℝ E) → TangentSpace I q :=
    fun i => Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1
  have hleft :
      dotProduct v (Matrix.mulVec (radialJacobiGram (I := I) g p x) v) =
        ∑ i, ∑ j, v i * (g.inner q (J i) (J j) * v j) := by
    simp only [dotProduct, Matrix.mulVec, radialJacobiGram_apply, q, J]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hright :
      g.inner q (∑ i, v i • J i) (∑ i, v i • J i) =
        ∑ i, ∑ j, v i * (g.inner q (J i) (J j) * v j) := by
    change
      g.inner q (∑ i, v i • J i) (∑ j, v j • J j) =
        ∑ i, ∑ j, v i * (g.inner q (J i) (J j) * v j)
    rw [map_sum (g.inner q) (fun i => v i • J i) Finset.univ]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsecond :
        g.inner q (J i) (∑ j, v j • J j) =
          ∑ j, g.inner q (J i) (v j • J j) :=
      map_sum (g.inner q (J i)) (fun j => v j • J j) Finset.univ
    rw [map_smul (g.inner q), smul_apply, smul_eq_mul]
    rw [hsecond, Finset.mul_sum]
    simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  change dotProduct v (Matrix.mulVec (radialJacobiGram (I := I) g p x) v) =
    g.inner q (∑ i, v i • J i) (∑ i, v i • J i)
  rw [hleft, hright]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma normalDensity_le_of_radial_entry_bound
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {C : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hentry : ∀ i j : Fin (Module.finrank ℝ E),
      |radialJacobiGram (I := I) g p x i j| ≤ C) :
    normalChartDensity (I := I) g p x ≤
      Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
        C ^ Module.finrank ℝ E) := by
  have hdet_pos_normal :
      0 < (normalGramMatrix (I := I) g p x).det := by
    simpa [normalGramMatrix] using
      DifferentialGeometry.Analysis.Integration.Measure.Parametric.paramGramMatrix_det_pos
        (I := I) g (NormalCoordinates.expMapDiffeo (I := I) g p) hxsrc
  have hdet_nonneg :
      0 ≤ (radialJacobiGram (I := I) g p x).det := by
    have hdet_pos : 0 < (radialJacobiGram (I := I) g p x).det := by
      rw [← normalGram_radialMat (I := I) g p hxsrc hxrad]
      exact hdet_pos_normal
    exact hdet_pos.le
  rw [normalDensity_radial (I := I) g p hxsrc hxrad]
  simpa [Fintype.card_fin] using
    sqrt_det_le_of_entry_bound
      (ι := Fin (Module.finrank ℝ E))
      (A := radialJacobiGram (I := I) g p x)
      (C := C) hdet_nonneg hentry

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma normalDensity_le_of_radial_length_bound
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {B : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hB : 0 ≤ B)
    (hJ : ∀ i : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) ≤ B) :
    normalChartDensity (I := I) g p x ≤
      Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
        (B * B) ^ Module.finrank ℝ E) :=
  normalDensity_le_of_radial_entry_bound
    (I := I) g p hxsrc hxrad
    (radialEntry_le_of_length_bound (I := I) g p x hB hJ)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma density_le_gronwall
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {K b B : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hBnn : 0 ≤ B) (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hG : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)))) 1 ≤ B) :
    normalChartDensity (I := I) g p x ≤
      Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
        (B * B) ^ Module.finrank ℝ E) :=
  normalDensity_le_of_radial_length_bound
    (I := I) g p hxsrc hxrad hBnn
    (Radial.radialJacobi_fin_le (I := I) g p x hK hb h1b hγ hcard F hpar hON
      hFdiff hJdiff hDJdiff hODE hG)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_le_gronwall_of_initial_bound
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {K b A B : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hBnn : 0 ≤ B) (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hinit : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    normalChartDensity (I := I) g p x ≤
      Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
        (B * B) ^ Module.finrank ℝ E) :=
  normalDensity_le_of_radial_length_bound
    (I := I) g p hxsrc hxrad hBnn
    (Radial.radialJacobi_fin_le_of_initial_bound (I := I) g p x hK hb h1b hγ hcard F
      hpar hON hFdiff hJdiff hDJdiff hODE hinit hmodel)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_le_gronwall_of_deriv_eq
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {K b A B : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hBnn : 0 ≤ B) (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderiv : ∀ k : Fin (Module.finrank ℝ E),
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0 : E) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    normalChartDensity (I := I) g p x ≤
      Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
        (B * B) ^ Module.finrank ℝ E) :=
  normalDensity_le_of_radial_length_bound
    (I := I) g p hxsrc hxrad hBnn
    (Radial.radialJacobi_fin_le_of_deriv_eq (I := I) g p x hK hb h1b hγ hcard F
      hpar hON hFdiff hJdiff hDJdiff hODE hderiv hbasis hmodel)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_le_gronwall_of_radius_deriv
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {r K b A B : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hBnn : 0 ≤ B) (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hxsmall : ‖x‖ < r)
    (hbasisSmall : ∀ k : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    normalChartDensity (I := I) g p x ≤
      Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
        (B * B) ^ Module.finrank ℝ E) :=
  normalDensity_le_of_radial_length_bound
    (I := I) g p hxsrc hxrad hBnn
    (Radial.radialJacobi_fin_le_of_radius_deriv (I := I) g p x hK hb h1b hγ hcard F
      hpar hON hFdiff hJdiff hDJdiff hODE hderivRadius hxsmall hbasisSmall
      hbasis hmodel)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_le_gronwall_of_scaled_radius
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {a r K b A B : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hBnn : 0 ≤ B) (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Set.Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hxsmall : ‖x‖ < r)
    (hscaledSmall : ∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r)
    (hinit : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B) :
    normalChartDensity (I := I) g p x ≤
      Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
        (B * B) ^ Module.finrank ℝ E) :=
  normalDensity_le_of_radial_length_bound
    (I := I) g p hxsrc hxrad hBnn
    (Radial.radialJacobi_fin_le_of_scaled_radius (I := I) g p x ha hK hb h1b hγ hcard F
      hpar hON hFdiff hJdiff hDJdiff hODE hderivRadius hxsmall hscaledSmall
      hinit hmodel hxrad)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_normalChartDensity_le_of_curvature_bound_at
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b A B : ℝ}, 0 ≤ B → 0 < a → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Set.Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      (∀ t ∈ Set.Icc (0 : ℝ) b,
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) →
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B →
      normalChartDensity (I := I) g p x ≤
        Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
          (B * B) ^ Module.finrank ℝ E) := by
  obtain ⟨r, hr, hfin⟩ := Radial.exists_radius_radialJacobi_basis_sqrt_inner_le_at_one (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b A B hBnn ha hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hxsrc hxrad hγ ι _ _ _ hcard F hpar hON hFdiff hinit hmodel
  let : Fintype ι := ‹Fintype ι›
  let : DecidableEq ι := ‹DecidableEq ι›
  let : Nonempty ι := ‹Nonempty ι›
  exact normalDensity_le_of_radial_length_bound (I := I) g p hxsrc hxrad hBnn
    (hfin x hx ha hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
      hγ hcard F hpar hON hFdiff hinit hmodel hxrad)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_dens_le_rm04
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b A B : ℝ}, 0 ≤ B → 0 < a → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Set.Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) →
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B →
      normalChartDensity (I := I) g p x ≤
        Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
          (B * B) ^ Module.finrank ℝ E) := by
  obtain ⟨r, hr, h⟩ := exists_normalChartDensity_le_of_curvature_bound_at (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b A B hBnn ha hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hxsrc hxrad hγ ι _ _ _ hcard F hpar hON hFdiff hinit hmodel
  exact h x hx hBnn ha hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm hxsrc hxrad
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hinit hmodel

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma radialJacobiGram_posDef
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    (radialJacobiGram (I := I) g p x).PosDef := by
  rw [← normalGram_radialMat (I := I) g p hxsrc hxrad]
  exact DifferentialGeometry.Analysis.Integration.Measure.Parametric.paramGramMatrix_posDef
    (I := I) g (NormalCoordinates.expMapDiffeo (I := I) g p) hxsrc

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma normalDensity_ge_of_eigen_bound
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {a : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (ha : 0 ≤ a)
    (heig : ∀ i : Fin (Module.finrank ℝ E),
      a ≤ (radialJacobiGram_posDef (I := I) g p hxsrc hxrad).isHermitian.eigenvalues i) :
    Real.sqrt (a ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x := by
  rw [normalDensity_radial (I := I) g p hxsrc hxrad]
  simpa [Fintype.card_fin] using
    Matrix.sqrt_pow_le_sqrt_det
      (ι := Fin (Module.finrank ℝ E))
      (A := radialJacobiGram (I := I) g p x)
      (a := a)
      (radialJacobiGram_posDef (I := I) g p hxsrc hxrad).posSemidef
      ha heig

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma normalDensity_ge_of_rayleigh_bound
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {a : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (ha : 0 ≤ a)
    (hray : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      a ≤ RCLike.re (dotProduct (star ⇑v)
        (Matrix.mulVec (radialJacobiGram (I := I) g p x) ⇑v))) :
    Real.sqrt (a ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x := by
  rw [normalDensity_radial (I := I) g p hxsrc hxrad]
  simpa [Fintype.card_fin] using
    Matrix.sqrt_pow_le_sqrt_det_of_rayleigh
      (ι := Fin (Module.finrank ℝ E))
      (A := radialJacobiGram (I := I) g p x)
      (a := a)
      (radialJacobiGram_posDef (I := I) g p hxsrc hxrad).posSemidef
      ha hray

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma normalDensity_ge_of_combo_bound
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {a : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (ha : 0 ≤ a)
    (hcombo : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      a ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (∑ i, v i • Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (∑ i, v i • Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) :
    Real.sqrt (a ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x :=
  normalDensity_ge_of_rayleigh_bound (I := I) g p hxsrc hxrad ha
    (fun v hv => by
      have h := hcombo v hv
      rw [← radialJacobiGram_quadratic (I := I) g p x (⇑v)] at h
      simpa using h)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma normalDensity_ge_of_dir_bound
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {a : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (ha : 0 ≤ a)
    (hdir : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      a ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) :
    Real.sqrt (a ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x :=
  normalDensity_ge_of_combo_bound (I := I) g p hxsrc hxrad ha
    (fun v hv => by
      have h := hdir v hv
      rw [radialJacobi_one_sum (I := I) g p x (fun i => v i) hxrad] at h
      exact h)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_normalChartDensity_ge_of_curvature_bound_at
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b B : ℝ}, 0 < a → 0 ≤ B → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Set.Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      (∀ t ∈ Set.Icc (0 : ℝ) b,
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a * B ≤ Real.sqrt
            (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1) →
      Real.sqrt ((B ^ 2) ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x := by
  obtain ⟨r, hr, hdir⟩ := Radial.exists_radius_radialJacobi_directional_inner_ge_at_one (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b B ha hB hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hxsrc hxrad hγ ι _ _ _ hcard F hpar hON hFdiff hmodel
  let : Fintype ι := ‹Fintype ι›
  let : DecidableEq ι := ‹DecidableEq ι›
  let : Nonempty ι := ‹Nonempty ι›
  exact normalDensity_ge_of_dir_bound (I := I) g p hxsrc hxrad (sq_nonneg B)
    (hdir x hx ha hB hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
      hγ hcard F hpar hON hFdiff hmodel hxrad)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_dens_ge_rm04
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b B : ℝ}, 0 < a → 0 ≤ B → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Set.Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a * B ≤ Real.sqrt
            (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1) →
      Real.sqrt ((B ^ 2) ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x := by
  obtain ⟨r, hr, h⟩ := exists_normalChartDensity_ge_of_curvature_bound_at (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b B ha hB hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hxsrc hxrad hγ ι _ _ _ hcard F hpar hON hFdiff hmodel
  exact h x hx ha hB hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm hxsrc hxrad
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hmodel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_normalChartDensity_bounds_of_curvature_bound_at
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b A B : ℝ}, 0 ≤ B → 0 < a → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Set.Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      (∀ t ∈ Set.Icc (0 : ℝ) b,
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) →
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a * B ≤ Real.sqrt
            (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1) →
      Real.sqrt ((B ^ 2) ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x ∧
        normalChartDensity (I := I) g p x ≤
          Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            (B * B) ^ Module.finrank ℝ E) := by
  obtain ⟨rle, hrle, hle⟩ := exists_normalChartDensity_le_of_curvature_bound_at (I := I) g p
  obtain ⟨rge, hrge, hge⟩ := exists_normalChartDensity_ge_of_curvature_bound_at (I := I) g p
  refine ⟨min rle rge, lt_min hrle hrge, ?_⟩
  intro x hx a K R Vb b A B hBnn ha hK hVb hb0 hb1 h1b hsmallBasis hsmallDir
    hlaunch hKbound hRm hxsrc hxrad hγ ι _ _ _ hcard F hpar hON hFdiff
    hinit hmodelLe hmodelGe
  let : Fintype ι := ‹Fintype ι›
  let : DecidableEq ι := ‹DecidableEq ι›
  let : Nonempty ι := ‹Nonempty ι›
  have hxle : ‖x‖ < rle := lt_of_lt_of_le hx (min_le_left rle rge)
  have hxge : ‖x‖ < rge := lt_of_lt_of_le hx (min_le_right rle rge)
  have hsmallBasis_le :
      ∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < rle :=
    fun k => lt_of_lt_of_le (hsmallBasis k) (min_le_left rle rge)
  have hsmallDir_ge :
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < rge :=
    fun v hv => lt_of_lt_of_le (hsmallDir v hv) (min_le_right rle rge)
  have hupper :
      normalChartDensity (I := I) g p x ≤
        Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
          (B * B) ^ Module.finrank ℝ E) :=
    hle x hxle hBnn ha hK hVb hb0 hb1 h1b hsmallBasis_le hlaunch hKbound hRm
      hxsrc hxrad hγ hcard F hpar hON hFdiff hinit hmodelLe
  have hlower :
      Real.sqrt ((B ^ 2) ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x :=
    hge x hxge ha hBnn hK hVb hb0 hb1 h1b hsmallDir_ge hlaunch hKbound hRm
      hxsrc hxrad hγ hcard F hpar hON hFdiff hmodelGe
  exact ⟨hlower, hupper⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_normalChartDensity_pair_bounds_of_curvature_bound_at
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b A Blo Bhi : ℝ}, 0 ≤ Blo → 0 ≤ Bhi →
      0 < a → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Set.Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      (∀ t ∈ Set.Icc (0 : ℝ) b,
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) →
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * Bhi →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a * Blo ≤ Real.sqrt
            (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1) →
      Real.sqrt ((Blo ^ 2) ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x ∧
        normalChartDensity (I := I) g p x ≤
          Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            (Bhi * Bhi) ^ Module.finrank ℝ E) := by
  obtain ⟨rle, hrle, hle⟩ := exists_normalChartDensity_le_of_curvature_bound_at (I := I) g p
  obtain ⟨rge, hrge, hge⟩ := exists_normalChartDensity_ge_of_curvature_bound_at (I := I) g p
  refine ⟨min rle rge, lt_min hrle hrge, ?_⟩
  intro x hx a K R Vb b A Blo Bhi hBlo hBhi ha hK hVb hb0 hb1 h1b
    hsmallBasis hsmallDir hlaunch hKbound hRm hxsrc hxrad hγ ι _ _ _ hcard F
    hpar hON hFdiff hinit hmodelLe hmodelGe
  let : Fintype ι := ‹Fintype ι›
  let : DecidableEq ι := ‹DecidableEq ι›
  let : Nonempty ι := ‹Nonempty ι›
  have hxle : ‖x‖ < rle := lt_of_lt_of_le hx (min_le_left rle rge)
  have hxge : ‖x‖ < rge := lt_of_lt_of_le hx (min_le_right rle rge)
  have hsmallBasis_le :
      ∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < rle :=
    fun k => lt_of_lt_of_le (hsmallBasis k) (min_le_left rle rge)
  have hsmallDir_ge :
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < rge :=
    fun v hv => lt_of_lt_of_le (hsmallDir v hv) (min_le_right rle rge)
  have hupper :
      normalChartDensity (I := I) g p x ≤
        Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
          (Bhi * Bhi) ^ Module.finrank ℝ E) :=
    hle x hxle hBhi ha hK hVb hb0 hb1 h1b hsmallBasis_le hlaunch hKbound hRm
      hxsrc hxrad hγ hcard F hpar hON hFdiff hinit hmodelLe
  have hlower :
      Real.sqrt ((Blo ^ 2) ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x :=
    hge x hxge ha hBlo hK hVb hb0 hb1 h1b hsmallDir_ge hlaunch hKbound hRm
      hxsrc hxrad hγ hcard F hpar hON hFdiff hmodelGe
  exact ⟨hlower, hupper⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_dens_two_rm04
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b A B : ℝ}, 0 ≤ B → 0 < a → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Set.Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) →
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a * B ≤ Real.sqrt
            (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1) →
      Real.sqrt ((B ^ 2) ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p x ∧
        normalChartDensity (I := I) g p x ≤
          Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            (B * B) ^ Module.finrank ℝ E) := by
  obtain ⟨r, hr, h⟩ := exists_normalChartDensity_bounds_of_curvature_bound_at (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b A B hBnn ha hK hVb hb0 hb1 h1b hsmallBasis hsmallDir
    hlaunch hKbound hRm hxsrc hxrad hγ ι _ _ _ hcard F hpar hON hFdiff
    hinit hmodelLe hmodelGe
  exact h x hx hBnn ha hK hVb hb0 hb1 h1b hsmallBasis hsmallDir hlaunch hKbound hRm
    hxsrc hxrad (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff
    hinit hmodelLe hmodelGe

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma ball_source_of_radius
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hR : R ≤ GaussLemma.expMapC2Radius (I := I) g p) :
    Metric.ball (0 : E) R ⊆ (NormalCoordinates.expMapDiffeo (I := I) g p).source := by
  intro w hw
  have hwR : ‖w‖ < R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw_target : w ∈ (normalChartAt (I := I) g p).target :=
    GaussLemma.ball_subset_normalChartAt_target (I := I) g p (hwR.trans_le hR)
  simpa [normalChartAt_target_eq (I := I) g p] using hw_target

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma density_ge_det
    (g : SmoothRiemannianMetric I M) (p : M) {x : E} {c : ℝ}
    (hxsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hdet : c ≤ (radialJacobiGram (I := I) g p x).det) :
    Real.sqrt c ≤ normalChartDensity (I := I) g p x := by
  rw [normalDensity_radial (I := I) g p hxsrc hxrad]
  exact Real.sqrt_le_sqrt hdet

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma density_ge_det_ball
    (g : SmoothRiemannianMetric I M) (p : M) {R c : ℝ}
    (hR : R ≤ GaussLemma.expMapC2Radius (I := I) g p)
    (hdet : ∀ w ∈ Metric.ball (0 : E) R,
      c ≤ (radialJacobiGram (I := I) g p w).det) :
    ∀ w ∈ Metric.ball (0 : E) R,
      Real.sqrt c ≤ normalChartDensity (I := I) g p w := by
  intro w hw
  have hwsrc : w ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    ball_source_of_radius (I := I) g p hR hw
  have hwrad : ‖w‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    have hwR : ‖w‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact hwR.trans_le hR
  exact density_ge_det (I := I) g p hwsrc hwrad (hdet w hw)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma density_ge_rayleigh_ball
    (g : SmoothRiemannianMetric I M) (p : M) {R a : ℝ}
    (hR : R ≤ GaussLemma.expMapC2Radius (I := I) g p)
    (ha : 0 ≤ a)
    (hray : ∀ w ∈ Metric.ball (0 : E) R,
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a ≤ RCLike.re (dotProduct (star ⇑v)
          (Matrix.mulVec (radialJacobiGram (I := I) g p w) ⇑v))) :
    ∀ w ∈ Metric.ball (0 : E) R,
      Real.sqrt (a ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p w := by
  intro w hw
  have hwsrc : w ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    ball_source_of_radius (I := I) g p hR hw
  have hwrad : ‖w‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    have hwR : ‖w‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact hwR.trans_le hR
  exact normalDensity_ge_of_rayleigh_bound (I := I) g p hwsrc hwrad ha (hray w hw)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma density_ge_combo_ball
    (g : SmoothRiemannianMetric I M) (p : M) {R a : ℝ}
    (hR : R ≤ GaussLemma.expMapC2Radius (I := I) g p)
    (ha : 0 ≤ a)
    (hcombo : ∀ w ∈ Metric.ball (0 : E) R,
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from w))
          (∑ i, v i • Variation.radialJacobiField (I := I) g p w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
          (∑ i, v i • Variation.radialJacobiField (I := I) g p w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) :
    ∀ w ∈ Metric.ball (0 : E) R,
      Real.sqrt (a ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p w := by
  intro w hw
  have hwsrc : w ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    ball_source_of_radius (I := I) g p hR hw
  have hwrad : ‖w‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    have hwR : ‖w‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact hwR.trans_le hR
  exact normalDensity_ge_of_combo_bound (I := I) g p hwsrc hwrad ha (hcombo w hw)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma density_ge_dir_ball
    (g : SmoothRiemannianMetric I M) (p : M) {R a : ℝ}
    (hR : R ≤ GaussLemma.expMapC2Radius (I := I) g p)
    (ha : 0 ≤ a)
    (hdir : ∀ w ∈ Metric.ball (0 : E) R,
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from w))
          (Variation.radialJacobiField (I := I) g p w
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
          (Variation.radialJacobiField (I := I) g p w
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) :
    ∀ w ∈ Metric.ball (0 : E) R,
      Real.sqrt (a ^ Module.finrank ℝ E) ≤ normalChartDensity (I := I) g p w := by
  intro w hw
  have hwsrc : w ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    ball_source_of_radius (I := I) g p hR hw
  have hwrad : ‖w‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    have hwR : ‖w‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact hwR.trans_le hR
  exact normalDensity_ge_of_dir_bound (I := I) g p hwsrc hwrad ha (hdir w hw)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChart_volume_le_of_radial_entry_bound
    (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA_meas : MeasurableSet A)
    (hA_source : A ⊆ (normalChartAt (I := I) g p).source)
    {C : ℝ}
    (hA_rad : (normalChartAt (I := I) g p) '' A ⊆
      Metric.ball (0 : E) (GaussLemma.expMapC2Radius (I := I) g p))
    (hentry : ∀ w ∈ (normalChartAt (I := I) g p) '' A,
      ∀ i j : Fin (Module.finrank ℝ E),
        |radialJacobiGram (I := I) g p w i j| ≤ C) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A ≤
      ∫⁻ _ in (normalChartAt (I := I) g p) '' A,
        ENNReal.ofReal
          (Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            C ^ Module.finrank ℝ E)) ∂(modelHaar (E := E)) := by
  have hA_target : A ⊆ (expMapDiffeo (I := I) g p).target := by
    simpa [normalChartAt_source_eq (I := I) g p] using hA_source
  have hB_meas : MeasurableSet ((normalChartAt (I := I) g p) '' A) := by
    simpa [normalChartAt] using
      DifferentialGeometry.Analysis.Integration.Measure.Parametric.measurableSet_symm_image_param
        (I := I) (M := M)
        (Ψ := expMapDiffeo (I := I) g p) hA_meas hA_target
  rw [normalChart_volume_eq (I := I) (M := M) g p hA_meas hA_source]
  refine MeasureTheory.setLIntegral_mono' hB_meas ?_
  intro w hw
  refine ENNReal.ofReal_le_ofReal ?_
  have hwsrc : w ∈ (expMapDiffeo (I := I) g p).source := by
    rcases hw with ⟨y, hyA, hyw⟩
    have hy_source : y ∈ (normalChartAt (I := I) g p).source := hA_source hyA
    have hw_target : normalChartAt (I := I) g p y ∈
        (normalChartAt (I := I) g p).target :=
      (normalChartAt (I := I) g p).map_source hy_source
    rw [hyw] at hw_target
    simpa [normalChartAt_target_eq (I := I) g p] using hw_target
  have hwrad : ‖w‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    have hwball : w ∈ Metric.ball (0 : E) (GaussLemma.expMapC2Radius (I := I) g p) := hA_rad hw
    simpa [Metric.mem_ball, dist_eq_norm] using hwball
  exact normalDensity_le_of_radial_entry_bound
    (I := I) g p hwsrc hwrad (hentry w hw)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChart_volume_le_of_radial_length_bound
    (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA_meas : MeasurableSet A)
    (hA_source : A ⊆ (normalChartAt (I := I) g p).source)
    {B : ℝ} (hB : 0 ≤ B)
    (hA_rad : (normalChartAt (I := I) g p) '' A ⊆
      Metric.ball (0 : E) (GaussLemma.expMapC2Radius (I := I) g p))
    (hJ : ∀ w ∈ (normalChartAt (I := I) g p) '' A,
      ∀ i : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from w))
          (Variation.radialJacobiField (I := I) g p w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
          (Variation.radialJacobiField (I := I) g p w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) ≤ B) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A ≤
      ∫⁻ _ in (normalChartAt (I := I) g p) '' A,
        ENNReal.ofReal
          (Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            (B * B) ^ Module.finrank ℝ E)) ∂(modelHaar (E := E)) :=
  normalChart_volume_le_of_radial_entry_bound
    (I := I) g p hA_meas hA_source hA_rad
    (fun w hw => radialEntry_le_of_length_bound (I := I) g p w hB (hJ w hw))

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChart_volume_le_const_mul_of_radial_length_bound
    (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA_meas : MeasurableSet A)
    (hA_source : A ⊆ (normalChartAt (I := I) g p).source)
    {B : ℝ} (hB : 0 ≤ B)
    (hA_rad : (normalChartAt (I := I) g p) '' A ⊆
      Metric.ball (0 : E) (GaussLemma.expMapC2Radius (I := I) g p))
    (hJ : ∀ w ∈ (normalChartAt (I := I) g p) '' A,
      ∀ i : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from w))
          (Variation.radialJacobiField (I := I) g p w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
          (Variation.radialJacobiField (I := I) g p w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)) ≤ B) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A ≤
      ENNReal.ofReal
          (Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            (B * B) ^ Module.finrank ℝ E)) *
        (modelHaar (E := E)) ((normalChartAt (I := I) g p) '' A) := by
  calc
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A
        ≤ ∫⁻ _ in (normalChartAt (I := I) g p) '' A,
            ENNReal.ofReal
              (Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
                (B * B) ^ Module.finrank ℝ E)) ∂(modelHaar (E := E)) :=
      normalChart_volume_le_of_radial_length_bound
        (I := I) g p hA_meas hA_source hB hA_rad hJ
    _ = ENNReal.ofReal
          (Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            (B * B) ^ Module.finrank ℝ E)) *
        (modelHaar (E := E)) ((normalChartAt (I := I) g p) '' A) :=
      MeasureTheory.setLIntegral_const ((normalChartAt (I := I) g p) '' A)
        (ENNReal.ofReal
          (Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) *
            (B * B) ^ Module.finrank ℝ E)))

end NormalChart




end DifferentialGeometry.Geometry.Comparison.Volume
