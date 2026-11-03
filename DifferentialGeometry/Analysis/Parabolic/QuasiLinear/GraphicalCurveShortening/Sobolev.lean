module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.Coefficients
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.LocalComposition
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
public import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.Basics

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

def centeredGraphDiffusionCoefficient (t : ℝ) : ℝ :=
  graphDiffusionCoefficient t - 1

theorem centeredGraphDiffusionCoefficient_smooth :
    ContDiff ℝ (⊤ : ℕ∞) centeredGraphDiffusionCoefficient := by
  exact (contDiff_graphDiffusionCoefficient (E := ℝ)).sub contDiff_const

theorem centeredGraphDiffusionCoefficient_zero :
    centeredGraphDiffusionCoefficient 0 = 0 := by
  simp [centeredGraphDiffusionCoefficient, graphDiffusionCoefficient]

theorem centeredGraphDiffusionCoefficient_deriv_bound :
    ∃ M : ℝ, ∀ t, |deriv centeredGraphDiffusionCoefficient t| ≤ M := by
  refine ⟨1, ?_⟩
  intro t
  have h := norm_deriv_le_of_lipschitz (x₀ := t)
    (graphDiffusionCoefficient_lipschitz (E := ℝ))
  change |deriv (fun s : ℝ => graphDiffusionCoefficient s - 1) t| ≤ 1
  simpa only [deriv_sub_const, Real.norm_eq_abs, NNReal.coe_one] using h

private theorem deriv_centeredGraphDiffusionCoefficient (t : ℝ) :
    deriv centeredGraphDiffusionCoefficient t =
      -2 * graphDiffusionCoefficient t ^ 2 * t := by
  have h := ((hasDerivAt_graphDiffusionCoefficient (hasDerivAt_id t)).sub_const 1).deriv
  change deriv (fun s : ℝ => graphDiffusionCoefficient s - 1) t = _
  simpa using h

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

def _root_.DeGiorgi.MemW1pWitness.graphDiffusionCoefficientSubOne
    {Ω : Set E} {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hΩ : IsOpen Ω) :
    DeGiorgi.MemW1pWitness 2 (fun x => graphDiffusionCoefficient (u x) - 1) Ω :=
  DeGiorgi.MemW1pWitness.compSmoothBounded (d := d) hΩ hu
    centeredGraphDiffusionCoefficient
    centeredGraphDiffusionCoefficient_smooth
    centeredGraphDiffusionCoefficient_zero
    centeredGraphDiffusionCoefficient_deriv_bound

theorem _root_.DeGiorgi.MemW1pWitness.graphDiffusionCoefficientSubOne_weakGrad
    {Ω : Set E} {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hΩ : IsOpen Ω) (x : E) :
    (hu.graphDiffusionCoefficientSubOne hΩ).weakGrad x =
      (-2 * graphDiffusionCoefficient (u x) ^ 2 * u x) • hu.weakGrad x := by
  ext i
  change deriv centeredGraphDiffusionCoefficient (u x) * hu.weakGrad x i = _
  rw [deriv_centeredGraphDiffusionCoefficient]
  rfl

theorem graphDiffusionCoefficient_sub_one_memW1p
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemW1p 2 u Ω) :
    DeGiorgi.MemW1p 2 (fun x => graphDiffusionCoefficient (u x) - 1) Ω :=
  (hu.someWitness.graphDiffusionCoefficientSubOne hΩ).memW1p

theorem hasWeakPartialDeriv_graphDiffusionCoefficient_sub_one
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => (-2 * graphDiffusionCoefficient (u x) ^ 2 * u x) * hu.weakGrad x i)
      (fun x => graphDiffusionCoefficient (u x) - 1) Ω := by
  have h := (hu.graphDiffusionCoefficientSubOne hΩ).isWeakGrad i
  simpa only [DeGiorgi.MemW1pWitness.graphDiffusionCoefficientSubOne_weakGrad,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using h

theorem graphDiffusionCoefficient_memW1p
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemW1p 2 u Ω) :
    DeGiorgi.MemW1p 2 (fun x => graphDiffusionCoefficient (u x)) Ω := by
  have h := ((hu.someWitness.graphDiffusionCoefficientSubOne hΩ).subConst
    hΩ (-1)).memW1p
  simpa only [sub_neg_eq_add, sub_add_cancel] using h

end DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

private theorem linear_add_mem_ball_of_closedBall
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : X →L[ℝ] Y) (u : X) {r : ℝ} (hr : 0 < r)
    (v : Metric.closedBall (0 : X) (r / (2 * (‖D‖ + 1)))) :
    D (u + v.val) ∈ Metric.ball (D u) r := by
  have hv : ‖v.val‖ ≤ r / (2 * (‖D‖ + 1)) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using v.property
  have hmul : ‖D‖ * (r / (2 * (‖D‖ + 1))) < r := by
    have hden : 0 < 2 * (‖D‖ + 1) := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    have hlt : ‖D‖ < 2 * (‖D‖ + 1) := by
      linarith only [norm_nonneg D]
    simpa only [mul_comm] using (mul_lt_mul_of_pos_right hlt hr)
  rw [Metric.mem_ball, dist_eq_norm, map_add, add_sub_cancel_left]
  exact (D.le_opNorm v.val).trans_lt
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg D)).trans_lt hmul)

private theorem lipschitzWith_linear_add_subtype
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} {t : Set Y} (D : X →L[ℝ] Y) (u : X)
    (hmap : ∀ v : s, D (u + v.val) ∈ t) :
    LipschitzWith ‖D‖₊ (fun v : s => (⟨D (u + v.val), hmap v⟩ : t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (D (u + v.val)) (D (u + w.val)) ≤ ‖D‖ * dist v.val w.val
  exact (D.dist_le_opNorm _ _).trans_eq (by rw [dist_add_left])

private theorem exists_lipschitz_comp_linear_add_on_closedBall
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PseudoMetricSpace Z]
    (D : X →L[ℝ] Y) (u : X) {r : ℝ} (hr : 0 < r) {C : ℝ≥0}
    (N : Metric.ball (D u) r → Z) (hN : LipschitzWith C N)
    (P : Y → Z → Prop) (hP : ∀ y, P y.val (N y)) :
    ∃ R : ℝ, 0 < R ∧ ∃ K : ℝ≥0,
      ∃ alpha : Metric.closedBall (0 : X) R → Z,
        LipschitzWith K alpha ∧ ∀ v, P (D (u + v.val)) (alpha v) := by
  let R := r / (2 * (‖D‖ + 1))
  have hR : 0 < R := div_pos hr (by positivity)
  let S := Metric.closedBall (0 : X) R
  have hmap (v : S) : D (u + v.val) ∈ Metric.ball (D u) r :=
    linear_add_mem_ball_of_closedBall D u hr v
  let A : S → Metric.ball (D u) r := fun v => ⟨D (u + v.val), hmap v⟩
  have hA : LipschitzWith ‖D‖₊ A :=
    lipschitzWith_linear_add_subtype D u hmap
  exact ⟨R, hR, C * ‖D‖₊, fun v => N (A v), hN.comp hA, fun v => hP (A v)⟩

theorem exists_graphDiffusionCoefficient_h1_on_closedBall
    {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ≥0,
      ∃ alpha : Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) R →
          TensorHs g 0 0 1,
        LipschitzWith C alpha ∧
        ∀ v x, scalarH1ToContinuous g (alpha v) x =
          graphDiffusionCoefficient (WithLp.toLp 2 (fun i : ι =>
            scalarH1ToContinuous g
              (tensorHsCongrL g 0 0 (by norm_num : ((1 : ℕ) : ℝ) = 1)
                (AddCircle.parameterDerivativeHsPi g 1 (f₀ + v.val) i)) x)) := by
  let D :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      (tensorHsCongrL g 0 0 (by norm_num1 : ((1 : ℕ) : ℝ) = 1)).comp
        (AddCircle.parameterDerivativeHs g 1))
  let F : (ι → ℝ) → ℝ := fun p => graphDiffusionCoefficient (WithLp.toLp 2 p)
  have hF : ContDiff ℝ ∞ F := contDiff_graphDiffusionCoefficient_comp_toLp
  have hcomp : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball (D f₀) r → TensorHs g 0 0 1,
        LipschitzWith C N ∧
        ∀ u x, scalarH1ToContinuous g (N u) x =
          F (scalarH1PiToContinuous g u x) := by
    obtain ⟨r, hr, C, N, hN, _, hNe, _⟩ := exists_scalarH1_composition_on_ball
      g F hF.contDiffOn isOpen_univ (D f₀) (subset_univ _)
    exact ⟨r, hr, C, N, hN, hNe⟩
  obtain ⟨r, hr, C, N, hN, hNe⟩ := hcomp
  exact exists_lipschitz_comp_linear_add_on_closedBall D f₀ hr N hN
    (fun w a => ∀ x, scalarH1ToContinuous g a x =
      F (fun i => scalarH1ToContinuous g (w i) x))
    (fun w x => hNe w x)
where
  contDiff_graphDiffusionCoefficient_comp_toLp :
      ContDiff ℝ ∞ (fun p : ι → ℝ =>
        graphDiffusionCoefficient (WithLp.toLp 2 p)) := by
    exact contDiff_graphDiffusionCoefficient.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff

end DifferentialGeometry.Analysis.Parabolic
