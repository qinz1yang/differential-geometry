module

public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.SubcriticalSmallTime

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

section RecentreNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def recenteredBallRetraction (c : X) (R : ℝ) (v : X) : X :=
  c + ballRetraction R (v - c)

theorem recenteredBallRetraction_lipschitzWith
    {R : ℝ} (hR : 0 ≤ R) (c : X) :
    LipschitzWith 2 (recenteredBallRetraction c R) := by
  have hshift : LipschitzWith 1 (fun v : X => v - c) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_sub_right]
  have hadd : LipschitzWith 1 (fun w : X => c + w) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_add_left]
  have hcomp :
      LipschitzWith (1 * (2 * 1))
        (fun v : X => c + ballRetraction R (v - c)) :=
    hadd.comp ((lipschitzWith_ballRetraction (X := X) hR).comp hshift)
  change LipschitzWith 2 (fun v : X => c + ballRetraction R (v - c))
  simpa only [one_mul, mul_one] using hcomp

end RecentreNormed

section RecentreHilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem recenteredBallRetraction_lipschitzWith_one
    {R : ℝ} (hR : 0 ≤ R) (c : X) :
    LipschitzWith 1 (recenteredBallRetraction c R) := by
  have hshift : LipschitzWith 1 (fun v : X => v - c) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_sub_right]
  have hadd : LipschitzWith 1 (fun w : X => c + w) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_add_left]
  have hcomp :
      LipschitzWith (1 * (1 * 1))
        (fun v : X => c + ballRetraction R (v - c)) :=
    hadd.comp ((lipschitzWith_one_ballRetraction (X := X) hR).comp hshift)
  change LipschitzWith 1 (fun v : X => c + ballRetraction R (v - c))
  simpa only [one_mul, mul_one] using hcomp

end RecentreHilbert

section RecentreNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem recenteredBallRetraction_mapsTo {R : ℝ} (hR : 0 ≤ R) (c : X) :
    Set.MapsTo (recenteredBallRetraction c R) Set.univ (Metric.closedBall c R) := by
  intro v _
  rw [Metric.mem_closedBall, dist_eq_norm, recenteredBallRetraction,
    add_comm c _, add_sub_cancel_right]
  exact ballRetraction_mem_closedBall hR (v - c)

theorem recenteredBallRetraction_eq_self_of_mem {R : ℝ} {c v : X}
    (hv : v ∈ Metric.closedBall c R) :
    recenteredBallRetraction c R v = v := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  rw [recenteredBallRetraction, ballRetraction_eq_self_of_mem hv, add_sub_cancel]

end RecentreNormed

section Truncation

variable {N : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}

def truncatedNonlin (N : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (u₀' : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) (R : ℝ) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a :=
  fun v => N (recenteredBallRetraction u₀' R v)

omit [NeZero (Module.finrank ℝ E)] in
theorem truncatedNonlin_eq_of_mem
    {u₀' : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)} {R : ℝ}
    {v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)}
    (hv : v ∈ Metric.closedBall u₀' R) :
    truncatedNonlin (I := I) (M := M) N u₀' R v = N v := by
  rw [truncatedNonlin, recenteredBallRetraction_eq_self_of_mem hv]

omit [NeZero (Module.finrank ℝ E)] in
theorem truncatedNonlin_lipschitzWith {L_R : ℝ≥0}
    {u₀' : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)} {R : ℝ} (hR : 0 ≤ R)
    (hN : LipschitzOnWith L_R N (Metric.closedBall u₀' R)) :
    LipschitzWith L_R (truncatedNonlin (I := I) (M := M) N u₀' R) := by
  change LipschitzWith L_R
    (fun x : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) ↦
      N (u₀' + ballRetraction R (x - u₀')))
  exact lipschitzWith_comp_ballRetraction hR hN

end Truncation

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinear_strong_existence_truncated_smallTime_ofCompact
    {N : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzOnWith L_R N (Metric.closedBall
      (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a + 1) ≤ a + 2 by linarith) u₀) R)) :
    ∃ T_R : ℝ, 0 < T_R ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTR : T ≤ T_R),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
        (gforce : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T),
        u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
          gforce = nemytskiiHa1 (I := I) (M := M)
              (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) ∧
          TimeSobolev.timeH1.trace0 _ T u =
              Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                (show a ≤ a + 2 by linarith) u₀ ∧
          TimeSobolev.timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) a
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
              nemytskiiHa1 (I := I) (M := M)
                (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)
                (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀
                  gforce) :=
  quasilinear_strong_existence_smallTime (I := I) (M := M)
    (h_compact := h_compact) u₀
    (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)

omit [NeZero (Module.finrank ℝ E)] in
theorem nemytskiiHa1_truncated_eqOn_ball
    {N : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    {u₀' : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)}
    (hN : LipschitzOnWith L_R N (Metric.closedBall u₀' R))
    (field : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) T)
    (hball : ∀ᵐ t ∂(timeMeasure T), field t ∈ Metric.closedBall u₀' R) :
    nemytskiiHa1 (I := I) (M := M)
        (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN) field =ᵐ[timeMeasure T]
      fun t => N (field t) := by
  have hcoe := nemytskiiHa1_coeFn (I := I) (M := M)
    (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN) field
  filter_upwards [hcoe, hball] with t ht htmem
  rw [ht, truncatedNonlin_eq_of_mem (I := I) (M := M) htmem]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_duhamel_solution_of_fixed_point_of_ae_mem_closedBall
    {N : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzOnWith L_R N (Metric.closedBall
      (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a + 1) ≤ a + 2 by linarith) u₀) R))
    {T : ℝ} (hT : 0 < T)
    (gforce : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (hfix : gforce = nemytskiiHa1 (I := I) (M := M)
        (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN)
        (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce))
    (hstay : ∀ᵐ t ∂(timeMeasure T),
        maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t ∈
          Metric.closedBall
            (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (a + 1) ≤ a + 2 by linarith) u₀) R) :
    ∃ u : MaximalRegularitySolutionSpace (I := I) (M := M) a T,
      u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
        gforce =ᵐ[timeMeasure T]
          (fun t => N (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
            a hT u₀ gforce t)) ∧
        TimeSobolev.timeH1.trace0 _ T u =
            Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show a ≤ a + 2 by linarith) u₀ ∧
        TimeSobolev.timeH1.timeDeriv _ T u =
          timeScaleLaplacian (I := I) (M := M) a
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) + gforce := by
  refine ⟨maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce, rfl, ?_, ?_, ?_⟩
  · conv_lhs => rw [hfix]
    exact nemytskiiHa1_truncated_eqOn_ball (I := I) (M := M) hR hN
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) hstay
  · exact maximalRegularityDuhamelMap_trace0 (I := I) (M := M) (a := a) (T := T)
      hT u₀ gforce
  · exact maximalRegularityDuhamelMap_timeDeriv_eq (I := I) (M := M)
      (h_compact := h_compact) (a := a) (T := T) hT u₀ gforce

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_const_inclusion
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (TimeSobolev.const T
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀)) i =
      TimeSobolev.const T (u₀.coeff i) := by
  refine Lp.ext ?_
  have hlhs := timeModeCoeff_coeFn (I := I) (M := M)
    (TimeSobolev.const T
      (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a + 1) ≤ a + 2 by linarith) u₀)) i
  have hconst := TimeSobolev.coeFn_const (X := Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1))
    (T := T)
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show (a + 1) ≤ a + 2 by linarith) u₀)
  have hrhs := TimeSobolev.coeFn_const (X := ℝ) (T := T) (u₀.coeff i)
  filter_upwards [hlhs, hconst, hrhs] with t htlhs htconst htrhs
  rw [htlhs, htconst, htrhs, Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_homog_sub_const_coeFn
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) (hT : 0 ≤ T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ⇑(timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ -
          TimeSobolev.const T
            (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (a + 1) ≤ a + 2 by linarith) u₀)) i) =ᵐ[timeMeasure T]
      fun t => (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) - 1) *
        u₀.coeff i := by
  have hhom : timeModeCoeff (I := I) (M := M)
      (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀) i =
        homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i :=
    maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (I := I) (M := M) (a := a) hT u₀ i
  have hneg : timeModeCoeff (I := I) (M := M)
      (-TimeSobolev.const T
        (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show (a + 1) ≤ a + 2 by linarith) u₀)) i =
        -TimeSobolev.const T (u₀.coeff i) := by
    rw [show (-TimeSobolev.const T
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀)) =
        (-1 : ℝ) • TimeSobolev.const T
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀) by rw [neg_one_smul],
      timeModeCoeff_smul (I := I) (M := M),
      timeModeCoeff_const_inclusion (I := I) (M := M) u₀ i, neg_one_smul]
  rw [show (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ -
        TimeSobolev.const T
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀)) =
      maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ +
        (-TimeSobolev.const T
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀)) from by rw [sub_eq_add_neg],
    timeModeCoeff_add (I := I) (M := M), hhom, hneg]
  have hmode : ⇑(homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i) =ᵐ[timeMeasure T]
      fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        u₀.coeff i :=
    TimeSobolev.coeFn_ofContinuousOn _
  have hconst := TimeSobolev.coeFn_const (X := ℝ) (T := T) (u₀.coeff i)
  have hadd := Lp.coeFn_add (homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)
    (-TimeSobolev.const T (u₀.coeff i))
  have hnegc := Lp.coeFn_neg (TimeSobolev.const T (u₀.coeff i))
  filter_upwards [hadd, hmode, hconst, hnegc] with t htadd htmode htconst htnegc
  rw [htadd, Pi.add_apply, htmode, htnegc, Pi.neg_apply, htconst]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_timeModeCoeff_homog_sub_const_sq_le
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) (hT : 0 ≤ T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ -
          TimeSobolev.const T
            (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (a + 1) ≤ a + 2 by linarith) u₀)) i‖ ^ 2 ≤
      T * (u₀.coeff i) ^ 2 := by
  set fdiff : ℝ → ℝ :=
    fun t => (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) - 1) *
      u₀.coeff i with hfdiff_def
  have hcont : Continuous fdiff := by rw [hfdiff_def]; fun_prop
  have hae := timeModeCoeff_homog_sub_const_coeFn (I := I) (M := M) u₀ hT i
  have heq : timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ -
          TimeSobolev.const T
            (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (a + 1) ≤ a + 2 by linarith) u₀)) i =
      TimeSobolev.ofContinuousOn (X := ℝ) (T := T) (f := fdiff)
        (hcont.continuousOn) := by
    refine Lp.ext ?_
    exact hae.trans (TimeSobolev.coeFn_ofContinuousOn _).symm
  rw [heq]
  have hbound : ‖TimeSobolev.ofContinuousOn (X := ℝ) (T := T) (f := fdiff)
        (hcont.continuousOn)‖ ≤ Real.sqrt T * |u₀.coeff i| := by
    refine TimeSobolev.norm_ofContinuousOn_le_of_bound _ (fun t ht => ?_)
    have hlam : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
      tensor_lambda_nonneg (I := I) (M := M) i
    have hexp_le : Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hexp_pos : 0 < Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) :=
      Real.exp_pos _
    rw [hfdiff_def, Real.norm_eq_abs, abs_mul]
    have habs_le : |Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hexp_le, hexp_pos]
    calc |Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) - 1| * |u₀.coeff i|
        ≤ 1 * |u₀.coeff i| :=
          mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
      _ = |u₀.coeff i| := one_mul _
  have hrhs_nonneg : 0 ≤ Real.sqrt T * |u₀.coeff i| :=
    mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hsq : ‖TimeSobolev.ofContinuousOn (X := ℝ) (T := T) (f := fdiff)
        (hcont.continuousOn)‖ ^ 2 ≤ (Real.sqrt T * |u₀.coeff i|) ^ 2 := by
    nlinarith [hbound, norm_nonneg (TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
      (f := fdiff) (hcont.continuousOn)), hrhs_nonneg]
  calc ‖TimeSobolev.ofContinuousOn (X := ℝ) (T := T) (f := fdiff)
          (hcont.continuousOn)‖ ^ 2
      ≤ (Real.sqrt T * |u₀.coeff i|) ^ 2 := hsq
    _ = T * (u₀.coeff i) ^ 2 := by rw [mul_pow, Real.sq_sqrt hT, sq_abs]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousSolutionFieldHa1_sub_const_norm_le
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) (hT : 0 ≤ T) :
    ‖maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ -
        TimeSobolev.const T
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀)‖ ≤
      Real.sqrt T *
        ‖Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show (a + 1) ≤ a + 2 by linarith) u₀‖ := by
  set ιu₀ := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
    (show (a + 1) ≤ a + 2 by linarith) u₀ with hιu₀
  rw [show Real.sqrt T * ‖ιu₀‖ = 1 * ‖TimeSobolev.const T ιu₀‖ by
    rw [TimeSobolev.norm_const, one_mul]]
  refine norm_le_of_weighted_perMode_le (I := I) (M := M)
    (a := a + 1) (b := a + 1)
    (h_compact := h_compact) (C := 1) (by norm_num) _ _ (fun i => ?_)
  have hdefect := norm_timeModeCoeff_homog_sub_const_sq_le (I := I) (M := M) u₀ hT i
  have hconst : timeModeCoeff (I := I) (M := M) (TimeSobolev.const T ιu₀) i =
      TimeSobolev.const T (u₀.coeff i) :=
    timeModeCoeff_const_inclusion (I := I) (M := M) u₀ i
  have hconst_norm : ‖timeModeCoeff (I := I) (M := M) (TimeSobolev.const T ιu₀) i‖ ^ 2 =
      T * (u₀.coeff i) ^ 2 := by
    rw [hconst, TimeSobolev.norm_const, mul_pow, Real.sq_sqrt hT, Real.norm_eq_abs,
      sq_abs]
  have hw_nonneg : 0 ≤ Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (a + 1) :=
    Spectral.Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i (a + 1)
  rw [one_pow, one_mul, hconst_norm]
  exact mul_le_mul_of_nonneg_left hdefect hw_nonneg

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelSolutionFieldHa1_sub_const_norm_le_ofCompact (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce -
        TimeSobolev.const T
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀)‖ ≤
      Real.sqrt T *
          ‖Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀‖ +
        2 * Real.sqrt T * ‖gforce‖ := by
  set ιu₀ := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
    (show (a + 1) ≤ a + 2 by linarith) u₀ with hιu₀
  have hsplit : maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce -
        TimeSobolev.const T ιu₀ =
      (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ -
          TimeSobolev.const T ιu₀) +
        maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT gforce := by
    rw [maximalRegularityDuhamelSolutionFieldHa1]; abel
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have hhom := maximalRegularityHomogeneousSolutionFieldHa1_sub_const_norm_le (I := I) (M := M)
    (h_compact := h_compact) u₀ hT.le
  have hduh := maximalRegularitySolutionFieldHa1_norm_le (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 gforce
  exact add_le_add hhom hduh

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelSolutionFieldTraceScale_tendsto_const_ofCompact
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀)
        (gforce : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
        (_hgB : ‖gforce‖ ≤ B),
      ‖maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce -
          TimeSobolev.const T
            (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (a + 1) ≤ a + 2 by linarith) u₀)‖ ≤ ε := by
  set ιu₀ := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
    (show (a + 1) ≤ a + 2 by linarith) u₀ with hιu₀
  set Mcoef := ‖ιu₀‖ + 2 * max B 0 with hMcoef
  have hMcoef_nonneg : 0 ≤ Mcoef := by
    have : 0 ≤ 2 * max B 0 := by positivity
    positivity
  refine ⟨min 1 ((ε / (Mcoef + 1)) ^ 2), ?_, ?_⟩
  · have hden : 0 < Mcoef + 1 := by positivity
    have : 0 < (ε / (Mcoef + 1)) ^ 2 := by positivity
    exact lt_min one_pos this
  intro T hT hTT₀ gforce hgB
  have hT1 : T ≤ 1 := hTT₀.trans (min_le_left _ _)
  have hden : 0 < Mcoef + 1 := by positivity
  have hT_le : T ≤ (ε / (Mcoef + 1)) ^ 2 := le_trans hTT₀ (min_le_right _ _)
  have hsqrtT_le : Real.sqrt T ≤ ε / (Mcoef + 1) := by
    rw [show ε / (Mcoef + 1) = Real.sqrt ((ε / (Mcoef + 1)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hT_le
  have hsqrtT_nonneg : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  refine le_trans (maximalRegularityDuhamelSolutionFieldHa1_sub_const_norm_le_ofCompact (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 u₀ gforce) ?_
  have hgforce_le : ‖gforce‖ ≤ max B 0 := le_trans hgB (le_max_left _ _)
  have hcombine : Real.sqrt T * ‖ιu₀‖ + 2 * Real.sqrt T * ‖gforce‖ ≤
      Real.sqrt T * Mcoef := by
    rw [hMcoef, mul_add]
    refine add_le_add (le_refl _) ?_
    rw [show Real.sqrt T * (2 * max B 0) = 2 * Real.sqrt T * max B 0 by ring]
    exact mul_le_mul_of_nonneg_left hgforce_le (by positivity)
  refine le_trans hcombine ?_
  calc Real.sqrt T * Mcoef
      ≤ (ε / (Mcoef + 1)) * Mcoef :=
        mul_le_mul_of_nonneg_right hsqrtT_le hMcoef_nonneg
    _ = ε * (Mcoef / (Mcoef + 1)) := by rw [div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [div_le_one hden]; linarith
    _ = ε := mul_one _

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
