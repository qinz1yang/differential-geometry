module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Interpolation.TimeL2Limit
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.Forcing
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.FieldIdentification
public import Mathlib.Algebra.Group.Basic
public import DifferentialGeometry.Analysis.ODE.Gronwall.ZeroUniqueness

@[expose] public section

section

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem eq_duhamel_of_strongSolution
    {Init High State Eq Trace : Type*} [AddGroup High] [AddGroup State]
    [AddGroup Eq] [AddGroup Trace]
    (Jinit : Init → Trace) (J : High → Eq) (L : High → Eq) (deriv : State → Eq)
    (trace0 : State → Trace) (link : State → Eq)
    (duhamelField : Init → Eq → High) (duhamelMap : Init → Eq → State)
    (u0 : Init) (F : Eq) (V : High) (u : State)
    (hJsub : ∀ x y, J (x - y) = J x - J y)
    (hLsub : ∀ x y, L (x - y) = L x - L y)
    (hDsub : ∀ x y, deriv (x - y) = deriv x - deriv y)
    (hTsub : ∀ x y, trace0 (x - y) = trace0 x - trace0 y)
    (hLinkSub : ∀ x y, link (x - y) = link x - link y)
    (hduhamelLink : J (duhamelField u0 F) = link (duhamelMap u0 F))
    (hduhamelTrace : trace0 (duhamelMap u0 F) = Jinit u0)
    (hduhamelDeriv : deriv (duhamelMap u0 F) = L (duhamelField u0 F) + F)
    (hlink : J V = link u)
    (htrace : trace0 u = Jinit u0)
    (heq : deriv u = L V + F)
    (hzero : ∀ v w, J v = link w → trace0 w = 0 → deriv w = L v → v = 0 ∧ w = 0) :
    V = duhamelField u0 F ∧ u = duhamelMap u0 F := by
  let dField := duhamelField u0 F
  let dMap := duhamelMap u0 F
  have hlinkDiff : J (V - dField) = link (u - dMap) := by
    calc
      J (V - dField) = J V - J dField := hJsub V dField
      _ = link u - link dMap := by rw [hlink, hduhamelLink]
      _ = link (u - dMap) := (hLinkSub u dMap).symm
  have htraceDiff : trace0 (u - dMap) = 0 := by
    calc
      trace0 (u - dMap) = trace0 u - trace0 dMap := hTsub u dMap
      _ = Jinit u0 - Jinit u0 := by rw [htrace, hduhamelTrace]
      _ = 0 := sub_self _
  have hderivDiff : deriv (u - dMap) = L (V - dField) := by
    calc
      deriv (u - dMap) = deriv u - deriv dMap := hDsub u dMap
      _ = (L V + F) - (L dField + F) := by rw [heq, hduhamelDeriv]
      _ = L V - L dField := by rw [add_sub_add_right_eq_sub]
      _ = L (V - dField) := (hLsub V dField).symm
  rcases hzero (V - dField) (u - dMap) hlinkDiff htraceDiff hderivDiff with ⟨hV, hu⟩
  exact ⟨sub_eq_zero.mp hV, sub_eq_zero.mp hu⟩

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter intervalIntegral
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
variable {a T : ℝ}

theorem eqOn_of_step {X : Type*} {f₁ f₂ : ℝ → X} {a₀ b δ : ℝ}
    (hδ : 0 < δ) (h0 : f₁ a₀ = f₂ a₀)
    (hstep : ∀ t ∈ Icc a₀ b, f₁ t = f₂ t →
      ∀ s ∈ Icc t (min b (t + δ)), f₁ s = f₂ s) :
    ∀ t ∈ Icc a₀ b, f₁ t = f₂ t := by
  intro target htarget
  obtain ⟨N, hN⟩ := exists_nat_gt ((target - a₀) / δ)
  have hratio : 0 ≤ (target - a₀) / δ :=
    div_nonneg (sub_nonneg.mpr htarget.1) hδ.le
  have hNpos : 0 < N := by
    exact_mod_cast (hratio.trans_lt hN)
  let d : ℝ := (target - a₀) / N
  have hd : 0 ≤ d := by
    dsimp [d]
    exact div_nonneg (sub_nonneg.mpr htarget.1) (Nat.cast_nonneg N)
  have hNd : (N : ℝ) * d = target - a₀ := by
    dsimp [d]
    field_simp
  have hdδ : d < δ := by
    have hprod : target - a₀ < (N : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp hN
    rw [show d = (target - a₀) / (N : ℝ) by rfl,
      div_lt_iff₀ (by exact_mod_cast hNpos)]
    nlinarith
  let grid : ℕ → ℝ := fun i => a₀ + (i : ℝ) * d
  have hgrid_mem : ∀ i ≤ N, grid i ∈ Icc a₀ b := by
    intro i hi
    have hi' : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    have hmul_nonneg : 0 ≤ (i : ℝ) * d :=
      mul_nonneg (Nat.cast_nonneg i) hd
    have hmul_le : (i : ℝ) * d ≤ (N : ℝ) * d :=
      mul_le_mul_of_nonneg_right hi' hd
    constructor
    · dsimp [grid]
      linarith
    · dsimp [grid]
      nlinarith [hNd, hmul_le, htarget.2]
  have hgrid_eq : ∀ i ≤ N, f₁ (grid i) = f₂ (grid i) := by
    intro i hi
    induction i with
    | zero => simpa only [grid, Nat.cast_zero, zero_mul, add_zero] using h0
    | succ i ih =>
        have hiN : i ≤ N := le_trans (Nat.le_succ i) hi
        have hprev : f₁ (grid i) = f₂ (grid i) := ih hiN
        refine hstep (grid i) (hgrid_mem i hiN) hprev (grid (i + 1)) ?_
        constructor
        · dsimp [grid]
          push_cast
          nlinarith [hd]
        · refine le_min (hgrid_mem (i + 1) hi).2 ?_
          dsimp [grid]
          push_cast
          nlinarith [hdδ]
  have hgrid_N : grid N = target := by
    dsimp [grid]
    nlinarith [hNd]
  rw [← hgrid_N]
  exact hgrid_eq N le_rfl

def strongCross
    (field : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T)
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (hlink :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) field =
        timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u) :
    CrossScaleField (I := I) (M := M) g r s a T where
  highRegularity := field
  lowRegularity := u
  link := by
    have hincl :
        ⇑(timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a ≤ a + 2 by linarith) field) =ᵐ[timeMeasure T]
          fun t => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a ≤ a + 2 by linarith) (field t) :=
      (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith)).coeFn_compLpL
          (p := 2) (μ := timeMeasure T) field
    have heq :
        ⇑(timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a ≤ a + 2 by linarith) field) =ᵐ[timeMeasure T]
          ⇑(timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u) := by
      rw [hlink]
    have hfun :
        ⇑(timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u)
            =ᵐ[timeMeasure T] u.toFun := by
      rw [timeH1.toTimeL2_apply, timeH1.toFunL2]
      exact TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun
    exact hincl.symm.trans (heq.trans hfun)

omit [NeZero (Module.finrank ℝ E)] in
theorem strongPair_zero (hT : 0 < T)
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (field : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T)
    (htrace : timeH1.trace0 _ T u = 0)
    (hlink :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) field =
        timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u)
    (heq : timeH1.timeDeriv _ T u =
      timeScaleLaplacian (I := I) (M := M) a field) :
    u = 0 ∧ field = 0 := by
  let x : CrossScaleField (I := I) (M := M) g r s a T :=
    strongCross (I := I) (M := M) field u hlink
  have hinit : u.initial = 0 := by
    simpa only [timeH1.trace0_apply] using htrace
  have heq' : u.deriv = timeScaleLaplacian (I := I) (M := M) a field := by
    simpa only [timeH1.timeDeriv_apply] using heq
  have hmode : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      ∀ᵐ t ∂(timeMeasure T),
        (u.deriv t).coeff i =
          -(TensorEigenIdx.lambda (I := I) (M := M) i) * x.coeffFun i t := by
    intro i
    have heqAe : (fun t => u.deriv t) =ᵐ[timeMeasure T]
        fun t => (timeScaleLaplacian (I := I) (M := M) a field) t := by
      rw [heq']
    have hΔ := timeScaleLaplacian_coeFn (I := I) (M := M) (τ := a) field
    filter_upwards [heqAe, hΔ, x.ae_coeffFun_eq_highRegularity_coeff] with t hut hΔt hxt
    have hc := congrArg (fun z => z.coeff i) hut
    rw [hΔt] at hc
    change (u.deriv t).coeff i =
      (tensorScaleLaplacian (I := I) (M := M) a (field t)).coeff i at hc
    rw [tensorScaleLaplacian_coeff] at hc
    have hxi : x.coeffFun i t = (field t).coeff i := hxt i
    rw [hxi]
    exact hc
  have hcoeff : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s) (t : ℝ),
      t ∈ Icc (0 : ℝ) T → x.coeffFun i t = 0 := by
    intro i t ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hy0 : x.coeffFun i 0 = 0 := by
      change (u.toFun 0).coeff i = 0
      rw [timeH1.toFun_zero, hinit]
      rfl
    have hy : ∀ s ∈ Icc (0 : ℝ) T,
        x.coeffFun i s = x.coeffFun i 0 + ∫ τ in (0 : ℝ)..s,
          (x.lowRegularity.deriv τ).coeff i := by
      intro s hs
      have h := x.coeffFun_eq_integral i hs
      have hinit : x.lowRegularity.initial.coeff i = x.coeffFun i 0 := by
        change x.lowRegularity.initial.coeff i = (x.lowRegularity.toFun 0).coeff i
        rw [timeH1.toFun_zero]
      rw [hinit] at h
      exact h
    have hdint : ∀ s ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun τ => (x.lowRegularity.deriv τ).coeff i) volume
          (0 : ℝ) s :=
      fun s hs => x.intervalIntegrable_deriv_coeffFun i h0 hs
    have hd : ∀ᵐ τ ∂volume, τ ∈ Ioc (0 : ℝ) T →
        (x.lowRegularity.deriv τ).coeff i =
          -TensorEigenIdx.lambda (I := I) (M := M) i * x.coeffFun i τ := by
      have h := hmode i
      change ∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) T)),
        (u.deriv τ).coeff i =
          -TensorEigenIdx.lambda (I := I) (M := M) i * x.coeffFun i τ at h
      rw [ae_restrict_iff' measurableSet_Icc] at h
      filter_upwards [h] with τ hτ hτmem
      exact hτ ⟨hτmem.1.le, hτmem.2⟩
    exact DifferentialGeometry.Analysis.ODE.eq_zero_of_integral_deriv_eq_neg_mul
      (y := fun s => x.coeffFun i s)
      (d := fun s => (x.lowRegularity.deriv s).coeff i)
      (lam := TensorEigenIdx.lambda (I := I) (M := M) i)
      (T := T) hy hy0 hdint hd (tensor_lambda_nonneg (I := I) (M := M) i) t ht
  have hfield : field = 0 := by
    refine Lp.ext ?_
    have hzero := Lp.coeFn_zero
      (E := Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
      (p := 2) (μ := timeMeasure T)
    have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [x.ae_coeffFun_eq_highRegularity_coeff, hzero, hmem] with t hxt hzt ht
    rw [hzt]
    refine Spectral.Tensor.SobolevScale.TensorHs.ext (funext fun i => ?_)
    have hxi : x.coeffFun i t = (field t).coeff i := hxt i
    rw [← hxi, hcoeff i t ht]
    rfl
  have hderiv : u.deriv = 0 := by
    rw [hfield] at heq'
    simpa only [map_zero] using heq'
  constructor
  · exact timeH1.ext (by simpa only [timeH1.initial_zero] using hinit)
      (by simpa only [timeH1.deriv_zero] using hderiv)
  · exact hfield

omit [NeZero (Module.finrank ℝ E)] in
theorem duhamelField_pin (hT : 0 < T)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force) =
      timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T
        (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ force) := by
  rw [timeH1.toTimeL2_apply]
  refine Lp.ext ?_
  have hincl :=
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith)).coeFn_compLpL
        (p := 2) (μ := timeMeasure T)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force)
  have hsol := solutionField_toFun_ae (I := I) (M := M)
    (a := a) hT h_compact u₀ force
  have hfun := TimeSobolev.coeFn_ofContinuousOn
    (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ force).continuousOn_toFun
  filter_upwards [hincl, hsol, hfun] with t hit hst hft
  change
    (timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force)) t =
        (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith))
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force t) at hit
  change
    (timeH1.toFunL2 (maximalRegularityDuhamelMap (I := I) (M := M)
      a hT u₀ force)) t =
        (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ force).toFun t at hft
  exact hit.trans (hst.trans hft.symm)

omit [NeZero (Module.finrank ℝ E)] in
theorem strongPair_eq_duhamel (hT : 0 < T)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (field : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T)
    (htrace : timeH1.trace0 _ T u =
      Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀)
    (hlink :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) field =
        timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u)
    (heq : timeH1.timeDeriv _ T u =
      timeScaleLaplacian (I := I) (M := M) a field + force) :
    field = maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force ∧
      u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ force := by
  exact eq_duhamel_of_strongSolution
    (Jinit := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith))
    (J := timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith))
    (L := timeScaleLaplacian (I := I) (M := M) a)
    (deriv := timeH1.timeDeriv _ T)
    (trace0 := timeH1.trace0 _ T)
    (link := timeH1.toTimeL2 _ T)
    (duhamelField := fun u₀ force =>
      maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force)
    (duhamelMap := fun u₀ force =>
      maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ force)
    u₀ force field u
    (fun x y => map_sub _ x y)
    (fun x y => map_sub _ x y)
    (fun x y => map_sub _ x y)
    (fun x y => map_sub _ x y)
    (fun x y => map_sub _ x y)
    (duhamelField_pin (I := I) (M := M) hT h_compact u₀ force)
    (maximalRegularityDuhamelMap_trace0 (I := I) (M := M) (a := a) hT u₀ force)
    (maximalRegularityDuhamelMap_timeDeriv_eq (I := I) (M := M) (a := a) hT h_compact u₀ force)
    hlink htrace heq
    (fun v w hvw htracew heqw => by
      rcases strongPair_zero (I := I) (M := M) hT w v htracew hvw heqw with ⟨hw, hv⟩
      exact ⟨hv, hw⟩)

omit [NeZero (Module.finrank ℝ E)] in
theorem strongNemy_fixed {L : ℝ≥0}
    {N : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    (hT : 0 < T)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (field : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T)
    (hN : LipschitzWith L N)
    (htrace : timeH1.trace0 _ T u =
      Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀)
    (hlink :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) field =
        timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u)
    (heq : timeH1.timeDeriv _ T u =
      timeScaleLaplacian (I := I) (M := M) a field + force)
    (hforce : force = nemytskii (I := I) (M := M) hN field) :
    force = nemytskii (I := I) (M := M) hN
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force) := by
  rcases strongPair_eq_duhamel (I := I) (M := M) hT h_compact
      u₀ force u field htrace hlink heq with ⟨hfield, _⟩
  calc
    force = nemytskii (I := I) (M := M) hN field := hforce
    _ = nemytskii (I := I) (M := M) hN
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ force) := by
      rw [hfield]

omit [NeZero (Module.finrank ℝ E)] in
theorem strongPair_unique {L : ℝ≥0}
    {N : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzWith L N) (hL : 2 * (L : ℝ) < 1)
    (force₁ force₂ : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (u₁ u₂ : timeH1 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (field₁ field₂ :
      timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T)
    (htrace₁ : timeH1.trace0 _ T u₁ =
      Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀)
    (htrace₂ : timeH1.trace0 _ T u₂ =
      Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀)
    (hlink₁ :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) field₁ =
        timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u₁)
    (hlink₂ :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith) field₂ =
        timeH1.toTimeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T u₂)
    (heq₁ : timeH1.timeDeriv _ T u₁ =
      timeScaleLaplacian (I := I) (M := M) a field₁ + force₁)
    (heq₂ : timeH1.timeDeriv _ T u₂ =
      timeScaleLaplacian (I := I) (M := M) a field₂ + force₂)
    (hforce₁ : force₁ = nemytskii (I := I) (M := M) hN field₁)
    (hforce₂ : force₂ = nemytskii (I := I) (M := M) hN field₂) :
    force₁ = force₂ ∧ field₁ = field₂ ∧ u₁ = u₂ := by
  have hfix₁ := strongNemy_fixed (I := I) (M := M) hT h_compact
    u₀ force₁ u₁ field₁ hN htrace₁ hlink₁ heq₁ hforce₁
  have hfix₂ := strongNemy_fixed (I := I) (M := M) hT h_compact
    u₀ force₂ u₂ field₂ hN htrace₂ hlink₂ heq₂ hforce₂
  rcases quasilinear_strong_unique (I := I) (M := M) (a := a)
      h_compact hT hT1 u₀ hN hL hfix₁ hfix₂ with ⟨hforces, hmaps⟩
  rcases strongPair_eq_duhamel (I := I) (M := M) hT h_compact
      u₀ force₁ u₁ field₁ htrace₁ hlink₁ heq₁ with ⟨hfield₁, hu₁⟩
  rcases strongPair_eq_duhamel (I := I) (M := M) hT h_compact
      u₀ force₂ u₂ field₂ htrace₂ hlink₂ heq₂ with ⟨hfield₂, hu₂⟩
  refine ⟨hforces, ?_, ?_⟩
  · calc
      field₁ = maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ force₁ := hfield₁
      _ = maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ force₂ := by rw [hforces]
      _ = field₂ := hfield₂.symm
  · calc
      u₁ = maximalRegularityDuhamelMap (I := I) (M := M)
          a hT u₀ force₁ := hu₁
      _ = maximalRegularityDuhamelMap (I := I) (M := M)
          a hT u₀ force₂ := hmaps
      _ = u₂ := hu₂.symm

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
