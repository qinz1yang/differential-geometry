module

public import DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.JacobianBounds
public import DifferentialGeometry.Analysis.Matrix.RayleighDeterminant
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati.Local
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Exponential.Variation.BranchHessian

open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi

@[expose] public section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Filter Matrix Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop




open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem hasDerivAt_denRatio
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q t : ℝ) (d : ℕ)
    (hq : 0 ≤ q) (ht : 0 < t)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hpos : 0 < (Gram.curveGram (I := I) g γ V t).det)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0) :
    HasDerivAt
      (fun r => Gram.curveDensity (I := I) g γ V r / HyperbolicModel.hyperbolicDensity q d r)
      ((Gram.curveDensity (I := I) g γ V t / HyperbolicModel.hyperbolicDensity q d t) *
        (curveMean (I := I) g γ V t - HyperbolicModel.hyperbolicMeanCurv q d t)) t := by
  have hden : HasDerivAt (Gram.curveDensity (I := I) g γ V)
      (curveMean (I := I) g γ V t * Gram.curveDensity (I := I) g γ V t) t := by
    refine (hasDerivAt_symmDen (I := I) hn g γ V t hγ hVdiff hpos hW).congr_deriv ?_
    rw [curveMean, curveShape]
  exact hasDerivAt_hyperbolicRatio
    (j' := fun r => curveMean (I := I) g γ V r *
      Gram.curveDensity (I := I) g γ V r)
    (m := curveMean (I := I) g γ V) hq ht hden rfl

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem denRatio_ge_of_dir
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q B : ℝ)
    (hq : 0 ≤ q) (hB : 0 < B)
    (hLI : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      LinearIndependent ℝ fun i => V i t)
    (hdir : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 →
        (B * t) ^ 2 ≤
          g.inner (γ t) (∑ i, v i • V i t) (∑ i, v i • V i t)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t := by
  refine ⟨(B / 2) ^ Fintype.card ι,
    pow_pos (div_pos hB (by norm_num)) _, ?_⟩
  filter_upwards [hLI, hdir, hyperbolicSn_le_two q, self_mem_nhdsWithin]
    with t hLIt hdirT hsn ht
  change 0 < t at ht
  have hgram := curveGram_posDef (I := I) g γ V t hLIt
  have hray : ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 →
      (B * t) ^ 2 ≤ RCLike.re
        (dotProduct (star ⇑v) (Matrix.mulVec (Gram.curveGram (I := I) g γ V t) ⇑v)) := by
    intro v hv
    have hquad := curveGram_dotVec (I := I) g γ V t (⇑v)
    change (B * t) ^ 2 ≤
      dotProduct (star ⇑v) (Matrix.mulVec (Gram.curveGram (I := I) g γ V t) ⇑v)
    rw [hquad]
    exact hdirT v hv
  have hdet := Matrix.sqrt_pow_le_sqrt_det_of_rayleigh
    (A := Gram.curveGram (I := I) g γ V t) (a := (B * t) ^ 2)
    hgram.posSemidef (sq_nonneg _) hray
  have hsqrt :
      Real.sqrt (((B * t) ^ 2) ^ Fintype.card ι) =
        (B * t) ^ Fintype.card ι := by
    calc
      Real.sqrt (((B * t) ^ 2) ^ Fintype.card ι) =
          Real.sqrt (((B * t) ^ Fintype.card ι) ^ 2) := by
            congr 1
            rw [← pow_mul, ← pow_mul]
            congr 1
            omega
      _ = |(B * t) ^ Fintype.card ι| := Real.sqrt_sq_eq_abs _
      _ = (B * t) ^ Fintype.card ι :=
        abs_of_nonneg (pow_nonneg (mul_nonneg hB.le ht.le) _)
  have hcurve :
      (B * t) ^ Fintype.card ι ≤ Gram.curveDensity (I := I) g γ V t := by
    rw [← hsqrt]
    simpa only [Gram.curveDensity] using hdet
  have hmodel : HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t ≤
      (2 * t) ^ Fintype.card ι := by
    exact pow_le_pow_left₀ (hyperbolicSn_pos hq ht).le hsn _
  rw [le_div_iff₀ (hyperbolicDensity_pos hq ht)]
  calc
    (B / 2) ^ Fintype.card ι * HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t ≤
        (B / 2) ^ Fintype.card ι * (2 * t) ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_left hmodel (pow_nonneg (div_nonneg hB.le (by norm_num)) _)
    _ = (B * t) ^ Fintype.card ι := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ Gram.curveDensity (I := I) g γ V t := hcurve

omit [NeZero (Module.finrank ℝ E)]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem curveRatio_anti
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q b : ℝ) (d : ℕ)
    (hq : 0 ≤ q)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hmean : ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤ HyperbolicModel.hyperbolicMeanCurv q d t) :
    AntitoneOn
      (fun t => Gram.curveDensity (I := I) g γ V t / HyperbolicModel.hyperbolicDensity q d t)
      (Ioo (0 : ℝ) b) := by
  let R : ℝ → ℝ := fun t =>
    Gram.curveDensity (I := I) g γ V t / HyperbolicModel.hyperbolicDensity q d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t - HyperbolicModel.hyperbolicMeanCurv q d t)) t := by
    intro t ht
    simpa only [R] using
      hasDerivAt_denRatio (I := I) hn g γ V q t d hq ht.1 (hγ t ht)
        (hVdiff t ht) (curveGram_det_pos (I := I) g γ V t (hLI t ht))
        (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (hyperbolicDensity_pos hq ht.1)
  have hdiff : DifferentiableOn ℝ R (Ioo (0 : ℝ) b) := by
    intro t ht
    exact (hR t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) b,
      R t * (curveMean (I := I) g γ V t - HyperbolicModel.hyperbolicMeanCurv q d t) ≤ 0 := by
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (hRpos t ht).le
      (sub_nonpos.mpr (hmean t ht))
  have hanti : AntitoneOn R (Ioo (0 : ℝ) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 b) hdiff.continuousOn ?_ ?_
    · simpa using hdiff
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) b := by simpa using ht
      rw [(hR t ht').deriv]
      exact hderiv t ht'
  simpa only [R] using hanti

omit [SigmaCompactSpace M] in
theorem curveMean_le_hyperbolic
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q a b : ℝ)
    (hq : 0 ≤ q)
    (ha : 0 < a)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) b,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = a ^ 2)
    (hVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0)
    (hDVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hRatioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * a) (Module.finrank ℝ E - 1) t) :
    ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤
        HyperbolicModel.hyperbolicMeanCurv (q * a) (Module.finrank ℝ E - 1) t := by
  let d : ℕ := Module.finrank ℝ E - 1
  have hqa : 0 ≤ q * a := mul_nonneg hq ha.le
  let m' : ℝ → ℝ := fun t =>
    -trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t) -
      trace ((curveShape (I := I) g γ V t) ^ 2)
  have hm : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (curveMean (I := I) g γ V) (m' t) t := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_le (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      hRic).1
  have hmle : ∀ t ∈ Ioo (0 : ℝ) b,
      m' t ≤ (d : ℝ) * (q * a) ^ 2 -
        curveMean (I := I) g γ V t ^ 2 / (d : ℝ) := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_le (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      hRic).2
  let R : ℝ → ℝ := fun t =>
    Gram.curveDensity (I := I) g γ V t / HyperbolicModel.hyperbolicDensity (q * a) d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t - HyperbolicModel.hyperbolicMeanCurv (q * a) d t)) t := by
    intro t ht
    simpa only [R, d] using
      hasDerivAt_denRatio (I := I) hn g γ V (q * a) t d hqa ht.1 (hγ t ht)
        (hVdiff t ht) (curveGram_det_pos (I := I) g γ V t (hLI t ht))
        (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (hyperbolicDensity_pos hqa ht.1)
  apply mean_le_hyperbolic_of_ratio hqa hd hm hmle hR hRpos
  simpa only [R, d] using hRatioLower




end DifferentialGeometry.Geometry.Comparison.Volume.Bishop

end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Filter Matrix Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop




open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem curveMean_le_on
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q a b : ℝ)
    (hq : 0 ≤ q)
    (ha : 0 < a)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) b,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = a ^ 2)
    (hVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0)
    (hDVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) b,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (γ t) (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t) ≤
        ricciTensor (I := I) g (γ t)
          (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t))
    (hRatioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * a) (Module.finrank ℝ E - 1) t) :
    ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤
        HyperbolicModel.hyperbolicMeanCurv (q * a) (Module.finrank ℝ E - 1) t := by
  let d : ℕ := Module.finrank ℝ E - 1
  have hqa : 0 ≤ q * a := mul_nonneg hq ha.le
  let m' : ℝ → ℝ := fun t =>
    -trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t) -
      trace ((curveShape (I := I) g γ V t) ^ 2)
  have hm : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (curveMean (I := I) g γ V) (m' t) t := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_on (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      (hRic t ht)).1
  have hmle : ∀ t ∈ Ioo (0 : ℝ) b,
      m' t ≤ (d : ℝ) * (q * a) ^ 2 -
        curveMean (I := I) g γ V t ^ 2 / (d : ℝ) := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_on (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      (hRic t ht)).2
  let R : ℝ → ℝ := fun t =>
    Gram.curveDensity (I := I) g γ V t / HyperbolicModel.hyperbolicDensity (q * a) d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t - HyperbolicModel.hyperbolicMeanCurv (q * a) d t)) t := by
    intro t ht
    simpa only [R, d] using
      hasDerivAt_denRatio (I := I) hn g γ V (q * a) t d hqa ht.1 (hγ t ht)
        (hVdiff t ht) (curveGram_det_pos (I := I) g γ V t (hLI t ht))
        (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (hyperbolicDensity_pos hqa ht.1)
  apply mean_le_hyperbolic_of_ratio hqa hd hm hmle hR hRpos
  simpa only [R, d] using hRatioLower




end DifferentialGeometry.Geometry.Comparison.Volume.Bishop
end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Filter Set Bundle
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop




open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

private noncomputable def familyCoeffMap
    {ι : Type*} [Fintype ι] (v : ι → E) :
    EuclideanSpace ℝ ι →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (toEuclidean (E := E)).toLinearEquiv.toLinearMap.comp
    ((Fintype.linearCombination ℝ v).comp
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)

omit [NeZero (Module.finrank ℝ E)] in
private lemma familyCoeffMap_apply
    {ι : Type*} [Fintype ι] (v : ι → E)
    (c : EuclideanSpace ℝ ι) :
    familyCoeffMap (E := E) v c =
      toEuclidean (E := E) (∑ i, c i • v i) := by
  change toEuclidean (E := E) (∑ i, c i • v i) =
    toEuclidean (E := E) (∑ i, c i • v i)
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_coeff_ge
    {ι : Type*} [Fintype ι]
    (v : ι → E) (hv : LinearIndependent ℝ v) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        δ ≤ ‖familyCoeffMap (E := E) v c‖ := by
  have hinj : Function.Injective (familyCoeffMap (E := E) v) := by
    intro c d hcd
    apply (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective
    apply hv.fintypeLinearCombination_injective
    apply (toEuclidean (E := E)).injective
    exact hcd
  rcases (familyCoeffMap (E := E) v).injective_iff_antilipschitz.mp hinj with
    ⟨K, _hK, hanti⟩
  refine ⟨1 / ((K : ℝ) + 1), by positivity, ?_⟩
  intro c hc
  have hdist := hanti.le_mul_dist c 0
  have hone : 1 ≤ (K : ℝ) * ‖familyCoeffMap (E := E) v c‖ := by
    simpa only [dist_zero_right, hc, map_zero, norm_zero] using hdist
  have hK_le : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hone' : 1 ≤ ((K : ℝ) + 1) * ‖familyCoeffMap (E := E) v c‖ :=
    hone.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
  exact (div_le_iff₀ (by positivity : 0 < (K : ℝ) + 1)).2 (by
    simpa only [one_mul, mul_comm] using hone')

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartCoeff_sum
    (w : E) :
    (∑ i, (toEuclidean (E := E) w) i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) = w := by
  let b :=
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
  have hsum :
      toEuclidean (E := E) w =
        ∑ i, (toEuclidean (E := E) w) i •
          EuclideanSpace.single i (1 : ℝ) := by
    simpa [b, EuclideanSpace.basisFun_apply] using
      (b.sum_repr (toEuclidean (E := E) w)).symm
  calc
    (∑ i, (toEuclidean (E := E) w) i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
        (toEuclidean (E := E)).symm
          (∑ i, (toEuclidean (E := E) w) i •
            EuclideanSpace.single i (1 : ℝ)) := by
      rw [map_sum]
      simp only [map_smul, DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis_apply]
    _ = (toEuclidean (E := E)).symm (toEuclidean (E := E) w) :=
      congrArg (toEuclidean (E := E)).symm hsum.symm
    _ = w := (toEuclidean (E := E)).symm_apply_apply w

omit [NeZero (Module.finrank ℝ E)] in
private lemma abs_quad_sub_le
    {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (hc : ‖c‖ = 1) :
    |dotProduct (⇑c) (Matrix.mulVec (A - B) (⇑c))| ≤
      (Fintype.card ι : ℝ) ^ 2 * ‖A - B‖ := by
  classical
  have hc_le (i : ι) : |c i| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hc]
    exact PiLp.norm_apply_le c i
  have hentry (i j : ι) : |(A - B) i j| ≤ ‖A - B‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((A - B) i) j).trans
      (norm_le_pi_norm (A - B) i)
  have hexpand :
      dotProduct (⇑c) (Matrix.mulVec (A - B) (⇑c)) =
        ∑ i, ∑ j, c i * ((A - B) i j * c j) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  calc
    |∑ i, ∑ j, c i * ((A - B) i j * c j)| ≤
        ∑ i, |∑ j, c i * ((A - B) i j * c j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i * ((A - B) i j * c j)| := by
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖A - B‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      rw [← mul_assoc]
      have hpair : |c i| * |(A - B) i j| ≤ 1 * ‖A - B‖ :=
        mul_le_mul (hc_le i) (hentry i j) (abs_nonneg _) zero_le_one
      exact (mul_le_mul hpair (hc_le j) (abs_nonneg _)
        (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring)
    _ = (Fintype.card ι : ℝ) ^ 2 * ‖A - B‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma quad_sub
    {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (c : ι → ℝ) :
    dotProduct c (Matrix.mulVec (A - B) c) =
      dotProduct c (Matrix.mulVec A c) -
        dotProduct c (Matrix.mulVec B c) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum :
      ∑ j, (A i j - B i j) * c j =
        (∑ j, A i j * c j) - ∑ j, B i j * c j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  ring

omit [T2Space M]
  [SigmaCompactSpace M] in
theorem exists_radial_base
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖d‖ = 1 →
          B ^ 2 ≤
            g.inner (Exponential.radialCurve (I := I) g p x t)
              (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
                (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1)
              (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
                (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn : 0 < n := NeZero.pos n
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨B₀, hB₀, hunit⟩ := Radial.exists_unitCoeff_ge (I := I) g p
  let ε : ℝ := B₀ ^ 2 / (2 * (n : ℝ) ^ 2)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  let A₀ := normalGramMatrix (I := I) g p 0
  have hclose0 : ∀ᶠ y in 𝓝 (0 : E),
      normalGramMatrix (I := I) g p y ∈ Metric.ball A₀ ε :=
    (normalGram_contAt (I := I) g p)
      (Metric.ball_mem_nhds A₀ hε)
  have htx : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hc0 : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    change Tendsto (fun t : ℝ => t • x) (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 (0 : E))
    exact hc0.mono_left inf_le_left
  have hclose : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      normalGramMatrix (I := I) g p (t • x) ∈ Metric.ball A₀ ε :=
    htx.eventually hclose0
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t • x ∈ (expMapDiffeo (I := I) g p).source :=
    htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t • x‖ < Exponential.GaussLemma.expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (Exponential.GaussLemma.expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hzeroRad : ‖(0 : E)‖ < Exponential.GaussLemma.expMapC2Radius (I := I) g p := by
    simpa using Exponential.GaussLemma.expMapC2Radius_pos (I := I) g p
  have hzeroSource : (0 : E) ∈ (expMapDiffeo (I := I) g p).source :=
    zero_mem_expMapDiffeo_source (I := I) g p
  have hbaseQuad
      (d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      dotProduct (⇑d) (Matrix.mulVec A₀ (⇑d)) =
        g.inner p (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
          (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
    dsimp only [A₀]
    rw [normalGram_radialMat (I := I) g p hzeroSource hzeroRad]
    rw [radialJacobiGram_quadratic (I := I) g p]
    have hpoint :
        (Exponential.expMap (I := I) g p
          (show TangentSpace I p from (0 : E)) : M) = p :=
      Exponential.expMap_zero (I := I) g p
    rw [hpoint]
    have hJzero (j : Fin (Module.finrank ℝ E)) :
        Exponential.Variation.radialJacobiField (I := I) g p 0 ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1 =
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j := by
      rw [radialJacobi_one (I := I) g p 0 _ hzeroRad]
      simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply]
      rw [Exponential.Smoothness.AtZero.mfderiv_expMap_at_zero (I := I) g p]
      rfl
    simp_rw [hJzero]
    rfl
  have hscale : (n : ℝ) ^ 2 * ε = B₀ ^ 2 / 2 := by
    dsimp only [ε]
    field_simp [ne_of_gt hnR]
  refine ⟨B₀ / 2, div_pos hB₀ (by norm_num), ?_⟩
  filter_upwards [hclose, hsrc, hrad] with t hcloseT hsrcT hradT
  intro d hd
  let A := normalGramMatrix (I := I) g p (t • x)
  have hnorm : ‖A - A₀‖ < ε := by
    simpa only [A, Metric.mem_ball, dist_eq_norm] using hcloseT
  have hpert := abs_quad_sub_le A A₀ d hd
  have hpertN :
      |dotProduct (⇑d) (Matrix.mulVec (A - A₀) (⇑d))| ≤
        (n : ℝ) ^ 2 * ‖A - A₀‖ := by
    simpa only [Fintype.card_fin, n] using hpert
  have hpert' :
      |dotProduct (⇑d) (Matrix.mulVec A (⇑d)) -
          dotProduct (⇑d) (Matrix.mulVec A₀ (⇑d))| < B₀ ^ 2 / 2 := by
    rw [← quad_sub A A₀ (⇑d)]
    exact hpertN.trans_lt
      ((mul_lt_mul_of_pos_left hnorm (sq_pos_of_pos hnR)).trans_eq hscale)
  have hbaseNonneg : 0 ≤
      g.inner p (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
        (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
    have hself (w : E) : 0 ≤ g.inner p w w := by
      by_cases hw : w = 0
      · subst w
        have hz : g.inner p (0 : E) = (0 : E →L[ℝ] ℝ) :=
          (g.inner p).map_zero
        have hz' : g.inner p (0 : E) (0 : E) = 0 := by
          calc
            g.inner p (0 : E) (0 : E) = (0 : E →L[ℝ] ℝ) (0 : E) :=
              congrArg (fun L : E →L[ℝ] ℝ => L (0 : E)) hz
            _ = 0 := rfl
        exact hz'.ge
      · exact (g.pos p w hw).le
    exact hself _
  have hbaseLower : B₀ ^ 2 ≤
      dotProduct (⇑d) (Matrix.mulVec A₀ (⇑d)) := by
    rw [hbaseQuad d]
    have hsqrt := hunit d hd
    nlinarith [Real.sq_sqrt hbaseNonneg]
  have hquadLower : (B₀ / 2) ^ 2 ≤
      dotProduct (⇑d) (Matrix.mulVec A (⇑d)) := by
    rcases abs_lt.mp hpert' with ⟨hlo, _⟩
    nlinarith [sq_pos_of_pos hB₀]
  have hAt : dotProduct (⇑d) (Matrix.mulVec A (⇑d)) =
      g.inner (Exponential.radialCurve (I := I) g p x t)
        (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
          (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1)
        (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
          (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1) := by
    dsimp only [A]
    rw [normalGram_radialMat (I := I) g p hsrcT hradT]
    rw [radialJacobiGram_quadratic (I := I) g p]
    change g.inner (Exponential.radialCurve (I := I) g p x t)
        (∑ i, d i • Exponential.Variation.radialJacobiField (I := I) g p (t • x)
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (∑ i, d i • Exponential.Variation.radialJacobiField (I := I) g p (t • x)
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) = _
    have hsum :
        (∑ i, d i • Exponential.Variation.radialJacobiField (I := I) g p (t • x)
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) =
          Exponential.Variation.radialJacobiField (I := I) g p (t • x)
            (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1 :=
      (radialJacobi_one_sum (I := I) g p (t • x) (⇑d) hradT).symm
    exact congrArg
      (fun z => g.inner (Exponential.radialCurve (I := I) g p x t) z z) hsum
  rwa [hAt] at hquadLower

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialRatio_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (v : ι → E)
    (q B : ℝ) (hq : 0 ≤ q) (hB : 0 < B)
    (hv : LinearIndependent ℝ v)
    (hone : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        B ^ 2 ≤
          g.inner (Exponential.radialCurve (I := I) g p x t)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (v i)) t /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t := by
  have htx : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hc0 : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    change Tendsto (fun t : ℝ => t • x) (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 (0 : E))
    exact hc0.mono_left inf_le_left
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t • x ∈ (expMapDiffeo (I := I) g p).source := by
    exact htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t • x‖ < Exponential.GaussLemma.expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (Exponential.GaussLemma.expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hLI : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      LinearIndependent ℝ fun i =>
        Exponential.Variation.radialJacobiField (I := I) g p x (v i) t := by
    filter_upwards [hsrc, hrad, self_mem_nhdsWithin] with t htsrc htrad ht
    change 0 < t at ht
    exact JacobiRiccati.radialJacobi_li (I := I) g p x hv ht.ne' htsrc htrad
  have hdir : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        (B * t) ^ 2 ≤
          g.inner (Exponential.radialCurve (I := I) g p x t)
            (∑ i, c i • Exponential.Variation.radialJacobiField (I := I) g p x (v i) t)
            (∑ i, c i • Exponential.Variation.radialJacobiField (I := I) g p x (v i) t) := by
    filter_upwards [hone, hrad, self_mem_nhdsWithin] with t honeT htrad ht
    change 0 < t at ht
    intro c hc
    let J := Exponential.Variation.radialJacobiField (I := I) g p (t • x) (∑ i, c i • v i) 1
    have hsum :
        (∑ i, c i • Exponential.Variation.radialJacobiField (I := I) g p x (v i) t) = t • J := by
      rw [← radialJacobi_sum_at (I := I) g p x v (⇑c) t htrad]
      rw [radialJacobi_scale (I := I) g p x (∑ i, c i • v i) t]
      dsimp only [J]
      rw [radialJacobi_one_smul (I := I) g p (t • x)
        (∑ i, c i • v i) t htrad]
    have hscale_aux (z : TangentSpace I (Exponential.radialCurve (I := I) g p x t)) :
        g.inner (Exponential.radialCurve (I := I) g p x t) (t • z) (t • z) =
          t ^ 2 * g.inner (Exponential.radialCurve (I := I) g p x t) z z := by
      rw [map_smul (g.inner _), smul_apply,
        map_smul (g.inner _ z), smul_eq_mul, smul_eq_mul]
      ring
    have hscale : g.inner (Exponential.radialCurve (I := I) g p x t) (t • J) (t • J) =
        t ^ 2 * g.inner (Exponential.radialCurve (I := I) g p x t) J J := hscale_aux J
    calc
      (B * t) ^ 2 ≤
          g.inner (Exponential.radialCurve (I := I) g p x t) (t • J) (t • J) := by
            rw [hscale]
            calc
              (B * t) ^ 2 = t ^ 2 * B ^ 2 := by ring
              _ ≤ t ^ 2 * g.inner (Exponential.radialCurve (I := I) g p x t) J J :=
                mul_le_mul_of_nonneg_left (honeT c hc) (sq_nonneg t)
      _ = g.inner (Exponential.radialCurve (I := I) g p x t)
          (∑ i, c i • Exponential.Variation.radialJacobiField (I := I) g p x (v i) t)
          (∑ i, c i • Exponential.Variation.radialJacobiField (I := I) g p x (v i) t) := by
            exact (congrArg (fun z =>
              g.inner (Exponential.radialCurve (I := I) g p x t) z z) hsum).symm
  exact denRatio_ge_of_dir (I := I) g (Exponential.radialCurve (I := I) g p x)
    (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (v i)) q B hq hB hLI hdir

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialRatio_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (v : ι → E)
    (q B : ℝ) (hq : 0 ≤ q) (hB : 0 < B)
    (hv : LinearIndependent ℝ v)
    (hbase : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖d‖ = 1 →
        B ^ 2 ≤
          g.inner (Exponential.radialCurve (I := I) g p x t)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
              (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
              (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (v i)) t /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t := by
  rcases exists_coeff_ge (E := E) v hv with ⟨δ, hδ, hcoeff⟩
  have htx : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hc0 : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    change Tendsto (fun t : ℝ => t • x) (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 (0 : E))
    exact hc0.mono_left inf_le_left
  have hrad : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t • x‖ < Exponential.GaussLemma.expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (Exponential.GaussLemma.expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hone : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        (δ * B) ^ 2 ≤
          g.inner (Exponential.radialCurve (I := I) g p x t)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1) := by
    filter_upwards [hbase, hrad] with t hbaseT htrad
    intro c hc
    let w : E := ∑ i, c i • v i
    let d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      familyCoeffMap (E := E) v c
    have hdge : δ ≤ ‖d‖ := by
      exact hcoeff c hc
    have hdpos : 0 < ‖d‖ := hδ.trans_le hdge
    let u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := ‖d‖⁻¹ • d
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hdpos)]
      exact inv_mul_cancel₀ hdpos.ne'
    let z : E := ∑ j, u j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j
    have hd : d = toEuclidean (E := E) w := by
      simpa only [d, w] using familyCoeffMap_apply (E := E) v c
    have hdsum : (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) = w := by
      rw [hd]
      exact chartCoeff_sum (E := E) w
    have hdu : d = ‖d‖ • u := by
      dsimp only [u]
      rw [smul_smul]
      simp only [mul_inv_cancel₀ hdpos.ne', one_smul]
    have hsumdu :
        (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) = ‖d‖ • z := by
      calc
        (∑ j, d j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) =
            ∑ j, (‖d‖ • u) j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j :=
          congrArg (fun a : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            ∑ j, a j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) hdu
        _ = ‖d‖ • z := by
          dsimp only [z]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (‖d‖ * u j) • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j =
            ‖d‖ • (u j • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
          rw [mul_smul]
    have hw : w = ‖d‖ • z := by
      rw [← hdsum]
      exact hsumdu
    have hmodel : B ^ 2 ≤
        g.inner (Exponential.radialCurve (I := I) g p x t)
          (Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1)
          (Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1) := by
      exact hbaseT u hu
    have hJ :
        Exponential.Variation.radialJacobiField (I := I) g p (t • x) w 1 =
          ‖d‖ • Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1 := by
      rw [hw]
      exact radialJacobi_one_smul (I := I) g p (t • x) z ‖d‖ htrad
    have hscale :
        g.inner (Exponential.radialCurve (I := I) g p x t)
            (‖d‖ • Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1)
            (‖d‖ • Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1) =
          ‖d‖ ^ 2 *
            g.inner (Exponential.radialCurve (I := I) g p x t)
              (Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1)
              (Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1) := by
      have hscale_aux
          (y : TangentSpace I (Exponential.radialCurve (I := I) g p x t)) :
          g.inner (Exponential.radialCurve (I := I) g p x t) (‖d‖ • y) (‖d‖ • y) =
            ‖d‖ ^ 2 * g.inner (Exponential.radialCurve (I := I) g p x t) y y := by
        rw [map_smul (g.inner _), smul_apply,
          map_smul (g.inner _ y), smul_eq_mul, smul_eq_mul]
        ring
      exact hscale_aux (Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1)
    have hδsq : δ ^ 2 ≤ ‖d‖ ^ 2 :=
      (sq_le_sq₀ hδ.le (norm_nonneg d)).2 hdge
    calc
      (δ * B) ^ 2 = δ ^ 2 * B ^ 2 := by ring
      _ ≤ ‖d‖ ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_right hδsq (sq_nonneg B)
      _ ≤ ‖d‖ ^ 2 *
          g.inner (Exponential.radialCurve (I := I) g p x t)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1)
            (Exponential.Variation.radialJacobiField (I := I) g p (t • x) z 1) :=
        mul_le_mul_of_nonneg_left hmodel (sq_nonneg ‖d‖)
      _ = g.inner (Exponential.radialCurve (I := I) g p x t)
          (Exponential.Variation.radialJacobiField (I := I) g p (t • x) w 1)
          (Exponential.Variation.radialJacobiField (I := I) g p (t • x) w 1) := by
        rw [hJ, hscale]
      _ = g.inner (Exponential.radialCurve (I := I) g p x t)
          (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
            (∑ i, c i • v i) 1)
          (Exponential.Variation.radialJacobiField (I := I) g p (t • x)
            (∑ i, c i • v i) 1) := by rfl
  exact radialRatio_ge (I := I) g p x v q (δ * B) hq (mul_pos hδ hB) hv hone

omit [T2Space M] [SigmaCompactSpace M] in
theorem radialRatio_auto
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (v : ι → E)
    (q : ℝ) (hq : 0 ≤ q) (hv : LinearIndependent ℝ v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (v i)) t /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) t := by
  obtain ⟨B, hB, hbase⟩ := exists_radial_base (I := I) g p x
  exact radialRatio_basis (I := I) g p x v q B hq hB hv hbase

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem curveMean_radialJacobiField_le_hyperbolicMeanCurv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (hu : u ≠ 0)
    (v : ι → E) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (q L : ℝ) (hq : 0 ≤ q)
    (hdom : ∀ t ∈ Ioo (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ Exponential.expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) L,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun x : E => Exponential.expMap (I := I) g p (show TangentSpace I p from x)) (t • u)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (Exponential.radialCurve (I := I) g p u t)
            (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
            (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (Exponential.radialCurve (I := I) g p u t)
          (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
          (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)) :
    ∀ t ∈ Ioo (0 : ℝ) L,
      curveMean (I := I) g (Exponential.radialCurve (I := I) g p u)
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)) t ≤
      HyperbolicModel.hyperbolicMeanCurv (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t := by
  by_cases hd0 : Module.finrank ℝ E - 1 = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.trans hd0)
    intro t ht
    simp [curveMean, Matrix.trace, HyperbolicModel.hyperbolicMeanCurv, hd0]
  have hd : 0 < Module.finrank ℝ E - 1 := Nat.pos_of_ne_zero hd0
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let γ := Exponential.radialCurve (I := I) g p u
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)
  let a : ℝ := Real.sqrt (g.inner p u u)
  have ha : 0 < a := Real.sqrt_pos.mpr (g.pos p u hu)
  have hγ t (ht : t ∈ Ioo (0 : ℝ) L) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    ((Exponential.Smoothness.contMDiffAt_expMap (I := I) g p (hdom t ht)).comp t
      (contMDiff_id.smul (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun _ : ℝ => u))).contMDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hspeed t (ht : t ∈ Ioo (0 : ℝ) L) :
      g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) = a ^ 2 :=
    (Exponential.GaussLemma.inner_curveVelocity_expMap_smul (I := I) g p u (hdom t ht)).trans
      (Real.sq_sqrt (g.pos p u hu).le).symm
  have hVperp t (ht : t ∈ Ioo (0 : ℝ) L) i :
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
    have h := Exponential.Variation.inner_curveVelocity_radialJacobiField (I := I) g p u (v i) (hdom t ht)
    dsimp only at h
    rw [hperp i, mul_zero] at h
    exact h
  have hDVperp t (ht : t ∈ Ioo (0 : ℝ) L) i :
      g.inner (γ t) (curveVelocity (I := I) γ t) (covDerivAlong (I := I) g γ (V i) t) = 0 :=
    (Exponential.Variation.inner_curveVelocity_covDerivAlong_radialJacobiField (I := I) g p u (v i)
      (hdom t ht)).trans (hperp i)
  have hVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t :=
    Exponential.Variation.differentiableAt_chartRep_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hDVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (covDerivAlong (I := I) g γ (V i)) t) t :=
    Exponential.Variation.differentiableAt_chartRep_covDerivAlong_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hLI t (ht : t ∈ Ioo (0 : ℝ) L) : LinearIndependent ℝ (fun i => V i t) :=
    Exponential.Variation.linearIndependent_radialJacobiField (I := I) g p u hv ht.1.ne' (hdom t ht) (hinj t ht)
  have hW t (ht : t ∈ Ioo (0 : ℝ) L) i j :
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 :=
    Exponential.Variation.jacobiWronskian_radialJacobiField_eq_zero (I := I) g p u (v i) (v j) (hdom t ht)
  have hJ t (ht : t ∈ Ioo (0 : ℝ) L) i : IsJacobiAt (I := I) g γ (V i) t :=
    Exponential.Variation.isJacobiAt_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hRatioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * a) (Module.finrank ℝ E - 1) t := by
    simpa only [hcard] using!
      (JacobiRiccati.exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
        g p u v (q * a) hv)
  exact curveMean_le_on (I := I) (n := 1) le_rfl g γ V q a L hq ha hcard hd hγ hspeed
    hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRic hRatioLower

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (hu : u ≠ 0)
    (v : ι → E) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (q L : ℝ) (hq : 0 ≤ q)
    (hdom : ∀ t ∈ Ioo (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ Exponential.expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) L,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun x : E => Exponential.expMap (I := I) g p (show TangentSpace I p from x)) (t • u)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (Exponential.radialCurve (I := I) g p u t)
            (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
            (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (Exponential.radialCurve (I := I) g p u t)
          (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
          (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)) :
    AntitoneOn
      (fun t => Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p u)
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)) t /
          HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t)
      (Ioo (0 : ℝ) L) := by
  let γ := Exponential.radialCurve (I := I) g p u
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)
  have hγ t (ht : t ∈ Ioo (0 : ℝ) L) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    ((Exponential.Smoothness.contMDiffAt_expMap (I := I) g p (hdom t ht)).comp t
      (contMDiff_id.smul (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun _ : ℝ => u))).contMDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t :=
    Exponential.Variation.differentiableAt_chartRep_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hLI t (ht : t ∈ Ioo (0 : ℝ) L) : LinearIndependent ℝ (fun i => V i t) :=
    Exponential.Variation.linearIndependent_radialJacobiField (I := I) g p u hv ht.1.ne' (hdom t ht) (hinj t ht)
  have hW t (ht : t ∈ Ioo (0 : ℝ) L) i j :
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 :=
    Exponential.Variation.jacobiWronskian_radialJacobiField_eq_zero (I := I) g p u (v i) (v j) (hdom t ht)
  exact curveRatio_anti (I := I) (n := 1) le_rfl g γ V
    (q * Real.sqrt (g.inner p u u)) L (Module.finrank ℝ E - 1)
    (mul_nonneg hq (Real.sqrt_nonneg _)) hγ hVdiff hLI hW
    (curveMean_radialJacobiField_le_hyperbolicMeanCurv (I := I) g p u hu v hv hperp
      hcard q L hq hdom hinj hRic)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem curveDensity_radialJacobiField_le_mul_hyperbolicDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (hu : u ≠ 0)
    (v : ι → E) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (q L : ℝ) (hq : 0 ≤ q)
    (hdom : ∀ t ∈ Ioo (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ Exponential.expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) L,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun x : E => Exponential.expMap (I := I) g p (show TangentSpace I p from x)) (t • u)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (Exponential.radialCurve (I := I) g p u t)
            (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
            (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (Exponential.radialCurve (I := I) g p u t)
          (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
          (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)) :
    ∀ t ∈ Ioo (0 : ℝ) L,
      Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p u)
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)) t ≤
      Gram.curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 *
      HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t := by
  let γ := Exponential.radialCurve (I := I) g p u
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)
  let R : ℝ → ℝ := fun t => Gram.curveDensity (I := I) g γ V t /
    HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t
  let D : ℝ := Gram.curveDensity (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0
  have hlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    simpa only [hcard] using!
      (JacobiRiccati.tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity
        (I := I) g p u v (q * Real.sqrt (g.inner p u u)))
  have hanti : AntitoneOn R (Ioo (0 : ℝ) L) :=
    antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
      g p u hu v hv hperp hcard q L hq hdom hinj hRic
  intro t ht
  have hupper : ∀ᶠ s in 𝓝[>] (0 : ℝ), R t ≤ R s := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht.1).filter_mono inf_le_left]
      with s hs hst
    exact hanti ⟨hs, hst.trans ht.2⟩ ht hst.le
  have hle : R t ≤ D := ge_of_tendsto hlim hupper
  exact (div_le_iff₀ (hyperbolicDensity_pos
    (mul_nonneg hq (Real.sqrt_nonneg _)) ht.1)).mp hle

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem exists_radius_radialJacobiField_comparison
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : E) (v : ι → E) (q b : ℝ),
      ‖x‖ < r →
      x ≠ 0 →
      LinearIndependent ℝ v →
      (∀ i, g.inner p x (v i) = 0) →
      0 ≤ q → b ≤ 1 →
      Fintype.card ι = Module.finrank ℝ E - 1 →
      RicciBoundedBelow (I := I) g
        (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)) →
      (∀ t ∈ Ioo (0 : ℝ) b,
          curveMean (I := I) g (Exponential.radialCurve (I := I) g p x)
              (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (v i)) t ≤
            HyperbolicModel.hyperbolicMeanCurv (q * Real.sqrt (g.inner p x x))
              (Module.finrank ℝ E - 1) t) ∧
        AntitoneOn
          (fun t =>
            Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
                (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (v i)) t /
              HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p x x))
                (Module.finrank ℝ E - 1) t)
          (Ioo (0 : ℝ) b) := by
  refine ⟨Exponential.GaussLemma.expMapC2Radius (I := I) g p, Exponential.GaussLemma.expMapC2Radius_pos (I := I) g p, ?_⟩
  intro x v q b hx hxne hv hperp hq hb hcard hRic
  have hsmall t (ht : t ∈ Ioo (0 : ℝ) b) :
      ‖t • x‖ < Exponential.GaussLemma.expMapC2Radius (I := I) g p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_right (ht.2.le.trans hb) (norm_nonneg x)).trans_lt
      (by simpa only [one_mul] using hx)
  have hdom t (ht : t ∈ Ioo (0 : ℝ) b) :=
    Exponential.GaussLemma.mem_expDomain_of_norm_lt_radius (I := I) g p (hsmall t ht)
  have hinj t (ht : t ∈ Ioo (0 : ℝ) b) :
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun y : E => Exponential.expMap (I := I) g p (show TangentSpace I p from y)) (t • x)) := by
    have hsrc := Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p (hsmall t ht)
    rw [← expDiffeo_mfderiv (I := I) g p hsrc]
    have hlocal := PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(ℝ, E)) (J := I) (n := 1) (expMapDiffeo (I := I) g p) hsrc
    exact (hlocal.mfderivToContinuousLinearEquiv (by norm_num)).injective
  have hRicγ t (_ht : t ∈ Ioo (0 : ℝ) b) :=
    hRic (Exponential.radialCurve (I := I) g p x t)
      (curveVelocity (I := I) (Exponential.radialCurve (I := I) g p x) t)
  exact ⟨curveMean_radialJacobiField_le_hyperbolicMeanCurv (I := I)
      g p x hxne v hv hperp hcard q b hq hdom hinj hRicγ,
    antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
      g p x hxne v hv hperp hcard q b hq hdom hinj hRicγ⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem normalRatio_anti
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u)
    (hperp : ∀ i : ι, g.inner p u (B (some i)) = 0)
    (q : ℝ) {b : ℝ}
    (hsrc : MapsTo (fun r : ℝ => r • u) (Ioo (0 : ℝ) b)
      (expMapDiffeo (I := I) g p).source)
    (hrad : ∀ r ∈ Ioo (0 : ℝ) b,
      ‖r • u‖ < Exponential.GaussLemma.expMapC2Radius (I := I) g p)
    (hcurve : AntitoneOn
      (fun r =>
        Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p u)
            (fun i : ι => Exponential.Variation.radialJacobiField (I := I) g p u (B (some i))) r /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) r)
      (Ioo (0 : ℝ) b)) :
    AntitoneOn
      (fun r =>
        r ^ Fintype.card ι * normalChartDensity (I := I) g p (r • u) /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) r)
      (Ioo (0 : ℝ) b) := by
  obtain ⟨c, hc, _hcval, hdensity⟩ :=
    JacobiRiccati.normalDensity_curve (I := I) g p u B hBu hperp hsrc hrad
  intro r hr s hs hrs
  calc
    s ^ Fintype.card ι * normalChartDensity (I := I) g p (s • u) /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) s =
        c * (Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p u)
            (fun i : ι => Exponential.Variation.radialJacobiField (I := I) g p u (B (some i))) s /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) s) := by
      rw [hdensity s hs]
      ring
    _ ≤ c * (Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p u)
            (fun i : ι => Exponential.Variation.radialJacobiField (I := I) g p u (B (some i))) r /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) r) :=
      mul_le_mul_of_nonneg_left (hcurve hr hs hrs) hc.le
    _ = r ^ Fintype.card ι * normalChartDensity (I := I) g p (r • u) /
          HyperbolicModel.hyperbolicDensity q (Fintype.card ι) r := by
      rw [hdensity r hr]
      ring




end DifferentialGeometry.Geometry.Comparison.Volume.Bishop

end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space (TangentBundle I M)] in
theorem intrinsic_geodesic_and_jacobi_eventually_eq_radial
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : E) :
    ∀ᶠ t in 𝓝[>] (0 : Real),
      intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from u) t =
        Exponential.radialCurve (I := I) g p u t ∧
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from u)
          (show TangentSpace I p from w) t : E) =
        (Exponential.Variation.radialJacobiField (I := I) g p u w t : E) := by
  filter_upwards [] with t
  exact ⟨(congrFun (Exponential.Intrinsic.radialCurve_eq_intrinsicGeodesic (I := I) g hEnorm p u) t).symm,
    congrArg (fun z : TangentBundle I M => (z.snd : E))
      (congrFun (Exponential.Variation.intrinsicJacobi_eq_radialJacobiField (I := I) g hEnorm p u w) t)⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem linIndep_of_ortho
    {ι : Type*} [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : ι → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    LinearIndependent Real v := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  have hpair := congrArg (fun z : E => g.inner p z (v j)) hc
  change g.inner p (∑ i ∈ s, c i • v i) (v j) =
    g.inner p 0 (v j) at hpair
  rw [map_sum, sum_apply, map_zero,
    zero_apply] at hpair
  have hsummand : ∀ i ∈ s,
      g.inner p (c i • v i) (v j) =
        c i * (if i = j then 1 else 0) := by
    intro i _
    rw [ContinuousLinearMap.map_smul, smul_apply,
      smul_eq_mul, hON i j]
  rw [Finset.sum_congr rfl hsummand] at hpair
  rw [Finset.sum_eq_single_of_mem j hj] at hpair
  · simpa only [ite_eq_left, mul_one] using hpair
  · intro i _ hij
    rw [ite_eq_right (by simpa using hij), mul_zero]

omit [T2Space (TangentBundle I M)] in
private theorem intrinsic_geodesic_tangent_variation_smooth
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) :
    Variation.Coordinates.IsSmoothVariation (I := I) fun s t =>
      intrinsicGeodesic (I := I) g hEnorm p (u + s • w) t := by
  change ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
    (fun q : Real × Real =>
      intrinsicGeodesic (I := I) g hEnorm p (u + q.1 • w) q.2)
  exact (Exponential.Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w : E)).of_le
    ENat.LEInfty.out

omit [T2Space (TangentBundle I M)] in
private theorem intrinsicJacobi_diff
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (t : Real) :
    DifferentiableAt Real
        (chartRepAt (I := I)
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w) t) t ∧
      DifferentiableAt Real
        (chartRepAt (I := I)
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun s => covDerivAlong (I := I) g
            (intrinsicGeodesic (I := I) g hEnorm p u)
            (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w) s) t) t := by
  let F : Real → Real → M := fun s r =>
    intrinsicGeodesic (I := I) g hEnorm p (u + s • w) r
  have hF : Variation.Coordinates.IsSmoothVariation (I := I) F :=
    intrinsic_geodesic_tangent_variation_smooth (I := I) g hEnorm p u w
  have hbase :
      (fun r : Real => F 0 r) =
        intrinsicGeodesic (I := I) g hEnorm p u := by
    funext r
    simp only [F, zero_smul, add_zero]
  have hfield :
      (fun r : Real =>
        mfderiv 𝓘(Real, Real) I (fun s : Real => F s r) 0 (1 : Real)) =
        Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w := by
    funext r
    rfl
  constructor
  · have h :=
      Variation.FirstVariation.variationField_chartRep_differentiableAt (I := I) F hF t
    rw [hbase, hfield] at h
    exact h
  · have h :=
      Variation.FirstVariation.variationField_covDeriv_chartRep_differentiableAt (I := I) g F hF t
    rw [hbase, hfield] at h
    exact h

omit [T2Space (TangentBundle I M)] in
private theorem intrinsicVelocity_smul
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (c : Real) :
    ((Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (c • u) 1).snd : E) =
      c • ((Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p u c).snd : E) := by
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  have hfun :
      (fun s : Real =>
        intrinsicGeodesic (I := I) g hEnorm p (c • u) s) =
        fun s => γ (c * s) := by
    funext s
    calc
      intrinsicGeodesic (I := I) g hEnorm p (c • u) s =
          intrinsicGeodesic (I := I) g hEnorm p (s • (c • u)) 1 :=
        (intrinsicGeodesic_smul (I := I) g hEnorm p (c • u) s).symm
      _ = intrinsicGeodesic (I := I) g hEnorm p ((c * s) • u) 1 := by
        rw [smul_smul, mul_comm]
      _ = γ (c * s) := by
        simpa only [γ] using
          intrinsicGeodesic_smul (I := I) g hEnorm p u (c * s)
  have hγ :
      MDifferentiableAt 𝓘(Real, Real) I γ (c * 1) :=
    ((intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
      (Filter.univ_mem)).mdifferentiableAt (by norm_num)
  have hvel := Exponential.Variation.curveVelocity_comp_mul (I := I) γ c 1 hγ
  change
    (curveVelocity (I := I)
      (fun s => intrinsicGeodesic (I := I) g hEnorm p (c • u) s) 1 : E) =
      c • (curveVelocity (I := I) γ c : E)
  rw [hfun]
  have hct : c * 1 = c := mul_one c
  rw [hct] at hvel
  exact hvel

omit [T2Space (TangentBundle I M)] in
theorem intrinsicJacobi_perp_ne
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) {t : Real}
    (ht : t ≠ 0) (hperp : g.inner p u w = 0) :
    g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
        (curveVelocity (I := I)
          (intrinsicGeodesic (I := I) g hEnorm p u) t)
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w t) = 0 := by
  have hfield :
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w t : E) =
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p (t • u) (t • w) 1 : E) := by
    have hleft :
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w t : E) =
          mfderiv 𝓘(Real, E) I
            (fun z : E => expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from z))
            (t • (u : E)) (t • (w : E)) :=
      Exponential.Variation.intrinsic_jacobi_at (I := I) g hEnorm p (u : E) (w : E) t
    have hright :
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p (t • u) (t • w) 1 : E) =
          mfderiv 𝓘(Real, E) I
            (fun z : E => expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from z))
            (t • (u : E)) (t • (w : E)) := by
      change
        mfderiv 𝓘(Real, Real) I
            (fun s : Real =>
              intrinsicGeodesic (I := I) g hEnorm p
                (show TangentSpace I p from
                  t • (u : E) + s • (t • (w : E))) 1)
            0 (1 : Real) =
          mfderiv 𝓘(Real, E) I
            (fun z : E => expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from z))
            (t • (u : E)) (t • (w : E))
      exact Exponential.Variation.intrinsic_jacobi_one (I := I) g hEnorm p
        (t • (u : E)) (t • (w : E))
    exact hleft.trans hright.symm
  have hscaled :=
    Exponential.Variation.intrinsicJacobi_perp (I := I) g hEnorm p
      (t • u) (t • w)
  rw [intrinsicGeodesic_smul (I := I) g hEnorm p u t,
    intrinsicVelocity_smul (I := I) g hEnorm p u t, ← hfield] at hscaled
  have hright : g.inner p (t • u) (t • w) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul,
      hperp, mul_zero]
  rw [hright] at hscaled
  change
    g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
        (t • curveVelocity (I := I)
          (intrinsicGeodesic (I := I) g hEnorm p u) t)
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w t) = 0 at hscaled
  have hmul :
      t * g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w t) = 0 := by
    simpa only [map_smul, smul_apply, smul_eq_mul] using
      hscaled
  exact (mul_eq_zero.mp hmul).resolve_left ht

omit [T2Space (TangentBundle I M)] in
private theorem intrinsicGeodesic_smooth
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) :
    ContMDiff 𝓘(Real, Real) I (8 : Nat)
      (intrinsicGeodesic (I := I) g hEnorm p u) := by
  let F : Real → Real → M := fun s t =>
    intrinsicGeodesic (I := I) g hEnorm p (u + s • (0 : TangentSpace I p)) t
  have hF : Variation.Coordinates.IsSmoothVariation (I := I) F :=
    intrinsic_geodesic_tangent_variation_smooth (I := I) g hEnorm p u 0
  have hincl : ContMDiff 𝓘(Real, Real)
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (8 : Nat)
      (fun t : Real => ((0 : Real), t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hcomp := (hF : ContMDiff _ _ _ _).comp hincl
  have heq :
      ((fun q : Real × Real => F q.1 q.2) ∘
          fun t : Real => ((0 : Real), t)) =
        intrinsicGeodesic (I := I) g hEnorm p u := by
    funext t
    simp only [F, Function.comp_apply, zero_smul, add_zero]
  rw [heq] at hcomp
  exact hcomp

omit [T2Space (TangentBundle I M)] in
private theorem intrinsicJacobi_dperp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) {t : Real}
    (ht : t ≠ 0) (hperp : g.inner p u w = 0)
    (hJdiff : DifferentiableAt Real
      (chartRepAt (I := I)
        (intrinsicGeodesic (I := I) g hEnorm p u)
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w) t) t) :
    g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
      (curveVelocity (I := I)
        (intrinsicGeodesic (I := I) g hEnorm p u) t)
      (covDerivAlong (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm p u)
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w) t) = 0 := by
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  let J := Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w
  have hγInf : ContMDiff 𝓘(Real, Real) I (8 : Nat) γ :=
    intrinsicGeodesic_smooth (I := I) g hEnorm p u
  have hγ : ContMDiffAt 𝓘(Real, Real) I 2 γ t :=
    hγInf.contMDiffAt.of_le (by norm_num)
  have hgeo : HasGeodesicEquationAt (I := I) g γ t := by
    simpa only [γ] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u t
  have hvelDiff : DifferentiableAt Real
      (chartRepAt (I := I) γ (curveVelocity (I := I) γ) t) t := by
    change DifferentiableAt Real
      (fun u : Real =>
        ((trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt Real (γ u))
          (mfderiv 𝓘(Real, Real) I γ u (1 : Real))) t
    exact Derivative.velocity_coord_diff (I := I) γ t hγ
  have hinner := Variation.FirstVariation.inner_deriv_at (I := I) (n := (2 : WithTop ℕ∞))
    (by norm_num) g γ (curveVelocity (I := I) γ) J t hγ hvelDiff (by
      simpa only [γ, J] using hJdiff)
  have hne : ∀ᶠ s in 𝓝 t, s ≠ 0 :=
    eventually_ne_nhds ht
  have hzeroEv :
      (fun s : Real =>
        g.inner (γ s) (curveVelocity (I := I) γ s) (J s)) =ᶠ[𝓝 t]
        (fun _ : Real => 0) := by
    filter_upwards [hne] with s hs
    simpa only [γ, J] using
      intrinsicJacobi_perp_ne (I := I) g hEnorm p u w hs hperp
  have hzero : HasDerivAt
      (fun s : Real =>
        g.inner (γ s) (curveVelocity (I := I) γ s) (J s)) 0 t :=
    (hasDerivAt_const (x := t) (c := (0 : Real))).congr_of_eventuallyEq
      hzeroEv
  have hvelZero :
      covDerivAlong (I := I) g γ (curveVelocity (I := I) γ) t = 0 := by
    change covDerivAlong (I := I) g γ
      (fun s => mfderiv 𝓘(Real, Real) I γ s (1 : Real)) t = 0
    exact Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
      (I := I) g γ t hγ hgeo
  have huniq := hinner.unique hzero
  simp only [hvelZero, map_zero, zero_apply, zero_add] at huniq
  simpa only [γ, J] using huniq

omit [T2Space (TangentBundle I M)] in
private theorem intrinsicWronsk_zero
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w₁ w₂ : TangentSpace I p) (b : Real) :
    ∀ t ∈ Set.Icc (0 : Real) b,
      jacobiWronskian (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm p u)
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w₁)
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w₂) t = 0 := by
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  let J := Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w₁
  let K := Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w₂
  have hγInf : ContMDiff 𝓘(Real, Real) I (8 : Nat) γ :=
    intrinsicGeodesic_smooth (I := I) g hEnorm p u
  have hγ : ∀ t ∈ Set.Icc (0 : Real) b,
      ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t := by
    intro t ht
    exact hγInf.contMDiffAt.of_le (by norm_num)
  have hJdiff : ∀ t ∈ Set.Icc (0 : Real) b,
      DifferentiableAt Real (chartRepAt (I := I) γ J t) t := by
    intro t ht
    simpa only [γ, J] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u w₁ t).1
  have hKdiff : ∀ t ∈ Set.Icc (0 : Real) b,
      DifferentiableAt Real (chartRepAt (I := I) γ K t) t := by
    intro t ht
    simpa only [γ, K] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u w₂ t).1
  have hDJdiff : ∀ t ∈ Set.Icc (0 : Real) b,
      DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ J s) t) t := by
    intro t ht
    simpa only [γ, J] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u w₁ t).2
  have hDKdiff : ∀ t ∈ Set.Icc (0 : Real) b,
      DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ K s) t) t := by
    intro t ht
    simpa only [γ, K] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u w₂ t).2
  have hJacobianJ : ∀ t ∈ Set.Icc (0 : Real) b,
      IsJacobiAt (I := I) g γ J t := by
    intro t ht
    change IsJacobiAt (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm p u)
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w₁) t
    exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (w₁ : E) t
  have hJacobianK : ∀ t ∈ Set.Icc (0 : Real) b,
      IsJacobiAt (I := I) g γ K t := by
    intro t ht
    change IsJacobiAt (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm p u)
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w₂) t
    exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (w₂ : E) t
  have hJ0 : J 0 = 0 := by
    simpa only [J] using Exponential.Variation.intrinsicJacobi_zero (I := I) g hEnorm p u w₁
  have hK0 : K 0 = 0 := by
    simpa only [K] using Exponential.Variation.intrinsicJacobi_zero (I := I) g hEnorm p u w₂
  simpa only [γ, J, K] using
    wronskian_zero_on (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ J K hγ hJdiff hKdiff hDJdiff hDKdiff hJacobianJ hJacobianK hJ0 hK0

omit [T2Space (TangentBundle I M)] in
private theorem intrinsicJacobi_li
    {ι : Type*}
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (v : ι → TangentSpace I p)
    (hv : LinearIndependent Real v) {t : Real} (ht : t ≠ 0)
    (hno : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p (t • (u : E))) :
    LinearIndependent Real fun i =>
      Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i) t :=
  Exponential.Variation.linearIndependent_intrinsicJacobi_of_not_isConjVec g hEnorm p u v hv ht hno

theorem exists_intrMean
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q) (hb : 1 < b)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      LinearIndependent Real v ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      curveMean (I := I) g γ V 1 / ell ≤
        ((Module.finrank Real E - 1 : Nat) : Real) / ell +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  classical
  let d : Nat := Module.finrank Real E - 1
  by_cases hd0 : d = 0
  · let v : Fin d → TangentSpace I p := fun i => Fin.elim0 (hd0 ▸ i)
    have hv : LinearIndependent Real v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      exact Fin.elim0 (hd0 ▸ i)
    have hperp : ∀ i, g.inner p u (v i) = 0 := by
      intro i
      exact Fin.elim0 (hd0 ▸ i)
    refine ⟨v, hv, hperp, ?_⟩
    have hmean0 :
        curveMean (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) 1 = 0 := by
      simp only [curveMean, Matrix.trace]
      apply Finset.sum_eq_zero
      intro i hi
      exact Fin.elim0 (hd0 ▸ i)
    simp only [d, hd0, Nat.cast_zero, zero_div, zero_mul, add_zero,
      hmean0]
    exact le_rfl
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    obtain ⟨v, hON, hperp'⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g p u hu
    have hperp : ∀ i, g.inner p u (v i) = 0 := by
      intro i
      rw [g.symm p u (v i)]
      exact hperp' i
    have hv : LinearIndependent Real v :=
      linIndep_of_ortho (I := I) g p v hON
    refine ⟨v, hv, hperp, ?_⟩
    let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
    let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i =>
      Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
    let ell : Real := Real.sqrt (g.inner p u u)
    have hell : 0 < ell := Real.sqrt_pos.2 hu
    have hγInf : ContMDiff 𝓘(Real, Real) I (8 : Nat) γ :=
      intrinsicGeodesic_smooth (I := I) g hEnorm p u
    have hγ : ∀ t ∈ Set.Ioo (0 : Real) b,
        ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t := by
      intro t ht
      exact hγInf.contMDiffAt.of_le (by norm_num)
    have hspeed : ∀ t ∈ Set.Ioo (0 : Real) b,
        g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) = ell ^ 2 := by
      intro t ht
      calc
        g.inner (γ t) (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t) =
            g.inner p u u := by
          change g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
            (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1)
            (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1) =
              g.inner p u u
          exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
        _ = ell ^ 2 := (Real.sq_sqrt hu.le).symm
    have hVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
      intro t ht i
      exact (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
    have hDVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        DifferentiableAt Real
          (chartRepAt (I := I) γ
            (fun s => covDerivAlong (I := I) g γ (V i) s) t) t := by
      intro t ht i
      exact (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).2
    have hVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
      intro t ht i
      exact intrinsicJacobi_perp_ne (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
    have hDVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t)
          (covDerivAlong (I := I) g γ (V i) t) = 0 := by
      intro t ht i
      exact intrinsicJacobi_dperp (I := I) g hEnorm p u (v i) ht.1.ne'
        (hperp i) (hVdiff t ht i)
    have hLI : ∀ t ∈ Set.Ioo (0 : Real) b,
        LinearIndependent Real fun i => V i t := by
      intro t ht
      exact intrinsicJacobi_li (I := I) g hEnorm p u v hv ht.1.ne' (hno t ht)
    have hW : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i j,
        jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
      intro t ht i j
      exact intrinsicWronsk_zero (I := I) g hEnorm p u (v i) (v j) b t
        ⟨ht.1.le, ht.2.le⟩
    have hJ : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        IsJacobiAt (I := I) g γ (V i) t := by
      intro t ht i
      exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) t
    have hRatio : ∃ C : Real, 0 < C ∧
        ∀ᶠ t in 𝓝[>] (0 : Real),
          C ≤ Gram.curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) d t := by
      obtain ⟨C, hC, hraw⟩ :=
        JacobiRiccati.exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
          g p (u : E) (fun i => (v i : E)) (q * ell) hv
      have hcurve :
          ∀ᶠ t in 𝓝[>] (0 : Real),
            γ t = Exponential.radialCurve (I := I) g p (u : E) t := by
        filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (0 : E)]
          with t ht
        exact ht.1
      have hfield_i : ∀ i,
          ∀ᶠ t in 𝓝[>] (0 : Real),
            (V i t : E) =
              (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) := by
        intro i
        filter_upwards [
          intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (v i : E)] with t ht
        exact ht.2
      have hfields :
          ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
            (V i t : E) =
              (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) :=
        Filter.eventually_all.2 hfield_i
      refine ⟨C, hC, ?_⟩
      filter_upwards [hraw, hcurve, hfields] with t hrt hct hft
      have hgram :
          Gram.curveGram (I := I) g γ V t =
            Gram.curveGram (I := I) g
              (Exponential.radialCurve (I := I) g p (u : E))
              (fun i => Exponential.Variation.radialJacobiField (I := I) g p
                (u : E) (v i : E)) t := by
        ext i j
        simp only [Gram.curveGram, Matrix.of_apply]
        rw [hct, hft i, hft j]
      calc
        C ≤ Gram.curveDensity (I := I) g
              (Exponential.radialCurve (I := I) g p (u : E))
              (fun i => Exponential.Variation.radialJacobiField (I := I) g p
                (u : E) (v i : E)) t /
              HyperbolicModel.hyperbolicDensity (q * ell) (Fintype.card (Fin d)) t := hrt
        _ = Gram.curveDensity (I := I) g γ V t /
              HyperbolicModel.hyperbolicDensity (q * ell) d t := by
          rw [Fintype.card_fin]
          simp only [Gram.curveDensity, hgram]
    have hmean := curveMean_le_hyperbolic
      (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ V q ell b hq hell (Fintype.card_fin d) hd hγ hspeed
      hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRic hRatio
    have hone : (1 : Real) ∈ Set.Ioo (0 : Real) b :=
      ⟨zero_lt_one, hb⟩
    have hmean1 := hmean 1 hone
    have hhyp :=
      hyperbolicMeanCurv_le d (mul_nonneg hq hell.le) (by norm_num : (0 : Real) < 1)
    have hrawBound :
        curveMean (I := I) g γ V 1 ≤
          (d : Real) + (d : Real) * q * ell := by
      calc
        curveMean (I := I) g γ V 1 ≤
            HyperbolicModel.hyperbolicMeanCurv (q * ell) d 1 := hmean1
        _ ≤ (d : Real) / 1 + (d : Real) * (q * ell) := hhyp
        _ = (d : Real) + (d : Real) * q * ell := by ring
    apply (div_le_iff₀ hell).2
    calc
      curveMean (I := I) g γ V 1 ≤
          (d : Real) + (d : Real) * q * ell := hrawBound
      _ = ((d : Real) / ell + (d : Real) * q) * ell := by
        rw [add_mul, div_mul_cancel₀ _ hell.ne']

theorem exists_intrRatio
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      LinearIndependent Real v ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      AntitoneOn
        (fun t => Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t)
        (Set.Ioo (0 : Real) b) := by
  classical
  let d : Nat := Module.finrank Real E - 1
  obtain ⟨v, hON, hperp'⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g p u hu
  have hperp : ∀ i, g.inner p u (v i) = 0 := by
    intro i
    rw [g.symm p u (v i)]
    exact hperp' i
  have hv : LinearIndependent Real v :=
    linIndep_of_ortho (I := I) g p v hON
  refine ⟨v, hv, hperp, ?_⟩
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i =>
    Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : Real := Real.sqrt (g.inner p u u)
  have hell : 0 < ell := by
    simpa only [ell] using Real.sqrt_pos.2 hu
  have hγInf : ContMDiff 𝓘(Real, Real) I (8 : Nat) γ :=
    intrinsicGeodesic_smooth (I := I) g hEnorm p u
  have hγ : ∀ t ∈ Set.Ioo (0 : Real) b,
      ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t := by
    intro t ht
    exact hγInf.contMDiffAt.of_le (by norm_num)
  have hspeed : ∀ t ∈ Set.Ioo (0 : Real) b,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = ell ^ 2 := by
    intro t ht
    calc
      g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) =
          g.inner p u u := by
        change g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
          (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1)
          (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1) =
            g.inner p u u
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
      _ = ell ^ 2 := (Real.sq_sqrt hu.le).symm
  have hVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
  have hDVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).2
  have hVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      intrinsicJacobi_perp_ne (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
  have hDVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      intrinsicJacobi_dperp (I := I) g hEnorm p u (v i) ht.1.ne'
        (hperp i) (hVdiff t ht i)
  have hLI : ∀ t ∈ Set.Ioo (0 : Real) b,
      LinearIndependent Real fun i => V i t := by
    intro t ht
    simpa only [γ, V] using
      intrinsicJacobi_li (I := I) g hEnorm p u v hv ht.1.ne' (hno t ht)
  have hW : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i j,
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
    intro t ht i j
    simpa only [γ, V] using
      intrinsicWronsk_zero (I := I) g hEnorm p u (v i) (v j) b t
        ⟨ht.1.le, ht.2.le⟩
  have hJ : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t := by
    intro t ht i
    change IsJacobiAt (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm p u)
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t
    exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) t
  have hRatio : ∃ C : Real, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : Real),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * ell) d t := by
    obtain ⟨C, hC, hraw⟩ :=
      JacobiRiccati.exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
        g p (u : E) (fun i => (v i : E)) (q * ell) hv
    have hcurve :
        ∀ᶠ t in 𝓝[>] (0 : Real),
          γ t = Exponential.radialCurve (I := I) g p (u : E) t := by
      filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (0 : E)]
        with t ht
      simpa only [γ] using ht.1
    have hfield_i : ∀ i,
        ∀ᶠ t in 𝓝[>] (0 : Real),
          (V i t : E) =
            (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) := by
      intro i
      filter_upwards [
        intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (v i : E)] with t ht
      simpa only [V] using ht.2
    have hfields :
        ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
          (V i t : E) =
            (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) :=
      Filter.eventually_all.2 hfield_i
    refine ⟨C, hC, ?_⟩
    filter_upwards [hraw, hcurve, hfields] with t hrt hct hft
    have hgram :
        Gram.curveGram (I := I) g γ V t =
          Gram.curveGram (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p
              (u : E) (v i : E)) t := by
      ext i j
      simp only [Gram.curveGram, Matrix.of_apply]
      rw [hct, hft i, hft j]
    calc
      C ≤ Gram.curveDensity (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p
              (u : E) (v i : E)) t /
            HyperbolicModel.hyperbolicDensity (q * ell) (Fintype.card (Fin d)) t := hrt
      _ = Gram.curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) d t := by
        rw [Fintype.card_fin]
        simp only [Gram.curveDensity, hgram]
  have hmean := curveMean_le_hyperbolic
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V q ell b hq hell (Fintype.card_fin d) hd hγ hspeed
    hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRic hRatio
  exact curveRatio_anti (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V (q * ell) b d (mul_nonneg hq hell.le) hγ hVdiff hLI hW hmean

theorem intrinsicRatioOfFrame
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    let γ := intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
    let ell := Real.sqrt (g.inner p u u)
    AntitoneOn
      (fun t => Gram.curveDensity (I := I) g γ V t /
        HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t)
      (Set.Ioo (0 : Real) b) := by
  classical
  let d : Nat := Module.finrank Real E - 1
  have hv : LinearIndependent Real v :=
    linIndep_of_ortho (I := I) g p v hON
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i =>
    Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : Real := Real.sqrt (g.inner p u u)
  have hell : 0 < ell := by
    simpa only [ell] using Real.sqrt_pos.2 hu
  have hγInf : ContMDiff 𝓘(Real, Real) I (8 : Nat) γ :=
    intrinsicGeodesic_smooth (I := I) g hEnorm p u
  have hγ : ∀ t ∈ Set.Ioo (0 : Real) b,
      ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t := by
    intro t ht
    exact hγInf.contMDiffAt.of_le (by norm_num)
  have hspeed : ∀ t ∈ Set.Ioo (0 : Real) b,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = ell ^ 2 := by
    intro t ht
    calc
      g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) =
          g.inner p u u := by
        change g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
          (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1)
          (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1) =
            g.inner p u u
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
      _ = ell ^ 2 := (Real.sq_sqrt hu.le).symm
  have hVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
  have hDVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).2
  have hVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      intrinsicJacobi_perp_ne (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
  have hDVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      intrinsicJacobi_dperp (I := I) g hEnorm p u (v i) ht.1.ne'
        (hperp i) (hVdiff t ht i)
  have hLI : ∀ t ∈ Set.Ioo (0 : Real) b,
      LinearIndependent Real fun i => V i t := by
    intro t ht
    simpa only [γ, V] using
      intrinsicJacobi_li (I := I) g hEnorm p u v hv ht.1.ne' (hno t ht)
  have hW : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i j,
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
    intro t ht i j
    simpa only [γ, V] using
      intrinsicWronsk_zero (I := I) g hEnorm p u (v i) (v j) b t
        ⟨ht.1.le, ht.2.le⟩
  have hJ : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t := by
    intro t ht i
    change IsJacobiAt (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm p u)
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t
    exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) t
  have hRatio : ∃ C : Real, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : Real),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * ell) d t := by
    obtain ⟨C, hC, hraw⟩ :=
      JacobiRiccati.exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
        g p (u : E) (fun i => (v i : E)) (q * ell) hv
    have hcurve :
        ∀ᶠ t in 𝓝[>] (0 : Real),
          γ t = Exponential.radialCurve (I := I) g p (u : E) t := by
      filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (0 : E)]
        with t ht
      simpa only [γ] using ht.1
    have hfield_i : ∀ i,
        ∀ᶠ t in 𝓝[>] (0 : Real),
          (V i t : E) =
            (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) := by
      intro i
      filter_upwards [
        intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (v i : E)] with t ht
      simpa only [V] using ht.2
    have hfields :
        ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
          (V i t : E) =
            (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) :=
      Filter.eventually_all.2 hfield_i
    refine ⟨C, hC, ?_⟩
    filter_upwards [hraw, hcurve, hfields] with t hrt hct hft
    have hgram :
        Gram.curveGram (I := I) g γ V t =
          Gram.curveGram (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p
              (u : E) (v i : E)) t := by
      ext i j
      simp only [Gram.curveGram, Matrix.of_apply]
      rw [hct, hft i, hft j]
    calc
      C ≤ Gram.curveDensity (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p
              (u : E) (v i : E)) t /
            HyperbolicModel.hyperbolicDensity (q * ell) (Fintype.card (Fin d)) t := hrt
      _ = Gram.curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) d t := by
        rw [Fintype.card_fin]
        simp only [Gram.curveDensity, hgram]
  have hmean := curveMean_le_hyperbolic
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V q ell b hq hell (Fintype.card_fin d) hd hγ hspeed
    hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRic hRatio
  exact curveRatio_anti (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V (q * ell) b d (mul_nonneg hq hell.le) hγ hVdiff hLI hW hmean

omit [T2Space (TangentBundle I M)] in
theorem intrinsicRatioOfFrame_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : ∀ t ∈ Set.Ioo (0 : Real) b,
      -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
          g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t) ≤
        ricciTensor (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)) :
    let γ := intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
    let ell := Real.sqrt (g.inner p u u)
    AntitoneOn
      (fun t => Gram.curveDensity (I := I) g γ V t /
        HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t)
      (Set.Ioo (0 : Real) b) := by
  classical
  let d : Nat := Module.finrank Real E - 1
  have hv : LinearIndependent Real v :=
    linIndep_of_ortho (I := I) g p v hON
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i =>
    Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : Real := Real.sqrt (g.inner p u u)
  have hell : 0 < ell := by
    simpa only [ell] using Real.sqrt_pos.2 hu
  have hγInf : ContMDiff 𝓘(Real, Real) I ∞ γ :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hγ : ∀ t ∈ Set.Ioo (0 : Real) b,
      ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t := by
    intro t ht
    exact hγInf.contMDiffAt.of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hspeed : ∀ t ∈ Set.Ioo (0 : Real) b,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = ell ^ 2 := by
    intro t ht
    calc
      g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) =
          g.inner p u u := by
        change g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
          (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1)
          (mfderiv 𝓘(Real, Real) I (intrinsicGeodesic (I := I) g hEnorm p u) t 1) =
            g.inner p u u
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
      _ = ell ^ 2 := (Real.sq_sqrt hu.le).symm
  have hVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
  have hDVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).2
  have hVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      intrinsicJacobi_perp_ne (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
  have hDVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      Exponential.Variation.intrinsicJacobi_dperp (I := I) g hEnorm p u (v i) ht.1.ne'
        (hperp i)
  have hLI : ∀ t ∈ Set.Ioo (0 : Real) b,
      LinearIndependent Real fun i => V i t := by
    intro t ht
    simpa only [γ, V] using
      Exponential.Variation.linearIndependent_intrinsicJacobi_of_not_isConjVec (I := I) g hEnorm p u v hv
        ht.1.ne' (hno t ht)
  have hW : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i j,
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
    intro t ht i j
    exact wronskian_eq_zero (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ (V i) (V j) (hγInf.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).1)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).1)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).2)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).2)
      (fun s _ => by
        change IsJacobiAt (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) s
        exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) s)
      (fun s _ => by
        change IsJacobiAt (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v j)) s
        exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v j : E) s)
      (by simp [V]) (by simp [V]) t ⟨ht.1.le, ht.2.le⟩
  have hJ : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t := by
    intro t ht i
    change IsJacobiAt (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm p u)
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t
    exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) t
  have hRatio : ∃ C : Real, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : Real),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * ell) d t := by
    obtain ⟨C, hC, hraw⟩ :=
      JacobiRiccati.exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
        g p (u : E) (fun i => (v i : E)) (q * ell) hv
    have hcurve :
        ∀ᶠ t in 𝓝[>] (0 : Real),
          γ t = Exponential.radialCurve (I := I) g p (u : E) t := by
      filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (0 : E)]
        with t ht
      simpa only [γ] using ht.1
    have hfield_i : ∀ i,
        ∀ᶠ t in 𝓝[>] (0 : Real),
          (V i t : E) =
            (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) := by
      intro i
      filter_upwards [
        intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (v i : E)] with t ht
      simpa only [V] using ht.2
    have hfields :
        ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
          (V i t : E) =
            (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) :=
      Filter.eventually_all.2 hfield_i
    refine ⟨C, hC, ?_⟩
    filter_upwards [hraw, hcurve, hfields] with t hrt hct hft
    have hgram :
        Gram.curveGram (I := I) g γ V t =
          Gram.curveGram (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p
              (u : E) (v i : E)) t := by
      ext i j
      simp only [Gram.curveGram, Matrix.of_apply]
      rw [hct, hft i, hft j]
    calc
      C ≤ Gram.curveDensity (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p
              (u : E) (v i : E)) t /
            HyperbolicModel.hyperbolicDensity (q * ell) (Fintype.card (Fin d)) t := hrt
      _ = Gram.curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) d t := by
        rw [Fintype.card_fin]
        simp only [Gram.curveDensity, hgram]
  have hmean := curveMean_le_on
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V q ell b hq hell (Fintype.card_fin d) hd hγ hspeed
    hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRic hRatio
  exact curveRatio_anti (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V (q * ell) b d (mul_nonneg hq hell.le) hγ hVdiff hLI hW hmean

omit [T2Space (TangentBundle I M)] in
theorem curveDensity_intrinsicJacobi_deriv_le
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (b : Real)
    (hu : 0 < g.inner p u u)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hno : ∀ t ∈ Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g 0) :
    let γ := intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i ↦ Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
    ∀ t ∈ Ioo (0 : Real) b,
      HasDerivAt (Gram.curveDensity (I := I) g γ V)
          (curveMean (I := I) g γ V t *
            Gram.curveDensity (I := I) g γ V t) t ∧
        curveMean (I := I) g γ V t *
            Gram.curveDensity (I := I) g γ V t ≤
          ((Module.finrank Real E - 1 : Nat) : Real) / t *
            Gram.curveDensity (I := I) g γ V t := by
  classical
  let d : Nat := Module.finrank Real E - 1
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i ↦
    Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
  dsimp only
  intro t ht
  have hLI : LinearIndependent Real fun i ↦ V i t := by
    simpa only [γ, V] using
      Exponential.Variation.linearIndependent_intrinsicJacobi_of_not_isConjVec (I := I) g hEnorm p u v hv ht.1.ne' (hno t ht)
  have hγInf : ContMDiff 𝓘(Real, Real) I
      ((⊤ : ℕ∞) : WithTop ℕ∞) γ := by
    exact intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hγ : ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t :=
    hγInf.contMDiffAt.of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hVdiff : ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
    intro i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
  have hW : ∀ i j, jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
    intro i j
    exact wronskian_eq_zero (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ (V i) (V j)
      (hγInf.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
      (fun s _ ↦ by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).1)
      (fun s _ ↦ by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).1)
      (fun s _ ↦ by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).2)
      (fun s _ ↦ by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).2)
      (fun s _ ↦ by
        convert Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) s using 1
        · funext r
          rfl)
      (fun s _ ↦ by
        convert Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v j : E) s using 1
        · funext r
          rfl)
      (by simp [V]) (by simp [V]) t ⟨ht.1.le, ht.2.le⟩
  have hu0 : (u : E) ≠ 0 := by
    intro h
    rw [h] at hu
    simp at hu
  have hdom s (hs : s ∈ Ioo (0 : ℝ) b) :
      (show TangentSpace I p from s • (u : E)) ∈ Exponential.expDomain (I := I) g p := by
    rw [Exponential.Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact mem_univ _
  have hinj s (hs : s ∈ Ioo (0 : ℝ) b) : Injective (mfderiv 𝓘(ℝ, E) I
      (fun x : E => Exponential.expMap (I := I) g p x) (s • (u : E))) := by
    rw [Exponential.Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
    exact Classical.not_not.mp (hno s hs)
  have hfields :
      (fun i s => (Exponential.Variation.radialJacobiField (I := I) g p u (v i) s : E)) =
        fun i s => (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i) s : E) := by
    funext i s
    exact (congrArg (fun z : TangentBundle I M => (z.snd : E))
      (congrFun (Exponential.Variation.intrinsicJacobi_eq_radialJacobiField g hEnorm p u (v i)) s)).symm
  have hmeanModel :
      curveMean (I := I) g γ V t ≤ HyperbolicModel.hyperbolicMeanCurv 0 d t := by
    have h := curveMean_radialJacobiField_le_hyperbolicMeanCurv
      (I := I) g p (u : E) hu0 (fun i => (v i : E)) hv hperp
      (Fintype.card_fin d) 0 b (by norm_num) hdom hinj
      (fun s hs => by simpa using hRic _ (curveVelocity (I := I)
        (Exponential.radialCurve (I := I) g p u) s)) t ht
    have hcurve : Exponential.radialCurve (I := I) g p u =
        intrinsicGeodesic (I := I) g hEnorm p u :=
      Exponential.Intrinsic.radialCurve_eq_intrinsicGeodesic g hEnorm p u
    rw [hcurve] at h
    simpa only [zero_mul, hfields, γ, V, d] using h
  have hmodel : HyperbolicModel.hyperbolicMeanCurv 0 d t ≤ (d : Real) / t := by
    simpa only [add_zero, mul_zero] using
      hyperbolicMeanCurv_le (q := (0 : Real)) (r := t) d (by norm_num) ht.1
  have hmean : curveMean (I := I) g γ V t ≤ (d : Real) / t :=
    hmeanModel.trans hmodel
  have hJderiv : HasDerivAt (Gram.curveDensity (I := I) g γ V)
      (curveMean (I := I) g γ V t *
        Gram.curveDensity (I := I) g γ V t) t := by
    refine (hasDerivAt_symmDen (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ V t hγ hVdiff
      (curveGram_det_pos (I := I) g γ V t hLI) hW).congr_deriv ?_
    rw [curveMean, curveShape]
  have hmul := mul_le_mul_of_nonneg_right hmean
    (curveDensity_pos (I := I) g γ V t hLI).le
  simpa only [γ, V, d] using And.intro hJderiv hmul




end DifferentialGeometry.Geometry.Comparison.Volume.Bishop

end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem linIndep_ortho
    {ι : Type*} [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : ι → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    LinearIndependent Real v := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  have hpair := congrArg (fun z : E => g.inner p z (v j)) hc
  change g.inner p (∑ i ∈ s, c i • v i) (v j) =
    g.inner p 0 (v j) at hpair
  rw [map_sum, sum_apply, map_zero,
    zero_apply] at hpair
  have hsummand : ∀ i ∈ s,
      g.inner p (c i • v i) (v j) =
        c i * (if i = j then 1 else 0) := by
    intro i _
    rw [ContinuousLinearMap.map_smul, smul_apply,
      smul_eq_mul, hON i j]
  rw [Finset.sum_congr rfl hsummand] at hpair
  rw [Finset.sum_eq_single_of_mem j hj] at hpair
  · simpa only [ite_eq_left, mul_one] using hpair
  · intro i _ hij
    rw [ite_eq_right (by simpa using hij), mul_zero]

omit [T2Space (TangentBundle I M)] in
private theorem intrinsicJacobi_li_on
    {ι : Type*}
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (v : ι → TangentSpace I p)
    (hv : LinearIndependent Real v) {t : Real} (ht : t ≠ 0)
    (hno : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p (t • (u : E))) :
    LinearIndependent Real fun i =>
      Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i) t := by
  let L : E →L[Real] E :=
    mfderiv 𝓘(Real, E) I
      (fun z : E => expMapIntrinsic (I := I) g hEnorm p
        (show TangentSpace I p from z))
      (t • (u : E))
  have hLinj : Function.Injective L := by
    unfold ConjugatePoint.IsConjVec at hno
    exact Classical.not_not.mp hno
  let a : Realˣ := Units.mk0 t ht
  let as : ι → Realˣ := fun _ => a
  have hscaled : LinearIndependent Real fun i => t • v i := by
    have has : as • v = fun i => t • v i := by
      funext i
      rfl
    rw [← has]
    exact hv.units_smul as
  have hmapped : LinearIndependent Real fun i => L (t • (v i : E)) :=
    hscaled.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hLinj)
  have hfield :
      (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i) t) =
        fun i => L (t • (v i : E)) := by
    funext i
    unfold Exponential.Variation.intrinsicJacobi
    dsimp only [L]
    apply eq_of_heq
    exact heq_of_eq
      (Exponential.Variation.intrinsic_jacobi_at (I := I) g hEnorm p (u : E) (v i : E) t)
  rw [hfield]
  exact hmapped

theorem exists_intrMean_at_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q s b : Real)
    (hq : 0 ≤ q) (hs : 0 < s) (hsb : s < b)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : 0 < Module.finrank Real E - 1 →
      let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Set.Ioo (0 : Real) b,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (γ t) (curveVelocity (I := I) γ t)
              (curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t)) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      LinearIndependent Real v ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      curveMean (I := I) g γ V s / ell ≤
        ((Module.finrank Real E - 1 : Nat) : Real) / (s * ell) +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  classical
  let d : Nat := Module.finrank Real E - 1
  by_cases hd0 : d = 0
  · let v : Fin d → TangentSpace I p := fun i => Fin.elim0 (hd0 ▸ i)
    have hv : LinearIndependent Real v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      exact Fin.elim0 (hd0 ▸ i)
    have hperp : ∀ i, g.inner p u (v i) = 0 := by
      intro i
      exact Fin.elim0 (hd0 ▸ i)
    refine ⟨v, hv, hperp, ?_⟩
    have hmean0 :
        curveMean (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) s = 0 := by
      simp only [curveMean, Matrix.trace]
      apply Finset.sum_eq_zero
      intro i hi
      exact Fin.elim0 (hd0 ▸ i)
    simp only [d, hd0, Nat.cast_zero, zero_div, zero_mul, add_zero,
      hmean0]
    exact le_rfl
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    obtain ⟨v, hON, hperp'⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g p u hu
    have hperp : ∀ i, g.inner p u (v i) = 0 := by
      intro i
      rw [g.symm p u (v i)]
      exact hperp' i
    have hv : LinearIndependent Real v :=
      linIndep_ortho (I := I) g p v hON
    refine ⟨v, hv, hperp, ?_⟩
    let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
    let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i =>
      Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
    let ell : Real := Real.sqrt (g.inner p u u)
    have hell : 0 < ell := by
      simpa only [ell] using Real.sqrt_pos.2 hu
    have hγInf : ContMDiff 𝓘(Real, Real) I ∞ γ :=
      intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
    have hγ : ∀ t ∈ Set.Ioo (0 : Real) b,
        ContMDiffAt 𝓘(Real, Real) I (2 : WithTop ℕ∞) γ t := by
      intro t ht
      exact hγInf.contMDiffAt.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hspeed : ∀ t ∈ Set.Ioo (0 : Real) b,
        g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) = ell ^ 2 := by
      intro t ht
      calc
        g.inner (γ t) (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t) =
            g.inner p u u := by
          change g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
            (mfderiv 𝓘(Real, Real) I
              (intrinsicGeodesic (I := I) g hEnorm p u) t 1)
            (mfderiv 𝓘(Real, Real) I
              (intrinsicGeodesic (I := I) g hEnorm p u) t 1) =
              g.inner p u u
          exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
        _ = ell ^ 2 := (Real.sq_sqrt hu.le).symm
    have hVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        DifferentiableAt Real (chartRepAt (I := I) γ (V i) t) t := by
      intro t ht i
      simpa only [γ, V] using
        (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
    have hDVdiff : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        DifferentiableAt Real
          (chartRepAt (I := I) γ
            (fun s => covDerivAlong (I := I) g γ (V i) s) t) t := by
      intro t ht i
      simpa only [γ, V] using
        (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).2
    have hVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
      intro t ht i
      simpa only [γ, V] using
        intrinsicJacobi_perp_ne (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
    have hDVperp : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        g.inner (γ t) (curveVelocity (I := I) γ t)
          (covDerivAlong (I := I) g γ (V i) t) = 0 := by
      intro t ht i
      simpa only [γ, V] using
        Exponential.Variation.intrinsicJacobi_dperp (I := I) g hEnorm p u (v i) ht.1.ne'
          (hperp i)
    have hLI : ∀ t ∈ Set.Ioo (0 : Real) b,
        LinearIndependent Real fun i => V i t := by
      intro t ht
      simpa only [γ, V] using
        intrinsicJacobi_li_on (I := I) g hEnorm p u v hv ht.1.ne' (hno t ht)
    have hW : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i j,
        jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
      intro t ht i j
      exact wronskian_eq_zero (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
        g γ (V i) (V j) (hγInf.of_le
          (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
        (fun s _ => by simpa only [γ, V] using
          (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).1)
        (fun s _ => by simpa only [γ, V] using
          (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).1)
        (fun s _ => by simpa only [γ, V] using
          (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).2)
        (fun s _ => by simpa only [γ, V] using
          (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).2)
        (fun s _ => by
          change IsJacobiAt (I := I) g
            (intrinsicGeodesic (I := I) g hEnorm p u)
            (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) s
          exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) s)
        (fun s _ => by
          change IsJacobiAt (I := I) g
            (intrinsicGeodesic (I := I) g hEnorm p u)
            (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v j)) s
          exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v j : E) s)
        (by simp [V]) (by simp [V]) t ⟨ht.1.le, ht.2.le⟩
    have hJ : ∀ t ∈ Set.Ioo (0 : Real) b, ∀ i,
        IsJacobiAt (I := I) g γ (V i) t := by
      intro t ht i
      change IsJacobiAt (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm p u)
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t
      exact Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) t
    have hRicγ : ∀ t ∈ Set.Ioo (0 : Real) b,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (γ t) (curveVelocity (I := I) γ t)
              (curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t) := by
      intro t ht
      simpa only [γ] using hRic hd t ht
    have hRatio : ∃ C : Real, 0 < C ∧
        ∀ᶠ t in 𝓝[>] (0 : Real),
          C ≤ Gram.curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) d t := by
      obtain ⟨C, hC, hraw⟩ :=
        JacobiRiccati.exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
          g p (u : E) (fun i => (v i : E)) (q * ell) hv
      have hcurve :
          ∀ᶠ t in 𝓝[>] (0 : Real),
            γ t = Exponential.radialCurve (I := I) g p (u : E) t := by
        filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (0 : E)]
          with t ht
        simpa only [γ] using ht.1
      have hfield_i : ∀ i,
          ∀ᶠ t in 𝓝[>] (0 : Real),
            (V i t : E) =
              (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) := by
        intro i
        filter_upwards [
          intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (v i : E)] with t ht
        simpa only [V] using ht.2
      have hfields :
          ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
            (V i t : E) =
              (Exponential.Variation.radialJacobiField (I := I) g p (u : E) (v i : E) t : E) :=
        Filter.eventually_all.2 hfield_i
      refine ⟨C, hC, ?_⟩
      filter_upwards [hraw, hcurve, hfields] with t hrt hct hft
      have hgram :
          Gram.curveGram (I := I) g γ V t =
            Gram.curveGram (I := I) g
              (Exponential.radialCurve (I := I) g p (u : E))
              (fun i => Exponential.Variation.radialJacobiField (I := I) g p
                (u : E) (v i : E)) t := by
        ext i j
        simp only [Gram.curveGram, Matrix.of_apply]
        rw [hct, hft i, hft j]
      calc
        C ≤ Gram.curveDensity (I := I) g
              (Exponential.radialCurve (I := I) g p (u : E))
              (fun i => Exponential.Variation.radialJacobiField (I := I) g p
                (u : E) (v i : E)) t /
              HyperbolicModel.hyperbolicDensity (q * ell) (Fintype.card (Fin d)) t := hrt
        _ = Gram.curveDensity (I := I) g γ V t /
              HyperbolicModel.hyperbolicDensity (q * ell) d t := by
          rw [Fintype.card_fin]
          simp only [Gram.curveDensity, hgram]
    have hmean := curveMean_le_on
      (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ V q ell b hq hell (Fintype.card_fin d) hd hγ hspeed
      hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRicγ hRatio
    have hsmem : s ∈ Set.Ioo (0 : Real) b :=
      ⟨hs, hsb⟩
    have hmeans := hmean s hsmem
    have hhyp := hyperbolicMeanCurv_le d (mul_nonneg hq hell.le) hs
    have hrawBound :
        curveMean (I := I) g γ V s ≤
          (d : Real) / s + (d : Real) * q * ell := by
      calc
        curveMean (I := I) g γ V s ≤
            HyperbolicModel.hyperbolicMeanCurv (q * ell) d s := hmeans
        _ ≤ (d : Real) / s + (d : Real) * (q * ell) := hhyp
        _ = (d : Real) / s + (d : Real) * q * ell := by ring
    apply (div_le_iff₀ hell).2
    calc
      curveMean (I := I) g γ V s ≤
          (d : Real) / s + (d : Real) * q * ell := hrawBound
      _ = ((d : Real) / (s * ell) + (d : Real) * q) * ell := by
        field_simp [hs.ne', hell.ne']

theorem exists_intrMean_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q) (hb : 1 < b)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : 0 < Module.finrank Real E - 1 →
      let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Set.Ioo (0 : Real) b,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (γ t) (curveVelocity (I := I) γ t)
              (curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t)) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      LinearIndependent Real v ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      curveMean (I := I) g γ V 1 / ell ≤
        ((Module.finrank Real E - 1 : Nat) : Real) / ell +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  simpa only [one_mul] using
    exists_intrMean_at_on (I := I) g hEnorm p u q 1 b hq zero_lt_one hb hu hno hRic




end DifferentialGeometry.Geometry.Comparison.Volume.Bishop

end
