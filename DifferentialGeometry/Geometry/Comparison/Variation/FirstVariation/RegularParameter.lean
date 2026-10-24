import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.Compactness.Compact
import DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.CurvatureCommutation
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.ArcLength
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.SpeedDerivative
import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Analysis.Calculus.ParametricIntervalIntegral

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem speed_positivity_near
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L s₀ : ℝ)
    (hf : IsSmoothVariation (I := I) f)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < speedSq (I := I) g f s₀ t) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ t ∈ Set.Icc 0 L,
        c ≤ Real.sqrt (speedSq (I := I) g f s t) := by
  classical
  have hsq_cont : Continuous (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) :=
    speedSq_continuous (I := I) (M := M) g f hf
  have hslice_cont : ContinuousOn (fun t : ℝ => speedSq (I := I) g f s₀ t) (Set.Icc 0 L) :=
    (hsq_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨m, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, m ≤ speedSq (I := I) g f s₀ t := by
    rcases (Set.eq_empty_or_nonempty (Set.Icc (0 : ℝ) L)) with hEmpty | hNe
    · refine ⟨1, one_pos, fun t ht => ?_⟩
      rw [hEmpty] at ht
      exact ((Set.mem_empty_iff_false t).mp ht).elim
    · obtain ⟨tm, htm_mem, htm_min⟩ :=
        isCompact_Icc.exists_isMinOn hNe hslice_cont
      exact ⟨speedSq (I := I) g f s₀ tm, hpos tm htm_mem, fun t ht => htm_min ht⟩
  obtain ⟨m_pos, hm_lb⟩ := hm
  have hS_open : IsOpen
      ((fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) ⁻¹' Set.Ioi (m / 2 : ℝ)) :=
    isOpen_Ioi.preimage hsq_cont
  have hZ_in_S :
      ({s₀} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) L ⊆
        (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) ⁻¹' Set.Ioi (m / 2 : ℝ) := by
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    have hp1' : p.1 = s₀ := hp1
    change (m / 2 : ℝ) < speedSq (I := I) g f p.1 p.2
    rw [hp1']
    have := hm_lb p.2 hp2
    linarith
  obtain ⟨U, V, hU_open, _hV_open, hs₀_in_U, hL_in_V, hUV_in_S⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc (a := (0 : ℝ)) (b := L))
      hS_open hZ_in_S
  have hs₀_in_U' : s₀ ∈ U := hs₀_in_U rfl
  rcases Metric.isOpen_iff.mp hU_open s₀ hs₀_in_U' with ⟨δ, δ_pos, hball_U⟩
  refine ⟨δ, δ_pos, Real.sqrt (m / 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
  intro s hs t ht
  have hs_in_U : s ∈ U := by
    apply hball_U
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases hs with ⟨h1, h2⟩
    constructor <;> linarith
  have ht_in_V : t ∈ V := hL_in_V ht
  have h_st_in_S : speedSq (I := I) g f s t > (m / 2 : ℝ) :=
    hUV_in_S (Set.mk_mem_prod hs_in_U ht_in_V)
  exact Real.sqrt_le_sqrt (le_of_lt h_st_in_S)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem S2_diff_under_interval_integral
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L s₀ : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < speedSq (I := I) g f s₀ t) :
    HasDerivAt
      (fun s : ℝ => ∫ t in (0 : ℝ)..L, Real.sqrt (speedSq (I := I) g f s t))
      (∫ t in (0 : ℝ)..L,
        fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (s₀, t) (1, 0)
          / (2 * Real.sqrt (speedSq (I := I) g f s₀ t)))
      s₀ := by
  have hcont : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2)
      (Set.Ioo (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc (0 : ℝ) L) :=
    (speedSq_contDiff (I := I) (M := M) g f hf).contDiffOn.of_le (by norm_num)
  exact DifferentialGeometry.Analysis.hasDerivAt_integral_sqrt
    (Φ := fun s t => speedSq (I := I) g f s t) (L := L) (s₀ := s₀) (ε := 1)
    hL (by norm_num) hcont hpos

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem first_variation_of_arcLength_at_regular_parameter
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L s₀ : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < speedSq (I := I) g f s₀ t) :
    HasDerivAt (fun s' : ℝ => arcLength (I := I) g (fun t : ℝ => f s' t) 0 L)
      (∫ t in (0 : ℝ)..L,
        g.inner (f s₀ t)
          (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
            (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) s₀)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s₀ u) t (1 : ℝ))
          / Real.sqrt (speedSq (I := I) g f s₀ t))
      s₀ := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  have harc : (fun s' : ℝ => arcLength (I := I) g (fun t : ℝ => f s' t) 0 L)
      = (fun s' : ℝ => ∫ t in (0 : ℝ)..L, Real.sqrt (speedSq (I := I) g f s' t)) := by
    funext s'; exact arcLength_slice_eq_integral_sqrt_speedSq (I := I) g f s' L
  rw [harc]
  have hS2 := S2_diff_under_interval_integral (I := I) g f L s₀ hf hL hpos
  set fsh : ℝ → ℝ → M := fun a b : ℝ => f (s₀ + a) b with hfsh
  have hfsh_smooth : IsSmoothVariation (I := I) fsh := by
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun q : ℝ × ℝ => (s₀ + q.1, q.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    exact (hf : ContMDiff _ _ _ _).comp hshift
  have hG_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ
      (fun q : ℝ × ℝ => speedSq (I := I) g f q.1 q.2) p :=
    fun p => ((speedSq_contDiff (I := I) (M := M) g f hf).differentiable
      (by simp)).differentiableAt
  have hintegrand_eq : Set.EqOn
      (fun t : ℝ =>
        fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (s₀, t) (1, 0)
          / (2 * Real.sqrt (speedSq (I := I) g f s₀ t)))
      (fun t : ℝ =>
        g.inner (f s₀ t)
          (covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) s₀)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s₀ u) t (1 : ℝ))
          / Real.sqrt (speedSq (I := I) g f s₀ t))
      (Set.uIcc 0 L) := by
    intro t _ht
    simp only []
    have hslice_f : HasDerivAt
        (fun a : ℝ => speedSq (I := I) g f (s₀ + a) t)
        (fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (s₀, t) (1, 0)) 0 := by
      have hslice0 : HasDerivAt (fun u : ℝ => speedSq (I := I) g f u t)
          (fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (s₀, t) (1, 0)) (s₀ + 0) := by
        rw [add_zero]
        exact TwoParameterDerivative.hasDerivAt_slice_fst
          (fun u v : ℝ => speedSq (I := I) g f u v) s₀ t (hG_diff (s₀, t))
      have hshift : HasDerivAt (fun a : ℝ => s₀ + a) (1 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add s₀
      have hcomp := hslice0.comp 0 hshift
      change HasDerivAt
        ((fun u : ℝ => speedSq (I := I) g f u t) ∘ HAdd.hAdd s₀)
        (fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2)
          (s₀, t) (1, 0)) 0
      simpa only [mul_one] using hcomp
    have hS1 := speedSq_hasDerivAt (I := I) g fsh t hfsh_smooth
    have hspeed_shift : ∀ a : ℝ, speedSq (I := I) g fsh a t
        = speedSq (I := I) g f (s₀ + a) t := fun a => rfl
    have hS1' : HasDerivAt (fun a : ℝ => speedSq (I := I) g f (s₀ + a) t)
        (2 * g.inner (fsh 0 t)
          (covDerivAlong (I := I) g (fun a : ℝ => fsh a t)
            (fun a : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => fsh a u) t (1 : ℝ)) 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => fsh 0 u) t (1 : ℝ))) 0 := by
      have heq : (fun a : ℝ => speedSq (I := I) g fsh a t)
          = (fun a : ℝ => speedSq (I := I) g f (s₀ + a) t) := by
        funext a; exact hspeed_shift a
      rw [heq] at hS1; exact hS1
    have hval := hS1'.unique hslice_f
    have hfoot0 : fsh 0 t = f s₀ t := by rw [hfsh]; simp
    have hcov_shift :
        covDerivAlong (I := I) g (fun a : ℝ => fsh a t)
            (fun a : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => fsh a u) t (1 : ℝ)) 0
          = covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) s₀ := by
      have := covDerivAlong_const_add_shift (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) s₀
      exact this
    rw [← hval]
    rw [hfoot0, hcov_shift]
    have hsh_velocityT : ∀ u : ℝ, (fun u' : ℝ => fsh 0 u') u = (fun u' : ℝ => f s₀ u') u := by
      intro u; rw [hfsh]; simp
    have hsh_velocityT_fun : (fun u : ℝ => fsh 0 u) = (fun u : ℝ => f s₀ u) := by
      funext u; rw [hfsh]; simp
    rw [hsh_velocityT_fun]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [intervalIntegral.integral_congr hintegrand_eq] at hS2
  exact hS2

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end
