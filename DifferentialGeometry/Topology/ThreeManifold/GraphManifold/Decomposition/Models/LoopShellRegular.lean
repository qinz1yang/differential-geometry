module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopShellRound
public import DifferentialGeometry.Analysis.Calculus.Derivative.Radial

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private theorem radialNorm_deriv (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ => ‖s • z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 := by
  have h : HasDerivAt (fun s : ℝ => s ^ 2 * ‖z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 :=
    ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖z‖ ^ 2)).congr_deriv (by norm_num)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem radialRadius_deriv {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    HasDerivAt (fun s : ℝ => loopModelRadius (s • z))
      (-2 * ‖z‖ ^ 2 / loopModelRadius z) 1 := by
  have hp : 0 < 2 * (1 - ‖z‖ ^ 2) := by nlinarith [norm_nonneg z]
  have ha : HasDerivAt (fun s : ℝ => 2 * (1 - ‖s • z‖ ^ 2)) (-4 * ‖z‖ ^ 2) 1 :=
    (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (radialNorm_deriv z)).const_mul 2).congr_deriv
      (by ring)
  have hd := ha.sqrt (by simpa only [one_smul] using hp.ne')
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with s
    rw [loopModelRadius_eq_sqrt]
  · simp only [one_smul]
    rw [loopModelRadius_eq_sqrt]
    ring

theorem loopShellRounding_regular {z : EuclideanSpace ℝ (Fin 2)}
    (hz : loopShellRounding z = 0) : fderiv ℝ loopShellRounding z ≠ 0 := by
  have hsrc := loopShellRounding_source hz.le
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ < 1} :=
    isOpen_lt continuous_norm continuous_const
  have hdiff : DifferentiableAt ℝ loopShellRounding z :=
    (loopShellRounding_smooth.contDiffAt (hopen.mem_nhds hsrc)).differentiableAt (by simp)
  have hRadius := radialRadius_deriv hsrc
  rcases loopShellRounding_zero_iff.mp hz with hi | ho
  · have hr : loopModelRadius z = 1 := by
      rw [loopModelRadius_eq_sqrt]
      have ha : (2 : ℝ) * (1 - ‖z‖ ^ 2) = 1 := by rw [hi]; norm_num
      rw [ha, Real.sqrt_one]
    have hd : HasDerivAt (fun s : ℝ => loopModelRadius (s • z)) (-1) 1 :=
      hRadius.congr_deriv (by rw [hi, hr]; norm_num)
    have hpoly : HasDerivAt (fun s : ℝ => 16 * (1 - loopModelRadius (s • z))) 16 1 :=
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hd).const_mul 16).congr_deriv (by norm_num)
    have hnear : ∀ᶠ s in 𝓝 (1 : ℝ), loopModelRadius (s • z) < 5 / 4 :=
      hd.continuousAt.eventually (Iio_mem_nhds (by
        change loopModelRadius ((1 : ℝ) • z) < 5 / 4
        rw [one_smul, hr]
        norm_num))
    have hphi : HasDerivAt (fun s : ℝ => loopShellRounding (s • z)) 16 1 :=
      hpoly.congr_of_eventuallyEq (by
        filter_upwards [hnear] with s hs
        exact loopShellRounding_inner (s • z) hs.le)
    exact DifferentialGeometry.fderiv_ne_zero_of_hasDerivAt_smul hdiff hphi (by norm_num)
  · have hsq := loopModelRadius_sq hsrc
    rw [ho] at hsq
    have hn : 0 ≤ loopModelRadius z := by
      rw [loopModelRadius_eq_sqrt]
      exact Real.sqrt_nonneg _
    have hgt : 21 / 16 < loopModelRadius z := by nlinarith
    have hpos : 0 < loopModelRadius z := by linarith
    have hr : loopModelRadius z = Real.sqrt (7 / 4) := by
      rw [loopModelRadius_eq_sqrt, ho]
      congr 1
      norm_num
    have hpoly : HasDerivAt
        (fun s : ℝ => 16 * (1 - loopModelRadius (s • z)) *
          (Real.sqrt (7 / 4) - loopModelRadius (s • z)))
        (16 * (1 - loopModelRadius z) * (2 * ‖z‖ ^ 2 / loopModelRadius z)) 1 :=
      ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hRadius).const_mul 16).mul
        ((hasDerivAt_const (1 : ℝ) (Real.sqrt (7 / 4))).sub hRadius)).congr_deriv (by
          simp only [Pi.sub_apply, one_smul, ← hr]
          ring)
    have hnear : ∀ᶠ s in 𝓝 (1 : ℝ), 21 / 16 < loopModelRadius (s • z) :=
      hRadius.continuousAt.eventually (Ioi_mem_nhds (by
        change 21 / 16 < loopModelRadius ((1 : ℝ) • z)
        rwa [one_smul]))
    have hphi : HasDerivAt (fun s : ℝ => loopShellRounding (s • z))
        (16 * (1 - loopModelRadius z) * (2 * ‖z‖ ^ 2 / loopModelRadius z)) 1 :=
      hpoly.congr_of_eventuallyEq (by
        filter_upwards [hnear] with s hs
        exact loopShellRounding_outer (s • z) hs.le)
    have hdne : 16 * (1 - loopModelRadius z) *
        (2 * ‖z‖ ^ 2 / loopModelRadius z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by linarith))
        (ne_of_gt (div_pos (by rw [ho]; norm_num) hpos))
    exact DifferentialGeometry.fderiv_ne_zero_of_hasDerivAt_smul hdiff hphi hdne

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
