module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.BoundaryCollar
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BoundaryTraceInjectivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness

theorem morrey_exists_concentric_restrictions_surrounding_collisions
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : freeLoop M} {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q)
    {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hrank : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z))
    (hseparate : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
      ∀ θ : loopCircle, q z ≠ γ θ) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧
      (∀ z : closedDisk, r₀ < ‖(z : ℂ)‖ →
        (∀ w, q w = q z → w = z) ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)) ∧
      (∀ x y : closedDisk, q x = q y → x ≠ y →
        ‖(x : ℂ)‖ ≤ r₀ ∧ ‖(y : ℂ)‖ ≤ r₀) ∧
      ∀ r : ℝ, r₀ < r → r < 1 →
        IsSmoothEmbeddedLoop (E := E) (diskTrace (affineSubdisk q 0 r)) ∧
        IsMorreyDisk g (diskTrace (affineSubdisk q 0 r)) (affineSubdisk q 0 r) ∧
        (∀ (θ : loopCircle) (w : closedDisk),
          q w = diskTrace (affineSubdisk q 0 r) θ →
            (w : ℂ) = r • (diskBoundary θ : ℂ)) ∧
        (∀ w : closedDisk, ‖(w : ℂ)‖ < r → ∀ θ : loopCircle,
          q w ≠ diskTrace (affineSubdisk q 0 r) θ) := by
  obtain ⟨σ, hσ, htrace⟩ := hq.trace
  have hboundary := hQ.boundary_fiber_eq hγ hσ htrace hrank hseparate
  have hsingle (z : closedDisk) (hz : ‖(z : ℂ)‖ = 1)
      (w : closedDisk) (hw : q w = q z) : w = z := by
    let c : Circle := ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
    have hb : diskBoundary θ = z := by
      apply Subtype.ext
      have hc := congrArg (fun v : Circle => (v : ℂ)) hθ
      simpa only [AddCircle.homeomorphCircle_apply] using! hc
    exact (hboundary θ w (hw.trans (congrArg q hb).symm)).trans hb
  obtain ⟨N, hN, hDN, hQN⟩ := hQ.2
  obtain ⟨rOld, hrOld, hrOld1, hcollarOld, hrestr⟩ :=
    hq.exists_regular_concentric_restrictions hQ hsingle hrank
  obtain ⟨rNew, hrNew, hrNew1, hcollarNew, hcollisionNew⟩ :=
    DifferentialGeometry.Geometry.exists_embedded_concentric_collar hN hDN
      (hQN.of_le (by norm_num))
      (by
        intro z hz w hw
        exact hsingle z hz w (((hQ.1 w).symm.trans hw).trans (hQ.1 z)))
      (fun z hz => hrank z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))
      (by
        intro z hz θ hzθ
        apply hseparate z hz (σ θ)
        have hqb : q (diskBoundary θ) = Q (diskBoundary θ) := (hQ.1 (diskBoundary θ)).symm
        have htraceθ : q (diskBoundary θ) = γ (σ θ) := by
          have hh := congrArg (fun f : C(loopCircle, M) => f θ) htrace
          simpa only [diskTrace, ContinuousMap.comp_apply] using hh
        exact (hQ.1 z).symm |>.trans (hzθ.trans (hqb.symm.trans htraceθ)))
  let r₀ := max rOld rNew
  have hr₀ : 0 ≤ r₀ := le_trans hrOld (le_max_left _ _)
  have hr₀1 : r₀ < 1 := max_lt hrOld1 hrNew1
  refine ⟨r₀, hr₀, hr₀1, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : rNew < ‖(z : ℂ)‖ := lt_of_le_of_lt (le_max_right _ _) hz
    have hh := hcollarNew z hz'
    refine ⟨?_, hh.2⟩
    intro w hw
    exact hh.1 w ((hQ.1 w).trans (hw.trans (hQ.1 z).symm))
  · intro x y hxy hne
    have hxy' : Q x = Q y := (hQ.1 x).trans (hxy.trans (hQ.1 y).symm)
    have hh := hcollisionNew x y hxy' hne
    exact ⟨le_trans hh.1 (le_max_right _ _), le_trans hh.2 (le_max_right _ _)⟩
  · intro r hr hr1
    obtain ⟨hloop, hmorrey, hfiber⟩ := hrestr r (lt_of_le_of_lt (le_max_left _ _) hr) hr1
    refine ⟨hloop, hmorrey, hfiber, ?_⟩
    intro w hw θ heq
    have hcoord := hfiber θ w heq
    have hnorm : ‖(w : ℂ)‖ = r := by
      rw [hcoord, norm_smul, Real.norm_eq_abs, abs_of_pos (hrOld.trans_lt (lt_of_le_of_lt (le_max_left _ _) hr)),
        (show ‖(diskBoundary θ : ℂ)‖ = 1 from Circle.norm_coe _), mul_one]
    exact (ne_of_lt hw) hnorm

end DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness
