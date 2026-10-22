import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction
import DifferentialGeometry.Topology.Embedding.TransverseIntersectionLimit

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

section Transport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem diskExtension_affineSubdisk_zero_apply_R15T (q : C(closedDisk, M)) (r : ℝ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    diskExtension (affineSubdisk q 0 r) w = diskExtension q (r • w) := by
  have hw' : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
  refine (diskExtension_coe (affineSubdisk q 0 r) ⟨w, hw'⟩).trans ?_
  change diskExtension q (0 + r • w) = _
  rw [zero_add]

theorem diskExtension_affineSubdisk_zero_eventuallyEq_R15T (q : C(closedDisk, M)) (r : ℝ)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    diskExtension (affineSubdisk q 0 r) =ᶠ[𝓝 u] fun w => diskExtension q (r • w) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
  exact diskExtension_affineSubdisk_zero_apply_R15T q r hw

theorem mfderiv_diskExtension_affineSubdisk_zero_R15T {q : C(closedDisk, M)} {r : ℝ}
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (r • u))) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (affineSubdisk q 0 r)) u =
      (show ℂ →L[ℝ] E from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (r • u)).comp
        (r • ContinuousLinearMap.id ℝ ℂ) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (r • u) := by
    by_contra h
    rw [mfderiv_zero_of_not_mdifferentiableAt h] at hinj
    have h01 : (0 : ℂ) = (1 : ℂ) := hinj (a₁ := (0 : ℂ)) (a₂ := (1 : ℂ)) rfl
    exact zero_ne_one h01
  have hS : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => r • z) u
      (r • ContinuousLinearMap.id ℝ ℂ) :=
    ((hasFDerivAt_id u).const_smul r).hasMFDerivAt
  have hcomp := hdiff.hasMFDerivAt.comp u hS
  exact (hcomp.congr_of_eventuallyEq
    (diskExtension_affineSubdisk_zero_eventuallyEq_R15T q r hu)).mfderiv

theorem surjective_coprod_comp_smul_R15T {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : r ≠ 0) (A B : ℂ →L[ℝ] F) (h : Function.Surjective (A.coprod (-B))) :
    Function.Surjective
      ((A.comp (r • ContinuousLinearMap.id ℝ ℂ)).coprod
        (-(B.comp (r • ContinuousLinearMap.id ℝ ℂ)))) := by
  intro y
  obtain ⟨⟨z₁, z₂⟩, hz⟩ := h y
  refine ⟨⟨r⁻¹ • z₁, r⁻¹ • z₂⟩, ?_⟩
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_inv_smul₀ hr] at hz ⊢
  exact hz

theorem noTransverse_of_trimmed_R15T {q : C(closedDisk, M)} {ρ₀ r : ℝ}
    (hcol : ∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hr : 0 < r) (hρr : ρ₀ < r)
    (htrim : ∀ u ∈ Metric.ball (0 : ℂ) 1, ∀ v ∈ Metric.ball (0 : ℂ) 1,
      u ≠ v → diskExtension (affineSubdisk q 0 r) u = diskExtension (affineSubdisk q 0 r) v →
      Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (affineSubdisk q 0 r)) u) →
      Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (affineSubdisk q 0 r)) v) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (affineSubdisk q 0 r)) u).coprod
          (-(show ℂ →L[ℝ] E from
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (affineSubdisk q 0 r)) v)))) :
    ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      x ≠ y → diskExtension q x = diskExtension q y →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y))) := by
  intro x hx y hy hxy hxyv hDx hDy hsurj
  have key : ∀ a ∈ Metric.ball (0 : ℂ) 1, ∀ b ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q a = diskExtension q b → ρ₀ < ‖a‖ → a = b := by
    intro a ha b hb hab hρa
    have ha' : a ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall ha
    have hb' : b ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hb
    have hq : q ⟨a, ha'⟩ = q ⟨b, hb'⟩ :=
      (diskExtension_coe q ⟨a, ha'⟩).symm.trans (hab.trans (diskExtension_coe q ⟨b, hb'⟩))
    exact congrArg Subtype.val (hcol ⟨a, ha'⟩ ⟨b, hb'⟩ hρa hq)
  have hxc : ‖x‖ ≤ ρ₀ := by
    by_contra h
    exact hxy (key x hx y hy hxyv (not_le.mp h))
  have hyc : ‖y‖ ≤ ρ₀ := by
    by_contra h
    exact hxy (key y hy x hx hxyv.symm (not_le.mp h)).symm
  obtain ⟨u, rfl⟩ : ∃ u : ℂ, x = r • u := ⟨r⁻¹ • x, (smul_inv_smul₀ hr.ne' x).symm⟩
  obtain ⟨v, rfl⟩ : ∃ v : ℂ, y = r • v := ⟨r⁻¹ • y, (smul_inv_smul₀ hr.ne' y).symm⟩
  have hnorm : ∀ w : ℂ, ‖r • w‖ ≤ ρ₀ → w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hw
    rw [Metric.mem_ball, dist_zero_right]
    by_contra h
    nlinarith [not_lt.mp h]
  have hu := hnorm u hxc
  have hv := hnorm v hyc
  have huv : u ≠ v := fun h => hxy (by rw [h])
  have hTinj : Function.Injective (fun z : ℂ => r • z) := smul_right_injective ℂ hr.ne'
  have hvalue : diskExtension (affineSubdisk q 0 r) u = diskExtension (affineSubdisk q 0 r) v := by
    rw [diskExtension_affineSubdisk_zero_apply_R15T q r hu,
      diskExtension_affineSubdisk_zero_apply_R15T q r hv]
    exact hxyv
  have hcu := mfderiv_diskExtension_affineSubdisk_zero_R15T hu hDx
  have hcv := mfderiv_diskExtension_affineSubdisk_zero_R15T hv hDy
  refine htrim u hu v hv huv hvalue ?_ ?_ ?_
  · rw [hcu]
    exact hDx.comp hTinj
  · rw [hcv]
    exact hDy.comp hTinj
  · have h := surjective_coprod_comp_smul_R15T hr.ne' _ _ hsurj
    rw [← hcu, ← hcv] at h
    exact h

end Transport

section C1Limit

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem contMDiffOn_diskExtension_affineSubdisk_zero_R15T {q : C(closedDisk, M)} {Q : ℂ → M}
    (hQ : SmoothDiskExtension (E := E) q Q) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension (affineSubdisk q 0 r))
      (Metric.ball (0 : ℂ) 1) := by
  intro u hu
  have hru : r • u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    have hu' : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
    nlinarith [norm_nonneg u]
  have hevQ := hQ.eventuallyEq_diskExtension hru
  obtain ⟨-, N, hN, hDN, hQs⟩ := hQ
  have hQat : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ Q (r • u) :=
    hQs.contMDiffAt (hN.mem_nhds (hDN (Metric.ball_subset_closedBall hru)))
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => r • z) u :=
    (contDiff_const_smul r).contMDiff.contMDiffAt
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (Q ∘ fun z : ℂ => r • z) u := hQat.comp u hsm
  have heq : diskExtension (affineSubdisk q 0 r) =ᶠ[𝓝 u] Q ∘ fun z : ℂ => r • z := by
    filter_upwards [diskExtension_affineSubdisk_zero_eventuallyEq_R15T q r hu,
      ((continuous_const_smul r).tendsto u).eventually hevQ] with w hw1 hw2
    exact hw1.trans hw2.symm
  exact ((hcomp.congr_of_eventuallyEq heq).of_le (by simp)).contMDiffWithinAt

theorem noTransverse_of_c1_limit_trimmed_R15T {q : C(closedDisk, M)} {Q : ℂ → M}
    (hQ : SmoothDiskExtension (E := E) q Q) {ρ₀ r : ℝ}
    (hcol : ∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hr : 0 < r) (hρr : ρ₀ < r) (hr1 : r ≤ 1)
    {v : ℕ → ℂ → M}
    (hv : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (v n) (Metric.ball (0 : ℂ) 1))
    (hinj : ∀ᶠ n in atTop, InjOn (v n) (Metric.ball (0 : ℂ) 1))
    (hval : ∀ p : M, ∀ x ∈ Metric.ball (0 : ℂ) 1,
      diskExtension (affineSubdisk q 0 r) x ∈ (extChartAt 𝓘(ℝ, E) p).source →
      Tendsto (fun n => extChartAt 𝓘(ℝ, E) p (v n x)) atTop
        (𝓝 (extChartAt 𝓘(ℝ, E) p (diskExtension (affineSubdisk q 0 r) x))))
    (hchart : ∀ p : M, ∀ K : Set ℂ, IsCompact K →
      K ⊆ Metric.ball (0 : ℂ) 1 ∩
        diskExtension (affineSubdisk q 0 r) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      ∀ᶠ n in atTop, MapsTo (v n) K (extChartAt 𝓘(ℝ, E) p).source)
    (hder : ∀ p : M, ∀ K : Set ℂ, IsCompact K →
      K ⊆ Metric.ball (0 : ℂ) 1 ∩
        diskExtension (affineSubdisk q 0 r) ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      TendstoUniformlyOn
        (fun n x => fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E) p (v n z)) x)
        (fun x => fderiv ℝ
          (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (affineSubdisk q 0 r) z)) x)
        atTop K) :
    ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      x ≠ y → diskExtension q x = diskExtension q y →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y))) :=
  noTransverse_of_trimmed_R15T hcol hr hρr fun _ hu _ hv' huv heq _ _ =>
    DifferentialGeometry.Topology.Manifold.not_surjective_coprod_mfderiv_of_injective_c1_limit
      Metric.isOpen_ball hv
      (contMDiffOn_diskExtension_affineSubdisk_zero_R15T hQ hr.le hr1) hinj hval hchart hder
      hu hv' huv heq

end C1Limit

end DifferentialGeometry.Geometry
