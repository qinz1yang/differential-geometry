import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ImmersionTraceLift
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMultiples
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.AngleTrace
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskBoundaryMetric
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

noncomputable section

open Set Function Manifold ContinuousMap Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem realContinuousLinearMap_injective_of_one_ne_zero (L : ℝ →L[ℝ] E)
    (h : L 1 ≠ 0) : Injective L := by
  intro a b hab
  have hz : (a - b) • L 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, map_sub, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right h)

theorem IsSmoothEmbeddedLoop.contDiff_parameterLift {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => γ (ψ t : loopCircle))) :
    ContDiff ℝ ∞ ψ := by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact contDiffAt_parameterLift_of_manifoldImmersion hγ.smooth
    (realContinuousLinearMap_injective_of_one_ne_zero _ (hγ.immersed (ψ t)))
    hψ.continuousAt (hc.contMDiffAt)

theorem IsSmoothEmbeddedLoop.contDiff_weakTraceLift {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)}
    (hu : DiskSmoothUpToBoundary (E := E) u) {σ : C(loopCircle, loopCircle)}
    (htrace : diskTrace u = γ.comp σ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hlift : ∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) : ContDiff ℝ ∞ ψ := by
  apply hγ.contDiff_parameterLift hψ
  apply hu.trace.congr
  intro t
  exact (congrArg γ (hlift t)).trans
    (congrArg (fun f : freeLoop M => f (t : loopCircle)) htrace).symm

theorem DiskWeakJordanTrace.exists_smooth_signed_lift {γ : freeLoop M}
    {u : C(closedDisk, M)} (h : DiskWeakJordanTrace γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) (hu : DiskSmoothUpToBoundary (E := E) u) :
    ∃ (σ : C(loopCircle, loopCircle)) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ ∧
      (∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) ∧ diskTrace u = γ.comp σ ∧
      ((Monotone ψ ∧ ∀ t, ψ (t + 1) = ψ t + 1) ∨
        (Antitone ψ ∧ ∀ t, ψ (t + 1) = ψ t - 1)) := by
  obtain ⟨σ, ⟨ψ, hc, hlift, hsign⟩, htrace⟩ := h
  exact ⟨σ, ψ, hγ.contDiff_weakTraceLift hu htrace hc hlift, hlift, htrace, hsign⟩

private theorem exists_int_shift_of_lift_eq {ψ ψ₀ : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ₀ : Continuous ψ₀)
    (h : ∀ t : ℝ, (ψ t : loopCircle) = (ψ₀ t : loopCircle)) :
    ∃ n : ℤ, ∀ t : ℝ, ψ t = ψ₀ t + (n : ℝ) := by
  have hcont : Continuous (fun t : ℝ => ψ t - ψ₀ t) := hψ.sub hψ₀
  have hInt : ∀ t : ℝ, ψ t - ψ₀ t ∈ Set.range (fun n : ℤ => (n : ℝ)) := by
    intro t
    have hz : ((ψ t - ψ₀ t : ℝ) : loopCircle) = 0 := by
      rw [AddCircle.coe_sub, h t, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    exact ⟨n, by simpa using hn⟩
  have hrange : Set.range (fun n : ℤ => (n : ℝ)) =
      (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩
    · intro hx
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      exact ⟨n, by simpa using hn⟩
  have hdisc : IsDiscrete (Set.range (fun n : ℤ => (n : ℝ))) := by
    rw [hrange]
    exact SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hconst (t : ℝ) : ψ 0 - ψ₀ 0 = ψ t - ψ₀ t :=
    isPreconnected_univ.constant_of_mapsTo hdisc hcont.continuousOn
      (fun s _ => hInt s) trivial trivial
  obtain ⟨n, hn⟩ := hInt 0
  refine ⟨n, fun t => ?_⟩
  have ht := hconst t
  have hdiff : ψ t - ψ₀ t = (n : ℝ) := by rw [← ht, ← hn]
  linarith

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem SmoothDiskExtension.deriv_ne_zero_of_boundary_rank {γ : freeLoop M}
    {u : C(closedDisk, M)} {U : ℂ → M}
    (hU : SmoothDiskExtension (E := E) u U) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    {σ : C(loopCircle, loopCircle)} (hσ : IsWeaklyMonotoneOnce σ)
    (htrace : diskTrace u = γ.comp σ)
    (hrank : ∀ z ∈ sphere (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hlift : ∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) :
    (∀ t, deriv ψ t ≠ 0) ∧
      ((StrictMono ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1)) ∨
        (StrictAnti ψ ∧ ∀ t, ψ (t + 1) = ψ t - 1)) := by
  obtain ⟨ψ₀, hψ₀c, hψ₀lift, hsign₀⟩ := hσ
  obtain ⟨n, hn⟩ := exists_int_shift_of_lift_eq hψ.continuous hψ₀c
    (fun t => (hlift t).trans (hψ₀lift t).symm)
  have hderne (t : ℝ) : deriv ψ t ≠ 0 := by
    intro hzero
    let θ : ℝ := 2 * Real.pi * t
    have hquot : θ / (2 * Real.pi) = t := by
      dsimp only [θ]
      field_simp
    have hfzero : fderiv ℝ ψ t = 0 := by
      ext
      simp [fderiv_eq_smul_deriv, hzero]
    let φ : ℝ → ℝ := fun θ => ψ (θ / (2 * Real.pi))
    have hφ : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.div_const _)
    have hφfzero : fderiv ℝ φ θ = 0 := by
      change fderiv ℝ (ψ ∘ (fun s : ℝ => s / (2 * Real.pi))) θ = 0
      have hscale : DifferentiableAt ℝ (fun s : ℝ => s / (2 * Real.pi)) θ :=
        differentiableAt_id.div_const (2 * Real.pi)
      rw [fderiv_comp θ (hψ.differentiable (by simp) _) hscale, hquot, hfzero]
      simp
    have hφzero : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ θ (1 : ℝ) = 0 := by
      rw [mfderiv_eq_fderiv, hφfzero]
      rfl
    have hz : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := by
      simp only [mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_one]
    have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (circleMap 0 1 θ) := by
      obtain ⟨_, N, hN, hDN, hUs⟩ := hU
      exact (hUs.contMDiffAt (hN.mem_nhds (hDN (sphere_subset_closedBall hz)))).mdifferentiableAt
        (by simp)
    have hangle := hU.angle_trace htrace (fun θ => hlift (θ / (2 * Real.pi)))
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
      (I'' := 𝓘(ℝ, E)) θ (hγ.smooth.mdifferentiable (by simp) (φ θ))
        (hφ.contMDiff.mdifferentiable (by simp) θ)
    have hvalue := congrArg (fun D : ℝ →L[ℝ] E => D 1) hchain
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        ((fun s : ℝ => γ (s : loopCircle)) ∘ φ) θ (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) (φ θ)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ θ (1 : ℝ)) at hvalue
    rw [hφzero, map_zero, ← hangle, mfderiv_diskMapBoundary hUd] at hvalue
    have hv : Complex.I * circleMap 0 1 θ = (0 : ℂ) :=
      hrank _ hz (hvalue.trans (map_zero _).symm)
    exact (mul_ne_zero Complex.I_ne_zero (circleMap_ne_center one_ne_zero)) hv
  refine ⟨hderne, ?_⟩
  rcases hsign₀ with ⟨hm₀, hp₀⟩ | ⟨hm₀, hp₀⟩
  · have hm : Monotone ψ := by
      intro s t hst
      rw [hn s, hn t]
      linarith [hm₀ hst]
    have hderpos : ∀ t, 0 < deriv ψ t := fun t =>
      lt_of_le_of_ne hm.deriv_nonneg (hderne t).symm
    refine Or.inl ⟨strictMono_of_deriv_pos hderpos, fun t => ?_⟩
    calc ψ (t + 1) = ψ₀ (t + 1) + (n : ℝ) := hn _
      _ = (ψ₀ t + 1) + (n : ℝ) := by rw [hp₀ t]
      _ = ψ t + 1 := by rw [hn t]; ring
  · have hm : Antitone ψ := by
      intro s t hst
      rw [hn s, hn t]
      linarith [hm₀ hst]
    have hderneg : ∀ t, deriv ψ t < 0 := fun t =>
      lt_of_le_of_ne hm.deriv_nonpos (hderne t)
    refine Or.inr ⟨strictAnti_of_deriv_neg hderneg, fun t => ?_⟩
    calc ψ (t + 1) = ψ₀ (t + 1) + (n : ℝ) := hn _
      _ = (ψ₀ t - 1) + (n : ℝ) := by rw [hp₀ t]
      _ = ψ t - 1 := by rw [hn t]; ring

end DifferentialGeometry.Geometry
