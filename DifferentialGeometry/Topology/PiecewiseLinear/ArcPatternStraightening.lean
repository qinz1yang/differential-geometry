/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.Compactness.UniformInjectivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLArcTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningStep
public import DifferentialGeometry.Topology.PiecewiseLinear.ConicalGermExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

section

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

private theorem exists_coreSegment_of_increasing_lift {S D : Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A}
    (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω))
    (h0 : (0 : (ℝ × ℝ) × ℝ) ∈ V) (hψ0 : ψ 0 = γ 0)
    (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hγmem : ∀ r ∈ Icc 0 s, γ r ∈ S ∩ Ω)
    (hdir : (Function.invFunOn ψ V (γ 0)).2 < (Function.invFunOn ψ V (γ s)).2) :
    ∃ τ : ℝ, 0 < τ ∧ coreSegment τ ⊆ V ∧
      ψ '' coreSegment τ = γ '' Icc 0 s ∧ ψ ((0, 0), τ) = γ s := by
  have hIcc : ∀ r ∈ Icc 0 s, r ∈ Icc (0 : ℝ) 1 :=
    fun r hr => ⟨hr.1, hr.2.trans hs1⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → (ℝ × ℝ) × ℝ, w = fun r => Function.invFunOn ψ V (γ r) :=
    ⟨_, rfl⟩
  have hwV : ∀ r ∈ Icc 0 s, w r ∈ V := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.surjOn.mapsTo_invFunOn (hγmem r hr)
  have hψw : ∀ r ∈ Icc 0 s, ψ (w r) = γ r := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.invOn_invFunOn.2 (hγmem r hr)
  have hwax : ∀ r ∈ Icc 0 s, (w r).1 = 0 := fun r hr =>
    (hψD (w r) (hwV r hr)).mp (by rw [hψw r hr]; exact hγD r (hIcc r hr))
  have hweq : ∀ r ∈ Icc 0 s, w r = ((0, 0), (w r).2) := fun r hr =>
    Prod.ext ((hwax r hr).trans Prod.mk_zero_zero.symm) rfl
  have hw0 : w 0 = 0 := by
    have h := hψ.bijOn.injOn.leftInvOn_invFunOn h0
    rw [hwdef]
    change Function.invFunOn ψ V (γ 0) = 0
    rw [← hψ0]
    exact h
  have hνc : ContinuousOn (fun r => (w r).2) (Icc 0 s) := by
    have h1 : ContinuousOn (Function.invFunOn ψ V) (S ∩ Ω) :=
      hψ.isPiecewiseAffineOn_invFunOn.continuousOn
    have h2 : ContinuousOn γ (Icc 0 s) := hγc.mono fun r hr => hIcc r hr
    rw [hwdef]
    exact continuous_snd.comp_continuousOn (h1.comp h2 fun r hr => hγmem r hr)
  have hνi : InjOn (fun r => (w r).2) (Icc 0 s) := by
    intro r₁ hr₁ r₂ hr₂ h
    apply hγi (hIcc r₁ hr₁) (hIcc r₂ hr₂)
    rw [← hψw r₁ hr₁, ← hψw r₂ hr₂, hweq r₁ hr₁, hweq r₂ hr₂]
    exact congrArg (fun t => ψ ((0, 0), t)) h
  have h0mem : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.le⟩
  have hsmem : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have hw0' : (w 0).2 = 0 := by rw [hw0]; rfl
  have hle : (w 0).2 ≤ (w s).2 := by
    rw [hwdef]
    exact hdir.le
  have hmono : StrictMonoOn (fun r => (w r).2) (Icc 0 s) :=
    hνc.strictMonoOn_of_injOn_Icc hs.le hle hνi
  have hτ : 0 < (w s).2 := by
    have := hmono h0mem hsmem hs
    simp only at this
    rwa [hw0'] at this
  have hseg : ∀ p ∈ coreSegment (w s).2, ∃ r ∈ Icc 0 s, w r = p := by
    rintro p ⟨hp1, hp2, hp3⟩
    have hmem : p.2 ∈ Icc (w 0).2 (w s).2 := ⟨by rw [hw0']; exact hp2, hp3⟩
    obtain ⟨r, hr, hνr⟩ := intermediate_value_Icc hs.le hνc hmem
    simp only at hνr
    exact ⟨r, hr, by rw [hweq r hr, hνr]; exact Prod.ext (Prod.mk_zero_zero.trans hp1.symm) rfl⟩
  have hnonneg (r : ℝ) (hr : r ∈ Icc 0 s) : 0 ≤ (w r).2 := by
    rw [← hw0']
    exact hmono.monotoneOn h0mem hr hr.1
  refine ⟨(w s).2, hτ, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hseg p hp
    exact hwV r hr
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hseg p hp
      exact ⟨r, hr, (hψw r hr).symm⟩
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨w r, ⟨hwax r hr, hnonneg r hr, ?_⟩, hψw r hr⟩
      rcases hr.2.eq_or_lt with h | h
      · rw [h]
      · exact (hmono hr hsmem h).le
  · rw [← hψw s hsmem, hweq s hsmem]

theorem exists_arcPatternStraightening_base {ι : Type*} (P : ι → Set (ℝ × ℝ))
    {S D : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγS : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ S) (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A}
    (hV : IsOpen V) (hΩ : IsOpen Ω) (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω))
    (hγ0Ω : γ 0 ∈ Ω) (hψZ : ∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i))
    (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) :
    ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (s τ : ℝ),
      IsOpen N ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < s ∧ s < 1 ∧ 0 < τ ∧
      coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = γ '' Icc 0 s ∧
      Φ 0 = γ 0 ∧ Φ ((0, 0), τ) = γ s ∧
      (∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) ∧
      ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let w₀ := Function.invFunOn ψ V (γ 0)
  have hw₀V : w₀ ∈ V := hψ.bijOn.surjOn.mapsTo_invFunOn ⟨hγS 0 hzero, hγ0Ω⟩
  have hψw₀ : ψ w₀ = γ 0 := hψ.bijOn.invOn_invFunOn.2 ⟨hγS 0 hzero, hγ0Ω⟩
  have hw₀axis : w₀.1 = 0 := (hψD w₀ hw₀V).mp (hψw₀.symm ▸ hγD 0 hzero)
  let T : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun p => p + w₀
  let N := T ⁻¹' V
  have hTcont : Continuous T := continuous_id.add continuous_const
  have hN : IsOpen N := hV.preimage hTcont
  have hTsurj : Function.Surjective T := fun y => ⟨y - w₀, sub_add_cancel y w₀⟩
  have hTimage : T '' N = V := image_preimage_eq V hTsurj
  have hT : IsPLHomeomorphOn T N V := by
    have h := (isPLHomeomorphOn_add_const w₀).restrict_isOpen hN (subset_univ N)
      (hTimage.symm ▸ hV)
    rwa [hTimage] at h
  let φ := ψ ∘ T
  have hφ : IsPLHomeomorphOn φ N (S ∩ Ω) := hT.trans hψ
  have h0N : (0 : (ℝ × ℝ) × ℝ) ∈ N := by
    change 0 + w₀ ∈ V
    simpa only [zero_add] using hw₀V
  have hφ0 : φ 0 = γ 0 := by
    change ψ (0 + w₀) = γ 0
    rwa [zero_add]
  have hφZ (i : ι) (p : (ℝ × ℝ) × ℝ) (hp : p ∈ N) : φ p ∈ Z i ↔ p.1 ∈ P i := by
    change ψ (p + w₀) ∈ Z i ↔ p.1 ∈ P i
    rw [hψZ i _ hp, Prod.fst_add, hw₀axis, add_zero]
  have hφD (p : (ℝ × ℝ) × ℝ) (hp : p ∈ N) : φ p ∈ D ↔ p.1 = 0 := by
    change ψ (p + w₀) ∈ D ↔ p.1 = 0
    rw [hψD _ hp, Prod.fst_add, hw₀axis, add_zero]
  obtain ⟨u, hu, hueq⟩ := continuousOn_iff'.mp hγc Ω hΩ
  have h0u : (0 : ℝ) ∈ u := by
    have h : (0 : ℝ) ∈ γ ⁻¹' Ω ∩ Icc 0 1 := ⟨hγ0Ω, hzero⟩
    rw [hueq] at h
    exact h.1
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.mp hu 0 h0u
  let s := min (δ / 2) (1 / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hIcc : ∀ r ∈ Icc 0 s, r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans hs1.le⟩
  have hγmem : ∀ r ∈ Icc 0 s, γ r ∈ S ∩ Ω := by
    intro r hr
    refine ⟨hγS r (hIcc r hr), ?_⟩
    have hru : r ∈ u := hδu (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact lt_of_le_of_lt (hr.2.trans (min_le_left _ _)) (half_lt_self hδ))
    have h : r ∈ u ∩ Icc 0 1 := ⟨hru, hIcc r hr⟩
    rw [← hueq] at h
    exact h.1
  have h0s : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, hs.le⟩
  have hss : s ∈ Icc (0 : ℝ) s := ⟨hs.le, le_rfl⟩
  have haxis (r : ℝ) (hr : r ∈ Icc 0 s) :
      (Function.invFunOn φ N (γ r)).1 = 0 := by
    apply (hφD _ (hφ.bijOn.surjOn.mapsTo_invFunOn (hγmem r hr))).mp
    rw [hφ.bijOn.invOn_invFunOn.2 (hγmem r hr)]
    exact hγD r (hIcc r hr)
  have hne : (Function.invFunOn φ N (γ 0)).2 ≠ (Function.invFunOn φ N (γ s)).2 := by
    intro heq
    have hi : Function.invFunOn φ N (γ 0) = Function.invFunOn φ N (γ s) :=
      Prod.ext ((haxis 0 h0s).trans (haxis s hss).symm) heq
    have hγeq := congrArg φ hi
    rw [hφ.bijOn.invOn_invFunOn.2 (hγmem 0 h0s),
      hφ.bijOn.invOn_invFunOn.2 (hγmem s hss)] at hγeq
    exact hs.ne' (hγi hzero (hIcc s hss) hγeq).symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨τ, hτ, hcore, himage, htip⟩ :=
      exists_coreSegment_of_increasing_lift hγc hγi hγD hφ h0N hφ0 hφD hs hs1.le hγmem hlt
    exact ⟨φ, N, s, τ, hN, hφ, hs, hs1, hτ, hcore, himage, hφ0, htip, hφZ, hφD⟩
  · have hfcont : Continuous axisFlip := continuous_fst.prodMk continuous_snd.neg
    have hφf : IsPLHomeomorphOn (φ ∘ axisFlip) (axisFlip ⁻¹' N) (S ∩ Ω) :=
      (isPLHomeomorphOn_axisFlip hN).trans hφ
    have hinvf : ∀ z ∈ S ∩ Ω, Function.invFunOn (φ ∘ axisFlip) (axisFlip ⁻¹' N) z =
        axisFlip (Function.invFunOn φ N z) := by
      intro z hz
      have ha := hφ.bijOn.surjOn.mapsTo_invFunOn hz
      have hφa := hφ.bijOn.invOn_invFunOn.2 hz
      have hfa : axisFlip (Function.invFunOn φ N z) ∈ axisFlip ⁻¹' N := by
        rw [mem_preimage, axisFlip_axisFlip]
        exact ha
      apply hφf.bijOn.injOn (hφf.bijOn.surjOn.mapsTo_invFunOn hz) hfa
      rw [hφf.bijOn.invOn_invFunOn.2 hz, Function.comp_apply, axisFlip_axisFlip, hφa]
    have hf0 : (φ ∘ axisFlip) 0 = γ 0 := by simpa only [Function.comp_apply, axisFlip,
      Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.mk_zero_zero] using hφ0
    have h0f : (0 : (ℝ × ℝ) × ℝ) ∈ axisFlip ⁻¹' N := by
      simpa only [mem_preimage, axisFlip, Prod.fst_zero, Prod.snd_zero, neg_zero,
        Prod.mk_zero_zero] using h0N
    have hdir : (Function.invFunOn (φ ∘ axisFlip) (axisFlip ⁻¹' N) (γ 0)).2 <
        (Function.invFunOn (φ ∘ axisFlip) (axisFlip ⁻¹' N) (γ s)).2 := by
      rw [hinvf _ (hγmem 0 h0s), hinvf _ (hγmem s hss)]
      simp only [axisFlip]
      linarith
    obtain ⟨τ, hτ, hcore, himage, htip⟩ :=
      exists_coreSegment_of_increasing_lift hγc hγi hγD hφf h0f hf0
        (fun p hp => hφD (axisFlip p) hp) hs hs1.le hγmem hdir
    exact ⟨φ ∘ axisFlip, axisFlip ⁻¹' N, s, τ, hN.preimage hfcont, hφf, hs, hs1, hτ,
      hcore, himage, hf0, htip, fun i p hp => hφZ i (axisFlip p) hp,
      fun p hp => hφD (axisFlip p) hp⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem IsPLHomeomorphOn.exists_homogeneous_preserving_radial_patterns
    {ι : Type*} {f : E → F} {U : Set E} {V : Set F}
    (hf : IsPLHomeomorphOn f U V) (hU : IsOpen U) (hV : IsOpen V) {x : E} (hx : x ∈ U)
    (S : ι → Set E) (T : ι → Set F)
    (hS : ∀ i v (t : ℝ), 0 < t → (x + t • v ∈ S i ↔ x + v ∈ S i))
    (hT : ∀ i w (t : ℝ), 0 < t → (f x + t • w ∈ T i ↔ f x + w ∈ T i))
    (hlocal : ∀ i z, z ∈ U → (z ∈ S i ↔ f z ∈ T i)) :
    ∃ (G : E → F) (ρ : ℝ), 0 < ρ ∧ ball x ρ ⊆ U ∧
      IsPLHomeomorphOn G univ univ ∧ EqOn G f (ball x ρ) ∧
      (∀ v (t : ℝ), 0 ≤ t → G (x + t • v) = G x + t • (G (x + v) - G x)) ∧
      (∀ i z, z ∈ S i ↔ G z ∈ T i) ∧ ∀ i, G '' S i = T i := by
  obtain ⟨G, ρ, hρ, hball, hG, hEq, hhom⟩ :=
    hf.exists_isPLHomeomorphOn_univ_homogeneous hU hV hx
  have hGx : G x = f x := hEq (mem_ball_self hρ)
  have hmem (i : ι) (z : E) : z ∈ S i ↔ G z ∈ T i := by
    apply forall_mem_iff_of_homogeneous hhom (hS i) ?_ hρ ?_ z
    · simpa only [hGx] using hT i
    · intro y hy
      rw [hEq hy]
      exact hlocal i y (hball hy)
  refine ⟨G, ρ, hρ, hball, hG, hEq, hhom, hmem, fun i => ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (hmem i z).mp hz
  · intro y hy
    obtain ⟨z, -, rfl⟩ := hG.bijOn.surjOn (mem_univ y)
    exact ⟨z, (hmem i z).mpr hy, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcPatternJunction {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    {Φ ψ : (ℝ × ℝ) × ℝ → A} {N V : Set ((ℝ × ℝ) × ℝ)}
    {S Ω Ω' D : Set A} {Z : ι → Set A}
    (hN : IsOpen N) (hV : IsOpen V) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω)) (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hZ : ∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i))
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0)
    (hψZ : ∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i))
    (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0)
    {τ : ℝ} (hq : ((0, 0), τ) ∈ N) (hqΩ' : Φ ((0, 0), τ) ∈ Ω')
    {v₀ u₀ : ℝ} (hv₀ : 0 < v₀) (hu₀ : 0 < u₀)
    (horient : ∀ v : ℝ, 0 < v → v ≤ v₀ → ∀ u : ℝ, 0 < u → u ≤ u₀ →
      Φ ((0, 0), τ - u) ≠ ψ (Function.invFunOn ψ V (Φ ((0, 0), τ)) + ((0, 0), v))) :
    ∃ (G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (ρ μ : ℝ), 0 < ρ ∧ 0 < μ ∧
      IsPLHomeomorphOn G univ univ ∧ ball ((0, 0), τ) ρ ⊆ N ∩ Φ ⁻¹' Ω' ∧
      (∀ p ∈ ball ((0, 0), τ) ρ, G p ∈ V ∧ ψ (G p) = Φ p) ∧
      (∀ i p, p.1 ∈ P i ↔ (G p).1 ∈ P i) ∧ (∀ p, p.1 = 0 ↔ (G p).1 = 0) ∧
      G ((0, 0), τ) = Function.invFunOn ψ V (Φ ((0, 0), τ)) ∧
      (∀ v : (ℝ × ℝ) × ℝ, ∀ t : ℝ, 0 ≤ t →
        G (((0, 0), τ) + t • v) = G ((0, 0), τ) + t • (G (((0, 0), τ) + v) - G ((0, 0), τ))) ∧
      ∀ u : ℝ, 0 ≤ u → G ((0, 0), τ + u) = G ((0, 0), τ) + ((0, 0), u / μ) := by
  obtain ⟨hU, hV₀, hg⟩ := IsPLHomeomorphOn.invFunOn_comp_of_inter hN hV hΩ hΩ' hΦ hψ
  set q₀ : (ℝ × ℝ) × ℝ := ((0, 0), τ) with hq₀def
  set w₀ := Function.invFunOn ψ V (Φ q₀) with hw₀def
  have hmemψ : ∀ p ∈ N ∩ Φ ⁻¹' Ω', Φ p ∈ S ∩ Ω' := fun p hp =>
    ⟨(hΦ.bijOn.mapsTo hp.1).1, hp.2⟩
  have hw₀V : w₀ ∈ V := hψ.bijOn.surjOn.mapsTo_invFunOn (hmemψ q₀ ⟨hq, hqΩ'⟩)
  have hψw₀ : ψ w₀ = Φ q₀ := hψ.bijOn.invOn_invFunOn.2 (hmemψ q₀ ⟨hq, hqΩ'⟩)
  have hw₀axis : w₀.1 = 0 := by
    apply (hψD w₀ hw₀V).mp
    rw [hψw₀]
    exact (hD q₀ hq).mpr rfl
  have hcone (q : (ℝ × ℝ) × ℝ) (hq : q.1 = 0) (i : ι)
      (v : (ℝ × ℝ) × ℝ) (t : ℝ) (ht : 0 < t) :
      (q + t • v).1 ∈ P i ↔ (q + v).1 ∈ P i := by
    simpa only [Prod.fst_add, Prod.smul_fst, hq, zero_add] using hP i v.1 t ht
  obtain ⟨G, ρ, hρ, hball, hG, hGeq, hGhom, hX, -⟩ :=
    hg.exists_homogeneous_preserving_radial_patterns hU hV₀ ⟨hq, hqΩ'⟩
      (fun i => {p | p.1 ∈ P i}) (fun i => {p | p.1 ∈ P i})
      (hcone q₀ rfl) (hcone w₀ hw₀axis) (fun i p hp => by
        have hy := hmemψ p hp
        have hinv := hψ.bijOn.invOn_invFunOn.2 hy
        have hVinv := hψ.bijOn.surjOn.mapsTo_invFunOn hy
        change p.1 ∈ P i ↔ (Function.invFunOn ψ V (Φ p)).1 ∈ P i
        rw [← hZ i p hp.1, ← hψZ i _ hVinv, hinv])
  have hGloc : ∀ p ∈ ball q₀ ρ, G p ∈ V ∧ ψ (G p) = Φ p := by
    intro p hp
    rw [hGeq hp]
    have hy := hmemψ p (hball hp)
    exact ⟨hψ.bijOn.surjOn.mapsTo_invFunOn hy, hψ.bijOn.invOn_invFunOn.2 hy⟩
  have hGq₀ : G q₀ = w₀ := hGeq (mem_ball_self hρ)
  have hconeAxis (q : (ℝ × ℝ) × ℝ) (hq : q.1 = 0)
      (v : (ℝ × ℝ) × ℝ) (t : ℝ) (ht : 0 < t) :
      (q + t • v).1 = 0 ↔ (q + v).1 = 0 :=
    add_smul_fst_eq_zero_iff hq v ht
  have hGq₀axis : (G q₀).1 = 0 := by rw [hGq₀]; exact hw₀axis
  have hL : ∀ p, p ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} ↔
      G p ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} := by
    refine forall_mem_iff_of_homogeneous hGhom (hconeAxis q₀ rfl)
      (hconeAxis (G q₀) hGq₀axis) hρ ?_
    intro p hp
    obtain ⟨hGV, hψG⟩ := hGloc p hp
    change p.1 = 0 ↔ (G p).1 = 0
    rw [← hD p (hball hp).1, ← hψG]
    exact hψD (G p) hGV
  obtain ⟨m, -, hm⟩ := hG.bijOn.surjOn (mem_univ (w₀ + ((0, 0), 1)))
  have hmaxis : m.1 = 0 := by
    refine (hL m).mpr ?_
    change (G m).1 = 0
    rw [hm]
    simp only [Prod.fst_add, hw₀axis, zero_add, Prod.mk_zero_zero]
  set μ := m.2 - τ with hμdef
  have hmq : m - q₀ = ((0, 0), μ) := by
    rw [hq₀def]
    ext <;> simp [hmaxis, hμdef]
  have hGsmul : ∀ t : ℝ, 0 ≤ t → G (q₀ + t • (m - q₀)) = w₀ + ((0, 0), t) := by
    intro t ht
    rw [hGhom (m - q₀) t ht, add_sub_cancel, hm, hGq₀, add_sub_cancel_left]
    congr 1
    ext <;> simp
  have hμpos : 0 < μ := by
    rcases lt_trichotomy μ 0 with hneg | hzero | hposμ
    · exfalso
      have hnμ : 0 < -μ := neg_pos.mpr hneg
      set t := min (min v₀ (u₀ / (-μ))) (ρ / (2 * (-μ))) with htdef
      have ht : 0 < t := lt_min (lt_min hv₀ (div_pos hu₀ hnμ)) (div_pos hρ (by positivity))
      have htv : t ≤ v₀ := (min_le_left _ _).trans (min_le_left _ _)
      have htu : t * (-μ) ≤ u₀ := by
        have h1 : t ≤ u₀ / (-μ) := (min_le_left _ _).trans (min_le_right _ _)
        rwa [le_div_iff₀ hnμ] at h1
      have htρ : t * (-μ) < ρ := by
        have h1 : t ≤ ρ / (2 * (-μ)) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith
      have hpeq : q₀ + t • (m - q₀) = ((0, 0), τ - t * (-μ)) := by
        rw [hmq, hq₀def]
        ext <;> simp
      have hpball : q₀ + t • (m - q₀) ∈ ball q₀ ρ := by
        rw [hpeq, mem_ball, hq₀def, dist_corePoint]
        rw [show τ - t * -μ - τ = -(t * -μ) by ring, abs_neg, abs_of_pos (mul_pos ht hnμ)]
        exact htρ
      have hΦp := (hGloc _ hpball).2
      rw [hGsmul t ht.le, hpeq] at hΦp
      exact horient t ht htv (t * (-μ)) (mul_pos ht hnμ) htu hΦp.symm
    · exfalso
      have hmeq : m = q₀ := by
        rw [← sub_eq_zero, hmq, hzero]
        rfl
      rw [hmeq, hGq₀] at hm
      have h2 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) hm
      simp only [Prod.snd_add, left_eq_add] at h2
      exact one_ne_zero h2
    · exact hposμ
  refine ⟨G, ρ, μ, hρ, hμpos, hG, hball, hGloc, hX, fun p => hL p, hGq₀, hGhom, fun u hu => ?_⟩
  have hpt : ((0, 0), τ + u) = q₀ + (u / μ) • (m - q₀) := by
    rw [hmq, hq₀def]
    ext <;> simp [div_mul_cancel₀ u hμpos.ne']
  rw [hpt, hGsmul (u / μ) (div_nonneg hu hμpos.le), hGq₀]

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcPatternStraightening_step_of_lt {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    {S D : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    {Φ : (ℝ × ℝ) × ℝ → A} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A} {τ s : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hcore : coreSegment τ ⊆ N)
    (hΦcore : Φ '' coreSegment τ = γ '' Icc 0 s) (hΦtip : Φ ((0, 0), τ) = γ s)
    (hZ : ∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i))
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω' : Set A}
    (hV : IsOpen V) (hΩ' : IsOpen Ω') (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hψZ : ∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0)
    {s' : ℝ} (hss' : s < s') (hs'1 : s' ≤ 1) (hcov : γ '' Icc s s' ⊆ S ∩ Ω')
    (horient : (Function.invFunOn ψ V (γ s)).2 < (Function.invFunOn ψ V (γ s')).2) :
    ∃ (Φ' : (ℝ × ℝ) × ℝ → A) (N' : Set ((ℝ × ℝ) × ℝ)) (Ω'' : Set A) (τ' : ℝ),
      IsOpen N' ∧ IsOpen Ω'' ∧ IsPLHomeomorphOn Φ' N' (S ∩ Ω'') ∧ τ < τ' ∧
      coreSegment τ' ⊆ N' ∧ Φ' '' coreSegment τ' = γ '' Icc 0 s' ∧ Φ' ((0, 0), τ') = γ s' ∧
      (∀ i p, p ∈ N' → (Φ' p ∈ Z i ↔ p.1 ∈ P i)) ∧
      (∀ p ∈ N', Φ' p ∈ D ↔ p.1 = 0) ∧
      ∀ p ∈ N', p.2 < τ → Φ' p = Φ p := by
  classical
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → (ℝ × ℝ) × ℝ, w = fun r => Function.invFunOn ψ V (γ r) :=
    ⟨_, rfl⟩
  have hγSΩ : ∀ r ∈ Icc s s', γ r ∈ S ∩ Ω' := fun r hr => hcov ⟨r, hr, rfl⟩
  have hIcc : ∀ r ∈ Icc s s', r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hs0.trans hr.1, hr.2.trans hs'1⟩
  have hwV : ∀ r ∈ Icc s s', w r ∈ V := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.surjOn.mapsTo_invFunOn (hγSΩ r hr)
  have hψw : ∀ r ∈ Icc s s', ψ (w r) = γ r := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.invOn_invFunOn.2 (hγSΩ r hr)
  have hwaxis : ∀ r ∈ Icc s s', (w r).1 = 0 := fun r hr =>
    (hψD (w r) (hwV r hr)).mp (by rw [hψw r hr]; exact hγD r (hIcc r hr))
  have hweq : ∀ r ∈ Icc s s', w r = ((0, 0), (w r).2) := fun r hr =>
    Prod.ext ((hwaxis r hr).trans Prod.mk_zero_zero.symm) rfl
  have hνc : ContinuousOn (fun r => (w r).2) (Icc s s') := by
    have h1 : ContinuousOn (Function.invFunOn ψ V) (S ∩ Ω') :=
      hψ.isPiecewiseAffineOn_invFunOn.continuousOn
    have h2 : ContinuousOn γ (Icc s s') := hγc.mono fun r hr => hIcc r hr
    rw [hwdef]
    exact continuous_snd.comp_continuousOn (h1.comp h2 fun r hr => hγSΩ r hr)
  have hνi : InjOn (fun r => (w r).2) (Icc s s') := by
    intro r₁ hr₁ r₂ hr₂ h
    apply hγi (hIcc r₁ hr₁) (hIcc r₂ hr₂)
    rw [← hψw r₁ hr₁, ← hψw r₂ hr₂, hweq r₁ hr₁, hweq r₂ hr₂]
    exact congrArg (fun t => ψ ((0, 0), t)) h
  have hsmem : s ∈ Icc s s' := ⟨le_rfl, hss'.le⟩
  have hs'mem : s' ∈ Icc s s' := ⟨hss'.le, le_rfl⟩
  have hlt : (w s).2 < (w s').2 := by rw [hwdef]; exact horient
  have hνmono : StrictMonoOn (fun r => (w r).2) (Icc s s') :=
    hνc.strictMonoOn_of_injOn_Icc hss'.le hlt.le hνi
  set v' := (w s').2 - (w s).2 with hv'def
  have hv' : 0 < v' := sub_pos.mpr hlt
  have hcoreψ : ∀ v ∈ Icc (0 : ℝ) v', ∃ r ∈ Icc s s',
      (w r).2 = (w s).2 + v ∧ w s + ((0, 0), v) = w r := by
    intro v hv
    have hmem : (w s).2 + v ∈ Icc (w s).2 (w s').2 :=
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨r, hr, hνr⟩ := intermediate_value_Icc hss'.le hνc hmem
    simp only at hνr
    refine ⟨r, hr, hνr, ?_⟩
    rw [hweq r hr, hweq s hsmem, hνr]
    ext <;> simp
  have hq₀N : ((0, 0), τ) ∈ N := hcore ⟨rfl, hτ.le, le_rfl⟩
  have hw₀eq : Function.invFunOn ψ V (Φ ((0, 0), τ)) = w s := by rw [hΦtip, hwdef]
  have hori : ∀ v : ℝ, 0 < v → v ≤ v' → ∀ u : ℝ, 0 < u → u ≤ τ →
      Φ ((0, 0), τ - u) ≠ ψ (Function.invFunOn ψ V (Φ ((0, 0), τ)) + ((0, 0), v)) := by
    intro v hv hvv u hu huτ heq
    obtain ⟨r, hr, hνr, hwr⟩ := hcoreψ v ⟨hv.le, hvv⟩
    rw [hw₀eq, hwr, hψw r hr] at heq
    have hmem : Φ ((0, 0), τ - u) ∈ γ '' Icc 0 s := by
      rw [← hΦcore]
      exact ⟨_, ⟨rfl, by linarith, by linarith⟩, rfl⟩
    obtain ⟨r₁, hr₁, hγr₁⟩ := hmem
    have hrr : r₁ = r := hγi ⟨hr₁.1, hr₁.2.trans (hss'.le.trans hs'1)⟩ (hIcc r hr)
      (hγr₁.trans heq)
    have hrs : r ≠ s := by
      intro hrs
      rw [hrs] at hνr
      linarith
    exact hrs (le_antisymm (hrr ▸ hr₁.2) hr.1)
  obtain ⟨G, ρ, μ, hρ, hμ, hG, hballN, hGloc, hGX, hGL, hGq₀, -, hGcore⟩ :=
    exists_arcPatternJunction P hP hN hV hΩ hΩ' hΦ hψ hZ hD hψZ hψD
      hq₀N (by rw [hΦtip]; exact (hγSΩ s hsmem).2) hv' hτ hori
  rw [hw₀eq] at hGq₀
  have hGc : Continuous G := continuousOn_univ.mp hG.isPiecewiseAffineOn.continuousOn
  have hGsurj : Function.Surjective G := fun y => by
    obtain ⟨x, -, hx⟩ := hG.bijOn.surjOn (mem_univ y)
    exact ⟨x, hx⟩
  have hN₂ : IsOpen (G ⁻¹' V) := hV.preimage hGc
  have hGimg : G '' (G ⁻¹' V) = V := image_preimage_eq V hGsurj
  have hGN₂ : IsPLHomeomorphOn G (G ⁻¹' V) V := by
    have h := hG.restrict_isOpen hN₂ (subset_univ _) (by rw [hGimg]; exact hV)
    rwa [hGimg] at h
  have hΞ : IsPLHomeomorphOn (ψ ∘ G) (G ⁻¹' V) (S ∩ Ω') := hGN₂.trans hψ
  have hGcore' : ∀ u : ℝ, 0 ≤ u → u ≤ μ * v' → ∃ r ∈ Icc s s',
      G ((0, 0), τ + u) = w r ∧ (w r).2 = (w s).2 + u / μ := by
    intro u hu huv
    have hmem : u / μ ∈ Icc (0 : ℝ) v' :=
      ⟨div_nonneg hu hμ.le, by rw [div_le_iff₀ hμ]; linarith⟩
    obtain ⟨r, hr, hνr, hwr⟩ := hcoreψ (u / μ) hmem
    exact ⟨r, hr, by rw [hGcore u hu, hGq₀, hwr], hνr⟩
  set τ' := τ + μ * v' with hτ'def
  have hττ' : τ < τ' := by rw [hτ'def]; linarith [mul_pos hμ hv']
  set Φ' : (ℝ × ℝ) × ℝ → A := fun p => if p.2 ≤ τ then Φ p else ψ (G p) with hΦ'def
  set N₁ : Set ((ℝ × ℝ) × ℝ) := (N ∩ {p | p.2 < τ}) ∪ ball ((0, 0), τ) ρ with hN₁def
  set N₃ : Set ((ℝ × ℝ) × ℝ) := G ⁻¹' V ∩ {p | τ < p.2} with hN₃def
  have hN₁o : IsOpen N₁ :=
    (hN.inter (isOpen_lt continuous_snd continuous_const)).union isOpen_ball
  have hN₃o : IsOpen N₃ := hN₂.inter (isOpen_lt continuous_const continuous_snd)
  have hN₁N : N₁ ⊆ N := union_subset inter_subset_left fun p hp => (hballN hp).1
  have hN₃N₂ : N₃ ⊆ G ⁻¹' V := inter_subset_left
  have hEq₁ : EqOn Φ' Φ N₁ := by
    rintro p (hp | hp)
    · exact ite_eq_left (le_of_lt hp.2)
    · by_cases h : p.2 ≤ τ
      · exact ite_eq_left h
      · change (if p.2 ≤ τ then Φ p else ψ (G p)) = Φ p
        rw [ite_eq_right h]
        exact (hGloc p hp).2
  have hEq₃ : EqOn Φ' (ψ ∘ G) N₃ := fun p hp => ite_eq_right (not_le.mpr hp.2)
  have hpt : ∀ p : (ℝ × ℝ) × ℝ, p.1 = 0 → p = ((0, 0), τ + (p.2 - τ)) := fun p hp =>
    Prod.ext (hp.trans Prod.mk_zero_zero.symm) (by ring)
  have hKlow : ∀ p ∈ coreSegment τ', p.2 ≤ τ → p ∈ N₁ := by
    rintro p ⟨hp1, hp2, -⟩ h
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl ⟨hcore ⟨hp1, hp2, h.le⟩, h⟩
    · refine Or.inr ?_
      rw [show p = ((0, 0), τ) from Prod.ext (hp1.trans Prod.mk_zero_zero.symm) h]
      exact mem_ball_self hρ
  have hKhigh : ∀ p ∈ coreSegment τ', τ < p.2 →
      p ∈ N₃ ∧ ∃ r ∈ Icc s s', s < r ∧ Φ' p = γ r := by
    rintro p ⟨hp1, hp2, hp3⟩ h
    obtain ⟨r, hr, hGr, hνr⟩ :=
      hGcore' (p.2 - τ) (by linarith) (by rw [hτ'def] at hp3; linarith)
    have hGp : G p = w r := by rw [hpt p hp1, hGr]
    have hrs : s < r := by
      rcases hr.1.eq_or_lt with hrs | hrs
      · exfalso
        rw [← hrs] at hνr
        have h0 : (p.2 - τ) / μ = 0 := by linarith
        rw [div_eq_zero_iff] at h0
        rcases h0 with h' | h'
        · linarith
        · exact hμ.ne' h'
      · exact hrs
    refine ⟨⟨?_, h⟩, r, hr, hrs, ?_⟩
    · change G p ∈ V
      rw [hGp]
      exact hwV r hr
    · change (if p.2 ≤ τ then Φ p else ψ (G p)) = γ r
      rw [ite_eq_right (not_le.mpr h), hGp, hψw r hr]
  have hKN : coreSegment τ' ⊆ N₁ ∪ N₃ := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · exact Or.inl (hKlow p hp h)
    · exact Or.inr (hKhigh p hp (not_le.mp h)).1
  have hΦcont : ContinuousOn Φ N := hΦ.isPiecewiseAffineOn.continuousOn
  have hΞcont : ContinuousOn (ψ ∘ G) (G ⁻¹' V) := hΞ.isPiecewiseAffineOn.continuousOn
  have hΦ'cont : ContinuousOn Φ' (N₁ ∪ N₃) := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    rcases hp with hp | hp
    · exact (hΦcont.continuousAt (hN.mem_nhds (hN₁N hp))).congr
        (Filter.eventuallyEq_of_mem (hN₁o.mem_nhds hp) fun q hq => (hEq₁ hq).symm)
    · exact (hΞcont.continuousAt (hN₂.mem_nhds (hN₃N₂ hp))).congr
        (Filter.eventuallyEq_of_mem (hN₃o.mem_nhds hp) fun q hq => (hEq₃ hq).symm)
  have hinj₁ : InjOn Φ' N₁ := (hΦ.bijOn.injOn.mono hN₁N).congr hEq₁.symm
  have hinj₃ : InjOn Φ' N₃ := (hΞ.bijOn.injOn.mono hN₃N₂).congr hEq₃.symm
  have hlowimg : ∀ p ∈ coreSegment τ', p.2 ≤ τ → Φ' p ∈ γ '' Icc 0 s := by
    intro p hp h
    rw [← hΦcore]
    exact ⟨p, ⟨hp.1, hp.2.1, h⟩, (ite_eq_left h).symm⟩
  have hinjK : InjOn Φ' (coreSegment τ') := by
    intro p hp q hq hpq
    by_cases hp2 : p.2 ≤ τ <;> by_cases hq2 : q.2 ≤ τ
    · exact hinj₁ (hKlow p hp hp2) (hKlow q hq hq2) hpq
    · exfalso
      obtain ⟨-, rq, hrq, hsrq, hrqeq⟩ := hKhigh q hq (not_le.mp hq2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg p hp hp2
      have := hγi ⟨hr₁.1, hr₁.2.trans (hss'.le.trans hs'1)⟩ (hIcc rq hrq)
        (hγr₁.trans (hpq.trans hrqeq))
      linarith [hr₁.2]
    · exfalso
      obtain ⟨-, rp, hrp, hsrp, hrpeq⟩ := hKhigh p hp (not_le.mp hp2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg q hq hq2
      have := hγi ⟨hr₁.1, hr₁.2.trans (hss'.le.trans hs'1)⟩ (hIcc rp hrp)
        (hγr₁.trans (hpq.symm.trans hrpeq))
      linarith [hr₁.2]
    · exact hinj₃ (hKhigh p hp (not_le.mp hp2)).1 (hKhigh q hq (not_le.mp hq2)).1 hpq
  obtain ⟨N'', hN''o, hKN'', hN''sub, hinjN''⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_isOpen_injOn_of_isCompact_of_locallyInjOn
      (hN₁o.union hN₃o) hΦ'cont (isCompact_coreSegment τ')
      hKN hinjK (fun p hp => by
        rcases hKN hp with h | h
        · exact ⟨N₁, hN₁o.mem_nhds h, hinj₁⟩
        · exact ⟨N₃, hN₃o.mem_nhds h, hinj₃⟩)
  have hsplit : N'' = (N'' ∩ N₁) ∪ (N'' ∩ N₃) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hN''sub]
  obtain ⟨Ω'', hΩ''o, hΦ'PL⟩ := isPLHomeomorphOn_union_of_eqOn hΦ hΞ hΩ hΩ'
    (hN''o.inter hN₁o) (hN''o.inter hN₃o) (inter_subset_right.trans hN₁N)
    (inter_subset_right.trans hN₃N₂) (hEq₁.mono inter_subset_right)
    (hEq₃.mono inter_subset_right) (by rw [← hsplit]; exact hinjN'')
  rw [← hsplit] at hΦ'PL
  have hcase : ∀ p ∈ N'', (p.2 ≤ τ ∧ p ∈ N ∧ Φ' p = Φ p) ∨
      (τ < p.2 ∧ G p ∈ V ∧ Φ' p = ψ (G p)) := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · refine Or.inl ⟨h, ?_, ite_eq_left h⟩
      rcases hN''sub hp with h1 | h1
      · exact hN₁N h1
      · exact absurd h1.2 (not_lt.mpr h)
    · refine Or.inr ⟨not_le.mp h, ?_, ite_eq_right h⟩
      rcases hN''sub hp with h1 | h1
      · rcases h1 with h1 | h1
        · exact absurd h1.2 (not_lt.mpr (not_le.mp h).le)
        · exact (hGloc p h1).1
      · exact h1.1
  have htip : Φ' ((0, 0), τ') = γ s' := by
    have hmem : ((0, 0), τ') ∈ coreSegment τ' := ⟨rfl, by linarith, le_rfl⟩
    obtain ⟨-, r, hr, -, hreq⟩ := hKhigh _ hmem hττ'
    obtain ⟨r', hr', hGr', hνr'⟩ := hGcore' (μ * v') (by positivity) le_rfl
    have hwr' : (w r').2 = (w s').2 := by
      rw [hνr', mul_div_cancel_left₀ v' hμ.ne', hv'def]
      ring
    have hr's : r' = s' := hνi hr' hs'mem hwr'
    rw [← hr's, ← hψw r' hr', ← hGr']
    change (if τ' ≤ τ then Φ _ else ψ (G _)) = _
    rw [ite_eq_right (not_le.mpr hττ'), hτ'def]
  refine ⟨Φ', N'', Ω'', τ', hN''o, hΩ''o, hΦ'PL, hττ', hKN'', ?_, htip, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      by_cases h : p.2 ≤ τ
      · exact image_mono (Icc_subset_Icc le_rfl hss'.le) (hlowimg p hp h)
      · obtain ⟨-, r, hr, -, heq⟩ := hKhigh p hp (not_le.mp h)
        exact ⟨r, ⟨hs0.trans hr.1, hr.2⟩, heq.symm⟩
    · rintro _ ⟨r, hr, rfl⟩
      by_cases hrs : r ≤ s
      · have hmem : γ r ∈ Φ '' coreSegment τ := by
          rw [hΦcore]
          exact ⟨r, ⟨hr.1, hrs⟩, rfl⟩
        obtain ⟨p, hp, hpeq⟩ := hmem
        exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans hττ'.le⟩, by rw [← hpeq]; exact ite_eq_left hp.2.2⟩
      · rw [not_le] at hrs
        have hrmem : r ∈ Icc s s' := ⟨hrs.le, hr.2⟩
        have hv : 0 < (w r).2 - (w s).2 := sub_pos.mpr (hνmono hsmem hrmem hrs)
        have hvle : (w r).2 - (w s).2 ≤ v' := by
          have h1 := hνmono.monotoneOn hrmem hs'mem hr.2
          rw [hv'def]
          linarith
        obtain ⟨r', hr', hGr', hνr'⟩ :=
          hGcore' (μ * ((w r).2 - (w s).2)) (by positivity)
            (mul_le_mul_of_nonneg_left hvle hμ.le)
        have hr'r : r' = r := by
          apply hνi hr' hrmem
          simp only
          rw [hνr', mul_div_cancel_left₀ _ hμ.ne']
          ring
        have hmem : ((0, 0), τ + μ * ((w r).2 - (w s).2)) ∈ coreSegment τ' :=
          ⟨rfl, by nlinarith, by rw [hτ'def]; nlinarith⟩
        refine ⟨_, hmem, ?_⟩
        change (if τ + μ * ((w r).2 - (w s).2) ≤ τ then Φ _ else ψ (G _)) = γ r
        rw [ite_eq_right (by nlinarith), hGr', hr'r, hψw r hrmem]
  · intro i p hp
    rcases hcase p hp with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq]
      exact hZ i p hpN
    · rw [heq, hψZ i _ hGV, ← hGX i p]
  · intro p hp
    rcases hcase p hp with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq]
      exact hD p hpN
    · rw [heq, hψD _ hGV, ← hGL p]
  · intro p _ h
    exact ite_eq_left h.le

theorem exists_arcPatternStraightening_step {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    {S D : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    {Φ : (ℝ × ℝ) × ℝ → A} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A} {τ s : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hcore : coreSegment τ ⊆ N)
    (hΦcore : Φ '' coreSegment τ = γ '' Icc 0 s) (hΦtip : Φ ((0, 0), τ) = γ s)
    (hZ : ∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i))
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω' : Set A}
    (hV : IsOpen V) (hΩ' : IsOpen Ω') (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hψZ : ∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0)
    {s' : ℝ} (hss' : s < s') (hs'1 : s' ≤ 1) (hcov : γ '' Icc s s' ⊆ S ∩ Ω') :
    ∃ (Φ' : (ℝ × ℝ) × ℝ → A) (N' : Set ((ℝ × ℝ) × ℝ)) (Ω'' : Set A) (τ' : ℝ),
      IsOpen N' ∧ IsOpen Ω'' ∧ IsPLHomeomorphOn Φ' N' (S ∩ Ω'') ∧ τ < τ' ∧
      coreSegment τ' ⊆ N' ∧ Φ' '' coreSegment τ' = γ '' Icc 0 s' ∧ Φ' ((0, 0), τ') = γ s' ∧
      (∀ i p, p ∈ N' → (Φ' p ∈ Z i ↔ p.1 ∈ P i)) ∧
      (∀ p ∈ N', Φ' p ∈ D ↔ p.1 = 0) ∧
      ∀ p ∈ N', p.2 < τ → Φ' p = Φ p := by
  classical
  have hsmem : s ∈ Icc s s' := ⟨le_rfl, hss'.le⟩
  have hs'mem : s' ∈ Icc s s' := ⟨hss'.le, le_rfl⟩
  have hγmem : ∀ r ∈ Icc s s', γ r ∈ S ∩ Ω' := fun r hr => hcov ⟨r, hr, rfl⟩
  have hIcc : ∀ r ∈ Icc s s', r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hs0.trans hr.1, hr.2.trans hs'1⟩
  have haxis : ∀ r ∈ Icc s s',
      Function.invFunOn ψ V (γ r) = ((0, 0), (Function.invFunOn ψ V (γ r)).2) := by
    intro r hr
    have h1 := hψ.bijOn.surjOn.mapsTo_invFunOn (hγmem r hr)
    have h2 := hψ.bijOn.invOn_invFunOn.2 (hγmem r hr)
    have h3 : (Function.invFunOn ψ V (γ r)).1 = 0 :=
      (hψD _ h1).mp (by rw [h2]; exact hγD r (hIcc r hr))
    exact Prod.ext (h3.trans Prod.mk_zero_zero.symm) rfl
  have hne : (Function.invFunOn ψ V (γ s)).2 ≠ (Function.invFunOn ψ V (γ s')).2 := by
    intro h
    have heq : Function.invFunOn ψ V (γ s) = Function.invFunOn ψ V (γ s') := by
      rw [haxis s hsmem, haxis s' hs'mem, h]
    have h1 := hψ.bijOn.invOn_invFunOn.2 (hγmem s hsmem)
    have h2 := hψ.bijOn.invOn_invFunOn.2 (hγmem s' hs'mem)
    have hγ : γ s = γ s' := by rw [← h1, ← h2, heq]
    exact hss'.ne (hγi (hIcc s hsmem) (hIcc s' hs'mem) hγ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact exists_arcPatternStraightening_step_of_lt P hP hγc hγi hγD hN hΩ hΦ
      hτ hs0 hcore hΦcore hΦtip
      hZ hD hV hΩ' hψ hψZ hψD hss' hs'1 hcov hlt
  · have hcont : Continuous axisFlip := continuous_fst.prodMk continuous_snd.neg
    have hψf : IsPLHomeomorphOn (ψ ∘ axisFlip) (axisFlip ⁻¹' V) (S ∩ Ω') :=
      (isPLHomeomorphOn_axisFlip hV).trans hψ
    have hinvf : ∀ z ∈ S ∩ Ω', Function.invFunOn (ψ ∘ axisFlip) (axisFlip ⁻¹' V) z =
        axisFlip (Function.invFunOn ψ V z) := by
      intro z hz
      have ha := hψ.bijOn.surjOn.mapsTo_invFunOn hz
      have hψa := hψ.bijOn.invOn_invFunOn.2 hz
      have hfa : axisFlip (Function.invFunOn ψ V z) ∈ axisFlip ⁻¹' V := by
        rw [mem_preimage, axisFlip_axisFlip]
        exact ha
      apply hψf.bijOn.injOn (hψf.bijOn.surjOn.mapsTo_invFunOn hz) hfa
      rw [hψf.bijOn.invOn_invFunOn.2 hz, Function.comp_apply, axisFlip_axisFlip, hψa]
    refine exists_arcPatternStraightening_step_of_lt P hP hγc hγi hγD hN hΩ hΦ
      hτ hs0 hcore hΦcore hΦtip
      hZ hD (hV.preimage hcont) hΩ' hψf
      (fun i p hp => hψZ i (axisFlip p) hp) (fun p hp => hψD (axisFlip p) hp) hss' hs'1 hcov ?_
    rw [hinvf _ (hγmem s hsmem), hinvf _ (hγmem s' hs'mem)]
    simp only [axisFlip]
    linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcPatternStraightening {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    {S D : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγS : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ S) (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    (hlocal : ∀ r ∈ Icc (0 : ℝ) 1,
      ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A),
        IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) ∧
        ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) :
    ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A) (τ : ℝ),
      IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧
      coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = γ '' Icc 0 1 ∧
      Φ 0 = γ 0 ∧ Φ ((0, 0), τ) = γ 1 ∧
      (∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) ∧
      ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 := by
  classical
  obtain ⟨ψ₀, V₀, Ω₀, hV₀, hΩ₀, hψ₀, hγ0Ω₀, hZ₀, hD₀⟩ :=
    hlocal 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨Φ₀, N₀, s₀, τ₀, hN₀, hΦ₀, hs₀, hs₀1, hτ₀, hcore₀, hcoreimg₀, hstart₀,
    htip₀, hZ₀, hD₀⟩ := exists_arcPatternStraightening_base P hγc hγi hγS hγD
      hV₀ hΩ₀ hψ₀ hγ0Ω₀ hZ₀ hD₀
  have hint : ∀ r : Icc s₀ (1 : ℝ),
      ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A),
        IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) ∧
        ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0 :=
    fun r => hlocal r ⟨hs₀.le.trans r.2.1, r.2.2⟩
  choose ψf Vf Ωf hVf hΩf hψf hγf hZf hDf using hint
  have hU : ∀ r : Icc s₀ (1 : ℝ), ∃ U : Set ℝ, IsOpen U ∧ γ ⁻¹' Ωf r ∩ Icc 0 1 = U ∩ Icc 0 1 :=
    fun r => continuousOn_iff'.mp hγc (Ωf r) (hΩf r)
  choose U hUo hUeq using hU
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := s₀) (b := (1 : ℝ)))
    hUo (fun x hx => by
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans hx.1, hx.2.trans le_rfl⟩
      have h : x ∈ γ ⁻¹' Ωf ⟨x, hx⟩ ∩ Icc 0 1 := ⟨hγf ⟨x, hx⟩, hx01⟩
      rw [hUeq] at h
      exact h.1)
  have hchain : ∀ n : ℕ, ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A)
      (τ : ℝ), IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧
        coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = γ '' Icc 0 (min (s₀ + n * (δ / 2)) (1 : ℝ)) ∧
        Φ 0 = γ 0 ∧ Φ ((0, 0), τ) = γ (min (s₀ + n * (δ / 2)) (1 : ℝ)) ∧
        (∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) ∧
        ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : min (s₀ + ((0 : ℕ) : ℝ) * (δ / 2)) (1 : ℝ) = s₀ := by
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_left hs₀1.le]
      rw [h0]
      exact ⟨Φ₀, N₀, Ω₀, τ₀, hN₀, hΩ₀, hΦ₀, hτ₀, hcore₀, hcoreimg₀, hstart₀, htip₀, hZ₀, hD₀⟩
    | succ n ih =>
      obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hstart, htip, hZ, hD⟩ := ih
      set a := s₀ + (n : ℝ) * (δ / 2) with hadef
      have ha' : s₀ + ((n + 1 : ℕ) : ℝ) * (δ / 2) = a + δ / 2 := by
        rw [hadef, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
      rw [ha']
      set s := min a (1 : ℝ) with hsdef
      set s' := min (a + δ / 2) (1 : ℝ) with hs'def
      have hs₀a : s₀ ≤ a := by
        rw [hadef]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (half_pos hδ).le)
      have hss' : s ≤ s' := min_le_min_right _ (le_add_of_nonneg_right (half_pos hδ).le)
      rcases hss'.lt_or_eq with hlt | heq
      · have hsmem : s ∈ Icc s₀ (1 : ℝ) := ⟨le_min hs₀a hs₀1.le, min_le_right _ _⟩
        obtain ⟨r, hr⟩ := hleb s hsmem
        have hdiff : s' - s ≤ δ / 2 := by
          rcases le_total a (1 : ℝ) with h | h
          · rw [hsdef, min_eq_left h]
            exact sub_le_iff_le_add.mpr ((min_le_left (a + δ / 2) (1 : ℝ)).trans_eq (add_comm _ _))
          · rw [hsdef, min_eq_right h]
            exact sub_le_iff_le_add.mpr
              ((min_le_right (a + δ / 2) (1 : ℝ)).trans (le_add_of_nonneg_left (half_pos hδ).le))
        have hs'1 : s' ≤ 1 := (min_le_right _ _).trans le_rfl
        have hs0 : 0 ≤ s := hs₀.le.trans hsmem.1
        have hcov : γ '' Icc s s' ⊆ S ∩ Ωf r := by
          rintro _ ⟨r', hr', rfl⟩
          have hr'01 : r' ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hr'.1, hr'.2.trans hs'1⟩
          refine ⟨hγS r' hr'01, ?_⟩
          have hr'U : r' ∈ U r := hr (by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr'.1)]
            exact lt_of_le_of_lt ((sub_le_sub_right hr'.2 s).trans hdiff) (half_lt_self hδ))
          have h : r' ∈ U r ∩ Icc 0 1 := ⟨hr'U, hr'01⟩
          rw [← hUeq] at h
          exact h.1
        obtain ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hττ', hcore', hcoreimg', htip', hZ',
          hD', hfix⟩ := exists_arcPatternStraightening_step P hP hγc hγi hγD hN hΩ hΦ
            hτ hs0 hcore hcoreimg htip hZ hD (hVf r) (hΩf r) (hψf r) (hZf r) (hDf r)
            hlt hs'1 hcov
        have hstart' : Φ' 0 = γ 0 :=
          (hfix 0 (hcore' ⟨rfl, le_rfl, (hτ.trans hττ').le⟩) hτ).trans hstart
        exact ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hτ.trans hττ', hcore', hcoreimg', hstart',
          htip', hZ', hD'⟩
      · rw [← heq]
        exact ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hstart, htip, hZ, hD⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (((1 : ℝ) - s₀) / (δ / 2))
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hstart, htip, hZ, hD⟩ := hchain n
  have hmin : min (s₀ + n * (δ / 2)) (1 : ℝ) = (1 : ℝ) := by
    apply min_eq_right
    rw [div_le_iff₀ (half_pos hδ)] at hn
    exact (sub_le_iff_le_add.mp hn).trans_eq (add_comm _ _)
  rw [hmin] at hcoreimg htip
  exact ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hstart, htip, hZ, hD⟩

end DifferentialGeometry.Topology.PiecewiseLinear
