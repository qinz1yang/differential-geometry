/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningEnds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.ConicalGermExtension
public import DifferentialGeometry.Topology.Compactness.UniformInjectivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLArcTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningStep

@[expose] public section

section

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcPatternEndJunction {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    {Φ ψ : (ℝ × ℝ) × ℝ → A} {N V : Set ((ℝ × ℝ) × ℝ)}
    {S Ω Ω' D : Set A} {Z : ι → Set A}
    (hN : IsOpen N) (hV : IsOpen V) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω)) (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hZ : ∀ i p, p ∈ N → 0 < p.2 → (Φ p ∈ Z i ↔ p.1 ∈ P i))
    (hD : ∀ p ∈ N, 0 < p.2 → (Φ p ∈ D ↔ p.1 = 0))
    {c : ℝ} (hψZ : ∀ i p, p ∈ V → p.2 < c → (ψ p ∈ Z i ↔ p.1 ∈ P i))
    (hψD : ∀ p ∈ V, p.2 < c → (ψ p ∈ D ↔ p.1 = 0))
    {τ : ℝ} (hτ : 0 < τ) (hq : ((0, 0), τ) ∈ N) (hqΩ' : Φ ((0, 0), τ) ∈ Ω')
    (hc : (Function.invFunOn ψ V (Φ ((0, 0), τ))).2 < c)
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
  obtain ⟨G, ρ₁, hρ₁, hball₁, hG, hGeq, hGhom⟩ :=
    hg.exists_isPLHomeomorphOn_univ_homogeneous hU hV₀ ⟨hq, hqΩ'⟩
  have hmemψ : ∀ p ∈ N ∩ Φ ⁻¹' Ω', Φ p ∈ S ∩ Ω' := fun p hp =>
    ⟨(hΦ.bijOn.mapsTo hp.1).1, hp.2⟩
  have hGloc : ∀ p ∈ ball q₀ ρ₁, G p ∈ V ∧ ψ (G p) = Φ p := by
    intro p hp
    rw [hGeq hp]
    have hy := hmemψ p (hball₁ hp)
    exact ⟨hψ.bijOn.surjOn.mapsTo_invFunOn hy, hψ.bijOn.invOn_invFunOn.2 hy⟩
  have hGq₀ : G q₀ = w₀ := hGeq (mem_ball_self hρ₁)
  have hGcont : Continuous G := continuousOn_univ.mp hG.isPiecewiseAffineOn.continuousOn
  have hw₀V : w₀ ∈ V := hψ.bijOn.surjOn.mapsTo_invFunOn (hmemψ q₀ ⟨hq, hqΩ'⟩)
  have hψw₀ : ψ w₀ = Φ q₀ := hψ.bijOn.invOn_invFunOn.2 (hmemψ q₀ ⟨hq, hqΩ'⟩)
  have hw₀axis : w₀.1 = 0 := by
    have h1 : Φ q₀ ∈ D := (hD q₀ hq hτ).mpr rfl
    rw [← hψw₀] at h1
    exact (hψD w₀ hw₀V hc).mp h1
  have hopen : IsOpen {p : (ℝ × ℝ) × ℝ | (G p).2 < c} :=
    isOpen_lt (continuous_snd.comp hGcont) continuous_const
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.isOpen_iff.mp hopen q₀ (by
    change (G q₀).2 < c
    rw [hGq₀]
    exact hc)
  set ρ := min (min ρ₁ τ) ρ₂ with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hτ) hρ₂
  have hballsub : ball q₀ ρ ⊆ ball q₀ ρ₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hpos : ∀ p ∈ ball q₀ ρ, 0 < p.2 := by
    intro p hp
    have h1 : dist p.2 q₀.2 < τ := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le (mem_ball.mp hp) ((min_le_left _ _).trans (min_le_right _ _)))
    have hq2 : q₀.2 = τ := rfl
    rw [hq2, Real.dist_eq] at h1
    have h2 := neg_abs_le (p.2 - τ)
    linarith
  have hsmall : ∀ p ∈ ball q₀ ρ, (G p).2 < c := fun p hp =>
    hball₂ (ball_subset_ball (min_le_right _ _) hp)
  have hcone (q : (ℝ × ℝ) × ℝ) (hq : q.1 = 0) (i : ι)
      (v : (ℝ × ℝ) × ℝ) (t : ℝ) (ht : 0 < t) :
      (q + t • v).1 ∈ P i ↔ (q + v).1 ∈ P i := by
    simpa only [Prod.fst_add, Prod.smul_fst, hq, zero_add] using hP i v.1 t ht
  have hconeAxis : ∀ q : (ℝ × ℝ) × ℝ, q.1 = 0 → ∀ v : (ℝ × ℝ) × ℝ, ∀ t : ℝ, 0 < t →
      (q + t • v ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} ↔ q + v ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0}) :=
    fun q hq v t ht => add_smul_fst_eq_zero_iff hq v ht
  have hGq₀axis : (G q₀).1 = 0 := by rw [hGq₀]; exact hw₀axis
  have hX : ∀ i p, p.1 ∈ P i ↔ (G p).1 ∈ P i := by
    intro i
    refine forall_mem_iff_of_homogeneous hGhom
      (S := {p : (ℝ × ℝ) × ℝ | p.1 ∈ P i})
      (S' := {p : (ℝ × ℝ) × ℝ | p.1 ∈ P i})
      (hcone q₀ rfl i) (hcone (G q₀) hGq₀axis i) hρ ?_
    intro p hp
    obtain ⟨hGV, hψG⟩ := hGloc p (hballsub hp)
    change p.1 ∈ P i ↔ (G p).1 ∈ P i
    rw [← hZ i p (hball₁ (hballsub hp)).1 (hpos p hp), ← hψG]
    exact hψZ i (G p) hGV (hsmall p hp)
  have hL : ∀ p, p ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} ↔ G p ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} := by
    refine forall_mem_iff_of_homogeneous hGhom (hconeAxis q₀ rfl) (hconeAxis (G q₀) hGq₀axis)
      hρ ?_
    intro p hp
    obtain ⟨hGV, hψG⟩ := hGloc p (hballsub hp)
    change p.1 = 0 ↔ (G p).1 = 0
    rw [← hD p (hball₁ (hballsub hp)).1 (hpos p hp), ← hψG]
    exact hψD (G p) hGV (hsmall p hp)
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
      have hΦp := (hGloc _ (hballsub hpball)).2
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
  refine ⟨G, ρ, μ, hρ, hμpos, hG, fun p hp => hball₁ (hballsub hp),
    fun p hp => hGloc p (hballsub hp), hX, fun p => hL p, hGq₀, hGhom, fun u hu => ?_⟩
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

theorem exists_arcPatternStraightening_at_end {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    (H : Set (ℝ × ℝ)) (hH : ∀ v (t : ℝ), 0 < t → (t • v ∈ H ↔ v ∈ H))
    {S B D Bd : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D) (hγ1 : γ 1 ∈ Bd)
    {Φ : (ℝ × ℝ) × ℝ → A} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A} {τ s : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hcore : coreSegment τ ⊆ N)
    (hΦcore : Φ '' coreSegment τ = γ '' Icc 0 s) (hΦtip : Φ ((0, 0), τ) = γ s)
    (hB : ∀ p ∈ N, Φ p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2)
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hZ : ∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) (hBd : ∀ p ∈ N, Φ p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω' : Set A}
    (hV : IsOpen V) (hΩ' : IsOpen Ω') (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hψB : ∀ p ∈ V, ψ p ∈ B ↔ p.1 ∈ H ∧ p.2 ≤ 0)
    (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0 ∧ p.2 ≤ 0)
    (hψZ : ∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) (hψBd : ∀ p ∈ V, ψ p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0)
    (hcov : γ '' Icc s 1 ⊆ S ∩ Ω') :
    ∃ (Φ' : (ℝ × ℝ) × ℝ → A) (N' : Set ((ℝ × ℝ) × ℝ)) (Ω'' : Set A) (τ' : ℝ),
      IsOpen N' ∧ IsOpen Ω'' ∧ IsPLHomeomorphOn Φ' N' (S ∩ Ω'') ∧ 0 < τ' ∧
      coreSegment τ' ⊆ N' ∧ Φ' '' coreSegment τ' = γ '' Icc 0 1 ∧
      (∀ p ∈ N', Φ' p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ p ∈ N', Φ' p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ i p, p ∈ N' → (Φ' p ∈ Z i ↔ p.1 ∈ P i)) ∧
      (∀ p ∈ N', Φ' p ∈ Bd ↔ p.1 ∈ H ∧ (p.2 = 0 ∨ p.2 = τ')) ∧
      Φ' 0 = Φ 0 ∧ Φ' ((0, 0), τ') = γ 1 := by
  classical
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → (ℝ × ℝ) × ℝ, w = fun r => Function.invFunOn ψ V (γ r) :=
    ⟨_, rfl⟩
  have hγSΩ : ∀ r ∈ Icc s 1, γ r ∈ S ∩ Ω' := fun r hr => hcov ⟨r, hr, rfl⟩
  have hIcc : ∀ r ∈ Icc s 1, r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hs0.trans hr.1, hr.2⟩
  have hwV : ∀ r ∈ Icc s 1, w r ∈ V := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.surjOn.mapsTo_invFunOn (hγSΩ r hr)
  have hψw : ∀ r ∈ Icc s 1, ψ (w r) = γ r := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.invOn_invFunOn.2 (hγSΩ r hr)
  have hwax : ∀ r ∈ Icc s 1, (w r).1 = 0 ∧ (w r).2 ≤ 0 := fun r hr =>
    (hψD (w r) (hwV r hr)).mp (by rw [hψw r hr]; exact hγD r (hIcc r hr))
  have hweq : ∀ r ∈ Icc s 1, w r = ((0, 0), (w r).2) := fun r hr =>
    Prod.ext ((hwax r hr).1.trans Prod.mk_zero_zero.symm) rfl
  have hνc : ContinuousOn (fun r => (w r).2) (Icc s 1) := by
    have h1 : ContinuousOn (Function.invFunOn ψ V) (S ∩ Ω') :=
      hψ.isPiecewiseAffineOn_invFunOn.continuousOn
    have h2 : ContinuousOn γ (Icc s 1) := hγc.mono fun r hr => hIcc r hr
    rw [hwdef]
    exact continuous_snd.comp_continuousOn (h1.comp h2 fun r hr => hγSΩ r hr)
  have hνi : InjOn (fun r => (w r).2) (Icc s 1) := by
    intro r₁ hr₁ r₂ hr₂ h
    apply hγi (hIcc r₁ hr₁) (hIcc r₂ hr₂)
    rw [← hψw r₁ hr₁, ← hψw r₂ hr₂, hweq r₁ hr₁, hweq r₂ hr₂]
    exact congrArg (fun t => ψ ((0, 0), t)) h
  have hsmem : s ∈ Icc s 1 := ⟨le_rfl, hs1.le⟩
  have h1mem : (1 : ℝ) ∈ Icc s 1 := ⟨hs1.le, le_rfl⟩
  have hw1 : (w 1).2 = 0 :=
    ((hψBd (w 1) (hwV 1 h1mem)).mp (by rw [hψw 1 h1mem]; exact hγ1)).2
  have hlt : (w s).2 < (w 1).2 := by
    rcases (hwax s hsmem).2.lt_or_eq with h | h
    · rwa [hw1]
    · exact absurd (hνi hsmem h1mem (h.trans hw1.symm)) hs1.ne
  have hνmono : StrictMonoOn (fun r => (w r).2) (Icc s 1) :=
    hνc.strictMonoOn_of_injOn_Icc hs1.le hlt.le hνi
  set v' := (w 1).2 - (w s).2 with hv'def
  have hv' : 0 < v' := sub_pos.mpr hlt
  have hws : (w s).2 = -v' := by rw [hv'def, hw1]; ring
  have hcoreψ : ∀ v ∈ Icc (0 : ℝ) v', ∃ r ∈ Icc s 1,
      (w r).2 = (w s).2 + v ∧ w s + ((0, 0), v) = w r := by
    intro v hv
    have hmem : (w s).2 + v ∈ Icc (w s).2 (w 1).2 :=
      ⟨le_add_of_nonneg_right hv.1, by linarith only [hv.2, hv'def]⟩
    obtain ⟨r, hr, hνr⟩ := intermediate_value_Icc hs1.le hνc hmem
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
      exact ⟨_, ⟨rfl, sub_nonneg.mpr huτ, sub_le_self τ hu.le⟩, rfl⟩
    obtain ⟨r₁, hr₁, hγr₁⟩ := hmem
    have hrr : r₁ = r := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc r hr) (hγr₁.trans heq)
    have hrs : r ≠ s := by
      intro hrs
      rw [hrs] at hνr
      linarith only [hνr, hv]
    exact hrs (le_antisymm (hrr ▸ hr₁.2) hr.1)
  let Q : Option ι → Set (ℝ × ℝ) := fun i => i.elim H P
  let Y : Option ι → Set A := fun i => i.elim B Z
  have hQ : ∀ i v (t : ℝ), 0 < t → (t • v ∈ Q i ↔ v ∈ Q i) := by
    intro i v t ht
    cases i with
    | none => exact hH v t ht
    | some i => exact hP i v t ht
  have hY : ∀ i p, p ∈ N → 0 < p.2 → (Φ p ∈ Y i ↔ p.1 ∈ Q i) := by
    intro i p hp ht
    cases i with
    | none => exact (hB p hp).trans (and_iff_left ht.le)
    | some i => exact hZ i p hp
  have hψY : ∀ i p, p ∈ V → p.2 < 0 → (ψ p ∈ Y i ↔ p.1 ∈ Q i) := by
    intro i p hp ht
    cases i with
    | none => exact (hψB p hp).trans (and_iff_left ht.le)
    | some i => exact hψZ i p hp
  obtain ⟨G, ρ, μ, hρ, hμ, hG, hballN, hGloc, hGQ, hGL, hGq₀, hGhom, hGcore⟩ :=
    exists_arcPatternEndJunction Q hQ hN hV hΩ hΩ' hΦ hψ hY
      (fun p hp hp2 => by rw [hD p hp]; exact and_iff_left hp2.le)
      hψY (fun p hp hp2 => by rw [hψD p hp]; exact and_iff_left hp2.le)
      hτ hq₀N (by rw [hΦtip]; exact (hγSΩ s hsmem).2)
      (by rw [hw₀eq]; linarith only [hws, hv'])
      hv' hτ hori
  have hGX : ∀ p, p.1 ∈ H ↔ (G p).1 ∈ H := hGQ none
  have hGP : ∀ i p, p.1 ∈ P i ↔ (G p).1 ∈ P i := fun i => hGQ (some i)
  rw [hw₀eq] at hGq₀
  set τ₁ := τ + μ * v' with hτ₁def
  have hμv : 0 < μ * v' := mul_pos hμ hv'
  have hττ₁ : τ < τ₁ := by rw [hτ₁def]; exact lt_add_of_pos_right τ hμv
  have hGq₀' : G ((0, 0), τ) = ((0, 0), -v') := by rw [hGq₀, hweq s hsmem, hws]
  have hGqf : G ((0, 0), τ₁) = 0 := by
    rw [hτ₁def, hGcore (μ * v') hμv.le, hGq₀, mul_div_cancel_left₀ v' hμ.ne', hweq s hsmem,
      hws]
    ext <;> simp
  have hGc : Continuous G := continuousOn_univ.mp hG.isPiecewiseAffineOn.continuousOn
  obtain ⟨Wf, ρf, hρf, -, hWf, hWfG, hWfhom⟩ :=
    hG.exists_isPLHomeomorphOn_univ_homogeneous isOpen_univ isOpen_univ
      (mem_univ ((0, 0), τ₁))
  have hWfq : Wf ((0, 0), τ₁) = 0 := (hWfG (mem_ball_self hρf)).trans hGqf
  have hcyl := add_axis_of_homogeneous hμ hv' hτ₁def hρf hGhom hGq₀' hWfG hWfq hWfhom
  have hflat : ∀ p : (ℝ × ℝ) × ℝ,
      Wf p = Wf (p.1, τ₁) + ((0, 0), (p.2 - τ₁) / μ) := by
    intro p
    have h := hcyl (p.1, 0) (p.2 - τ₁)
    have e1 : ((0, 0), τ₁) + (p.1, (0 : ℝ)) = (p.1, τ₁) := by ext <;> simp
    have e2 : ((0, 0), τ₁) + (p.1, (0 : ℝ)) + ((0, 0), p.2 - τ₁) = p := by ext <;> simp
    rwa [e2, e1] at h
  set lam : ℝ × ℝ → ℝ := fun a => (Wf (a, τ₁)).2 with hlamdef
  have hlamPA : IsPiecewiseAffineOn lam univ := by
    let emb : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
      (LinearMap.inl ℝ (ℝ × ℝ) ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) ((0, 0), τ₁)
    have hemb : IsPiecewiseAffineOn emb univ := isPiecewiseAffineOn_of_affine emb isOpen_univ
    have h := (hWf.isPiecewiseAffineOn.comp hemb).affine_comp
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
    rw [preimage_univ, inter_univ] at h
    refine h.congr fun a _ => ?_
    simp only [hlamdef, Function.comp_apply, emb]
    congr 2
    ext <;> simp
  have hlam0 : lam 0 = 0 := by
    change (Wf ((0, 0), τ₁)).2 = 0
    rw [hWfq]
    rfl
  set cf : ℝ × ℝ → ℝ := fun a => -μ * lam a with hcfdef
  have hcfPA : IsPiecewiseAffineOn cf univ :=
    (isPiecewiseAffineOn_real_affine hlamPA (-μ) 0).congr fun a _ => by simp [hcfdef]
  have hcf0 : cf 0 = 0 := by simp [hcfdef, hlam0]
  set t₁ := τ + μ * v' / 2 with ht₁def
  set Sc := verticalClamp cf t₁ with hScdef
  have hSc : IsPLHomeomorphOn Sc univ univ := isPLHomeomorphOn_verticalClamp hcfPA t₁
  set G' := G ∘ Sc with hG'def
  have hG' : IsPLHomeomorphOn G' univ univ := hSc.trans hG
  have hG'c : Continuous G' := continuousOn_univ.mp hG'.isPiecewiseAffineOn.continuousOn
  have hScfst : ∀ p, (Sc p).1 = p.1 := fun p => rfl
  have hG'X : ∀ p, p.1 ∈ H ↔ (G' p).1 ∈ H := fun p =>
    Iff.trans Iff.rfl (hGX (Sc p))
  have hG'P : ∀ i p, p.1 ∈ P i ↔ (G' p).1 ∈ P i := fun i p =>
    Iff.trans Iff.rfl (hGP i (Sc p))
  have hG'L : ∀ p, p.1 = 0 ↔ (G' p).1 = 0 := fun p => Iff.trans Iff.rfl (hGL (Sc p))
  have hG'axis : ∀ t, G' ((0, 0), t) = G ((0, 0), t) := fun t => by
    simp only [hG'def, Function.comp_apply, hScdef, verticalClamp_axis hcf0]
  set ρ' := min ρ (μ * v' / 2) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (half_pos hμv)
  have hball' : ball (((0 : ℝ), (0 : ℝ)), τ) ρ' ⊆ ball ((0, 0), τ) ρ :=
    ball_subset_ball (min_le_left _ _)
  have hScball : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) ρ', Sc p = p := by
    intro p hp
    apply verticalClamp_of_le
    have h1 : dist p.2 τ < ρ' := lt_of_le_of_lt (le_max_right _ _) (mem_ball.mp hp)
    rw [Real.dist_eq] at h1
    have h2 := le_abs_self (p.2 - τ)
    have h3 : ρ' ≤ μ * v' / 2 := min_le_right _ _
    rw [ht₁def]
    linarith only [h1, h2, h3]
  have hG'loc : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) ρ', G' p ∈ V ∧ ψ (G' p) = Φ p := by
    intro p hp
    simp only [hG'def, Function.comp_apply, hScball p hp]
    exact hGloc p (hball' hp)
  have hG'core : ∀ u : ℝ, 0 ≤ u → u ≤ μ * v' → ∃ r ∈ Icc s 1,
      G' ((0, 0), τ + u) = w r ∧ (w r).2 = (w s).2 + u / μ := by
    intro u hu huv
    have hmem : u / μ ∈ Icc (0 : ℝ) v' :=
      ⟨div_nonneg hu hμ.le, by rw [div_le_iff₀ hμ]; simpa only [mul_comm] using huv⟩
    obtain ⟨r, hr, hνr, hwr⟩ := hcoreψ (u / μ) hmem
    exact ⟨r, hr, by rw [hG'axis, hGcore u hu, hGq₀, hwr], hνr⟩
  have hGsurj' : Function.Surjective G' := fun y => by
    obtain ⟨x, -, hx⟩ := hG'.bijOn.surjOn (mem_univ y)
    exact ⟨x, hx⟩
  have hN₂ : IsOpen (G' ⁻¹' V) := hV.preimage hG'c
  have hGimg : G' '' (G' ⁻¹' V) = V := image_preimage_eq V hGsurj'
  have hGN₂ : IsPLHomeomorphOn G' (G' ⁻¹' V) V := by
    have h := hG'.restrict_isOpen hN₂ (subset_univ _) (by rw [hGimg]; exact hV)
    rwa [hGimg] at h
  have hΞ : IsPLHomeomorphOn (ψ ∘ G') (G' ⁻¹' V) (S ∩ Ω') := hGN₂.trans hψ
  set Φ' : (ℝ × ℝ) × ℝ → A := fun p => if p.2 ≤ τ then Φ p else ψ (G' p) with hΦ'def
  set N₁ : Set ((ℝ × ℝ) × ℝ) := (N ∩ {p | p.2 < τ}) ∪ ball ((0, 0), τ) ρ' with hN₁def
  set N₃ : Set ((ℝ × ℝ) × ℝ) := G' ⁻¹' V ∩ {p | τ < p.2} with hN₃def
  have hN₁o : IsOpen N₁ :=
    (hN.inter (isOpen_lt continuous_snd continuous_const)).union isOpen_ball
  have hN₃o : IsOpen N₃ := hN₂.inter (isOpen_lt continuous_const continuous_snd)
  have hN₁N : N₁ ⊆ N := union_subset inter_subset_left fun p hp => (hballN (hball' hp)).1
  have hN₃N₂ : N₃ ⊆ G' ⁻¹' V := inter_subset_left
  have hEq₁ : EqOn Φ' Φ N₁ := by
    rintro p (hp | hp)
    · exact ite_eq_left (le_of_lt hp.2)
    · by_cases h : p.2 ≤ τ
      · exact ite_eq_left h
      · change (if p.2 ≤ τ then Φ p else ψ (G' p)) = Φ p
        rw [ite_eq_right h]
        exact (hG'loc p hp).2
  have hEq₃ : EqOn Φ' (ψ ∘ G') N₃ := fun p hp => ite_eq_right (not_le.mpr hp.2)
  have hpt : ∀ p : (ℝ × ℝ) × ℝ, p.1 = 0 → p = ((0, 0), τ + (p.2 - τ)) := fun p hp =>
    Prod.ext (hp.trans Prod.mk_zero_zero.symm) (by ring)
  have hKlow : ∀ p ∈ coreSegment τ₁, p.2 ≤ τ → p ∈ N₁ := by
    rintro p ⟨hp1, hp2, -⟩ h
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl ⟨hcore ⟨hp1, hp2, h.le⟩, h⟩
    · refine Or.inr ?_
      rw [show p = ((0, 0), τ) from Prod.ext (hp1.trans Prod.mk_zero_zero.symm) h]
      exact mem_ball_self hρ'
  have hKhigh : ∀ p ∈ coreSegment τ₁, τ < p.2 →
      p ∈ N₃ ∧ ∃ r ∈ Icc s 1, s < r ∧ Φ' p = γ r := by
    rintro p ⟨hp1, hp2, hp3⟩ h
    obtain ⟨r, hr, hGr, hνr⟩ :=
      hG'core (p.2 - τ) (sub_nonneg.mpr h.le)
        (by rw [hτ₁def] at hp3; linarith only [hp3])
    have hGp : G' p = w r := by rw [hpt p hp1, hGr]
    have hrs : s < r := by
      rcases hr.1.eq_or_lt with hrs | hrs
      · exfalso
        rw [← hrs] at hνr
        have h0 : (p.2 - τ) / μ = 0 := by linarith only [hνr]
        rw [div_eq_zero_iff] at h0
        rcases h0 with h' | h'
        · exact (sub_pos.mpr h).ne' h'
        · exact hμ.ne' h'
      · exact hrs
    refine ⟨⟨?_, h⟩, r, hr, hrs, ?_⟩
    · change G' p ∈ V
      rw [hGp]
      exact hwV r hr
    · change (if p.2 ≤ τ then Φ p else ψ (G' p)) = γ r
      rw [ite_eq_right (not_le.mpr h), hGp, hψw r hr]
  have hKN : coreSegment τ₁ ⊆ N₁ ∪ N₃ := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · exact Or.inl (hKlow p hp h)
    · exact Or.inr (hKhigh p hp (not_le.mp h)).1
  have hΦcont : ContinuousOn Φ N := hΦ.isPiecewiseAffineOn.continuousOn
  have hΞcont : ContinuousOn (ψ ∘ G') (G' ⁻¹' V) := hΞ.isPiecewiseAffineOn.continuousOn
  have hΦ'cont : ContinuousOn Φ' (N₁ ∪ N₃) := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    rcases hp with hp | hp
    · exact (hΦcont.continuousAt (hN.mem_nhds (hN₁N hp))).congr
        (Filter.eventuallyEq_of_mem (hN₁o.mem_nhds hp) fun q hq => (hEq₁ hq).symm)
    · exact (hΞcont.continuousAt (hN₂.mem_nhds (hN₃N₂ hp))).congr
        (Filter.eventuallyEq_of_mem (hN₃o.mem_nhds hp) fun q hq => (hEq₃ hq).symm)
  have hinj₁ : InjOn Φ' N₁ := (hΦ.bijOn.injOn.mono hN₁N).congr hEq₁.symm
  have hinj₃ : InjOn Φ' N₃ := (hΞ.bijOn.injOn.mono hN₃N₂).congr hEq₃.symm
  have hlowimg : ∀ p ∈ coreSegment τ₁, p.2 ≤ τ → Φ' p ∈ γ '' Icc 0 s := by
    intro p hp h
    rw [← hΦcore]
    exact ⟨p, ⟨hp.1, hp.2.1, h⟩, (ite_eq_left h).symm⟩
  have hinjK : InjOn Φ' (coreSegment τ₁) := by
    intro p hp q hq hpq
    by_cases hp2 : p.2 ≤ τ <;> by_cases hq2 : q.2 ≤ τ
    · exact hinj₁ (hKlow p hp hp2) (hKlow q hq hq2) hpq
    · exfalso
      obtain ⟨-, rq, hrq, hsrq, hrqeq⟩ := hKhigh q hq (not_le.mp hq2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg p hp hp2
      have := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc rq hrq) (hγr₁.trans (hpq.trans hrqeq))
      linarith only [this, hr₁.2, hsrq]
    · exfalso
      obtain ⟨-, rp, hrp, hsrp, hrpeq⟩ := hKhigh p hp (not_le.mp hp2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg q hq hq2
      have := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc rp hrp)
        (hγr₁.trans (hpq.symm.trans hrpeq))
      linarith only [this, hr₁.2, hsrp]
    · exact hinj₃ (hKhigh p hp (not_le.mp hp2)).1 (hKhigh q hq (not_le.mp hq2)).1 hpq
  obtain ⟨N'', hN''o, hKN'', hN''sub, hinjN''⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_isOpen_injOn_of_isCompact_of_locallyInjOn
      (hN₁o.union hN₃o) hΦ'cont (isCompact_coreSegment τ₁)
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
      (τ < p.2 ∧ G' p ∈ V ∧ Φ' p = ψ (G' p)) := by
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
        · exact (hG'loc p h1).1
      · exact h1.1
  set δ₀ := μ * v' / 2 with hδ₀def
  have hδ₀ : 0 < δ₀ := half_pos hμv
  have hlamc : Continuous lam := continuousOn_univ.mp hlamPA.continuousOn
  obtain ⟨r₁, hr₁, hr₁lam⟩ : ∃ r₁ > 0, ∀ a : ℝ × ℝ, ‖a‖ < r₁ →
      μ * |lam a| < min (δ₀ / 4) (ρf / 4) := by
    have hm : 0 < min (δ₀ / 4) (ρf / 4) / μ :=
      div_pos (lt_min (by positivity) (by positivity)) hμ
    obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp hlamc 0 _ hm
    refine ⟨r, hr, fun a ha => ?_⟩
    have h := hball a (by rw [dist_zero_right]; exact ha)
    rw [Real.dist_eq, hlam0, sub_zero, lt_div_iff₀ hμ] at h
    simpa only [mul_comm] using h
  set rT := min (min (δ₀ / 2) (ρf / 2)) r₁ with hrTdef
  have hrT : 0 < rT := lt_min (lt_min (by positivity) (by positivity)) hr₁
  have hrTδ : rT ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrTρ : rT ≤ ρf / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hTprop : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ₁) rT, (G' p).2 = (p.2 - τ₁) / μ := by
    intro p hp
    have hd := mem_ball.mp hp
    rw [Prod.dist_eq] at hd
    have hp1 : ‖p.1‖ < rT := by
      have h := lt_of_le_of_lt (le_max_left _ _) hd
      rwa [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right] at h
    have hp2 : |p.2 - τ₁| < rT := by
      have h := lt_of_le_of_lt (le_max_right _ _) hd
      rwa [Real.dist_eq] at h
    have hcfp := hr₁lam p.1 (lt_of_lt_of_le hp1 (min_le_right _ _))
    have hcfabs : |cf p.1| = μ * |lam p.1| := by
      rw [hcfdef]
      simp only
      rw [abs_mul, abs_neg, abs_of_pos hμ]
    have hc1 : μ * |lam p.1| < δ₀ / 4 := lt_of_lt_of_le hcfp (min_le_left _ _)
    have hc2 : μ * |lam p.1| < ρf / 4 := lt_of_lt_of_le hcfp (min_le_right _ _)
    have hge : 2 * |cf p.1| ≤ p.2 - t₁ := by
      rw [hcfabs, ht₁def]
      have h3 := neg_abs_le (p.2 - τ₁)
      have h4 : τ₁ = τ + 2 * δ₀ := by rw [hτ₁def, hδ₀def]; ring
      linarith only [hc1, hp2, hrTδ, h3, h4, hδ₀def]
    have hSp : Sc p = (p.1, p.2 + cf p.1) := verticalClamp_of_ge hge
    have hSball : Sc p ∈ ball (((0 : ℝ), (0 : ℝ)), τ₁) ρf := by
      rw [hSp, mem_ball, Prod.dist_eq]
      apply max_lt
      · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
        linarith only [hp1, hrTρ, hρf]
      · rw [Real.dist_eq]
        calc |p.2 + cf p.1 - τ₁| = |(p.2 - τ₁) + cf p.1| := by congr 1; ring
          _ ≤ |p.2 - τ₁| + |cf p.1| := abs_add_le _ _
          _ < ρf := by rw [hcfabs]; linarith only [hp2, hc2, hrTρ, hρf]
    have hG'p : G' p = Wf (Sc p) := by
      simp only [hG'def, Function.comp_apply]
      exact (hWfG hSball).symm
    rw [hG'p, hflat (Sc p), hSp, Prod.snd_add]
    change lam p.1 + ((p.2 + -μ * lam p.1 - τ₁) / μ) = (p.2 - τ₁) / μ
    field_simp [hμ.ne']
    ring
  set Mset : Set ((ℝ × ℝ) × ℝ) := {p | (G' p).2 < 0 ∧ p.2 < τ₁ - rT / 2} with hMdef
  have hMo : IsOpen Mset := (isOpen_lt (continuous_snd.comp hG'c) continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)
  set Nf := N'' ∩ (({p | p.2 < τ} ∪ Mset) ∪ ball (((0 : ℝ), (0 : ℝ)), τ₁) rT) with hNfdef
  have hNfo : IsOpen Nf := hN''o.inter
    (((isOpen_lt continuous_snd continuous_const).union hMo).union isOpen_ball)
  have hNfsub : Nf ⊆ N'' := inter_subset_left
  have hKNf : coreSegment τ₁ ⊆ Nf := by
    intro p hp
    refine ⟨hKN'' hp, ?_⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    by_cases h1 : p.2 < τ
    · exact Or.inl (Or.inl h1)
    by_cases h2 : p.2 < τ₁ - rT / 2
    · refine Or.inl (Or.inr ⟨?_, h2⟩)
      obtain ⟨r, hr, hGr, hνr⟩ :=
        hG'core (p.2 - τ) (sub_nonneg.mpr (not_lt.mp h1))
          (by rw [hτ₁def] at hp3; linarith only [hp3])
      rw [hpt p hp1, hGr, hνr, hws]
      have h3 : p.2 - τ < μ * v' := by
        rw [hτ₁def] at h2
        linarith only [h2, hrT]
      have h4 : (p.2 - τ) / μ < v' := by
        rw [div_lt_iff₀ hμ]
        simpa only [mul_comm] using h3
      linarith only [h4]
    · refine Or.inr ?_
      rw [show p = ((0, 0), p.2) from Prod.ext (hp1.trans Prod.mk_zero_zero.symm) rfl,
        mem_ball, dist_corePoint, abs_sub_comm, abs_of_nonneg (by linarith only [hp3])]
      linarith only [h2, hrT]
  have hheight : ∀ p ∈ Nf, τ < p.2 →
      ((G' p).2 ≤ 0 ↔ p.2 ≤ τ₁) ∧ ((G' p).2 = 0 ↔ p.2 = τ₁) := by
    rintro p ⟨-, hp⟩ hpτ
    rcases hp with (hp | hp) | hp
    · exact absurd hp (not_lt.mpr hpτ.le)
    · have h3 : p.2 < τ₁ := by linarith only [hp.2, hrT]
      exact ⟨iff_of_true hp.1.le h3.le, iff_of_false hp.1.ne h3.ne⟩
    · rw [hTprop p hp]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hμ, zero_mul]
        constructor <;> intro h <;> linarith only [h]
      · rw [div_eq_zero_iff, sub_eq_zero]
        exact ⟨fun h => h.resolve_right hμ.ne', Or.inl⟩
  obtain ⟨O₃, hO₃, himg₃⟩ := hΦ'PL.exists_image_eq_inter hNfo
  rw [inter_eq_right.mpr hNfsub] at himg₃
  have hΦ'Nf := hΦ'PL.restrict_of_image_eq_inter hNfo hNfsub hO₃ (by rw [himg₃, inter_assoc])
  rw [inter_assoc] at hΦ'Nf
  refine ⟨Φ', Nf, Ω'' ∩ O₃, τ₁, hNfo, hΩ''o.inter hO₃, hΦ'Nf, hτ.trans hττ₁, hKNf, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      by_cases h : p.2 ≤ τ
      · exact image_mono (Icc_subset_Icc le_rfl hs1.le) (hlowimg p hp h)
      · obtain ⟨-, r, hr, -, heq⟩ := hKhigh p hp (not_le.mp h)
        exact ⟨r, ⟨hs0.trans hr.1, hr.2⟩, heq.symm⟩
    · rintro _ ⟨r, hr, rfl⟩
      by_cases hrs : r ≤ s
      · have hmem : γ r ∈ Φ '' coreSegment τ := by
          rw [hΦcore]
          exact ⟨r, ⟨hr.1, hrs⟩, rfl⟩
        obtain ⟨p, hp, hpeq⟩ := hmem
        exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans hττ₁.le⟩, by rw [← hpeq]; exact ite_eq_left hp.2.2⟩
      · rw [not_le] at hrs
        have hrmem : r ∈ Icc s 1 := ⟨hrs.le, hr.2⟩
        have hv : 0 < (w r).2 - (w s).2 := sub_pos.mpr (hνmono hsmem hrmem hrs)
        have hvle : (w r).2 - (w s).2 ≤ v' := by
          have h1 := hνmono.monotoneOn hrmem h1mem hr.2
          rw [hv'def]
          exact sub_le_sub_right h1 _
        obtain ⟨r', hr', hGr', hνr'⟩ :=
          hG'core (μ * ((w r).2 - (w s).2)) (mul_pos hμ hv).le
            (mul_le_mul_of_nonneg_left hvle hμ.le)
        have hr'r : r' = r := by
          apply hνi hr' hrmem
          simp only
          rw [hνr', mul_div_cancel_left₀ _ hμ.ne']
          ring
        have hmem : ((0, 0), τ + μ * ((w r).2 - (w s).2)) ∈ coreSegment τ₁ :=
          ⟨rfl, add_nonneg hτ.le (mul_pos hμ hv).le, by
            rw [hτ₁def]
            exact add_le_add (le_refl τ) (mul_le_mul_of_nonneg_left hvle hμ.le)⟩
        refine ⟨_, hmem, ?_⟩
        change (if τ + μ * ((w r).2 - (w s).2) ≤ τ then Φ _ else ψ (G' _)) = γ r
        rw [ite_eq_right (not_le.mpr (lt_add_of_pos_right τ (mul_pos hμ hv))),
          hGr', hr'r, hψw r hrmem]
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hB p hpN]
      exact ⟨fun ⟨a, b⟩ => ⟨a, b, h.trans hττ₁.le⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩
    · rw [heq, hψB _ hGV, ← hG'X p, (hheight p hp h).1]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hτ.le.trans h.le, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hD p hpN]
      exact ⟨fun ⟨a, b⟩ => ⟨a, b, h.trans hττ₁.le⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩
    · rw [heq, hψD _ hGV, ← hG'L p, (hheight p hp h).1]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hτ.le.trans h.le, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  · intro i p hp
    rcases hcase p (hNfsub hp) with ⟨_, hpN, heq⟩ | ⟨_, hGV, heq⟩
    · rw [heq, hZ i p hpN]
    · rw [heq, hψZ i _ hGV, ← hG'P i p]
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hBd p hpN]
      exact and_congr_right fun _ =>
        ⟨Or.inl, fun h' => h'.resolve_right (ne_of_lt (h.trans_lt hττ₁))⟩
    · rw [heq, hψBd _ hGV, ← hG'X p, (hheight p hp h).2]
      exact and_congr_right fun _ =>
        ⟨Or.inr, fun h' => h'.resolve_left (ne_of_gt (hτ.trans h))⟩
  · exact ite_eq_left hτ.le
  · have hw10 : w 1 = 0 := Prod.ext (hwax 1 h1mem).1 hw1
    change (if τ₁ ≤ τ then Φ _ else ψ (G' _)) = γ 1
    rw [ite_eq_right (not_le.mpr hττ₁), hG'axis, hGqf, ← hw10, hψw 1 h1mem]

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcPatternStraightening_end_step_of_lt {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    (H : Set (ℝ × ℝ)) (hH : ∀ v (t : ℝ), 0 < t → (t • v ∈ H ↔ v ∈ H))
    {S B D Bd : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    {Φ : (ℝ × ℝ) × ℝ → A} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A} {τ s : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hcore : coreSegment τ ⊆ N)
    (hΦcore : Φ '' coreSegment τ = γ '' Icc 0 s) (hΦtip : Φ ((0, 0), τ) = γ s)
    (hB : ∀ p ∈ N, Φ p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2)
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hZ : ∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) (hBd : ∀ p ∈ N, Φ p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω' : Set A}
    (hV : IsOpen V) (hΩ' : IsOpen Ω') (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hψB : ∀ p ∈ V, ψ p ∈ B ↔ p.1 ∈ H) (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0)
    (hψZ : ∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) (hψBd : ∀ p ∈ V, ψ p ∉ Bd)
    {s' : ℝ} (hss' : s < s') (hs'1 : s' ≤ 1) (hcov : γ '' Icc s s' ⊆ S ∩ Ω')
    (horient : (Function.invFunOn ψ V (γ s)).2 < (Function.invFunOn ψ V (γ s')).2) :
    ∃ (Φ' : (ℝ × ℝ) × ℝ → A) (N' : Set ((ℝ × ℝ) × ℝ)) (Ω'' : Set A) (τ' : ℝ),
      IsOpen N' ∧ IsOpen Ω'' ∧ IsPLHomeomorphOn Φ' N' (S ∩ Ω'') ∧ τ < τ' ∧
      coreSegment τ' ⊆ N' ∧ Φ' '' coreSegment τ' = γ '' Icc 0 s' ∧ Φ' ((0, 0), τ') = γ s' ∧
      (∀ p ∈ N', Φ' p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2) ∧
      (∀ p ∈ N', Φ' p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
      (∀ i p, p ∈ N' → (Φ' p ∈ Z i ↔ p.1 ∈ P i)) ∧ (∀ p ∈ N', Φ' p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0) ∧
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
  let Q : Option ι → Set (ℝ × ℝ) := fun i => i.elim H P
  let Y : Option ι → Set A := fun i => i.elim B Z
  have hQ : ∀ i v (t : ℝ), 0 < t → (t • v ∈ Q i ↔ v ∈ Q i) := by
    intro i v t ht
    cases i with
    | none => exact hH v t ht
    | some i => exact hP i v t ht
  have hY : ∀ i p, p ∈ N → 0 < p.2 → (Φ p ∈ Y i ↔ p.1 ∈ Q i) := by
    intro i p hp ht
    cases i with
    | none => exact (hB p hp).trans (and_iff_left ht.le)
    | some i => exact hZ i p hp
  have hψY : ∀ i p, p ∈ V → (ψ p ∈ Y i ↔ p.1 ∈ Q i) := by
    intro i p hp
    cases i with
    | none => exact hψB p hp
    | some i => exact hψZ i p hp
  obtain ⟨G, ρ, μ, hρ, hμ, hG, hballN, hGloc, hGQ, hGL, hGq₀, -, hGcore⟩ :=
    exists_arcPatternEndJunction Q hQ hN hV hΩ hΩ' hΦ hψ hY
      (fun p hp hp2 => by rw [hD p hp]; exact and_iff_left hp2.le)
      (c := (w s).2 + 1) (fun i p hp _ => hψY i p hp) (fun p hp _ => hψD p hp)
      hτ hq₀N (by rw [hΦtip]; exact (hγSΩ s hsmem).2) (by rw [hw₀eq]; linarith)
      hv' hτ hori
  have hGX : ∀ p, p.1 ∈ H ↔ (G p).1 ∈ H := hGQ none
  have hGP : ∀ i p, p.1 ∈ P i ↔ (G p).1 ∈ P i := fun i => hGQ (some i)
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
  refine ⟨Φ', N'', Ω'', τ', hN''o, hΩ''o, hΦ'PL, hττ', hKN'', ?_, htip, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro p hp
    rcases hcase p hp with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq]
      exact hB p hpN
    · rw [heq, hψB _ hGV, ← hGX p]
      exact (and_iff_left (by linarith)).symm
  · intro p hp
    rcases hcase p hp with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq]
      exact hD p hpN
    · rw [heq, hψD _ hGV, ← hGL p]
      exact (and_iff_left (by linarith)).symm
  · intro i p hp
    rcases hcase p hp with ⟨_, hpN, heq⟩ | ⟨_, hGV, heq⟩
    · rw [heq]
      exact hZ i p hpN
    · rw [heq, hψZ i _ hGV, ← hGP i p]
  · intro p hp
    rcases hcase p hp with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq]
      exact hBd p hpN
    · rw [heq]
      exact iff_of_false (hψBd _ hGV) (fun heq => by linarith [heq.2])
  · intro p _ h
    exact ite_eq_left h.le

theorem exists_arcPatternStraightening_end_step {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    (H : Set (ℝ × ℝ)) (hH : ∀ v (t : ℝ), 0 < t → (t • v ∈ H ↔ v ∈ H))
    {S B D Bd : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    {Φ : (ℝ × ℝ) × ℝ → A} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A} {τ s : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hcore : coreSegment τ ⊆ N)
    (hΦcore : Φ '' coreSegment τ = γ '' Icc 0 s) (hΦtip : Φ ((0, 0), τ) = γ s)
    (hB : ∀ p ∈ N, Φ p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2)
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hZ : ∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) (hBd : ∀ p ∈ N, Φ p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω' : Set A}
    (hV : IsOpen V) (hΩ' : IsOpen Ω') (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hψB : ∀ p ∈ V, ψ p ∈ B ↔ p.1 ∈ H) (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0)
    (hψZ : ∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) (hψBd : ∀ p ∈ V, ψ p ∉ Bd)
    {s' : ℝ} (hss' : s < s') (hs'1 : s' ≤ 1) (hcov : γ '' Icc s s' ⊆ S ∩ Ω') :
    ∃ (Φ' : (ℝ × ℝ) × ℝ → A) (N' : Set ((ℝ × ℝ) × ℝ)) (Ω'' : Set A) (τ' : ℝ),
      IsOpen N' ∧ IsOpen Ω'' ∧ IsPLHomeomorphOn Φ' N' (S ∩ Ω'') ∧ τ < τ' ∧
      coreSegment τ' ⊆ N' ∧ Φ' '' coreSegment τ' = γ '' Icc 0 s' ∧ Φ' ((0, 0), τ') = γ s' ∧
      (∀ p ∈ N', Φ' p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2) ∧
      (∀ p ∈ N', Φ' p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
      (∀ i p, p ∈ N' → (Φ' p ∈ Z i ↔ p.1 ∈ P i)) ∧ (∀ p ∈ N', Φ' p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0) ∧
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
  · exact exists_arcPatternStraightening_end_step_of_lt P hP H hH hγc hγi hγD hN hΩ hΦ
      hτ hs0 hcore hΦcore hΦtip
      hB hD hZ hBd hV hΩ' hψ hψB hψD hψZ hψBd hss' hs'1 hcov hlt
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
    refine exists_arcPatternStraightening_end_step_of_lt P hP H hH hγc hγi hγD hN hΩ hΦ
      hτ hs0 hcore hΦcore hΦtip
      hB hD hZ hBd (hV.preimage hcont) hΩ' hψf (fun p hp => hψB (axisFlip p) hp)
      (fun p hp => hψD (axisFlip p) hp) (fun i p hp => hψZ i (axisFlip p) hp)
      (fun p hp => hψBd (axisFlip p) hp) hss' hs'1 hcov ?_
    rw [hinvf _ (hγmem s hsmem), hinvf _ (hγmem s' hs'mem)]
    simp only [axisFlip]
    linarith

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcPatternStraightening_with_ends {ι : Type*} (P : ι → Set (ℝ × ℝ))
    (hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i))
    (H : Set (ℝ × ℝ)) (hH : ∀ v (t : ℝ), 0 < t → (t • v ∈ H ↔ v ∈ H))
    {S B D Bd : Set A} {Z : ι → Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγS : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ S) (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    (hγ1 : γ 1 ∈ Bd)
    {ψ₀ : (ℝ × ℝ) × ℝ → A} {V₀ : Set ((ℝ × ℝ) × ℝ)} {Ω₀ : Set A} (hV₀ : IsOpen V₀)
    (hΩ₀ : IsOpen Ω₀) (hψ₀ : IsPLHomeomorphOn ψ₀ V₀ (S ∩ Ω₀))
    (h0V₀ : (0 : (ℝ × ℝ) × ℝ) ∈ V₀) (hψ₀0 : ψ₀ 0 = γ 0)
    (hψ₀B : ∀ p ∈ V₀, ψ₀ p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2)
    (hψ₀D : ∀ p ∈ V₀, ψ₀ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hψ₀Z : ∀ i p, p ∈ V₀ → (ψ₀ p ∈ Z i ↔ p.1 ∈ P i))
    (hψ₀Bd : ∀ p ∈ V₀, ψ₀ p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0)
    {ψ₁ : (ℝ × ℝ) × ℝ → A} {V₁ : Set ((ℝ × ℝ) × ℝ)} {Ω₁ : Set A} (hV₁ : IsOpen V₁)
    (hΩ₁ : IsOpen Ω₁) (hψ₁ : IsPLHomeomorphOn ψ₁ V₁ (S ∩ Ω₁)) (hγ1Ω₁ : γ 1 ∈ Ω₁)
    (hψ₁B : ∀ p ∈ V₁, ψ₁ p ∈ B ↔ p.1 ∈ H ∧ p.2 ≤ 0)
    (hψ₁D : ∀ p ∈ V₁, ψ₁ p ∈ D ↔ p.1 = 0 ∧ p.2 ≤ 0)
    (hψ₁Z : ∀ i p, p ∈ V₁ → (ψ₁ p ∈ Z i ↔ p.1 ∈ P i))
    (hψ₁Bd : ∀ p ∈ V₁, ψ₁ p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0)
    (hint : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ))
      (Ω : Set A), IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ p ∈ V, ψ p ∈ B ↔ p.1 ∈ H) ∧ (∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) ∧
        (∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) ∧ ∀ p ∈ V, ψ p ∉ Bd) :
    ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A) (τ : ℝ),
      IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧ coreSegment τ ⊆ N ∧
      Φ '' coreSegment τ = γ '' Icc 0 1 ∧
      (∀ p ∈ N, Φ p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) ∧
      (∀ p ∈ N, Φ p ∈ Bd ↔ p.1 ∈ H ∧ (p.2 = 0 ∨ p.2 = τ)) ∧
      Φ 0 = γ 0 ∧ Φ ((0, 0), τ) = γ 1 := by
  classical
  obtain ⟨s₀, τ₀, hs₀, hs₀1, hτ₀, hcore₀, hcoreimg₀, htip₀⟩ :=
    exists_arcStraightening_base hγc hγi hγS hγD hΩ₀ hψ₀ h0V₀ hψ₀0 hψ₀D
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u₁, hu₁, hu₁eq⟩ := continuousOn_iff'.mp hγc Ω₁ hΩ₁
  have h1u₁ : (1 : ℝ) ∈ u₁ := by
    have h : (1 : ℝ) ∈ γ ⁻¹' Ω₁ ∩ Icc 0 1 := ⟨hγ1Ω₁, hmem1⟩
    rw [hu₁eq] at h
    exact h.1
  obtain ⟨δ₁, hδ₁, hδ₁u⟩ := Metric.isOpen_iff.mp hu₁ 1 h1u₁
  set sb := max s₀ (1 - δ₁ / 2) with hsbdef
  have hsb1 : sb < 1 := max_lt hs₀1 (by linarith)
  have hs₀sb : s₀ ≤ sb := le_max_left _ _
  have hcov₁ : γ '' Icc sb 1 ⊆ S ∩ Ω₁ := by
    rintro _ ⟨r, hr, rfl⟩
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans (hs₀sb.trans hr.1), hr.2⟩
    refine ⟨hγS r hr01, ?_⟩
    have hsbr : 1 - δ₁ / 2 ≤ r := (le_max_right _ _).trans hr.1
    have hru : r ∈ u₁ := hδ₁u (by
      rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
      linarith)
    have h : r ∈ u₁ ∩ Icc 0 1 := ⟨hru, hr01⟩
    rw [← hu₁eq] at h
    exact h.1
  have hint' : ∀ r : Icc s₀ sb, ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A),
      IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ p ∈ V, ψ p ∈ B ↔ p.1 ∈ H) ∧ (∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) ∧
        (∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) ∧ ∀ p ∈ V, ψ p ∉ Bd := fun r =>
    hint r ⟨hs₀.trans_le r.2.1, r.2.2.trans_lt hsb1⟩
  choose ψf Vf Ωf hVf hΩf hψf hγf hBf hDf hZf hBdf using hint'
  have hU : ∀ r : Icc s₀ sb, ∃ U : Set ℝ, IsOpen U ∧ γ ⁻¹' Ωf r ∩ Icc 0 1 = U ∩ Icc 0 1 :=
    fun r => continuousOn_iff'.mp hγc (Ωf r) (hΩf r)
  choose U hUo hUeq using hU
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := s₀) (b := sb))
    hUo (fun x hx => by
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans hx.1, hx.2.trans hsb1.le⟩
      have h : x ∈ γ ⁻¹' Ωf ⟨x, hx⟩ ∩ Icc 0 1 := ⟨hγf ⟨x, hx⟩, hx01⟩
      rw [hUeq] at h
      exact h.1)
  have hchain : ∀ n : ℕ, ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A)
      (τ : ℝ), IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧
        coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = γ '' Icc 0 (min (s₀ + n * (δ / 2)) sb) ∧
        Φ ((0, 0), τ) = γ (min (s₀ + n * (δ / 2)) sb) ∧
        (∀ p ∈ N, Φ p ∈ B ↔ p.1 ∈ H ∧ 0 ≤ p.2) ∧
        (∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
        (∀ i p, p ∈ N → (Φ p ∈ Z i ↔ p.1 ∈ P i)) ∧
        (∀ p ∈ N, Φ p ∈ Bd ↔ p.1 ∈ H ∧ p.2 = 0) ∧ Φ 0 = γ 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : min (s₀ + ((0 : ℕ) : ℝ) * (δ / 2)) sb = s₀ := by
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_left hs₀sb]
      rw [h0]
      exact ⟨ψ₀, V₀, Ω₀, τ₀, hV₀, hΩ₀, hψ₀, hτ₀, hcore₀, hcoreimg₀, htip₀, hψ₀B, hψ₀D,
        hψ₀Z, hψ₀Bd, hψ₀0⟩
    | succ n ih =>
      obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hB, hD, hZ, hBd, hstart⟩ := ih
      set a := s₀ + (n : ℝ) * (δ / 2) with hadef
      have ha' : s₀ + ((n + 1 : ℕ) : ℝ) * (δ / 2) = a + δ / 2 := by
        rw [hadef]
        push_cast
        ring
      rw [ha']
      set s := min a sb with hsdef
      set s' := min (a + δ / 2) sb with hs'def
      have hs₀a : s₀ ≤ a := by
        rw [hadef]
        have : (0 : ℝ) ≤ n * (δ / 2) := by positivity
        linarith
      have hss' : s ≤ s' := min_le_min_right _ (by linarith)
      rcases hss'.lt_or_eq with hlt | heq
      · have hsmem : s ∈ Icc s₀ sb := ⟨le_min hs₀a hs₀sb, min_le_right _ _⟩
        obtain ⟨r, hr⟩ := hleb s hsmem
        have hdiff : s' - s ≤ δ / 2 := by
          rcases le_total a sb with h | h
          · rw [hsdef, min_eq_left h]
            linarith [min_le_left (a + δ / 2) sb]
          · rw [hsdef, min_eq_right h]
            linarith [min_le_right (a + δ / 2) sb]
        have hs'1 : s' ≤ 1 := (min_le_right _ _).trans hsb1.le
        have hs0 : 0 ≤ s := hs₀.le.trans hsmem.1
        have hcov : γ '' Icc s s' ⊆ S ∩ Ωf r := by
          rintro _ ⟨r', hr', rfl⟩
          have hr'01 : r' ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hr'.1, hr'.2.trans hs'1⟩
          refine ⟨hγS r' hr'01, ?_⟩
          have hr'U : r' ∈ U r := hr (by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr'.1])]
            linarith [hr'.2])
          have h : r' ∈ U r ∩ Icc 0 1 := ⟨hr'U, hr'01⟩
          rw [← hUeq] at h
          exact h.1
        obtain ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hττ', hcore', hcoreimg', htip', hB', hD', hZ',
          hBd', hfix⟩ := exists_arcPatternStraightening_end_step P hP H hH hγc hγi hγD hN hΩ hΦ
            hτ hs0 hcore hcoreimg
            htip hB hD hZ hBd (hVf r) (hΩf r) (hψf r) (hBf r) (hDf r) (hZf r) (hBdf r) hlt hs'1
            hcov
        exact ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hτ.trans hττ', hcore', hcoreimg', htip', hB',
          hD', hZ', hBd',
          (hfix 0 (hcore' ⟨rfl, le_rfl, (hτ.trans hττ').le⟩) hτ).trans hstart⟩
      · rw [← heq]
        exact ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hB, hD, hZ, hBd, hstart⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((sb - s₀) / (δ / 2))
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hB, hD, hZ, hBd, hstart⟩ := hchain n
  have hmin : min (s₀ + n * (δ / 2)) sb = sb := by
    apply min_eq_right
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  rw [hmin] at hcoreimg htip
  obtain ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hτ', hcore', hcoreimg', hB', hD', hZ', hBd',
    hstart', htip'⟩ := exists_arcPatternStraightening_at_end P hP H hH hγc hγi hγD hγ1 hN hΩ hΦ hτ
    (hs₀.le.trans hs₀sb) hsb1
    hcore hcoreimg htip hB hD hZ hBd hV₁ hΩ₁ hψ₁ hψ₁B hψ₁D hψ₁Z hψ₁Bd hcov₁
  exact ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hτ', hcore', hcoreimg', hB', hD', hZ', hBd',
    hstart'.trans hstart, htip'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
