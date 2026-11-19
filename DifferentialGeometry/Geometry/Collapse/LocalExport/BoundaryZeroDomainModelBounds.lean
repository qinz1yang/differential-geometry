module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
public import DifferentialGeometry.Geometry.Fibration.ZeroDomainEstimates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem globalZeroBlockMap_apply
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (k : Z.finite_centres.toFinset)
    (p : X) :
    ((globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius *
          Calculus.annularCutoff Calculus.cutoffProfile
            ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) *
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∧
      (globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))).snd =
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius *
          Calculus.annularCutoff Calculus.cutoffProfile
            ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) := by
  refine ⟨?_, rfl⟩
  change (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius *
      Calculus.annularCutoff Calculus.cutoffProfile
        ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p)) •
      planeAxis ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) : ℝ²) 0 = _
  rw [PiLp.smul_apply, planeAxis_apply_zero, smul_eq_mul]

theorem zeroModel_radial_bounds
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (k : Z.finite_centres.toFinset)
    (f : X → BlockSpace (fun _ : BlockTag L Z => ℝ²)) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) :
    ∀ p, 9 / 10 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
        (f p (.inr (.inr (.inr (.inl k))))).snd →
      899 / 1000 < Calculus.annularCutoff Calculus.cutoffProfile
          ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) ∧
        (((f p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 ≤
            4 / 10 * (f p (.inr (.inr (.inr (.inl k))))).snd →
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p < 402 / 1000) ∧
        (((f p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
            4 / 10 * (f p (.inr (.inr (.inr (.inl k))))).snd →
          |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p - 4 / 10| < 2 / 1000) := by
  intro p hv9
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hF1, hF2⟩ := globalZeroBlockMap_apply L Z k p
  obtain ⟨hc1, hc2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (f p (.inr (.inr (.inr (.inl k)))) -
    globalBlockMap L Z p (.inr (.inr (.inr (.inl k)))))
  rw [WithLp.sub_fst, PiLp.sub_apply, hF1] at hc1
  rw [WithLp.sub_snd, hF2] at hc2
  exact zero_domain_radial_bounds hR hδ₀ (hc1.trans_lt (hZE p)) (hc2.trans_lt (hZE p)) hv9

theorem zeroModel_annulus_bounds
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (k : Z.finite_centres.toFinset)
    (f : X → BlockSpace (fun _ : BlockTag L Z => ℝ²)) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) :
    ∀ p, 3 / 10 ≤ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p →
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p < 381 / 1000 →
      Calculus.annularCutoff Calculus.cutoffProfile
          ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) = 1 ∧
        999 / 1000 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
          (f p (.inr (.inr (.inr (.inl k))))).snd ∧
        ((f p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 <
          4 / 10 * (f p (.inr (.inr (.inr (.inl k))))).snd := by
  intro p h3 h381
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hone : Calculus.annularCutoff Calculus.cutoffProfile
      ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) = 1 :=
    Calculus.annularCutoff_eq_one (fun _ ht => Calculus.cutoffProfile_eq_one ht)
      ⟨h3, by linarith⟩
  obtain ⟨hF1, hF2⟩ := globalZeroBlockMap_apply L Z k p
  obtain ⟨hc1, hc2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (f p (.inr (.inr (.inr (.inl k)))) -
    globalBlockMap L Z p (.inr (.inr (.inr (.inl k)))))
  rw [WithLp.sub_fst, PiLp.sub_apply, hF1, hone, mul_one] at hc1
  rw [WithLp.sub_snd, hF2, hone, mul_one] at hc2
  exact ⟨hone, zero_domain_annulus_ratio_lt hR hδ₀ h381 (hc1.trans_lt (hZE p))
    (hc2.trans_lt (hZE p))⟩

end DifferentialGeometry.Geometry.Collapse
