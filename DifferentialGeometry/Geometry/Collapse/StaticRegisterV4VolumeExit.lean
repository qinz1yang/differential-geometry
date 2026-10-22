import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4NbBinding

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem ClosedRegisterV4.wPrime_pos_V4C {D : ClosedEarlyData} {T : ClosedThresholdsV4 D}
    (R : ClosedRegisterV4 D T) : 0 < closedWPrime R.later.scale := by
  have hw := R.later.w_pos
  have hΛ := R.later.Λ_pos
  unfold closedWPrime
  positivity

theorem ClosedFamilyInstanceV4.volume_exit_V4C {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedThresholdsV4 D} (hv : PartialClosedThresholdValidityV4 K A Wseq gseq D T)
    {R : ClosedRegisterV4 D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceV4 K R M δ εr Λz) (p : M.X) :
    0 < closedVStarV4 T R.later.scale ∧
      closedVStarV4 T R.later.scale ≤ (ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 := by
  have h := volume_lower_at_modified_scale_of_pos M.gX p R.wPrime_pos_V4C (F.ρ_pos p)
    (F.ρ_bounds p).2.le
  have he : closedVStarV4 T R.later.scale =
      closedWPrime R.later.scale / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) := by
    rw [closedVStarV4, hv.I₁_eq]
  rw [he]
  exact h

theorem ClosedFamilyInstanceC14DV4.volume_exit_V4C {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedThresholdsV4 D} (hv : PartialClosedThresholdValidityV4 K A Wseq gseq D T)
    {R : ClosedRegisterV4 D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceC14DV4 K R M δ εr Λz) (p : M.X) :
    0 < closedVStarV4 T R.later.scale ∧
      closedVStarV4 T R.later.scale ≤ (ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 :=
  F.toC14_VAL6.volume_exit_V4C hv p

theorem PartialClosedThresholdValidityV4.volume_exit_on_tail_V4C {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedThresholdsV4 D} (hv : PartialClosedThresholdValidityV4 K A Wseq gseq D T)
    (hf : ∀ m, ClosedMemberFacts (Wseq m)) (R : ClosedRegisterV4 D T) :
    ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
      ∃ F : ClosedFamilyInstanceV4 K R M δ εr Λz, ∀ p : M.X,
        0 < closedVStarV4 T R.later.scale ∧
          closedVStarV4 T R.later.scale ≤ (ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := hv.family hf
  obtain ⟨-, -, -, -, -, -, δ, -, -, ht⟩ := h R
  refine ⟨δ, εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
    R.later.split.β₁, ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁, fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -⟩ := ht m hm
  exact ⟨M, F, fun p => F.volume_exit_V4C hv p⟩

theorem exists_partialClosedThresholdValidityV4Rows_volume_V4C (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      T.Nb = maxNb_V4C ∧ T.cw = maxCw_V4C ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T,
        ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
          ∃ F : ClosedFamilyInstanceV4 K R M δ εr Λz, ∀ p : M.X,
            0 < closedVStarV4 T R.later.scale ∧
              closedVStarV4 T R.later.scale ≤ (ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 := by
  obtain ⟨T, hv, hNb, hcw, -⟩ :=
    exists_partialClosedThresholdValidityV4Rows_nbmax_V4C K hK A hA Wseq gseq hf hg
  exact ⟨T, hv, hNb, hcw,
    fun R => hv.toPartialClosedThresholdValidityV4.volume_exit_on_tail_V4C hf R⟩

end DifferentialGeometry.Geometry.Collapse
