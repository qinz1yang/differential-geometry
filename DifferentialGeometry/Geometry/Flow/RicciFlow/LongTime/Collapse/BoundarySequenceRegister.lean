module

public import DifferentialGeometry.Geometry.Collapse.BoundarySequenceAssignmentJoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] Collapse.BoundaryStandingSequence.conn

section Output

variable {Θ : Collapse.BoundaryStratumThresholds} {θ ν : ℝ} {χ : Collapse.BoundaryChainThresholds}
  {K : ℕ} {A : ℝ → ℝ} {E : Collapse.BoundaryEarlyChainScale Θ θ ν χ} {V : ℝ}
  {S : Collapse.BoundaryStandingSequence K A Θ.δStar} {n : ℕ} {R : Collapse.BoundaryRegisterOverChainScale E V}

end Output

theorem exists_boundarySequenceAssignmentX_of_augmented_thresholds_satisfying_late_requests {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {θ ν : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1 / 1000000) {χ : Collapse.BoundaryChainThresholds}
    (E : Collapse.BoundaryEarlyChainScale (bdryThresholdsAugmented K hK A hA θ ν) θ ν χ)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholdsAugmented K hK A hA θ ν).δStar)
    (Rq : Collapse.BoundaryLateRequests) :
    ∃ V : ℝ, E.T ≤ V ∧ ∃ R : Collapse.BoundaryRegisterOverChainScale E V,
      Rq.Lmax V R.δlocal ≤ R.Lmax ∧ R.βd ≤ Rq.βd V R.δlocal R.Lmax ∧
      R.εN ≤ Rq.εN V R.δlocal R.Lmax ∧ Rq.H V R.δlocal R.Lmax R.βd R.εN ≤ R.Hd ∧
      R.rd ≤ Rq.rd V R.δlocal R.Lmax R.βd R.εN R.Hd ∧
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Collapse.BoundaryMemberOutputWithChainScale S n R := by
  obtain ⟨V, hTV, δ, hδ, hδδ', hev⟩ :=
    bdry_early_continuation_augmented hθ hθ1 hν hν1 E.toBoundaryEarlyScale S
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℝ, Lb = max (Collapse.bdryLmaxX E.toBoundaryEarlyOverX)
      (max (bdryThresholdsAugmented K hK A hA θ ν).σC⁻¹
        (max ((bdryThresholdsAugmented K hK A hA θ ν).sigmaEdge E.toBdryParamsScale)⁻¹
          ((bdryThresholdsAugmented K hK A hA θ ν).sigmaSlim E.toBdryParamsScale)⁻¹)) :=
    ⟨_, rfl⟩
  have hθ2 : 0 < θ ^ 2 / 40000000 :=
    div_pos (sq_pos_of_pos hθ) (by norm_num)
  let Rq' : Collapse.BoundaryLateRequests :=
    { Rq with
      Lmax := fun V δ => max (Rq.Lmax V δ) Lb
      εN := fun V δ L => min (Rq.εN V δ L) (θ ^ 2 / 40000000)
      εN_pos := fun V δ L => lt_min (Rq.εN_pos V δ L) hθ2 }
  obtain ⟨R, hRδ, h1, h2, h3, h4, h5⟩ :=
    Collapse.exists_boundaryRegisterOver E.toBoundaryEarlyOver V δ hδ hδδ' Rq'
  subst hRδ
  have h1' : max (Rq.Lmax V R.δlocal) Lb ≤ R.Lmax := h1
  have h3' : R.εN = min (Rq.εN V R.δlocal R.Lmax) (θ ^ 2 / 40000000) := h3
  have hL : Lb ≤ R.Lmax := (le_max_right _ _).trans h1'
  rw [hLb] at hL
  have hσC : (bdryThresholdsAugmented K hK A hA θ ν).σC⁻¹ ≤ R.Lmax :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hσE : ((bdryThresholdsAugmented K hK A hA θ ν).sigmaEdge E.toBdryParamsScale)⁻¹ ≤ R.Lmax :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hσS : ((bdryThresholdsAugmented K hK A hA θ ν).sigmaSlim E.toBdryParamsScale)⁻¹ ≤ R.Lmax :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hεN : R.εN ≤ θ ^ 2 / 40000000 := h3'.trans_le (min_le_right _ _)
  let RB : Collapse.BoundaryRegisterOverChainScale E V :=
    { toBoundaryRegisterOverX :=
        Collapse.BoundaryRegisterOverX.ofRegister E.toBoundaryEarlyOverX R hTV
          ((le_max_left _ _).trans hL)
      Lmax_ge_σC := hσC
      Lmax_ge_σE := hσE
      Lmax_ge_σS := hσS
      εN_le_θ := hεN }
  have hw' : 0 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) :=
    div_pos E.w_pos
      (mul_pos (by norm_num)
        (pow_pos (add_pos zero_lt_one (mul_pos (by norm_num) (inv_pos.mpr E.Λ_pos))) 3))
  have hX : 0 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 := by
    have : 0 < min (1 / 2 : ℝ) (R.rd / 4) :=
      lt_min (by norm_num) (div_pos R.rd_pos (by norm_num))
    exact mul_pos hw' (sq_pos_of_pos this)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((hev R.Lmax R.Lmax_pos hσC hσE hσS R.βd R.εN
    R.βd_pos R.εN_pos hεN).and (Collapse.eventually_bdry_ratio_sq_lt S.δ₀_pos hX))
  refine ⟨V, hTV, RB, (le_max_left _ _).trans h1', h2, h3'.trans_le (min_le_left _ _), h4, h5,
    max n₀ ⌈1140 * E.Δ / 35⌉₊, fun n hn => ?_⟩
  obtain ⟨hBA, hprem⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hidx : 1140 * E.Δ ≤ 35 * ((n + 1 : ℕ) : ℝ) := by
    have h1'' : 1140 * E.Δ / 35 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have h2'' : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ n
    have hbound : 1140 * E.Δ ≤ ((n + 1 : ℕ) : ℝ) * 35 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 35)).mp (h1''.trans h2'')
    simpa only [mul_comm] using hbound
  exact ⟨⟨⟨hBA.toBoundaryCollarCompletionWithOrientation, hprem⟩, hidx⟩, hBA⟩

theorem exists_boundarySequenceAssignmentX_of_augmented_thresholds {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {θ ν : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1 / 1000000) {χ : Collapse.BoundaryChainThresholds}
    (E : Collapse.BoundaryEarlyChainScale (bdryThresholdsAugmented K hK A hA θ ν) θ ν χ)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholdsAugmented K hK A hA θ ν).δStar) :
    ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverChainScale E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Collapse.BoundaryMemberOutputWithChainScale S n R := by
  obtain ⟨V, -, R, -, -, -, -, -, hR⟩ :=
    exists_boundarySequenceAssignmentX_of_augmented_thresholds_satisfying_late_requests hθ hθ1 hν hν1 E S
      Collapse.BoundaryLateRequests.trivial
  exact ⟨V, R, hR⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
