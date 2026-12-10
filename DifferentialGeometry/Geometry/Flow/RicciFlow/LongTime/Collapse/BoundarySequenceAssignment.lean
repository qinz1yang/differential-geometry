module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterOver
public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevelThresholds

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [local instance] Collapse.BoundaryStandingSequence.conn

theorem boundarySequenceAssignment_of_register {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices K hK A hA)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, E.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < E.δ' ∧
      ∀ R : Collapse.BoundaryRegisterOver E V, R.δlocal = δ →
        ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Nonempty (Collapse.BoundaryMemberOutput S n R) := by
  obtain ⟨V, hTV, δ, hδ, hδδ', hev⟩ := bdry_early_continuation E S
  refine ⟨V, hTV, δ, hδ, hδδ', fun R hR => ?_⟩
  subst hR
  have hw' : 0 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) := by
    have := E.w_pos
    have := E.Λ_pos
    positivity
  have hX : 0 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 := by
    have : 0 < min (1 / 2 : ℝ) (R.rd / 4) := lt_min (by norm_num) (by linarith [R.rd_pos])
    positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((hev R.Lmax R.Lmax_pos R.βd R.εN R.βd_pos
    R.εN_pos).and (Collapse.eventually_bdry_ratio_sq_lt S.δ₀_pos hX))
  exact ⟨n₀, fun n hn => ⟨hn₀ n hn⟩⟩

theorem exists_boundarySequenceAssignment_req {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices K hK A hA)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar)
    (Rq : Collapse.BoundaryLateRequests) :
    ∃ V : ℝ, E.T ≤ V ∧ ∃ R : Collapse.BoundaryRegisterOver E V,
      Rq.Lmax V R.δlocal ≤ R.Lmax ∧ R.βd ≤ Rq.βd V R.δlocal R.Lmax ∧
      R.εN = Rq.εN V R.δlocal R.Lmax ∧ Rq.H V R.δlocal R.Lmax R.βd R.εN ≤ R.Hd ∧
      R.rd ≤ Rq.rd V R.δlocal R.Lmax R.βd R.εN R.Hd ∧
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Nonempty (Collapse.BoundaryMemberOutput S n R) := by
  obtain ⟨V, hTV, δ, hδ, hδδ', hR⟩ := boundarySequenceAssignment_of_register E S
  obtain ⟨R, hRδ, h1, h2, h3, h4, h5⟩ := Collapse.exists_boundaryRegisterOver E V δ hδ hδδ' Rq
  subst hRδ
  exact ⟨V, hTV, R, h1, h2, h3, h4, h5, hR R rfl⟩

theorem exists_boundarySequenceAssignment {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices K hK A hA)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOver E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Nonempty (Collapse.BoundaryMemberOutput S n R) := by
  obtain ⟨V, -, R, -, -, -, -, -, hR⟩ :=
    exists_boundarySequenceAssignment_req E S Collapse.BoundaryLateRequests.trivial
  exact ⟨V, R, hR⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
