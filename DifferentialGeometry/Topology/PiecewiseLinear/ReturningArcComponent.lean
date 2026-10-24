import Mathlib.Analysis.Convex.GaugeRescale
import DifferentialGeometry.Topology.Connected.FinitePartition
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies
import DifferentialGeometry.Topology.Connected.ArcPartition

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.eq_of_preconnected_of_mem_endpoints
    {T A : Set E} {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) T)
    (hA : IsPreconnected A) (hAT : A ⊆ T) (h₀ : γ 0 ∈ A) (h₁ : γ 1 ∈ A) : A = T := by
  let e : Icc (0 : ℝ) 1 ≃ₜ T := hγ.homeomorph
  refine Topology.eq_of_preconnected_of_mem_endpoints (e := e) hA hAT ?_ ?_
  · change γ 0 ∈ A
    exact h₀
  · change γ 1 ∈ A
    exact h₁

theorem exists_member_eq_of_arc_between_partition_boundary_marks
    {C : Set (Set E)} (hC : C.Finite)
    (hdis : C.PairwiseDisjoint id) {W : Set E}
    (hcharts : ∀ T ∈ C, ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) T ∧
      T ∩ W = {δ 0, δ 1}) {A : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hAC : A ⊆ ⋃₀ C)
    (h₀ : γ 0 ∈ W) (h₁ : γ 1 ∈ W) : A ∈ C := by
  have hA : IsConnected A :=
    (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ |>.isConnected
  have hclosed (T : Set E) (hTC : T ∈ C) : IsClosed T := by
    obtain ⟨δ, hδ, _⟩ := hcharts T hTC
    exact ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ).isPolyhedron.isClosed
  obtain ⟨T, ⟨hTC, hAT⟩, -⟩ :=
    Topology.existsUnique_subset_of_isConnected_of_finite_closed_partition
      hA hC hclosed hdis hAC
  obtain ⟨δ, -, hTW⟩ := hcharts T hTC
  have hγ₀ : γ 0 ∈ A := hγ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hγ₁ : γ 1 ∈ A := hγ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hne : γ 0 ≠ γ 1 := fun h =>
    zero_ne_one (hγ.bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  have hsub : A ∩ W ⊆ ({δ 0, δ 1} : Set E) := by
    intro x hx
    rw [← hTW]
    exact ⟨hAT hx.1, hx.2⟩
  have hpairsub : ({γ 0, γ 1} : Set E) ⊆ A ∩ W := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨hγ₀, h₀⟩
    · exact ⟨hγ₁, h₁⟩
  have hγmem : γ 0 ∈ ({δ 0, δ 1} : Set E) := hsub (hpairsub (by simp))
  have hγmem' : γ 1 ∈ ({δ 0, δ 1} : Set E) := hsub (hpairsub (by simp))
  have hδmem : δ 0 ∈ ({γ 0, γ 1} : Set E) ∧ δ 1 ∈ ({γ 0, γ 1} : Set E) := by
    rcases hγmem with h0 | h0 <;> rcases hγmem' with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · exact ⟨by rw [← h0]; simp, by rw [← h1]; simp⟩
    · exact ⟨by rw [← h1]; simp, by rw [← h0]; simp⟩
    · exact (hne (h0.trans h1.symm)).elim
  have hpair : ({δ 0, δ 1} : Set E) ⊆ ({γ 0, γ 1} : Set E) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hδmem.1
    · exact hδmem.2
  have hAW : A ∩ W = ({γ 0, γ 1} : Set E) :=
    Subset.antisymm (hsub.trans hpair) hpairsub
  have hmarks : ∀ T ∈ C, ∃ e : Icc (0 : ℝ) 1 ≃ₜ T,
      T ∩ W = {(e 0 : E), (e 1 : E)} := by
    intro T hTC
    obtain ⟨δ, hδ, hTW⟩ := hcharts T hTC
    refine ⟨hδ.homeomorph, ?_⟩
    rw [hTW]
    rfl
  exact Topology.exists_member_eq_of_isConnected_of_finite_closed_partition
    hC hclosed hdis (fun T hTC => by
      obtain ⟨δ, hδ, -⟩ := hcharts T hTC
      exact ⟨hδ.homeomorph⟩) hA hAC hAW hne hmarks

end DifferentialGeometry.Topology.PiecewiseLinear
