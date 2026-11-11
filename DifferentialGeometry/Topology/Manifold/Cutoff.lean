module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_contMDiff_cutoff_of_enclosure {E H M F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F]
    [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {W : Set M} (hW : IsOpen W) {η : M → F} (hη : ContMDiffOn I 𝓘(ℝ, F) ∞ η W)
    {r : ℝ} {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hencl : ∀ x ∈ W, ‖η x‖ < r → x ∈ K) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hbr : b ≤ r) :
    ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ x, ζ x ∈ Icc 0 1) ∧
      (∀ x ∈ W, ‖η x‖ ≤ a → ζ x = 1) ∧ (∀ x, ζ x ≠ 0 → x ∈ W ∧ ‖η x‖ < b) := by
  classical
  let ψ : ContDiffBump (0 : F) := { rIn := a, rOut := b, rIn_pos := ha, rIn_lt_rOut := hab }
  let ζ : M → ℝ := fun x => if x ∈ W then ψ (η x) else 0
  let T : Set M := K ∩ η ⁻¹' closedBall 0 b
  have hT : IsClosed T :=
    (hη.continuousOn.mono hKW).preimage_isClosed_of_isClosed hK.isClosed isClosed_closedBall
  have hsupp : ∀ x, ζ x ≠ 0 → x ∈ W ∧ ‖η x‖ < b := by
    intro x hx
    by_cases hxW : x ∈ W
    · refine ⟨hxW, ?_⟩
      have hne : ψ (η x) ≠ 0 := by simpa [ζ, hxW] using hx
      have hmem : η x ∈ support ψ := hne
      rw [ψ.support_eq, mem_ball, dist_zero_right] at hmem
      exact hmem
    · exact absurd (by simp [ζ, hxW]) hx
  have hsuppT : support ζ ⊆ T := by
    intro x hx
    obtain ⟨hxW, hxb⟩ := hsupp x hx
    exact ⟨hencl x hxW (hxb.trans_le hbr), by
      rw [mem_preimage, mem_closedBall, dist_zero_right]; exact hxb.le⟩
  have htsupp : tsupport ζ ⊆ T := closure_minimal hsuppT hT
  refine ⟨ζ, ?_, ?_, ?_, ?_, hsupp⟩
  · intro x
    by_cases hxW : x ∈ W
    · have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => ψ (η y)) x :=
        (ψ.contDiff.contMDiff.contMDiffAt).comp x ((hη x hxW).contMDiffAt (hW.mem_nhds hxW))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hxW] with y hy
      simp [ζ, hy]
    · have hxT : x ∉ T := fun h => hxW (hKW h.1)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hT.isOpen_compl.mem_nhds hxT] with y hy
      by_contra hne
      exact hy (hsuppT hne)
  · exact hK.of_isClosed_subset (show IsClosed (tsupport ζ) from isClosed_closure)
      (htsupp.trans inter_subset_left)
  · intro x
    by_cases hxW : x ∈ W
    · simp only [ζ, hxW, ite_true]
      exact ⟨ψ.nonneg, ψ.le_one⟩
    · simp [ζ, hxW]
  · intro x hxW hxa
    simp only [ζ, hxW, ite_true]
    exact ψ.one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right])

end DifferentialGeometry.Topology.Manifold
