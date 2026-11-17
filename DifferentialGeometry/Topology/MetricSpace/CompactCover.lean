module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

open Set Filter

theorem IsCompact.exists_finite_cover_compact_closure_subset {E X : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [TopologicalSpace X] {K W : Set E}
    (hK : IsCompact K) {F : E → X} (hF : Continuous F) (G : X → Set X)
    (hG : ∀ x, IsOpen (G x) ∧ x ∈ G x) (hW : IsOpen W) (hKW : K ⊆ W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (C N : Fin m → Set E) (x : Fin m → X), (∀ j, IsCompact (C j)) ∧
      (∀ j, IsOpen (N j)) ∧ (∀ j, C j ⊆ N j) ∧ (∀ j, IsCompact (closure (N j))) ∧
      (∀ j, closure (N j) ⊆ W) ∧ (∀ j, F '' closure (N j) ⊆ G (x j)) ∧
      (∀ j, ∀ z ∈ closure (N j), ∀ z' ∈ closure (N j), ‖z - z'‖ < δ) ∧
      (∀ j, x j ∈ F '' (K ∩ C j)) ∧ K ⊆ ⋃ j, interior (C j) := by
  classical
  have hr : ∀ z : E, ∃ r : ℝ, 0 < r ∧ (z ∈ K → r < δ / 4 ∧
      Metric.closedBall z (2 * r) ⊆ W ∩ F ⁻¹' G (F z)) := by
    intro z
    by_cases hz : z ∈ K
    · have hopen : IsOpen (W ∩ F ⁻¹' G (F z)) := hW.inter ((hG (F z)).1.preimage hF)
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp hopen z ⟨hKW hz, (hG (F z)).2⟩
      refine ⟨min (ε / 4) (δ / 8), lt_min (by linarith) (by linarith), fun _ => ⟨?_, ?_⟩⟩
      · have := min_le_right (ε / 4) (δ / 8); linarith
      · refine (Metric.closedBall_subset_ball ?_).trans hball
        have := min_le_left (ε / 4) (δ / 8); linarith
    · exact ⟨1, one_pos, fun h => absurd h hz⟩
  choose r hrpos hrK using hr
  obtain ⟨t, htK, hcover⟩ :=
    hK.elim_nhds_subcover (fun z => Metric.ball z (r z))
      (fun z _ => Metric.ball_mem_nhds z (hrpos z))
  let e : Fin t.card ≃ t := t.equivFin.symm
  let zc : Fin t.card → E := fun j => (e j : E)
  have hzcK : ∀ j, zc j ∈ K := fun j => htK _ (e j).2
  have hclN : ∀ j, closure (Metric.ball (zc j) (2 * r (zc j))) ⊆
      Metric.closedBall (zc j) (2 * r (zc j)) := fun j => Metric.closure_ball_subset_closedBall
  refine ⟨t.card, fun j => Metric.closedBall (zc j) (r (zc j)),
    fun j => Metric.ball (zc j) (2 * r (zc j)), fun j => F (zc j),
    fun j => isCompact_closedBall _ _, fun j => Metric.isOpen_ball, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Metric.closedBall_subset_ball (by linarith [hrpos (zc j)])
  · intro j
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hclN j)
  · intro j
    exact ((hclN j).trans ((hrK _ (hzcK j)).2)).trans inter_subset_left
  · intro j
    rintro _ ⟨w, hw, rfl⟩
    exact ((hrK _ (hzcK j)).2 (hclN j hw)).2
  · intro j w hw w' hw'
    have h1 := hclN j hw
    have h2 := hclN j hw'
    rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
    have h3 : ‖w - w'‖ ≤ ‖w - zc j‖ + ‖w' - zc j‖ := by
      calc ‖w - w'‖ = ‖(w - zc j) - (w' - zc j)‖ := by congr 1; abel
        _ ≤ ‖w - zc j‖ + ‖w' - zc j‖ := norm_sub_le _ _
    have h4 := (hrK _ (hzcK j)).1
    linarith
  · intro j
    exact ⟨zc j, ⟨hzcK j, Metric.mem_closedBall_self (hrpos (zc j)).le⟩, rfl⟩
  · intro w hw
    have hw' := hcover hw
    simp only [mem_iUnion] at hw'
    obtain ⟨z, hzt, hwz⟩ := hw'
    refine mem_iUnion.mpr ⟨e.symm ⟨z, hzt⟩, ?_⟩
    have hz : zc (e.symm ⟨z, hzt⟩) = z := by simp [zc]
    change w ∈ interior (Metric.closedBall (zc (e.symm ⟨z, hzt⟩)) (r (zc (e.symm ⟨z, hzt⟩))))
    rw [hz]
    exact Metric.ball_subset_interior_closedBall hwz

namespace DifferentialGeometry.Topology

theorem exists_lebesgue_good {B : Type*} [TopologicalSpace B] [CompactSpace B] {ε : B → ℂ}
    (hε : _root_.Topology.IsEmbedding ε) (Good : Set B → Prop)
    (hmono : ∀ V W : Set B, IsOpen W → W ⊆ V → Good V → Good W)
    (hempty : Good ∅) (hloc : ∀ b, ∃ V, IsOpen V ∧ b ∈ V ∧ Good V) :
    ∃ δ > 0, ∀ T : Set ℂ, IsOpen T → (∀ z ∈ T, ∀ w ∈ T, ‖z - w‖ < δ) → Good (ε ⁻¹' T) := by
  choose V hVo hbV hV using hloc
  have hc : ∀ b, ∃ t : Set ℂ, IsOpen t ∧ ε ⁻¹' t = V b := fun b =>
    hε.isInducing.isOpen_iff.mp (hVo b)
  choose t hto htV using hc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_range hε.continuous) hto
    (by
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ ε ⁻¹' t y := by rw [htV]; exact hbV y
      exact mem_iUnion.mpr ⟨y, hy⟩)
  refine ⟨δ, hδ, fun T hTo hT => ?_⟩
  rcases (ε ⁻¹' T).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he]
    exact hempty
  obtain ⟨b, hb⟩ := hball (ε y) (mem_range_self y)
  refine hmono _ _ (hTo.preimage hε.continuous) (fun y' hy' => ?_) (hV b)
  rw [← htV b]
  apply hb
  rw [Metric.mem_ball, dist_eq_norm]
  exact hT _ hy' _ hy

end DifferentialGeometry.Topology
