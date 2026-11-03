module

public import DifferentialGeometry.Topology.Diffeomorph.Collar
import all DifferentialGeometry.Topology.Diffeomorph.Collar

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold



private theorem verticalAxialDerivative_continuousOn
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
    (A : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) (N × ℝ) ∞) :
    ContinuousOn (fun q : N × ℝ => deriv (fun t => (A (q.1, t)).2) q.2) A.source := by
  exact (contMDiffOn_deriv_snd A.open_source
    (contMDiff_snd.comp_contMDiffOn A.contMDiffOn_toFun)).continuousOn

theorem exists_uniform_vertical_width_of_pos_axial_derivative
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [CompactSpace N]
    (A : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) (N × ℝ) ∞)
    (hsource : ∀ p : N, (p, 0) ∈ A.source)
    (hzero : ∀ p : N, (A (p, 0)).2 = 0)
    (hpos : ∀ p : N, 0 < deriv (fun t => (A (p, t)).2) 0)
    (l u : ℝ) (hl : l < 0) (hu : 0 < u) :
    ∃ R : ℝ, 0 < R ∧ R < min (-l) u ∧
      (univ ×ˢ Icc (-R) R ⊆ A.source) ∧
      (∀ q ∈ univ ×ˢ Icc (-R) R, A q ∈ univ ×ˢ Ioo l u) ∧
      (∀ q ∈ univ ×ˢ Ioo (-R) R, q.2 ≤ 0 → (A q).2 ≤ 0) ∧
      (∀ p : N, ∀ s ∈ Ioo (-R) R, ∀ t ∈ Ioo (-R) R, s < t → (A (p, s)).2 < (A (p, t)).2) := by
  let f : N × ℝ → ℝ := fun q => (A q).2
  let d : N × ℝ → ℝ := fun q => deriv (fun t => (A (q.1, t)).2) q.2
  let W := (A.source ∩ d ⁻¹' Ioi (0 : ℝ)) ∩ f ⁻¹' Ioo l u
  have hd : ContinuousOn d A.source := verticalAxialDerivative_continuousOn A
  have hf : ContinuousOn f A.source := A.contMDiffOn_toFun.continuousOn.snd
  have hW : IsOpen W :=
    (hf.mono inter_subset_left).isOpen_inter_preimage
      (hd.isOpen_inter_preimage A.open_source isOpen_Ioi) isOpen_Ioo
  have hbase : (univ : Set N) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨p, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨hsource p, hpos p⟩,
      by change (A (p, 0)).2 ∈ Ioo l u; rw [hzero p]; exact ⟨hl, hu⟩⟩
  obtain ⟨S, T, _, hT, hS, h0T, hST⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hbase
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.mp hT 0 (h0T (mem_singleton 0))
  let R := min (ρ / 2) (min (-l / 2) (u / 2))
  have hR : 0 < R := by
    dsimp only [R]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hRρ : R < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hRband : R < min (-l) u := by
    have hRl : R ≤ -l / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hRu : R ≤ u / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact lt_min (by linarith) (by linarith)
  have hstrip : univ ×ˢ Icc (-R) R ⊆ W := by
    rintro q ⟨_, hq⟩
    apply hST
    refine ⟨hS (mem_univ q.1), hρT ?_⟩
    have ha : |q.2| < ρ := (abs_le.mpr hq).trans_lt hRρ
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ha
  refine ⟨R, hR, hRband, fun q hq => (hstrip hq).1.1, fun q hq => ?_, ?_, ?_⟩
  · exact ⟨mem_univ _, (hstrip hq).2⟩
  · rintro q ⟨_, hq⟩ hq0
    have hmono : StrictMonoOn (fun t => (A (q.1, t)).2) (Ioo (-R) R) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
      · apply hf.comp (continuous_const.prodMk continuous_id).continuousOn
        intro t ht
        exact (hstrip ⟨mem_univ _, ht.1.le, ht.2.le⟩).1.1
      · intro t ht
        have ht' : t ∈ Ioo (-R) R := interior_subset ht
        exact (hstrip (show (q.1, t) ∈ univ ×ˢ Icc (-R) R from
          ⟨mem_univ _, ht'.1.le, ht'.2.le⟩)).1.2
    have hz : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
    have hh := hmono.monotoneOn hq hz hq0
    rw [hzero q.1] at hh
    exact hh
  · intro p s hs t ht hst
    have hmono : StrictMonoOn (fun r => (A (p, r)).2) (Ioo (-R) R) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
      · apply hf.comp (continuous_const.prodMk continuous_id).continuousOn
        intro r hr
        exact (hstrip ⟨mem_univ _, hr.1.le, hr.2.le⟩).1.1
      · intro r hr
        have hr' : r ∈ Ioo (-R) R := interior_subset hr
        exact (hstrip (show (p, r) ∈ univ ×ˢ Icc (-R) R from
          ⟨mem_univ _, hr'.1.le, hr'.2.le⟩)).1.2
    exact hmono hs ht hst

end DifferentialGeometry.Topology.Manifold
