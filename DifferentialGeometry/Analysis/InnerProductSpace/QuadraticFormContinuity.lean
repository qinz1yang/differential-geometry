module

public import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

open DifferentialGeometry.Tensor0SBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def metricFiberDataOfBilinear
    (q : V →L[ℝ] V →L[ℝ] ℝ)
    (hq_symm : ∀ v w, q v w = q w v)
    (hq_pos : ∀ v, v ≠ 0 → 0 < q v v) :
    MetricFiberData V := by
  classical
  refine MetricFiberData.ofFlat
    { toFun := fun v => (q v).toLinearMap
      map_add' := ?_
      map_smul' := ?_ }
    ?_ hq_symm ?_
  · intro v w
    ext z
    exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_add q v w)
  · intro c v
    ext z
    exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_smul q c v)
  · intro v w h
    have hsub : q (v - w) = 0 := by
      ext z
      rw [map_sub, sub_apply]
      exact sub_eq_zero.mpr (congrArg (fun L : Module.Dual ℝ V => L z) h)
    have hzero : q (v - w) (v - w) = 0 := by
      simpa using congrArg (fun L : V →L[ℝ] ℝ => L (v - w)) hsub
    by_contra hne
    exact (ne_of_gt (hq_pos (v - w) (sub_ne_zero.mpr hne))) hzero
  · intro v
    by_cases hv : v = 0
    · subst v
      simp
    · exact (hq_pos v hv).le

private theorem metricFiberDataOfBilinear_inner
    (q : V →L[ℝ] V →L[ℝ] ℝ)
    (hq_symm : ∀ v w, q v w = q w v)
    (hq_pos : ∀ v, v ≠ 0 → 0 < q v v)
    (v w : V) :
    (metricFiberDataOfBilinear q hq_symm hq_pos).inner v w = q v w := rfl

theorem exists_Icc_quadraticForm_sub_le_of_continuousOn
    (q : V →L[ℝ] V →L[ℝ] ℝ)
    (hq_symm : ∀ v w, q v w = q w v)
    (hq_pos : ∀ v, v ≠ 0 → 0 < q v v)
    (g : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {a b δ : ℝ}
    (hab : a < b) (hδ : 0 < δ)
    (hcont : ContinuousOn
      (fun p : ℝ × {v : V // q v v = 1} => g p.1 p.2.1 p.2.1)
      (Set.Ico a b ×ˢ Set.univ))
    (hga : g a = q) :
    ∃ T : ℝ, 0 < T ∧ a + T < b ∧
      ∀ t ∈ Set.Icc a (a + T), ∀ v, q v v = 1 →
        |g t v v - q v v| ≤ δ := by
  classical
  let Dq := metricFiberDataOfBilinear q hq_symm hq_pos
  let Ssub : Set V := {v : V | q v v = 1}
  let S := {v : V // q v v = 1}
  have hqcont : Continuous (fun v : V => q v v) := by continuity
  have hclosed : IsClosed Ssub := isClosed_eq hqcont continuous_const
  have hsub : Ssub ⊆ {v : V | Dq.inner v v ≤ 1} := by
    intro v hv
    change (metricFiberDataOfBilinear q hq_symm hq_pos).inner v v ≤ 1
    rw [metricFiberDataOfBilinear_inner]
    exact le_of_eq hv
  have hcompact : IsCompact Ssub :=
    (Dq.isCompact_inner_self_le 1).of_isClosed_subset hclosed hsub
  have hcompactS : IsCompact (Set.univ : Set S) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hcompact)
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let F : ℝ × S → ℝ := fun p => g p.1 p.2.1 p.2.1
  have hcontK : ContinuousOn F (Set.Icc a c ×ˢ (Set.univ : Set S)) := by
    apply hcont.mono
    intro p hp
    exact ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hcb⟩, hp.2⟩
  have hcompactK : IsCompact (Set.Icc a c ×ˢ (Set.univ : Set S)) :=
    isCompact_Icc.prod hcompactS
  have hUnif : UniformContinuousOn F (Set.Icc a c ×ˢ (Set.univ : Set S)) :=
    hcompactK.uniformContinuousOn_of_continuous hcontK
  obtain ⟨η, hη, hηprop⟩ :=
    (Metric.uniformContinuousOn_iff.mp hUnif) δ hδ
  let T := min (η / 2) ((c - a) / 2)
  have hTpos : 0 < T := by
    dsimp [T]
    exact lt_min (half_pos hη) (half_pos (sub_pos.mpr hac))
  have hTη : T ≤ η / 2 := min_le_left _ _
  have hTc : T ≤ (c - a) / 2 := min_le_right _ _
  refine ⟨T, hTpos, ?_, ?_⟩
  · nlinarith [hcb, hTc]
  · intro t ht v hv
    let p : ℝ × S := (t, ⟨v, hv⟩)
    let p0 : ℝ × S := (a, ⟨v, hv⟩)
    have hp : p ∈ Set.Icc a c ×ˢ (Set.univ : Set S) := by
      exact ⟨⟨ht.1, by nlinarith [ht.2, hTc]⟩, trivial⟩
    have hp0 : p0 ∈ Set.Icc a c ×ˢ (Set.univ : Set S) := by
      exact ⟨⟨le_rfl, le_of_lt hac⟩, trivial⟩
    have hdist : dist p p0 < η := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        nlinarith [ht.2, hTη]
      · simpa [p, p0] using hη
    have hclose := hηprop p hp p0 hp0 hdist
    rw [Real.dist_eq] at hclose
    dsimp [F, p, p0] at hclose
    rw [hga] at hclose
    simpa using le_of_lt hclose

end DifferentialGeometry.Analysis.InnerProductSpace
