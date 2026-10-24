import DifferentialGeometry.External.Schoenflies.Realization
import DifferentialGeometry.Topology.Embedding.PeriodicCurve
import DifferentialGeometry.Analysis.Calculus.CurveSubdivision
import DifferentialGeometry.Analysis.Calculus.Periodic.ChordSeparation

open Set Metric

namespace DifferentialGeometry.Topology.Planar

private theorem exists_uniform_positive_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} (hv : ContinuousOn v (Icc 0 2))
    (hne : ∀ x ∈ Icc (0 : ℝ) 2, v x ≠ 0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ L : E →L[ℝ] ℝ, ‖L‖ = 1 ∧
        ∀ y ∈ Icc x (x + δ), 0 < L (v y) := by
  obtain ⟨c, hc, d, hd, hproj⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_positive_functionals hv hne
  refine ⟨min (d / 2) 1, lt_min (half_pos hd) zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx
  obtain ⟨L, hL, hpos⟩ := hproj x ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨L, hL, ?_⟩
  intro y hy
  apply hc.trans (hpos y ?_ ?_)
  · exact ⟨hx.1.trans hy.1, by linarith [hy.2, hx.2, min_le_right (d / 2) (1 : ℝ)]⟩
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1)]
    linarith [hy.2, min_le_left (d / 2) (1 : ℝ)]

private theorem periodic_mesh_succ
    {E : Type*} {γ : ℝ → E} (hperiod : Function.Periodic γ 1)
    (m : ℕ) (i : ZMod (m + 3)) :
    γ ((↑(i + 1).val : ℝ) / (m + 3)) =
      γ ((i.val : ℝ) / (m + 3) + 1 / (m + 3)) := by
  have hN : 0 < (m : ℝ) + 3 := by positivity
  have hval := ZMod.val_lt i
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  by_cases hi : i.val + 1 < m + 3
  · rw [Nat.mod_eq_of_lt hi, Nat.cast_add, Nat.cast_one, add_div]
  · have hi' : i.val + 1 = m + 3 := by omega
    rw [hi', Nat.mod_self, Nat.cast_zero, zero_div]
    have hi'' : (i.val : ℝ) + 1 = (m : ℝ) + 3 := by exact_mod_cast hi'
    rw [← add_div, hi'', div_self hN.ne']
    symm
    simpa using hperiod 0

private theorem mesh_vertex_injective
    {E : Type*} {γ : ℝ → E} (hinj : InjOn γ (Ico (0 : ℝ) 1)) (m : ℕ) :
    Function.Injective (fun i : ZMod (m + 3) => γ ((i.val : ℝ) / (m + 3))) := by
  have hN : 0 < (m : ℝ) + 3 := by positivity
  have hmem (i : ZMod (m + 3)) : (i.val : ℝ) / (m + 3) ∈ Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_lt_one hN).mpr ?_⟩
    exact_mod_cast ZMod.val_lt i
  intro i j hij
  apply ZMod.val_injective (m + 3)
  have heq := hinj (hmem i) (hmem j) hij
  have heq' := (div_left_inj' hN.ne').mp heq
  exact_mod_cast heq'

theorem exists_inscribed_prePolygon
    {γ v : ℝ → Schoenflies.Plane} (hv : Continuous v)
    (hd : ∀ x, HasDerivAt γ (v x) x) (hne : ∀ x, v x ≠ 0)
    (hperiod : Function.Periodic γ 1) (hinj : InjOn γ (Ico (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ P : Schoenflies.PrePolygon m,
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = γ ((i.val : ℝ) / (m + 3))) ∧
      ∀ i : ZMod (m + 3), ∃ L : Schoenflies.Plane →L[ℝ] ℝ,
        ‖L‖ = 1 ∧ ∀ x ∈ Icc ((i.val : ℝ) / (m + 3))
          ((i.val : ℝ) / (m + 3) + 2 / (m + 3)), 0 < L (v x) := by
  obtain ⟨η, hη, hη1, hchords⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_chord_separation hv hd hne hperiod hinj
  obtain ⟨δ, hδ, hδ1, hprojection⟩ :=
    exists_uniform_positive_projection hv.continuousOn (fun x _ => hne x)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt
    (lt_min hη (lt_min (by positivity : 0 < δ / 3) hε))
  have hN : 0 < (m : ℝ) + 3 := by positivity
  have hmesh : 1 / (m + 3 : ℝ) < min η (min (δ / 3) ε) :=
    (one_div_le_one_div_of_le (by positivity) (by linarith :
      (m : ℝ) + 1 ≤ m + 3)).trans_lt hm
  have hmesha : 1 / (m + 3 : ℝ) < η := hmesh.trans_le (min_le_left _ _)
  have hmeshb : 1 / (m + 3 : ℝ) < δ / 3 :=
    hmesh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hmeshc : 1 / (m + 3 : ℝ) < ε :=
    hmesh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let p : ZMod (m + 3) → Schoenflies.Plane := fun i => γ ((i.val : ℝ) / (m + 3))
  have hmem (i : ZMod (m + 3)) : (i.val : ℝ) / (m + 3) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr ?_⟩
    exact_mod_cast (ZMod.val_lt i).le
  have hend (i : ZMod (m + 3)) :
      (i.val : ℝ) / (m + 3) + 1 / (m + 3) ≤ 1 := by
    rw [← add_div, div_le_one hN]
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt i)
  have hsucc (i : ZMod (m + 3)) :
      p (i + 1) = γ ((i.val : ℝ) / (m + 3) + 1 / (m + 3)) :=
    periodic_mesh_succ hperiod m i
  have hordered (i j : ZMod (m + 3)) (hij : i.val < j.val) :
      segment ℝ (p i) (p (i + 1)) ∩ segment ℝ (p j) (p (j + 1)) ⊆
        {p i, p (i + 1)} ∩ {p j, p (j + 1)} := by
    rw [hsucc i, hsucc j]
    apply hchords (1 / (m + 3)) ⟨by positivity, hmesha⟩
      _ (hmem i) _ (hmem j) _ (hend j)
    rw [← add_div, div_le_div_iff_of_pos_right hN]
    exact_mod_cast Nat.succ_le_of_lt hij
  have hedges (i j : ZMod (m + 3)) (hij : i ≠ j) :
      segment ℝ (p i) (p (i + 1)) ∩ segment ℝ (p j) (p (j + 1)) ⊆
        {p i, p (i + 1)} := by
    have hval : i.val ≠ j.val := fun h => hij (ZMod.val_injective (m + 3) h)
    rcases lt_or_gt_of_ne hval with hi | hj
    · exact (hordered i j hi).trans inter_subset_left
    · intro z hz
      exact (hordered j i hj ⟨hz.2, hz.1⟩).2
  refine ⟨m, ⟨p, mesh_vertex_injective hinj m, hedges⟩, hmeshc, fun _ => rfl, ?_⟩
  intro i
  obtain ⟨L, hL, hpos⟩ := hprojection _ (hmem i)
  refine ⟨L, hL, fun x hx => hpos x ⟨hx.1, ?_⟩⟩
  have htwo : 2 / (m + 3 : ℝ) < δ := by
    rw [show 2 / (m + 3 : ℝ) = 2 * (1 / (m + 3)) by ring]
    linarith
  linarith [hx.2]

end DifferentialGeometry.Topology.Planar
