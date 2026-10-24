import DifferentialGeometry.Topology.MetricSpace.ClosedSegmentNeighborhood
import DifferentialGeometry.Topology.MetricSpace.SegmentExteriorDistance

set_option autoImplicit false

open Set Metric

namespace Metric

variable {X : Type*} [MetricSpace X]

theorem dist_to_isometric_ray_of_not_mem_range
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hopen : ∀ (a b : ℝ) (σ : Icc a b → X), Isometry σ →
      IsOpen (σ '' {t | a < (t : ℝ) ∧ (t : ℝ) < b}))
    {γ : Ici (0 : ℝ) → X} (hγ : Isometry γ) {x : X} (hx : x ∉ range γ)
    (t : Ici (0 : ℝ)) :
    dist x (γ t) = dist x (γ ⟨0, by simp⟩) + (t : ℝ) := by
  let d : ℝ := dist x (γ ⟨0, by simp⟩)
  let D : ℝ := d + 2 * (t : ℝ) + 1
  have ht : 0 ≤ (t : ℝ) := t.property
  have hd : 0 ≤ d := dist_nonneg
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have htD : (t : ℝ) ≤ D := by dsimp [D]; linarith
  let σ : Icc (0 : ℝ) D → X := fun u => γ ⟨u, u.property.1⟩
  have hσ : Isometry σ := by
    apply Isometry.of_dist_eq
    intro u v
    change dist (γ ⟨u, u.property.1⟩) (γ ⟨v, v.property.1⟩) = dist u v
    rw [hγ.dist_eq]
    exact Subtype.dist_eq u v
  have ho : IsOpen (σ '' {u | 0 < (u : ℝ) ∧ (u : ℝ) < D}) :=
    hopen 0 D σ hσ
  have hxσ : x ∉ range σ := by
    rintro ⟨u, hu⟩
    exact hx ⟨⟨u, u.property.1⟩, hu⟩
  let u : Icc (0 : ℝ) D := ⟨t, ht, htD⟩
  have hdist := dist_to_segment_of_not_mem_range hsegments hD hσ ho hxσ u
  have hmin : d + (t : ℝ) ≤
      dist x (γ ⟨D, hD⟩) + (D - (t : ℝ)) := by
    have hDt : D - (t : ℝ) = d + (t : ℝ) + 1 := by dsimp [D]; ring
    rw [hDt]
    linarith [dist_nonneg (x := x) (y := γ ⟨D, hD⟩)]
  have hdist' : dist x (γ t) =
      min (d + (t : ℝ)) (dist x (γ ⟨D, hD⟩) + (D - (t : ℝ))) := by
    simpa only [σ, u, d, Subtype.coe_mk] using hdist
  rw [hdist', min_eq_left hmin]

end Metric
