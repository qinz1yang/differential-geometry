module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.BlockIsolation
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.Decomposition
public import DifferentialGeometry.Topology.CompactIntervalPartition
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.ExactMarker
public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.SupportLists
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.TorusCollar
public import DifferentialGeometry.Analysis.InnerProductSpace.AffineMarkerSpectralSection
public import DifferentialGeometry.Topology.MetricSpace.LipschitzBallSeparation

@[expose] public section

set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

open DifferentialGeometry.Analysis

theorem exists_modelBlock_derivative_bounds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (s₀ R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E), 0 < R → ‖A‖ ≤ 1 →
      ‖fderiv ℝ (Analysis.boundaryModel s₀ R A z₀) z‖ ≤ P ∧
        ‖fderiv ℝ (fderiv ℝ (Analysis.boundaryModel s₀ R A z₀)) z‖ ≤ R * P := by
  obtain ⟨P, hP1, hP, hP'⟩ := exists_boundaryBlock_derivative_bounds
  exact ⟨P, hP1, fun s₀ R A z₀ z hR hA =>
    ⟨norm_fderiv_boundaryModel_le hP s₀ hR.ne' hA z₀ z,
      norm_fderiv_fderiv_boundaryModel_le hP' s₀ hR hA z₀ z⟩⟩

theorem subsingleton_supports_meeting_reference_ball {X ι : Type*} [PseudoMetricSpace X]
    (S : ι → Set X) (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, 1 ≤ dist x y)
    {p : X} {C R L r : ℝ} (hC : C ≤ 95 / 100 * L) (hL : 0 < L) (hR0 : 0 ≤ R) (hR : R < 2 * r)
    (hr : r * (1000 * L) < 1) :
    {i | (S i ∩ ball p (C * R)).Nonempty}.Subsingleton := by
  intro i hi j hj
  refine Topology.eq_of_supports_meet_small_set S (ball p (C * R)) hsep (fun x hx y hy => ?_) hi hj
  have := dist_lt_of_mem_reference_ball hC hL hR0 hR hr hx hy
  linarith

theorem abs_height_sub_forty_lt_thousandth {u v η ζ ε : ℝ} (hu : |u - η * ζ| < ε)
    (hv : |v - ζ| < ε) (hv9 : 9 / 10 ≤ v) (hε : ε < 1 / 1000000) (heq : u = 40 * v) :
    |η - 40| < 1 / 1000 :=
  (abs_height_sub_forty_lt_of_frontier hu hv hv9 (by linarith) heq).trans
    (height_frontier_bound hε)

theorem boundary_marker_eq_one_of_near_band_point {s t r : ℝ} (ht : t ∈ Icc (32 : ℝ) 78)
    (hnear : ‖boundaryBlock s - boundaryBlock t‖ < r) (hr : r < 1 / 10000) :
    s ∈ Ioo (31 : ℝ) 79 ∧ boundaryProfile s = 1 := by
  obtain ⟨hclose, hone⟩ := abs_sub_lt_and_boundaryProfile_eq_one_of_block_near ht hnear hr
  exact ⟨⟨by linarith [(abs_lt.mp hclose).1, ht.1], by linarith [(abs_lt.mp hclose).2, ht.2]⟩,
    hone⟩

theorem boundary_block_eq_zero_of_stages {H A : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (V : Submodule ℝ H) (f g : ℕ → H)
    (t : ℕ → ℝ) (n : ℕ) (s : Set ℝ) (hs : (1 : ℝ) ∈ s)
    (hstep : ∀ j < n, f (j + 1) = f j + t j • (g j - f j))
    (hcontrib : ∀ j < n, t j ≠ 0 → V.starProjection (f j) = 0 →
      ∃ (S : Finset A) (L : A → Submodule ℝ H) (x : A → H) (w : A → ℝ),
        ∑ i ∈ S, w i = 1 ∧ (∀ i ∈ S, w i ≠ 0 → L i ≤ Vᗮ) ∧
        (∀ i ∈ S, w i ≠ 0 → V.starProjection (x i) = 0) ∧
        ∑ i ∈ S, w i • (⨆ a ∈ s, Module.End.eigenspace
          (∑ k ∈ S, w k • (L k)ᗮ.starProjection).toLinearMap a).starProjection (g j - x i) = 0)
    (h0 : V.starProjection (f 0) = 0) : ∀ j ≤ n, V.starProjection (f j) = 0 :=
  Submodule.starProjection_stages_eq_of_contributors V 0 f g t n s hs hstep hcontrib h0

theorem exists_slim_base_interval_union {α β α' β' : ℝ} (hα : α' < α) (hβ : β < β')
    {F : Set ℝ} (hF : F.Finite) :
    ∃ I : Finset (ℝ × ℝ), (∀ ab ∈ I, ab.1 < ab.2) ∧
      IsCompact (⋃ ab ∈ I, Icc ab.1 ab.2) ∧ (⋃ ab ∈ I, Icc ab.1 ab.2) ⊆ Ioo α' β' ∧
      Icc α β ⊆ interior (⋃ ab ∈ I, Icc ab.1 ab.2) ∧
      Disjoint (frontier (⋃ ab ∈ I, Icc ab.1 ab.2)) F := by
  obtain ⟨I, hI, hcov⟩ :=
    DifferentialGeometry.Topology.exists_finite_Icc_cover_avoiding isCompact_Icc isOpen_Ioo
      (fun _ hx => ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩) hF
  set K := ⋃ ab ∈ I, Icc ab.1 ab.2 with hK
  have hIooK : ∀ ab ∈ I, Ioo ab.1 ab.2 ⊆ interior K := fun ab hab =>
    interior_maximal ((Ioo_subset_Icc_self).trans (subset_biUnion_of_mem (u := fun ab : ℝ × ℝ =>
      Icc ab.1 ab.2) hab)) isOpen_Ioo
  refine ⟨I, fun ab hab => (hI ab hab).1, I.isCompact_biUnion fun _ _ => isCompact_Icc,
    iUnion₂_subset fun ab hab => (hI ab hab).2.1, fun x hx => ?_, ?_⟩
  · obtain ⟨ab, hab, hxab⟩ := mem_iUnion₂.mp (hcov hx)
    exact hIooK ab hab hxab
  · rw [Set.disjoint_left]
    intro x hx hxF
    have hclosed : IsClosed K := isClosed_biUnion_finset fun _ _ => isClosed_Icc
    have hxK : x ∈ K := hclosed.closure_subset hx.1
    obtain ⟨ab, hab, hxab⟩ := mem_iUnion₂.mp hxK
    rcases eq_or_lt_of_le hxab.1 with h1 | h1
    · exact (hI ab hab).2.2.1 (h1 ▸ hxF)
    rcases eq_or_lt_of_le hxab.2 with h2 | h2
    · exact (hI ab hab).2.2.2 (h2 ▸ hxF)
    exact hx.2 (hIooK ab hab ⟨h1, h2⟩)

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
