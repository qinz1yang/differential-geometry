import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.BlockIsolation
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.ModelBlock
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.ExactMarker
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.TorusCollar
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.SupportLists
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.AffineHeight
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.RetainedFaces
import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.Decomposition

set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

open DifferentialGeometry.Analysis

theorem exists_modelBlock_derivative_bounds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (s₀ R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E), 0 < R → ‖A‖ ≤ 1 →
      ‖fderiv ℝ (modelBlock s₀ R A z₀) z‖ ≤ P ∧
        ‖fderiv ℝ (fderiv ℝ (modelBlock s₀ R A z₀)) z‖ ≤ R * P := by
  obtain ⟨P, hP1, hP, hP'⟩ := exists_boundaryBlock_deriv_bounds
  exact ⟨P, hP1, fun s₀ R A z₀ z hR hA =>
    ⟨norm_fderiv_modelBlock_le s₀ hR.ne' hA hP z₀ z,
      norm_fderiv_fderiv_modelBlock_le s₀ hR hA hP' z₀ z⟩⟩

theorem subsingleton_supports_meeting_reference_ball {X ι : Type*} [PseudoMetricSpace X]
    (S : ι → Set X) (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, 1 ≤ dist x y)
    {p : X} {C R L r : ℝ} (hC : C ≤ 95 / 100 * L) (hL : 0 < L) (hR0 : 0 ≤ R) (hR : R < 2 * r)
    (hr : r * (1000 * L) < 1) :
    {i | (S i ∩ ball p (C * R)).Nonempty}.Subsingleton := by
  intro i hi j hj
  refine eq_of_supports_meet_small_set S (ball p (C * R)) hsep (fun x hx y hy => ?_) hi hj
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
  starProjection_stages_eq_of_contributors V 0 f g t n s hs hstep hcontrib h0

theorem exists_slim_base_interval_union {α β α' β' : ℝ} (hα : α' < α) (hβ : β < β')
    {F : Set ℝ} (hF : F.Finite) :
    ∃ I : Finset (ℝ × ℝ), (∀ ab ∈ I, ab.1 < ab.2) ∧
      IsCompact (⋃ ab ∈ I, Icc ab.1 ab.2) ∧ (⋃ ab ∈ I, Icc ab.1 ab.2) ⊆ Ioo α' β' ∧
      Icc α β ⊆ interior (⋃ ab ∈ I, Icc ab.1 ab.2) ∧
      Disjoint (frontier (⋃ ab ∈ I, Icc ab.1 ab.2)) F :=
  exists_compact_interval_union_avoiding isCompact_Icc isOpen_Ioo
    (fun _ hx => ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩) hF

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
