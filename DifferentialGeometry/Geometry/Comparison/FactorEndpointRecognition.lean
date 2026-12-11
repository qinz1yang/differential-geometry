module

public import DifferentialGeometry.Geometry.Comparison.FactorGeometry
public import DifferentialGeometry.Geometry.Comparison.OneDimensionalSegments
public import DifferentialGeometry.Topology.MetricSpace.EndpointCoordinate
public import DifferentialGeometry.Topology.MetricSpace.EndpointModel
public import DifferentialGeometry.Topology.MetricSpace.HalfIntervalEndpoint
public import DifferentialGeometry.Topology.MetricSpace.SegmentCurves

public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]

theorem exists_interval_or_ray_isometry_of_endpoint_of_dimH_le_one
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hdim : dimH (univ : Set X) ≤ 1) {p : X}
    (hend : ∀ x y : X, dist x p + dist p y = dist x y → x = p ∨ y = p) :
    (∃ L : ℝ, 0 < L ∧ ∃ e : X ≃ᵢ Icc (0 : ℝ) L, ∀ x, (e x : ℝ) = dist p x) ∨
    (∃ e : X ≃ᵢ Ici (0 : ℝ), ∀ x, (e x : ℝ) = dist p x) := by
  have hcurves := arbitrarily_short_curves_of_metric_segments hsegments
  have hopen := isOpen_segment_image_of_dimH_le_one hcurves hcomp
    (fun z => ⟨1, zero_lt_one, isClosed_closedBall.isComplete⟩) hdim
  have hiso := isometry_dist_from_endpoint_of_isOpen_segments hsegments hopen hend
  apply exists_interval_or_ray_isometry_of_isometry_dist _ hiso
  intro x
  obtain ⟨c, hc, hc0, hc1, _⟩ := hcurves p x 1 zero_lt_one
  exact ⟨c, hc, hc0, hc1⟩

theorem exists_interval_or_ray_isometry_of_half_interval_chart_of_dimH_le_one
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hdim : dimH (univ : Set X) ≤ 1) {p : X} {r : ℝ} (hr : 0 < r)
    (e : Ico (0 : ℝ) r ≃ᵢ ball p r) (he0 : (e ⟨0, le_rfl, hr⟩ : X) = p) :
    (∃ L : ℝ, 0 < L ∧ ∃ f : X ≃ᵢ Icc (0 : ℝ) L, ∀ x, (f x : ℝ) = dist p x) ∨
    (∃ f : X ≃ᵢ Ici (0 : ℝ), ∀ x, (f x : ℝ) = dist p x) :=
  exists_interval_or_ray_isometry_of_endpoint_of_dimH_le_one hsegments hcomp hdim
    (metric_endpoint_of_pointed_half_interval_chart hsegments hr e he0)

end DifferentialGeometry.Geometry.Comparison

namespace IsometryEquiv

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]

theorem exists_interval_or_ray_product_of_factor_endpoint [CompleteSpace X] [Nontrivial Y]
    (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E)
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : DifferentialGeometry.Geometry.Comparison.fourPointComparison 0 (univ : Set X)) (hdim : dimH (univ : Set Y) ≤ 1)
    {w : Y} (hend : ∀ x y : Y, dist x w + dist w y = dist x y → x = w ∨ y = w) :
    (∃ L : ℝ, 0 < L ∧ ∃ F : X ≃ᵢ WithLp 2 (E × Icc (0 : ℝ) L),
      ∀ x, (F x).fst = (e x).fst ∧ ((F x).snd : ℝ) = dist w (e x).snd) ∨
    (∃ F : X ≃ᵢ WithLp 2 (E × Ici (0 : ℝ)),
      ∀ x, (F x).fst = (e x).fst ∧ ((F x).snd : ℝ) = dist w (e x).snd) := by
  let := e.completeSpace_l2_product_factor u
  rcases DifferentialGeometry.Geometry.Comparison.exists_interval_or_ray_isometry_of_endpoint_of_dimH_le_one
      (e.exists_segment_l2_product_factor u hsegments)
      (DifferentialGeometry.Geometry.Comparison.fourPointComparison_l2_product_factor hcomp e u) hdim hend with
    ⟨L, hL, φ, hφ⟩ | ⟨φ, hφ⟩
  · let F : X ≃ᵢ WithLp 2 (E × Icc (0 : ℝ) L) :=
      e.trans (withLpProdCongr 2 (IsometryEquiv.refl E) φ)
    refine Or.inl ⟨L, hL, F, ?_⟩
    intro x
    exact ⟨rfl, hφ (e x).snd⟩
  · let F : X ≃ᵢ WithLp 2 (E × Ici (0 : ℝ)) :=
      e.trans (withLpProdCongr 2 (IsometryEquiv.refl E) φ)
    refine Or.inr ⟨F, ?_⟩
    intro x
    exact ⟨rfl, hφ (e x).snd⟩

theorem exists_interval_or_ray_product_of_factor_half_interval_chart [CompleteSpace X] [Nontrivial Y]
    (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E)
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : DifferentialGeometry.Geometry.Comparison.fourPointComparison 0 (univ : Set X)) (hdim : dimH (univ : Set Y) ≤ 1)
    {w : Y} {r : ℝ} (hr : 0 < r) (h : Ico (0 : ℝ) r ≃ᵢ ball w r)
    (hh : (h ⟨0, le_rfl, hr⟩ : Y) = w) :
    (∃ L : ℝ, 0 < L ∧ ∃ F : X ≃ᵢ WithLp 2 (E × Icc (0 : ℝ) L),
      ∀ x, (F x).fst = (e x).fst ∧ ((F x).snd : ℝ) = dist w (e x).snd) ∨
    (∃ F : X ≃ᵢ WithLp 2 (E × Ici (0 : ℝ)),
      ∀ x, (F x).fst = (e x).fst ∧ ((F x).snd : ℝ) = dist w (e x).snd) :=
  e.exists_interval_or_ray_product_of_factor_endpoint u hsegments hcomp hdim
    (metric_endpoint_of_pointed_half_interval_chart (e.exists_segment_l2_product_factor u hsegments) hr h hh)

end IsometryEquiv
