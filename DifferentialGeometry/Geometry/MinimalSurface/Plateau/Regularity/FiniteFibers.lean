module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Choose
public import DifferentialGeometry.Analysis.Complex.BranchedCoordinateFibers
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BranchedCoordinate
public import DifferentialGeometry.Topology.Maps.FiniteFiber

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

private theorem morrey_interior_locally_finite_fibers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (a : closedDisk) (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1) :
    ∃ s : Set closedDisk, IsOpen s ∧ a ∈ s ∧
      ∀ y : M, (s ∩ u ⁻¹' {y}).Finite := by
  obtain ⟨m, B, _, _, _, hrest⟩ :=
    DiskRegularity.morrey_leading_projection_branched_coordinate hu hγ ha
  dsimp only at hrest
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ρ, hρ, _, e,
    hesource, he, _, _, _, _, _, _, hepower⟩ := hrest
  let p := diskExtension u a
  let π : M → ℂ := fun y =>
    chartLeadingPlaneProjection g p p (B a) (extChartAt 𝓘(ℝ, E) p y)
  have hpower : ∀ z ∈ e.source,
      π (diskExtension u z) = π (diskExtension u a) +
        (e z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
    intro z hz
    rw [he]
    exact hepower z hz
  let s : Set closedDisk := Subtype.val ⁻¹' e.source
  refine ⟨s, e.open_source.preimage continuous_subtype_val, ?_, ?_⟩
  · change (a : ℂ) ∈ e.source
    rw [hesource]
    exact Metric.mem_ball_self hρ
  · intro y
    have hf := Analysis.finite_fiber_of_normalized_power_coordinate hpower y
    refine Set.Finite.of_injOn (f := (Subtype.val : closedDisk → ℂ)) ?_
      (Subtype.val_injective.injOn) hf
    intro z hz
    have hzy : u z = y := hz.2
    exact ⟨hz.1, by simpa only [diskExtension_coe] using hzy⟩

theorem DiskRegularity.morrey_finite_fibers_of_boundary_fibers_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hboundary : ∀ a : closedDisk, ‖(a : ℂ)‖ = 1 →
      ∀ z : closedDisk, u z = u a → z = a) :
    ∀ y : M, (u ⁻¹' {y}).Finite := by
  let B : Set closedDisk := Subtype.val ⁻¹' Metric.sphere (0 : ℂ) 1
  have hB : IsClosed B := Metric.isClosed_sphere.preimage continuous_subtype_val
  have hboundary' : ∀ y : M, (u ⁻¹' {y} ∩ B).Nonempty →
      (u ⁻¹' {y}).Subsingleton := by
    rintro y ⟨a, ha, haB⟩ z hz w hw
    have ha' : u a = y := by simpa using ha
    have hz' : u z = y := by simpa using hz
    have hw' : u w = y := by simpa using hw
    have haNorm : ‖(a : ℂ)‖ = 1 := by
      simpa [B, Metric.mem_sphere, dist_zero_right] using haB
    exact (hboundary a haNorm z (hz'.trans ha'.symm)).trans
      (hboundary a haNorm w (hw'.trans ha'.symm)).symm
  have hlocal : ∀ x ∈ (Bᶜ : Set closedDisk), ∃ U ∈ 𝓝 x,
      ∀ y : M, (U ∩ u ⁻¹' {y}).Finite := by
    intro x hx
    have hxne : ‖(x : ℂ)‖ ≠ 1 := by
      intro hnorm
      apply hx
      change (x : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      simpa [Metric.mem_sphere, dist_zero_right] using hnorm
    have hxlt : ‖(x : ℂ)‖ < 1 := by
      have hle : ‖(x : ℂ)‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
      exact lt_of_le_of_ne hle hxne
    obtain ⟨U, hUopen, hxU, hUfin⟩ :=
      morrey_interior_locally_finite_fibers hu hγ x (by
        simpa only [Metric.mem_ball, dist_zero_right] using hxlt)
    exact ⟨U, hUopen.mem_nhds hxU, hUfin⟩
  exact DifferentialGeometry.Topology.finite_fiber_of_compact_of_locally_finite_fiber_off
    (B := B) (f := (u : closedDisk → M)) u.continuous hB hboundary' hlocal
