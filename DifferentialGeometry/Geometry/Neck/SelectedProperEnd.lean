module

public import DifferentialGeometry.Geometry.Neck.ProperSlabEnd
public import DifferentialGeometry.Topology.Manifold.SurvivingSlabSelection

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem exists_proper_neck_end_of_infinite_updates
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {eps : ℝ} (heps : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (label : ℕ → ι) (i : ι) (hinfinite : {n | label n = i}.Infinite)
    (sphere : ℕ → ι → Sphere 2 → M)
    (hunchanged : ∀ n, label n ≠ i → sphere (n + 1) i = sphere n i)
    (P : ℕ → PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (μ : ℕ → Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2)
    (hlower : ∀ n z, P n (z, 0) = sphere n (label n) z)
    (hupper : ∀ n z, P n (z, 1) = sphere (n + 1) (label n) (μ n z))
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W n = range (sphere n (label n)))
    (hsphere : ∀ n, range (sphere n (label n)) ⊆ frontier (W n))
    (hfilled : ∀ n, range (sphere n (label n)) ⊆ interior (W (n + 1)))
    (point : ℕ → M) (neck : ∀ n, SpatialNeck g eps (point n))
    (hcontrolled : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      (neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hband : ∀ n, (neck n).map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆
      P n '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, label (s n) = i) ∧
      (∀ m, label m = i ↔ ∃ n, s n = m) ∧
      ∃ Θ : Cylinder → M,
        ContMDiffOn CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
        (let U : TopologicalSpace.Opens Cylinder :=
          ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
         IsSmoothEmbedding CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : U => Θ z)) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ W 0 = range (sphere 0 i) ∩ W 0 ∧
        (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ (z, t) = P (s 0) (z, t)) ∧
        (∀ z, Θ (z, 0) = sphere 0 i z) ∧
        ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
          T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val)) := by
  obtain ⟨s, hmono, hlabel, hcover, hbase, hs, hseam, hadj, hsep, hinitial⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_slab_sequence_of_infinite_updates
      label i hinfinite sphere hunchanged P hsource μ hlower hupper W hW
        hcontained hinter hsphere hfilled
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  obtain ⟨Θ, hsm, hi, hp, he, hr, hb, _, hscalar⟩ :=
    exists_proper_neck_product_of_fresh_slabs_eq_on_first_slab g heps
      (fun n => point (s n)) (fun n => neck (s n))
      hcompact (fun n => P (s n)) (fun n => (μ (s n)).symm) hs hseam hadj hsep
      (fun n => hcontrolled (s n)) (fun n => hband (s n))
  refine ⟨s, hmono, hlabel, hcover, Θ, hsm, hi, hp, he, hr, ?_, hb, ?_, hscalar⟩
  · rw [hr]
    exact hinitial
  intro z
  exact (hb z 0 ⟨le_rfl, zero_le_one⟩).trans (hbase z)

theorem exists_proper_neck_end_of_finite_updates
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {eps : ℝ} (heps : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (label : ℕ → ι) (hlabels : (range label).Finite)
    (sphere : ℕ → ι → Sphere 2 → M)
    (hunchanged : ∀ n i, label n ≠ i → sphere (n + 1) i = sphere n i)
    (P : ℕ → PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (μ : ℕ → Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2)
    (hlower : ∀ n z, P n (z, 0) = sphere n (label n) z)
    (hupper : ∀ n z, P n (z, 1) = sphere (n + 1) (label n) (μ n z))
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W n = range (sphere n (label n)))
    (hsphere : ∀ n, range (sphere n (label n)) ⊆ frontier (W n))
    (hfilled : ∀ n, range (sphere n (label n)) ⊆ interior (W (n + 1)))
    (point : ℕ → M) (neck : ∀ n, SpatialNeck g eps (point n))
    (hcontrolled : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      (neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hband : ∀ n, (neck n).map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆
      P n '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ i : ι, ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, label (s n) = i) ∧
      ∃ Θ : Cylinder → M,
        ContMDiffOn CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
        (let U : TopologicalSpace.Opens Cylinder :=
          ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
         IsSmoothEmbedding CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : U => Θ z)) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ W 0 = range (sphere 0 i) ∩ W 0 ∧
        (∀ z, Θ (z, 0) = sphere 0 i z) ∧
        ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
          T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val)) := by
  obtain ⟨i, s, hmono, hlabel, _⟩ := hlabels.exists_strictMono_enumeration_fiber
  have hinfinite : {n | label n = i}.Infinite :=
    (Set.infinite_range_of_injective hmono.injective).mono (by
      rintro n ⟨m, rfl⟩
      exact hlabel m)
  obtain ⟨t, ht, hlabelt, _, Θ, hsm, hi, hp, he, hr, hinitial, _, hb, hscalar⟩ :=
    exists_proper_neck_end_of_infinite_updates g heps hcompact label i hinfinite sphere
      (fun n => hunchanged n i) P hsource μ hlower hupper W hW hcontained hinter hsphere hfilled
      point neck hcontrolled hband
  exact ⟨i, t, ht, hlabelt, Θ, hsm, hi, hp, he, hr, hinitial, hb, hscalar⟩

end DifferentialGeometry.Geometry.Neck
