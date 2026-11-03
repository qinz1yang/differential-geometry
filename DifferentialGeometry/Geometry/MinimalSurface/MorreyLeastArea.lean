module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.BoundaryRegularity

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry.Topology Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def morreyLeastArea (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Set M) (γ : freeLoop M) : ℝ :=
  sInf ((fun v : C(closedDisk, M) => riemannianDiskArea g v) ''
    {v | DiskWeakJordanTrace γ v ∧ Set.range v ⊆ W ∧ ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w})

omit [FiniteDimensional ℝ E] in
theorem morreyLeastArea_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Set M)
    (γ : freeLoop M) : 0 ≤ morreyLeastArea g W γ := by
  apply Real.sInf_nonneg
  rintro _ ⟨v, _, rfl⟩
  exact riemannianDiskArea_nonneg g v

omit [FiniteDimensional ℝ E] in
theorem morreyLeastArea_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {W : Set M} {γ : freeLoop M}
    {v : C(closedDisk, M)} (hv : DiskWeakJordanTrace γ v) (hW : Set.range v ⊆ W)
    (hL : ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) :
    morreyLeastArea g W γ ≤ riemannianDiskArea g v := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact riemannianDiskArea_nonneg g w
  · exact ⟨v, ⟨hv, hW, hL⟩, rfl⟩

theorem IsMorreyDisk.area_eq_morreyLeastArea_of_lipschitz
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {W : Set M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) (hW : Set.range u ⊆ W)
    (hlip : ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    riemannianDiskArea g u = morreyLeastArea g W γ := by
  apply le_antisymm
  · refine le_csInf ⟨riemannianDiskArea g u, u, ⟨hu.trace, hW, hlip⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, _, hL⟩, rfl⟩
    exact hu.minimizesLipschitz v hv hL
  · exact morreyLeastArea_le g hu.trace hW hlip

theorem IsMorreyDisk.area_eq_morreyLeastArea [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {W : Set M} (hd : Module.finrank ℝ E = 3)
    {γ : freeLoop M} (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) (hW : Set.range u ⊆ W) :
    riemannianDiskArea g u = morreyLeastArea g W γ := by
  obtain ⟨U, hU⟩ := hu.exists_smooth_extension g hd hγ
  exact hu.area_eq_morreyLeastArea_of_lipschitz hW (hU.lipschitz g)

theorem exists_attained_morreyLeastArea_of_morrey [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {W : Set M} (hd : Module.finrank ℝ E = 3)
    {γ : freeLoop M} (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) (hW : Set.range u ⊆ W) :
    ∃ v : C(closedDisk, M), DiskWeakJordanTrace γ v ∧ Set.range v ⊆ W ∧
      (∃ L : ℝ≥0, ∀ z w : closedDisk,
        riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      riemannianDiskArea g v = morreyLeastArea g W γ := by
  obtain ⟨U, hU⟩ := hu.exists_smooth_extension g hd hγ
  exact ⟨u, hu.trace, hW, hU.lipschitz g, hu.area_eq_morreyLeastArea hd hγ hW⟩

end DifferentialGeometry.Geometry
