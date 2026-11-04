module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E F G R H K L S A B X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace S]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {P : ModelWithCorners ℝ G L} {Q : ModelWithCorners ℝ R S}
  [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace B] [ChartedSpace K B]
  [TopologicalSpace X] [ChartedSpace L X]
  [TopologicalSpace Y] [ChartedSpace S Y]
  {n : ℕ∞ω}

theorem isLocalDiffeomorph_of_comp_cover (u : A → X) (v : B → X)
    (hcover : range u ∪ range v = univ)
    (hu : IsLocalDiffeomorph I P n u) (hv : IsLocalDiffeomorph J P n v)
    (f : X → Y)
    (hfu : IsLocalDiffeomorph I Q n (f ∘ u))
    (hfv : IsLocalDiffeomorph J Q n (f ∘ v)) :
    IsLocalDiffeomorph P Q n f := by
  intro x
  have hx : x ∈ range u ∪ range v := hcover.symm ▸ mem_univ x
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact isLocalDiffeomorphAt_of_comp (hfu z) (hu z)
  · exact isLocalDiffeomorphAt_of_comp (hfv z) (hv z)

namespace Topology.Manifold

variable {ι : Type*} {Eι : ι → Type*} [NGι : ∀ i, NormedAddCommGroup (Eι i)]
  [NSι : ∀ i, NormedSpace ℝ (Eι i)] {Hι : ι → Type*} [THι : ∀ i, TopologicalSpace (Hι i)]
  (Iι : ∀ i, ModelWithCorners ℝ (Eι i) (Hι i))
  {Aι : ι → Type*} [TAι : ∀ i, TopologicalSpace (Aι i)]
  [CAι : ∀ i, ChartedSpace (Hι i) (Aι i)]

theorem isLocalDiffeomorph_of_cover
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace N] [ChartedSpace K N]
    (f : M → N) (φ : ∀ i, Aι i → M)
    (hφ : ∀ (i : ι) (x : Aι i), IsLocalDiffeomorphAt (Iι i) I ∞ (φ i) x)
    (hcover : ∀ x : M, ∃ (i : ι) (y : Aι i), φ i y = x)
    (hf : ∀ (i : ι) (x : Aι i), IsLocalDiffeomorphAt (Iι i) J ∞ (f ∘ φ i) x) :
    IsLocalDiffeomorph I J ∞ f := by
  intro x
  obtain ⟨i, y, rfl⟩ := hcover x
  exact isLocalDiffeomorphAt_of_comp (hf i y) (hφ i y)

theorem isLocalDiffeomorph_of_local_cover
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace N] [ChartedSpace K N]
    (f : M → N) (φ : ∀ i, Aι i → M) (s : ∀ i, Set (Aι i))
    (hφ : ∀ (i : ι) (x : Aι i), x ∈ s i → IsLocalDiffeomorphAt (Iι i) I ∞ (φ i) x)
    (hcover : ∀ x : M, ∃ (i : ι) (y : Aι i), y ∈ s i ∧ φ i y = x)
    (hf : ∀ (i : ι) (x : Aι i), x ∈ s i → IsLocalDiffeomorphAt (Iι i) J ∞ (f ∘ φ i) x) :
    IsLocalDiffeomorph I J ∞ f := by
  intro x
  obtain ⟨i, y, hy, rfl⟩ := hcover x
  exact isLocalDiffeomorphAt_of_comp (hf i y hy) (hφ i y hy)

end Topology.Manifold

variable {ι : Type*} {Eι : ι → Type*} [NGι : ∀ i, NormedAddCommGroup (Eι i)]
  [NSι : ∀ i, NormedSpace ℝ (Eι i)] {Hι : ι → Type*} [THι : ∀ i, TopologicalSpace (Hι i)]
  (Iι : ∀ i, ModelWithCorners ℝ (Eι i) (Hι i))
  {Aι : ι → Type*} [TAι : ∀ i, TopologicalSpace (Aι i)]
  [CAι : ∀ i, ChartedSpace (Hι i) (Aι i)]

theorem isLocalDiffeomorph_of_comp_finite_cover
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace N] [ChartedSpace K N]
    (u : ∀ i, Aι i → M) (hcover : ⋃ i, range (u i) = univ)
    (hu : ∀ (i : ι) (x : Aι i), IsLocalDiffeomorphAt (Iι i) I ∞ (u i) x)
    (f : M → N)
    (hfu : ∀ (i : ι) (x : Aι i), IsLocalDiffeomorphAt (Iι i) J ∞ (f ∘ u i) x) :
    IsLocalDiffeomorph I J ∞ f := by
  apply Topology.Manifold.isLocalDiffeomorph_of_cover Iι f u hu _ hfu
  intro x
  have hx : x ∈ ⋃ i, range (u i) := hcover.symm ▸ mem_univ x
  simpa only [mem_iUnion, mem_range] using hx

end DifferentialGeometry
