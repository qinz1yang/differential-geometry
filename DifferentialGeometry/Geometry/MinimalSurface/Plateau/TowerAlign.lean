module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionEdgeSides
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ReparametrizedFoldCompetitor
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.VertexCollisionPairsDescent

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

universe u

section Align

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem range_subset_of_relRegularNbhd {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    {f : C(closedDisk, M)} {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {Nb : Set M} {R : M → M}
    (hN : IsRelRegularNbhd f Nb R ∧ IsSectorControlledCollapse (E := E) F T α Nb R) :
    Set.range f ⊆ Nb := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, ⟨hLN, -⟩⟩, -⟩ := hN
  exact hLN

omit [FiniteDimensional ℝ E] in
theorem exists_relRegularNbhd_sector_of_localProduct
    (hlp : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M}
      {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
      {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
      IsPreparedSheetComplex (E := E) f F T α N A φ h →
      HasLocalProductCollapse (E := E) f F T α (h '' A.space))
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h) :
    ∃ (Nb : Set M) (R : M → M), (IsRelRegularNbhd f Nb R ∧
      IsSectorControlledCollapse (E := E) F T α Nb R) := by
  obtain ⟨Nb, R, hN, hsc, -⟩ := relative_regular_nbhd_sector hprep (hlp hprep)
  exact ⟨Nb, R, hN, hsc⟩

omit [FiniteDimensional ℝ E] in
theorem hlt_of_cover {M M' : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E M'] [T2Space M'] {f : C(closedDisk, M)} {F : ℂ → M}
    {f' : C(closedDisk, M')} {F' : ℂ → M'} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    [Finite T.faces] {α : ℂ → ℂ} {N N' : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {A' : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {φ' : ℂ → EuclideanSpace ℝ (Fin N')}
    {h : EuclideanSpace ℝ (Fin N) → M} {h' : EuclideanSpace ℝ (Fin N') → M'}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    (hprep' : IsPreparedSheetComplex (E := E) f' F' T α N' A' φ' h')
    (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z) (τ : M' → M')
    (hτ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ τ) (hτ₁ : ∀ x, pr (τ x) = pr x) (hτ₃ : ∀ x, τ x ≠ x)
    (hfib : ∀ x y, pr x = pr y → y = x ∨ y = τ x) (hconn : IsConnected (pr ⁻¹' Set.range f)) :
    vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
      vertexCollisionPairs T (diskExtension f ∘ α) :=
  vertexCollisionPairs_ssubset_of_cover hprep hprep' pr hlift τ hτ.continuous hτ₁ hτ₃ hfib
    hconn

omit [FiniteDimensional ℝ E] in
theorem hasAmbientCollar_of_h {M : Type u} [TopologicalSpace M] {Nb : Set M}
    (O : TopologicalSpace.Opens M) (hNO : Nb ⊆ O)
    (hHO : ∃ HO : unitInterval × M → M, ContinuousOn HO (univ ×ˢ (O : Set M)) ∧
      (∀ x ∈ (O : Set M), HO (0, x) = x) ∧ (∀ x ∈ (O : Set M), HO (1, x) ∈ Nb) ∧
      (∀ t, ∀ x ∈ Nb, HO (t, x) = x) ∧ ∀ t, MapsTo (fun x => HO (t, x)) O O) :
    HasAmbientCollar Nb := by
  obtain ⟨HO, h1, h2, h3, h4, h5⟩ := hHO
  exact ⟨O, HO, O.isOpen, hNO, h1, h2, h3, h4, h5⟩

omit [FiniteDimensional ℝ E] in
theorem exists_ambientCollar_isotopy_of_hasAmbientCollar {M : Type u} [TopologicalSpace M] {Nb : Set M}
    (hcol : HasAmbientCollar Nb) :
    ∃ O : TopologicalSpace.Opens M, Nb ⊆ O ∧
      ∃ HO : unitInterval × M → M, ContinuousOn HO (univ ×ˢ (O : Set M)) ∧
        (∀ x ∈ (O : Set M), HO (0, x) = x) ∧ (∀ x ∈ (O : Set M), HO (1, x) ∈ Nb) ∧
        (∀ t, ∀ x ∈ Nb, HO (t, x) = x) ∧ ∀ t, MapsTo (fun x => HO (t, x)) O O := by
  obtain ⟨O, G, hO, hNO, h1, h2, h3, h4, h5⟩ := hcol
  exact ⟨⟨O, hO⟩, hNO, G, h1, h2, h3, h4, h5⟩

variable (hcaps : ∀ {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M], Module.finrank ℝ E = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := E) f F T α N A φ h →
    ∀ {Nb : Set M} {R : M → M}, (IsRelRegularNbhd f Nb R ∧
    IsSectorControlledCollapse (E := E) F T α Nb R) →
    Nonempty (connectedComponentIn (frontier Nb) (f (diskBoundary 0)) ≃ₜ sphere2) →
    ∃ ap am : C(closedDisk, M),
      (∃ L : ℝ≥0, ∀ z w : closedDisk,
        riemannianEDistOf g (ap z) (ap w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      (∃ L : ℝ≥0, ∀ z w : closedDisk,
        riemannianEDistOf g (am z) (am w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      DiskWeakJordanTrace Γ ap ∧ DiskWeakJordanTrace Γ am ∧
      riemannianDiskArea g ap + riemannianDiskArea g am ≤ 2 * riemannianDiskArea g f ∧
      ((∃ x y : closedDisk, x ≠ y ∧ f x = f y) →
        riemannianDiskArea g ap + riemannianDiskArea g am < 2 * riemannianDiskArea g f ∨
          HasReparametrizedFold g ap (diskExtension f) ∨
            HasReparametrizedFold g am (diskExtension f)))
variable (hR11 : ∀ {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M], Module.finrank ℝ E = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    [Finite T.faces] {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := E) f F T α N A φ h →
    ∀ {Nb : Set M} {R : M → M}, (IsRelRegularNbhd f Nb R ∧
    IsSectorControlledCollapse (E := E) F T α Nb R) →
    IsEmpty (connectedComponentIn (frontier Nb) (f (diskBoundary 0)) ≃ₜ sphere2) →
    ∃ (O : TopologicalSpace.Opens M) (M' : Type u) (_ : TopologicalSpace M')
      (_ : ChartedSpace E M') (_ : IsManifold 𝓘(ℝ, E) ∞ M') (_ : T2Space M') (pr : M' → M)
      (hπ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ pr)
      (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) pr x))
      (τ : M' → M') (f' : C(closedDisk, M')) (Γ' : freeLoop M'),
      Nb ⊆ O ∧ IsConnected (O : Set M) ∧
      (∃ HO : unitInterval × M → M, ContinuousOn HO (univ ×ˢ (O : Set M)) ∧
        (∀ x ∈ (O : Set M), HO (0, x) = x) ∧ (∀ x ∈ (O : Set M), HO (1, x) ∈ Nb) ∧
        (∀ t, ∀ x ∈ Nb, HO (t, x) = x) ∧ ∀ t, MapsTo (fun x => HO (t, x)) O O) ∧
      Set.range pr = O ∧ IsCoveringMapOn pr (O : Set M) ∧ ConnectedSpace M' ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ τ ∧
      (∀ x, pr (τ x) = pr x) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      (∀ x y, pr x = pr y → y = x ∨ y = τ x) ∧ IsConnected (pr ⁻¹' Set.range f) ∧
      (∀ z, pr (f' z) = f z) ∧ (∀ θ, pr (Γ' θ) = Γ θ) ∧
      IsMorreyDisk (g.pullback pr hπ himm) Γ' f' ∧
      (∃ (F' : ℂ → M') (N' : ℕ)
        (A' : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
        (φ' : ℂ → EuclideanSpace ℝ (Fin N')) (h' : EuclideanSpace ℝ (Fin N') → M'),
        IsPreparedSheetComplex (E := E) f' F' T α N' A' φ' h') ∧
      vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
        vertexCollisionPairs T (diskExtension f ∘ α))
variable (hR14 : ∀ {M M' : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
    [T2Space M'], Module.finrank ℝ E = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := E) f F T α N A φ h →
    ∀ (O : TopologicalSpace.Opens M) (pr : M' → M) (_ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ pr),
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) pr x)) →
    IsCoveringMapOn pr (O : Set M) → Set.range pr = O → Set.range f ⊆ O →
    ∀ (τ : M' → M'), (∀ x, pr (τ x) = pr x) → (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
    (∀ x y, pr x = pr y → y = x ∨ y = τ x) →
    ∀ (f' : C(closedDisk, M')), (∀ z, pr (f' z) = f z) → Function.Injective f' →
    Function.Injective f)

include hcaps hR11 hR14

theorem prepared_least_area_embedded_aligned (hdim : Module.finrank ℝ E = 3)
    (hlp : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M}
      {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
      {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
      IsPreparedSheetComplex (E := E) f F T α N A φ h →
      HasLocalProductCollapse (E := E) f F T α (h '' A.space))
    (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)}
    {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} [Finite T.faces] {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hf : IsMorreyDisk g Γ f) (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    (hcard : (vertexCollisionPairs T (diskExtension f ∘ α)).card ≤ n) : Function.Injective f :=
  prepared_least_area_embedded hdim
    (fun f F T α Nb R => IsRelRegularNbhd f Nb R ∧
      IsSectorControlledCollapse (E := E) F T α Nb R)
    range_subset_of_relRegularNbhd
      (fun {M} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] (_hdim : Module.finrank ℝ E = 3)
        {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M}
        {f : C(closedDisk, M)} (_hf : IsMorreyDisk g Γ f)
        {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
        {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
        {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
        (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h) =>
        exists_relRegularNbhd_sector_of_localProduct hlp hprep) hcaps
    reparametrized_fold_competitor hR11 hR14 n hf hprep hcard

end Align

end DifferentialGeometry.Geometry
