import DifferentialGeometry.Analysis.Calculus.Hadamard.Within
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersion
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.ProfileClosedRank
import DifferentialGeometry.Geometry.Metric.Conformal.CutoffProfileMetric
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SpanningDiskCompetitors
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ReparametrizedFoldCompetitor
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexFlat
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TowerEngine
import DifferentialGeometry.Geometry.MinimalSurface.Variation.CompactDiskMetricIntegral
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ClosedRank
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology NNReal ENNReal ComplexConjugate

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section FlatDisk

variable (RelNbhd : ∀ {M : Type}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], C(closedDisk, M) → (ℂ → M) → _root_.Geometry.SimplicialComplex ℝ ℂ →
    (ℂ → ℂ) → Set M → (M → M) → Prop)
variable (hspine : ∀ {M : Type}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    {α : ℂ → ℂ} {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R → Set.range f ⊆ Nb)
variable (hR10 : ∀ {M : Type}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∃ (Nb : Set M) (R : M → M), RelNbhd f F T α Nb R)
variable (hcaps : ∀ {M : Type}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∀ {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R →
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
variable (hR11 : ∀ {M : Type}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    [Finite T.faces] {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∀ {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R →
    IsEmpty (connectedComponentIn (frontier Nb) (f (diskBoundary 0)) ≃ₜ sphere2) →
    ∃ (O : TopologicalSpace.Opens M) (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace Euclidean3 M') (_ : IsManifold 𝓘(ℝ, Euclidean3) ∞ M') (_ : T2Space M') (pr : M' → M)
      (hπ : ContMDiff 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) ∞ pr)
      (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) pr x))
      (τ : M' → M') (f' : C(closedDisk, M')) (Γ' : freeLoop M'),
      Nb ⊆ O ∧ IsConnected (O : Set M) ∧
      (∃ HO : unitInterval × M → M, ContinuousOn HO (univ ×ˢ (O : Set M)) ∧
        (∀ x ∈ (O : Set M), HO (0, x) = x) ∧ (∀ x ∈ (O : Set M), HO (1, x) ∈ Nb) ∧
        (∀ t, ∀ x ∈ Nb, HO (t, x) = x) ∧ ∀ t, MapsTo (fun x => HO (t, x)) O O) ∧
      Set.range pr = O ∧ IsCoveringMapOn pr (O : Set M) ∧ ConnectedSpace M' ∧
      ContMDiff 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) ∞ τ ∧
      (∀ x, pr (τ x) = pr x) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      (∀ x y, pr x = pr y → y = x ∨ y = τ x) ∧ IsConnected (pr ⁻¹' Set.range f) ∧
      (∀ z, pr (f' z) = f z) ∧ (∀ θ, pr (Γ' θ) = Γ θ) ∧
      IsMorreyDisk (g.pullback pr hπ himm) Γ' f' ∧
      (∃ (F' : ℂ → M') (N' : ℕ)
        (A' : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
        (φ' : ℂ → EuclideanSpace ℝ (Fin N')) (h' : EuclideanSpace ℝ (Fin N') → M'),
        IsPreparedSheetComplex (E := Euclidean3) f' F' T α N' A' φ' h') ∧
      vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
        vertexCollisionPairs T (diskExtension f ∘ α))
variable (hR14 : ∀ {M M' : Type}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M] [TopologicalSpace M'] [ChartedSpace Euclidean3 M'] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M']
    [T2Space M'], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∀ (O : TopologicalSpace.Opens M) (pr : M' → M) (_ : ContMDiff 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) ∞ pr),
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) pr x)) →
    IsCoveringMapOn pr (O : Set M) → Set.range pr = O → Set.range f ⊆ O →
    ∀ (τ : M' → M'), (∀ x, pr (τ x) = pr x) → (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
    (∀ x y, pr x = pr y → y = x ∨ y = τ x) →
    ∀ (f' : C(closedDisk, M')), (∀ z, pr (f' z) = f z) → Function.Injective f' →
    Function.Injective f)

include hspine hR10 hcaps hR11 hR14

theorem flatDisk_injective_of_tower (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) Euclidean3)
    (Γ : freeLoop Euclidean3) (hf : IsMorreyDisk g Γ flatDisk) :
    Function.Injective flatDisk :=
  Geometry.prepared_least_area_embedded (E := Euclidean3) (M := Euclidean3) (g := g) (Γ := Γ)
    (f := flatDisk) (F := ⇑flatCLM) (T := triComplex) (α := radialGrid) (N := 3)
    (A := bipyramid) (φ := ⇑flatAffine) (h := bipyramidRealization)
    finrank_euclideanSpace_fin RelNbhd hspine hR10 hcaps reparametrized_fold_competitor
    hR11 hR14 0 hf flatDisk_prepared (le_of_eq flatDisk_complexity_zero)

end FlatDisk

section HC2

variable (RelNbhd : ∀ {M : Type u}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], C(closedDisk, M) → (ℂ → M) → _root_.Geometry.SimplicialComplex ℝ ℂ →
    (ℂ → ℂ) → Set M → (M → M) → Prop)
variable (hspine : ∀ {M : Type u}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    {α : ℂ → ℂ} {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R → Set.range f ⊆ Nb)
variable (hR10 : ∀ {M : Type u}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∃ (Nb : Set M) (R : M → M), RelNbhd f F T α Nb R)
variable (hcaps : ∀ {M : Type u}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∀ {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R →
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
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    [Finite T.faces] {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∀ {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R →
    IsEmpty (connectedComponentIn (frontier Nb) (f (diskBoundary 0)) ≃ₜ sphere2) →
    ∃ (O : TopologicalSpace.Opens M) (M' : Type u) (_ : TopologicalSpace M')
      (_ : ChartedSpace Euclidean3 M') (_ : IsManifold 𝓘(ℝ, Euclidean3) ∞ M') (_ : T2Space M') (pr : M' → M)
      (hπ : ContMDiff 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) ∞ pr)
      (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) pr x))
      (τ : M' → M') (f' : C(closedDisk, M')) (Γ' : freeLoop M'),
      Nb ⊆ O ∧ IsConnected (O : Set M) ∧
      (∃ HO : unitInterval × M → M, ContinuousOn HO (univ ×ˢ (O : Set M)) ∧
        (∀ x ∈ (O : Set M), HO (0, x) = x) ∧ (∀ x ∈ (O : Set M), HO (1, x) ∈ Nb) ∧
        (∀ t, ∀ x ∈ Nb, HO (t, x) = x) ∧ ∀ t, MapsTo (fun x => HO (t, x)) O O) ∧
      Set.range pr = O ∧ IsCoveringMapOn pr (O : Set M) ∧ ConnectedSpace M' ∧
      ContMDiff 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) ∞ τ ∧
      (∀ x, pr (τ x) = pr x) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      (∀ x y, pr x = pr y → y = x ∨ y = τ x) ∧ IsConnected (pr ⁻¹' Set.range f) ∧
      (∀ z, pr (f' z) = f z) ∧ (∀ θ, pr (Γ' θ) = Γ θ) ∧
      IsMorreyDisk (g.pullback pr hπ himm) Γ' f' ∧
      (∃ (F' : ℂ → M') (N' : ℕ)
        (A' : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
        (φ' : ℂ → EuclideanSpace ℝ (Fin N')) (h' : EuclideanSpace ℝ (Fin N') → M'),
        IsPreparedSheetComplex (E := Euclidean3) f' F' T α N' A' φ' h') ∧
      vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
        vertexCollisionPairs T (diskExtension f ∘ α))
variable (hR14 : ∀ {M M' : Type u}
    [TopologicalSpace M] [ChartedSpace Euclidean3 M] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M]
    [T2Space M] [TopologicalSpace M'] [ChartedSpace Euclidean3 M'] [IsManifold 𝓘(ℝ, Euclidean3) ∞ M']
    [T2Space M'], Module.finrank ℝ Euclidean3 = 3 →
    ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
    IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
    IsPreparedSheetComplex (E := Euclidean3) f F T α N A φ h →
    ∀ (O : TopologicalSpace.Opens M) (pr : M' → M) (_ : ContMDiff 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) ∞ pr),
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, Euclidean3) 𝓘(ℝ, Euclidean3) pr x)) →
    IsCoveringMapOn pr (O : Set M) → Set.range pr = O → Set.range f ⊆ O →
    ∀ (τ : M' → M'), (∀ x, pr (τ x) = pr x) → (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
    (∀ x y, pr x = pr y → y = x ∨ y = τ x) →
    ∀ (f' : C(closedDisk, M')), (∀ z, pr (f' z) = f z) → Function.Injective f' →
    Function.Injective f)

include hspine hR10 hcaps hR11 hR14

theorem prepared_least_area_embedded
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
    ∀ (n : ℕ) (γU : freeLoop U) (f : C(closedDisk, U)) {F' : ℂ → U}
      {T : _root_.Geometry.SimplicialComplex ℝ ℂ} [Finite T.faces] {α : ℂ → ℂ} {N : ℕ}
      {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → U},
      IsMorreyDisk G γU f → IsPreparedSheetComplex (E := Euclidean3) f F' T α N A φ h →
      (vertexCollisionPairs T (diskExtension f ∘ α)).card ≤ n → Function.Injective f := by
  intro U δ hδ hU G n γU f F' T _ α N A φ h hf hprep hcard
  exact Geometry.prepared_least_area_embedded finrank_euclideanSpace_fin RelNbhd hspine hR10 hcaps
    reparametrized_fold_competitor hR11 hR14
    n hf hprep hcard

end HC2

end DifferentialGeometry.RicciFlow.LongTime
