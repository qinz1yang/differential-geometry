import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexFIX
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
import DifferentialGeometry.Geometry.MinimalSurface.Variation.NonzeroFoldFlow
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import Mathlib.Topology.Covering.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open scoped Topology Manifold ContDiff NNReal ENNReal ComplexConjugate

namespace DifferentialGeometry.Geometry

universe u

abbrev sphere2_R12 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def HasReparametrizedFold_R12 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : C(closedDisk, M))
    (U₀ : ℂ → M) : Prop :=
  ∃ (p R : ℝ) (ψ₁ ψ₂ : ℂ → ℂ), 0 < R ∧ ‖(p : ℂ)‖ + R < 1 ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension a) (closedHalfDisk p R) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension a ∘ conj) (closedHalfDisk p R) ∧
    (∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension a) (closedHalfDisk p R) z)) ∧
    (∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension a ∘ conj) (closedHalfDisk p R) z)) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₁ (openHalfDisk p R) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₂ (openHalfDisk p R) ∧
    MapsTo ψ₁ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) ∧
    MapsTo ψ₂ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ z)) ∧
    (∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₂ z)) ∧
    EqOn (diskExtension a) (U₀ ∘ ψ₁) (openHalfDisk p R) ∧
    EqOn (diskExtension a ∘ conj) (U₀ ∘ ψ₂) (openHalfDisk p R) ∧
    inwardConormalWithin g (diskExtension a) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E) ((diskExtension a ∘ conj) (p : ℂ)) (diskExtension a (p : ℂ))
        (inwardConormalWithin g (diskExtension a ∘ conj) (closedHalfDisk p R) (p : ℂ)) ≠ 0

theorem top_caps_force_injective_R12 {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M}
    {f : C(closedDisk, M)} (hf : IsMorreyDisk g Γ f)
    (hR4r : ∀ {U₀ : ℂ → M}, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₀ (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U₀ z) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U₀ z = 0) →
      ∀ a : C(closedDisk, M),
        (∃ L : ℝ≥0, ∀ z w : closedDisk, riemannianEDistOf g (a z) (a w) ≤ (L : ℝ≥0∞) * edist z w) →
        HasReparametrizedFold_R12 g a U₀ →
        ∃ v : C(closedDisk, M),
          (∃ K : ℝ≥0, ∀ z w : closedDisk,
            riemannianEDistOf g (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) ∧
          diskTrace v = diskTrace a ∧ riemannianDiskArea g v < riemannianDiskArea g a)
    (hcaps : ∃ ap am : C(closedDisk, M),
      (∃ L : ℝ≥0, ∀ z w : closedDisk, riemannianEDistOf g (ap z) (ap w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      (∃ L : ℝ≥0, ∀ z w : closedDisk, riemannianEDistOf g (am z) (am w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      DiskWeakJordanTrace Γ ap ∧ DiskWeakJordanTrace Γ am ∧
      riemannianDiskArea g ap + riemannianDiskArea g am ≤ 2 * riemannianDiskArea g f ∧
      ((∃ x y : closedDisk, x ≠ y ∧ f x = f y) →
        riemannianDiskArea g ap + riemannianDiskArea g am < 2 * riemannianDiskArea g f ∨
          HasReparametrizedFold_R12 g ap (diskExtension f) ∨
            HasReparametrizedFold_R12 g am (diskExtension f))) :
    Function.Injective f := by
  obtain ⟨ap, am, hLp, hLm, htp, htm, hsum, hfold⟩ := hcaps
  intro x y hxy
  by_contra hne
  have hp := hf.minimizesLipschitz ap htp hLp
  have hm := hf.minimizesLipschitz am htm hLm
  have key : ∀ a : C(closedDisk, M), DiskWeakJordanTrace Γ a →
      (∃ L : ℝ≥0, ∀ z w : closedDisk, riemannianEDistOf g (a z) (a w) ≤ (L : ℝ≥0∞) * edist z w) →
      HasReparametrizedFold_R12 g a (diskExtension f) →
      riemannianDiskArea g f < riemannianDiskArea g a := by
    intro a ht hL hF
    obtain ⟨v, hvL, hvtr, hvA⟩ := hR4r hf.smoothInterior hf.conformal hf.harmonic a hL hF
    have hvt : DiskWeakJordanTrace Γ v := by
      obtain ⟨σ, hσ, hσeq⟩ := ht
      exact ⟨σ, hσ, hvtr.trans hσeq⟩
    exact (hf.minimizesLipschitz v hvt hvL).trans_lt hvA
  rcases hfold ⟨x, y, hne, hxy⟩ with hlt | hF | hF
  · linarith
  · have := key ap htp hLp hF
    linarith
  · have := key am htm hLm hF
    linarith

theorem prepared_least_area_embedded_R12 (hdim : Module.finrank ℝ E = 3)
    (RelNbhd : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M], C(closedDisk, M) → (ℂ → M) → _root_.Geometry.SimplicialComplex ℝ ℂ →
      (ℂ → ℂ) → Set M → (M → M) → Prop)
    (hspine : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
      {α : ℂ → ℂ} {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R → Set.range f ⊆ Nb)
    (hR10 : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M], Module.finrank ℝ E = 3 →
      ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
      IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
      {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
      IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h →
      ∃ (Nb : Set M) (R : M → M), RelNbhd f F T α Nb R)
    (hcaps : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M], Module.finrank ℝ E = 3 →
      ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
      IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
      {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
      IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h →
      ∀ {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R →
      Nonempty (connectedComponentIn (frontier Nb) (f (diskBoundary 0)) ≃ₜ sphere2_R12) →
      ∃ ap am : C(closedDisk, M),
        (∃ L : ℝ≥0, ∀ z w : closedDisk,
          riemannianEDistOf g (ap z) (ap w) ≤ (L : ℝ≥0∞) * edist z w) ∧
        (∃ L : ℝ≥0, ∀ z w : closedDisk,
          riemannianEDistOf g (am z) (am w) ≤ (L : ℝ≥0∞) * edist z w) ∧
        DiskWeakJordanTrace Γ ap ∧ DiskWeakJordanTrace Γ am ∧
        riemannianDiskArea g ap + riemannianDiskArea g am ≤ 2 * riemannianDiskArea g f ∧
        ((∃ x y : closedDisk, x ≠ y ∧ f x = f y) →
          riemannianDiskArea g ap + riemannianDiskArea g am < 2 * riemannianDiskArea g f ∨
            HasReparametrizedFold_R12 g ap (diskExtension f) ∨
              HasReparametrizedFold_R12 g am (diskExtension f)))
    (hR4r : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U₀ : ℂ → M},
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₀ (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U₀ z) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U₀ z = 0) →
      ∀ a : C(closedDisk, M),
        (∃ L : ℝ≥0, ∀ z w : closedDisk, riemannianEDistOf g (a z) (a w) ≤ (L : ℝ≥0∞) * edist z w) →
        HasReparametrizedFold_R12 g a U₀ →
        ∃ v : C(closedDisk, M),
          (∃ K : ℝ≥0, ∀ z w : closedDisk,
            riemannianEDistOf g (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) ∧
          diskTrace v = diskTrace a ∧ riemannianDiskArea g v < riemannianDiskArea g a)
    (hR11 : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M], Module.finrank ℝ E = 3 →
      ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
      IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
      [Finite T.faces] {α : ℂ → ℂ} {N : ℕ}
      {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
      IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h →
      ∀ {Nb : Set M} {R : M → M}, RelNbhd f F T α Nb R →
      IsEmpty (connectedComponentIn (frontier Nb) (f (diskBoundary 0)) ≃ₜ sphere2_R12) →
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
          IsPreparedSheetComplex_FIX (E := E) f' F' T α N' A' φ' h') ∧
        vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
          vertexCollisionPairs T (diskExtension f ∘ α))
    (hR14 : ∀ {M M' : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
      [T2Space M'], Module.finrank ℝ E = 3 →
      ∀ {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)},
      IsMorreyDisk g Γ f → ∀ {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
      {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
      IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h →
      ∀ (O : TopologicalSpace.Opens M) (pr : M' → M) (_ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ pr),
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) pr x)) →
      IsCoveringMapOn pr (O : Set M) → Set.range pr = O → Set.range f ⊆ O →
      ∀ (τ : M' → M'), (∀ x, pr (τ x) = pr x) → (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
      (∀ x y, pr x = pr y → y = x ∨ y = τ x) →
      ∀ (f' : C(closedDisk, M')), (∀ z, pr (f' z) = f z) → Function.Injective f' →
      Function.Injective f)
    (n : ℕ) :
    ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {f : C(closedDisk, M)} {F : ℂ → M}
      {T : _root_.Geometry.SimplicialComplex ℝ ℂ} [Finite T.faces] {α : ℂ → ℂ} {N : ℕ}
      {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
      {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M},
      IsMorreyDisk g Γ f → IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h →
      (vertexCollisionPairs T (diskExtension f ∘ α)).card ≤ n → Function.Injective f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ g Γ f F T _ α N A φ h hf hprep hcard
  obtain ⟨Nb, R, hN⟩ := hR10 hdim hf hprep
  by_cases hs : Nonempty (connectedComponentIn (frontier Nb) (f (diskBoundary 0)) ≃ₜ sphere2_R12)
  · exact top_caps_force_injective_R12 hf (hR4r g) (hcaps hdim hf hprep hN hs)
  · obtain ⟨O, M', _, _, _, _, pr, hpr, himm, τ, f', Γ', hNO, -, -, hrange, hcov, -, -,
      hτ₁, hτ₂, hτ₃, hfib, -, hlift, -, hf', ⟨F', N', A', φ', h', hprep'⟩, hlt⟩ :=
      hR11 hdim hf hprep hN (not_nonempty_iff.mp hs)
    have hcard' : (vertexCollisionPairs T (diskExtension f' ∘ α)).card < n :=
      (Finset.card_lt_card hlt).trans_le hcard
    have hinj' : Function.Injective f' := ih _ hcard' hf' hprep' le_rfl
    exact hR14 hdim hf hprep O pr hpr himm hcov hrange ((hspine hN).trans hNO) τ hτ₁ hτ₂ hτ₃
      hfib f' hlift hinj'

end DifferentialGeometry.Geometry
