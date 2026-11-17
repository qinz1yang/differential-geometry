module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Parameter

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open Bundle Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem pullbackFamily_inner_contMDiffAt (g : ℝ → SmoothRiemannianMetric I M) {U : Set ℝ}
    (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (U ×ˢ univ))
    (W0 W1 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner (ψ q.1 q.2) (mfderiv I I (ψ q.1) q.2 (W0 q.2))
        (mfderiv I I (ψ q.1) q.2 (W1 q.2))) (t, x) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hnhds : U ×ˢ (univ : Set M) ∈ 𝓝 (t, x) := (hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩
  have hψa : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry fun (s : ℝ) (y : M) => ψ s y) (t, x) := hψ.contMDiffAt hnhds
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1, ψ p.1 p.2)) (t, x) := contMDiffAt_fst.prodMk hψa
  have hnhds' : U ×ˢ (univ : Set M) ∈ 𝓝 (t, ψ t x) :=
    (hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩
  have hmetric := (hg.contMDiffAt hnhds').comp (t, x) hmap
  have hvec : ∀ W : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨ψ p.1 p.2, mfderiv I I (ψ p.1) p.2 (W p.2)⟩ :
          TangentBundle I M)) (t, x) := by
    intro W
    have hw : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, W p.2⟩ : TangentBundle I M)) (t, x) :=
      (W.contMDiff.contMDiffAt).comp (t, x) contMDiffAt_snd
    exact hψa.partial_mfderiv_apply hw le_rfl
  have happ := ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ) (b := fun p : ℝ × M => ψ p.1 p.2)
    hmetric (hvec W0) (hvec W1)
  rw [Bundle.contMDiffAt_totalSpace] at happ
  exact happ.2

end DifferentialGeometry.Geometry
