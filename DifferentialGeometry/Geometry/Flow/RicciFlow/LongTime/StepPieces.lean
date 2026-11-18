module

public import DifferentialGeometry.Topology.Maps.WholeFiberFactorization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ChartJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DyadicWindow
public import DifferentialGeometry.Geometry.Metric.Pullback.EmbeddingPullback
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Set TopologicalSpace
open Manifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem good_comp_isometry (H : FiniteVolumeHyperbolicModel.{u})
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (gN : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c)
    (e : H.Carrier ≃ H.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H.metric e p = H.metric.inner p)
    (φ : H.Carrier → N) (β : ℝ) (U' : Opens H.Carrier)
    (hU' : e '' riemannianBallOf H.metric H.basepoint (2 * β⁻¹) ⊆ U')
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U')
    (hemb : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => φ x))
    (herr : ∀ k : ℕ, k ≤ ⌈β⁻¹⌉₊ →
      ∀ y ∈ e '' riemannianBallOf H.metric H.basepoint (2 * β⁻¹), Geometry.Hyperbolic.ckErr H gN c φ k y < β) :
    ∃ U : Opens H.Carrier,
      riemannianBallOf H.metric H.basepoint (2 * β⁻¹) ⊆ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => φ (e x)) U ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => φ (e x)) ∧
      ∀ k : ℕ, k ≤ ⌈β⁻¹⌉₊ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * β⁻¹),
        Geometry.Hyperbolic.ckErr H gN c (fun x => φ (e x)) k p < β := by
  let U : Opens H.Carrier := ⟨e ⁻¹' U', U'.isOpen.preimage he.continuous⟩
  have hinj : ∀ y ∈ U', Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y) :=
    Geometry.Metric.Pullback.injective_mfderiv_of_isSmoothEmbedding φ U' hφ hemb
  refine ⟨U, fun x hx => hU' ⟨x, hx, rfl⟩, ?_, ?_, fun k hk p hp => ?_⟩
  · exact hφ.comp he.contMDiffOn (fun x hx => hx)
  · let Φ := (isoDiffeo e he he').toPartialDiffeomorph
    have hUΦ : (U : Set H.Carrier) ⊆ Φ.source := fun x _ => mem_univ x
    have hW : (⟨(Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
        image_opens_isOpen Φ hUΦ⟩ : Opens H.Carrier) = U' := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y, by simpa [U] using hy, e.apply_symm_apply y⟩
    have hemb' : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : (⟨(Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
          image_opens_isOpen Φ hUΦ⟩ : Opens H.Carrier) => φ x) := by
      rw [hW]; exact hemb
    exact hemb'.comp_diffeomorph (PartialDiffeomorph.toOpensDiffeo Φ hUΦ)
  · have hep : e p ∈ U' := hU' ⟨p, hp, rfl⟩
    change Geometry.Hyperbolic.ckErr H gN c (fun q => φ (e q)) k p < β
    rw [ckErr_comp_isometry_source H H e he he' hiso gN U' φ hφ hinj c hc k p hep]
    exact herr k hk (e p) ⟨p, hp, rfl⟩

theorem isotopy (H : FiniteVolumeHyperbolicModel.{u})
    (hchart : ∀ (A : CkAtlas (𝓡 3) H.Carrier) (D : Set H.Carrier) (k : ℕ) (ε : ℝ),
      IsCompact D → D ⊆ A.cover → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (F : H.Carrier → H.Carrier) (O : Set H.Carrier), IsOpen O → D ⊆ O →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ F O → CkCloseInAtlas A D (k + 1) δ F →
          ∀ j : ℕ, j ≤ k → ∀ q ∈ D, Geometry.Hyperbolic.ckErr H H.metric 1 F j q ≤ ε)
    (A : CkAtlas (𝓡 3) H.Carrier) (D D' : Set H.Carrier) (B : Opens H.Carrier)
    (hD'c : IsCompact D') (hD'D : D' ⊆ interior D) (hD'A : D' ⊆ A.cover) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ψ : ℝ → ℝ → H.Carrier → H.Carrier) (W : ℝ → H.Carrier → H.Carrier)
      (C : Set H.Carrier) (ρ : ℝ) {N : Type u} (f : H.Carrier → N) (φ : H.Carrier → N)
      (U' : Set H.Carrier) (e : H.Carrier ≃ H.Carrier),
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : (ℝ × ℝ) × H.Carrier => Ψ q.1.1 q.1.2 q.2) →
      (∀ s y, Ψ s s y = y) → (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) →
      (∀ s t y, y ∉ C → Ψ s t y = y) → C ⊆ riemannianBallOf H.metric H.basepoint ρ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ψ 0 t x = W t x) →
      (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D (k + 1) ε₀ (W t)) →
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ (B : Set H.Carrier), Ψ μ 0 p ∈ D') →
      (∀ x ∈ D, f x ∈ φ '' U') →
      (∀ x ∈ D, Ψ 0 1 x = e.symm (Function.invFunOn φ U' (f x))) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × H.Carrier => Ψ q.1 0 q.2) ∧
      (∀ μ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p => Ψ μ 0 p) ∧
        Function.Bijective (fun p => Ψ μ 0 p)) ∧
      (∀ p, Ψ 0 0 p = p) ∧
      (∀ μ p, p ∉ riemannianBallOf H.metric H.basepoint ρ → Ψ μ 0 p = p) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k → ∀ p ∈ (B : Set H.Carrier),
        Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => Ψ μ 0 x) j p ≤ ε) ∧
      (∀ p, Ψ 1 0 p ∈ D → f (Ψ 1 0 p) = φ (e p)) := by
  obtain ⟨ε₀, hε₀, hS80⟩ := ckErr_of_chartJets H hchart A D D' B hD'c hD'D hD'A k hε
  refine ⟨ε₀, hε₀, fun Ψ W C ρ N f φ U' e hΨ hid hgrp hC hCρ hW hjets hloc hf hΨ1 => ?_⟩
  have : Nonempty H.Carrier := ⟨H.basepoint⟩
  obtain ⟨h0, hbij, hsupp, hend⟩ :=
    DifferentialGeometry.Topology.groupoid_transition_bijective_and_intertwines f φ U' e Ψ D C hf hid hgrp hC hΨ1
  have hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × H.Carrier => Ψ q.1 0 q.2) := by
    have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
        (fun q : ℝ × H.Carrier => (((q.1, (0 : ℝ)) : ℝ × ℝ), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact hΨ.comp hm
  refine ⟨hE, fun μ => ⟨?_, hbij μ⟩, h0, fun μ p hp => hsupp μ p (fun hpC => hp (hCρ hpC)),
    hS80 Ψ W hΨ hid hgrp hW hjets hloc, hend⟩
  exact hE.comp (contMDiff_const.prodMk contMDiff_id)

end DifferentialGeometry.RicciFlow.LongTime
