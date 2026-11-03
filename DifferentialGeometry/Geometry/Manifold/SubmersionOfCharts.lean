module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.SmoothChartEmbeddingPiece
public import DifferentialGeometry.Topology.Manifold.SmoothChartSubmanifold

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Metric Manifold Topology TopologicalSpace
open DifferentialGeometry.Topology.Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Manifold

universe u

theorem exists_smooth_submersion_of_charts
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H' : Type u} [NormedAddCommGroup H'] [NormedSpace ℝ H'] [FiniteDimensional ℝ H']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : M → H') {k : ℕ} (X : Opens M)
    (hf : ∀ p ∈ X, ContMDiffAt I 𝓘(ℝ, H') ∞ f p) (B : Set H')
    (hmaps : ∀ p ∈ X, f p ∈ B)
    (hchart : ∀ y ∈ B, ∃ (σ : EuclideanSpace ℝ (Fin k) → H') (O : Set H'),
      σ 0 = y ∧ ContDiff ℝ ∞ σ ∧ Topology.IsEmbedding σ ∧
      (∀ x, Function.Injective (fderiv ℝ σ x)) ∧ IsOpen O ∧ Set.range σ = B ∩ O)
    (hrank : ∀ p ∈ X, Module.finrank ℝ
      (LinearMap.range ((mvfderiv I f p : TangentSpace I p →L[ℝ] H') :
        TangentSpace I p →ₗ[ℝ] H')) = k) :
    ∃ (N : Type u) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) N) (_ : IsManifold (𝓡 k) ∞ N)
      (ι : N → H'),
      Topology.IsEmbedding ι ∧ ContMDiff (𝓡 k) 𝓘(ℝ, H') ∞ ι ∧ Set.range ι = B ∧
      ∃ π : X → N, ContMDiff I (𝓡 k) ∞ π ∧
        (∀ x, Function.Surjective (mfderiv I (𝓡 k) π x)) ∧ ∀ x, ι (π x) = f x := by
  classical
  have hpiece : ∀ y : B, ∃ (κ : H' → EuclideanSpace ℝ (Fin k))
      (φ : EuclideanSpace ℝ (Fin k) → H') (O' : Set H'),
      ContDiff ℝ ∞ κ ∧ IsOpen O' ∧ (y : H') ∈ O' ∧
      ContDiffOn ℝ ∞ φ (ball 0 1) ∧
      (∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1,
        φ b ∈ B ∩ O' ∧ κ (φ b) = b) ∧
      ∀ y' ∈ B ∩ O', κ y' ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1 ∧ φ (κ y') = y' := by
    intro y
    obtain ⟨σ, O, h0, hs, he, hi, hO, hr⟩ := hchart y y.2
    obtain ⟨κ, φ, O', hκ, hO', hσ0, hφ, h1, h2⟩ :=
      exists_chartPiece_of_embedding hs he (hi 0) hO hr
    exact ⟨κ, φ, O', hκ, hO', h0 ▸ hσ0, hφ, h1, h2⟩
  choose κ φ O hκs hO hyO hφs hφ hκ using hpiece
  have hcov : B ⊆ ⋃ y : B, O y := fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyO ⟨y, hy⟩⟩
  exact
    letI := linearChartedSpace B κ hκs φ O 1 hO hφs hφ hκ hcov
    letI := linearIsManifold B κ hκs φ O 1 hO hφs hφ hκ hcov
    (by
      have hιsm : ContMDiff (𝓡 k) 𝓘(ℝ, H') ∞ (Subtype.val : B → H') := by
        have h := contMDiff_linearInclusion B κ hκs φ O 1 hO hφs hφ hκ hcov
        dsimp only at h
        exact h
      have hιinj : ∀ y : B, Function.Injective
          (mfderiv (𝓡 k) 𝓘(ℝ, H') (Subtype.val : B → H') y) := by
        intro y
        have h := mfderiv_linearInclusion_injective B κ hκs φ O 1 hO hφs hφ hκ hcov y
        dsimp only at h
        exact h
      let π : X → B := fun z => ⟨f z, hmaps z z.2⟩
      have hsm : ContMDiff I 𝓘(ℝ, H') ∞ (fun z : X => f z) := by
        intro z
        exact (hf z z.2).comp z ((contMDiff_subtype_val (I := I) (U := X)) z)
      have hπsm : ContMDiff I (𝓡 k) ∞ π := by
        intro x
        rw [contMDiffAt_iff_target]
        refine ⟨((Topology.IsInducing.subtypeVal.continuous_iff).2 hsm.continuous).continuousAt, ?_⟩
        have hgx : ContMDiffAt I 𝓘(ℝ, H') ∞ (fun z : X => f z) x := hsm x
        have h1 := ((hκs (linearChartIdx B O hcov (π x))).contMDiff).contMDiffAt.comp x hgx
        exact h1
      have hsubm : ∀ x : X, Function.Surjective (mfderiv I (𝓡 k) π x) := by
        intro x
        have hpd : MDifferentiableAt I (𝓡 k) π x :=
          (hπsm x).mdifferentiableAt (by simp)
        have hvd : MDifferentiableAt (𝓡 k) 𝓘(ℝ, H')
            (Subtype.val : B → H') (π x) :=
          (hιsm (π x)).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp x hvd hpd
        have hfd : MDifferentiableAt I 𝓘(ℝ, H') f (x : M) :=
          (hf x x.2).mdifferentiableAt (by simp)
        have hvv : MDifferentiableAt I I (Subtype.val : X → M) x :=
          ((contMDiff_subtype_val (I := I) (U := X)) x).mdifferentiableAt
            (by decide : (∞ : WithTop ℕ∞) ≠ 0)
        have hcomp2 := mfderiv_comp x hfd hvv
        have hvp : (Subtype.val ∘ π : X → H') = f ∘ (Subtype.val : X → M) := rfl
        rw [hvp, hcomp2, mfderiv_subtype_val (I := I) X x] at hcomp
        have hrk := hrank x x.2
        let D : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) :=
          mfderiv I (𝓡 k) π x
        let Dv : EuclideanSpace ℝ (Fin k) →L[ℝ] H' :=
          mfderiv (𝓡 k) 𝓘(ℝ, H') (Subtype.val : B → H') (π x)
        let A : TangentSpace I (x : M) →L[ℝ] H' :=
          mfderiv I 𝓘(ℝ, H') f (x : M)
        have hmv : mvfderiv I f (x : M) = A := rfl
        rw [hmv] at hrk
        have hAeq : A = Dv.comp D := hcomp
        have h1 : LinearMap.range A.toLinearMap = Submodule.map Dv.toLinearMap
            (LinearMap.range D.toLinearMap) := by
          have hAl : A.toLinearMap = Dv.toLinearMap.comp D.toLinearMap := by rw [hAeq]; rfl
          rw [hAl]
          exact LinearMap.range_comp _ _
        have h2 := (Submodule.equivMapOfInjective Dv.toLinearMap (hιinj (π x))
          (LinearMap.range D.toLinearMap)).finrank_eq
        rw [← h1, hrk] at h2
        have h3 : LinearMap.range D.toLinearMap = ⊤ :=
          Submodule.eq_top_of_finrank_eq (h2.trans finrank_euclideanSpace_fin.symm)
        exact LinearMap.range_eq_top.1 h3
      refine ⟨B, inferInstance, inferInstance, inferInstance, Subtype.val, ?_, hιsm,
        Subtype.range_coe, π, hπsm, hsubm, ?_⟩
      · exact Topology.IsEmbedding.subtypeVal
      · intro x
        rfl
    )

end DifferentialGeometry.Geometry.Manifold
