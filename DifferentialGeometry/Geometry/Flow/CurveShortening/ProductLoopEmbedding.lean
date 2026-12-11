module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Topology.LoopSpace.Loops
public import DifferentialGeometry.Topology.Embedding.Sphere
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
public import DifferentialGeometry.Topology.Manifold.AddCircle.SmoothEmbedding
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def smoothLoopEmbedding
    (A : QuotientProductAtlas I M) {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) :
    letI := A.charts
    DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I.prod 𝓘(ℝ, ℝ))
      (Q := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) (N + 2) := by
  let κ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → ℂ := fun z =>
    (AddCircle.homeomorphCircle one_ne_zero z : ℂ)
  let φ : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → EuclideanSpace ℝ (Fin N) × ℂ :=
    Prod.map e.map κ
  let L : (EuclideanSpace ℝ (Fin N) × ℂ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N + 2)) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))).prodCongr
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
  have hκ : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ κ :=
    DifferentialGeometry.Topology.is_smooth_embedding_homeomorph_circle
  have hκcoe : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t : ℝ => κ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) :=
    hκ.contMDiff.comp AddCircle.contMDiff_coe
  have hκcoe_injective (t : ℝ) : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (fun s : ℝ => κ (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) t) := by
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (κ ∘ fun s : ℝ => (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) t)
    rw [mfderiv_comp t (hκ.contMDiff.mdifferentiableAt (by simp))
      (AddCircle.contMDiff_coe.mdifferentiableAt (by simp))]
    exact ((hκ.isImmersion.isImmersionAt (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)).mfderiv_injective
      (by simp)).comp (AddCircle.bijective_mfderiv_coe t).injective
  have hcover : ContMDiff (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) ∞
      (φ ∘ productCoverProjection (M := M)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact e.smooth.prodMap hκcoe
  have hcover_injective (p : M × ℝ) : Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ)
        (φ ∘ productCoverProjection (M := M)) p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    change Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod 𝓘(ℝ, ℂ))
      (Prod.map e.map (fun t : ℝ => κ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) p)
    rw [mfderiv_prodMap (e.smooth.mdifferentiableAt (by simp))
      (hκcoe.mdifferentiableAt (by simp))]
    intro u v huv
    exact Prod.ext
      (e.injective_mfderiv p.1 (congrArg Prod.fst huv))
      (hκcoe_injective p.2 (congrArg Prod.snd huv))
  letI := A.charts
  letI := A.smoothManifold
  have hφ : ContMDiff (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) ∞ φ :=
    (isLocalDiffeomorph_productCoverProjection A).contMDiff_of_comp_of_surjective
      (surjective_productCoverProjection (M := M)) hcover
  have hφ_injective (q : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) : Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) φ q) := by
    obtain ⟨p, rfl⟩ := surjective_productCoverProjection (M := M) q
    have h := hcover_injective p
    rw [mfderiv_comp p (hφ.mdifferentiableAt (by simp))
      (A.cover_smooth.mdifferentiableAt (by simp))] at h
    intro u v huv
    obtain ⟨u', rfl⟩ := (A.cover_derivative_bijective p).surjective u
    obtain ⟨v', rfl⟩ := (A.cover_derivative_bijective p).surjective v
    exact congrArg _ (h huv)
  have hclosed : _root_.Topology.IsClosedEmbedding φ :=
    e.isClosedEmbedding.prodMap
      (hκ.contMDiff.continuous.isClosedEmbedding hκ.isEmbedding.injective)
  have hemb : IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) ∞ φ :=
    ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
      (by simp) hφ hφ_injective, hclosed.isEmbedding⟩
  have hLφ := hemb.continuousLinearEquiv_comp L
  exact
    { map := L ∘ φ
      smooth := hLφ.contMDiff
      isClosedEmbedding := L.toHomeomorph.isClosedEmbedding.comp hclosed
      injective_mfderiv := fun q =>
        (hLφ.isImmersion.isImmersionAt q).mfderiv_injective (by simp) }

@[simp]
theorem smoothLoopEmbedding_map
    (A : QuotientProductAtlas I M) {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (q : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :
    letI := A.charts
    (A.smoothLoopEmbedding e).map q =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
        (e.map q.1, Complex.orthonormalBasisOneI.repr
          (AddCircle.homeomorphCircle one_ne_zero q.2 : ℂ)) := rfl

end DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas

end
