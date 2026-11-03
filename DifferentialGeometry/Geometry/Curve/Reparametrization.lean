module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_comp_add_apply_one {γ : ℝ → M} (s d : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (s + d)) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ γ (t + d)) s (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) I γ (s + d) (1 : ℝ) := by
  have hadd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t + d) s
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) s)) :=
    ((hasFDerivAt_id s).add_const d).hasMFDerivAt
  exact congrArg (fun A : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (γ (s + d)) ↦ A (1 : ℝ))
    (hγ.hasMFDerivAt.comp s hadd).mfderiv

theorem mfderiv_comp_affine_apply_one {γ : ℝ → M} (s c d : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (c * s + d)) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ γ (c * t + d)) s (1 : ℝ) : E) =
      c • (mfderiv 𝓘(ℝ, ℝ) I γ (c * s + d) (1 : ℝ) : E) := by
  have ha : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ c * t + d) s
      (c • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) s)) :=
    (((hasFDerivAt_id s).const_smul c).add_const d).hasMFDerivAt
  have hh := congrArg
    (fun A : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (γ (c * s + d)) ↦ A (1 : ℝ))
    (hγ.hasMFDerivAt.comp s ha).mfderiv
  exact hh.trans ((mfderiv 𝓘(ℝ, ℝ) I γ (c * s + d)).map_smul c (1 : ℝ))

theorem contMDiffOn_comp_affine_time {f : ℝ × ℝ → M} {J K : Set ℝ} {c d : ℝ} {n : ℕ∞ω}
    (hmap : Set.MapsTo (fun t : ℝ => c * t + d) K J)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) I n f (Set.univ ×ˢ J)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) I n
      (fun p : ℝ × ℝ => f (p.1, c * p.2 + d)) (Set.univ ×ˢ K) := by
  have hfst : ContDiff ℝ n (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hsnd : ContDiff ℝ n (fun p : ℝ × ℝ => c * p.2 + d) :=
    (contDiff_snd.const_smul c).add contDiff_const
  have hshift : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n
      (fun p : ℝ × ℝ => (p.1, c * p.2 + d)) :=
    (hfst.prodMk hsnd).contMDiff
  exact hf.comp hshift.contMDiffOn (fun p hp => ⟨Set.mem_univ _, hmap hp.2⟩)

theorem mfderivWithin_comp_affine_apply_one {γ : ℝ → M} {J K : Set ℝ} {c d t : ℝ}
    (hmap : Set.MapsTo (fun s : ℝ => c * s + d) K J)
    (hK : UniqueDiffWithinAt ℝ K t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ J (c * t + d)) :
    mfderivWithin 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (c * s + d)) K t (1 : ℝ) =
      c • mfderivWithin 𝓘(ℝ, ℝ) I γ J (c * t + d) (1 : ℝ) := by
  have hinner : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => c * s + d) K t (c • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)) :=
    (((hasFDerivAt_id t).const_smul c).add_const d).hasFDerivWithinAt.hasMFDerivWithinAt
  have hcomp := hγ.hasMFDerivWithinAt.comp t hinner hmap
  have hh := congrArg
    (fun A : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace I (γ (c * t + d)) => A (1 : ℝ))
    (hcomp.mfderivWithin hK.uniqueMDiffWithinAt)
  change (mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ fun s : ℝ => c * s + d) K t (1 : ℝ) : E) =
    c • (mfderivWithin 𝓘(ℝ, ℝ) I γ J (c * t + d) (1 : ℝ) : E)
  exact hh.trans ((mfderivWithin 𝓘(ℝ, ℝ) I γ J (c * t + d)).map_smul c (1 : ℝ))

end DifferentialGeometry.Geometry
