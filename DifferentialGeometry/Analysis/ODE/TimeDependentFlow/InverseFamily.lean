module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import DifferentialGeometry.Geometry.Bundle.VectorField.Pushforward

@[expose] public section

section

namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


@[instance_reducible]
noncomputable def tangentSpaceSeminormedAddCommGroup (x : M) :
    SeminormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (SeminormedAddCommGroup E)

attribute [local instance] tangentSpaceSeminormedAddCommGroup

@[instance_reducible]
noncomputable def tangentSpaceNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

attribute [local instance] tangentSpaceNormedAddCommGroup

@[instance_reducible]
noncomputable def tangentSpaceNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

attribute [local instance] tangentSpaceNormedSpace

@[instance_reducible]
private noncomputable def prodTangentSpaceSeminormedAddCommGroup (q : ℝ × M) :
    SeminormedAddCommGroup (TangentSpace (𝓘(ℝ, ℝ).prod I) q) :=
  inferInstanceAs (SeminormedAddCommGroup (ℝ × E))

attribute [local instance] prodTangentSpaceSeminormedAddCommGroup

@[instance_reducible]
private noncomputable def prodTangentSpaceNormedAddCommGroup (q : ℝ × M) :
    NormedAddCommGroup (TangentSpace (𝓘(ℝ, ℝ).prod I) q) :=
  inferInstanceAs (NormedAddCommGroup (ℝ × E))

attribute [local instance] prodTangentSpaceNormedAddCommGroup

@[instance_reducible]
private noncomputable def prodTangentSpaceNormedSpace (q : ℝ × M) :
    NormedSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod I) q) :=
  inferInstanceAs (NormedSpace ℝ (ℝ × E))

attribute [local instance] prodTangentSpaceNormedSpace

theorem inverseFamily_hasMFDerivWithinAt
    {Φ : ℝ → (M ≃ₘ⟮I, I⟯ M)}
    {W : ℝ → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    {T : ℝ}
    (hΦ : ∀ y : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (Φ s : M → M) y) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(W t ((Φ t : M → M) y)))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hsymm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Φ q.1).symm : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => ((Φ s).symm : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ t).symm (W t)
            (((Φ t).symm : M → M) x))) := by
  intro x t ht
  let y : M := ((Φ t).symm : M → M) x
  have hΨy : (Φ t : M → M) y = x := by
    simp only [y, Diffeomorph.apply_symm_apply]
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)) :=
    isOpen_Ioo.prod isOpen_univ
  have hsymm_at : ContMDiffAt 𝓘(ℝ, ℝ) I ∞
      (fun s : ℝ => ((Φ s).symm : M → M) x) t := by
    have htotal : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => ((Φ q.1).symm : M → M) q.2) (t, x) :=
      hsymm.contMDiffAt
      (hopen.mem_nhds ⟨ht, Set.mem_univ x⟩)
    exact htotal.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have hsymm_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I
      (fun s : ℝ => ((Φ s).symm : M → M) x) t :=
    hsymm_at.mdifferentiableAt (by simp)
  let vΦ : TangentSpace I y :=
    mfderiv 𝓘(ℝ, ℝ) I
      (fun s : ℝ => ((Φ s).symm : M → M) x) t (1 : ℝ)
  let P : ℝ × M → M := fun q => (Φ q.1 : M → M) q.2
  let C : ℝ → ℝ × M := fun s =>
    (s, ((Φ s).symm : M → M) x)
  have hP_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ P (t, y) := by
    exact hjoint.contMDiffAt
      (hopen.mem_nhds ⟨ht, Set.mem_univ y⟩)
  have hP_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I P (t, y) :=
    hP_at.mdifferentiableAt (by simp)
  have hC_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) C t := by
    apply (mdifferentiableAt_id.prodMk hsymm_diff).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun _ => rfl
  have hC_val : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) C t (1 : ℝ) =
      ((1 : ℝ), vΦ) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I)
      (fun s : ℝ => (id s, ((Φ s).symm : M → M) x)) t (1 : ℝ) =
        ((1 : ℝ), vΦ)
    rw [mfderiv_prodMk mdifferentiableAt_id hsymm_diff]
    change ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t) (1 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => ((Φ s).symm : M → M) x) t) (1 : ℝ)) =
        ((1 : ℝ), vΦ)
    rw [mfderiv_id]
    rfl
  have hPC : P ∘ C = (fun _ : ℝ => x) := by
    funext s
    exact (Φ s).apply_symm_apply x
  have htotal_zero :
      mfderiv (𝓘(ℝ, ℝ).prod I) I P (t, y) ((1 : ℝ), vΦ) = 0 := by
    have hCt : C t = (t, y) := rfl
    have hchain := mfderiv_comp_apply t hP_diff hC_diff (1 : ℝ)
    rw [hCt, hC_val] at hchain
    have hchain' :
        mfderiv 𝓘(ℝ, ℝ) I (P ∘ C) t (1 : ℝ) =
          mfderiv (𝓘(ℝ, ℝ).prod I) I P (t, y) ((1 : ℝ), vΦ) :=
      hchain
    calc
      mfderiv (𝓘(ℝ, ℝ).prod I) I P (t, y) ((1 : ℝ), vΦ) =
          mfderiv 𝓘(ℝ, ℝ) I (P ∘ C) t (1 : ℝ) := hchain'.symm
      _ = 0 := by
        rw [hPC, mfderiv_const]
        change (0 : ℝ →L[ℝ] TangentSpace I x) 1 = 0
        rfl
  have htime_has :=
    (hΦ y t ht).hasMFDerivAt (Ici_mem_nhds ht.1)
  have htime :
      mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => P (s, y)) t (1 : ℝ) =
        -(W t ((Φ t : M → M) y)) := by
    rw [show (fun s : ℝ => P (s, y)) =
      (fun s : ℝ => (Φ s : M → M) y) from rfl]
    rw [htime_has.mfderiv]
    change (1 : ℝ) • (-(W t ((Φ t : M → M) y))) =
      -(W t ((Φ t : M → M) y))
    rw [one_smul]
  have hsplit := mfderiv_prod_eq_add_apply hP_diff
    (v := ((1 : ℝ), vΦ))
  have hsum := hsplit.symm.trans htotal_zero
  simp only [P] at hsum
  have htime' :
      mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ s : M → M) y) t (1 : ℝ) =
        -(W t ((Φ t : M → M) y)) := by
    simpa only [P] using htime
  rw [htime'] at hsum
  have hsum' :
      -(W t ((Φ t : M → M) y)) +
          mfderiv I I (Φ t : M → M) y vΦ = 0 := by
    change -(W t ((Φ t : M → M) y)) +
        mfderiv I I (fun z : M => (Φ t : M → M) z) y vΦ = 0
    exact hsum
  have hspace :
      mfderiv I I (Φ t : M → M) y vΦ =
        W t ((Φ t : M → M) y) := by
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, add_comm] using hsum'
  have hinv := DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.mfderiv_symm_self (Φ t) y vΦ
  have hvΦ0 :
      vΦ = mfderiv I I ((Φ t).symm : M → M) ((Φ t : M → M) y)
        (W t ((Φ t : M → M) y)) := by
    rw [← hspace]
    exact hinv.symm
  have hvΦ := hvΦ0
  rw [hΨy] at hvΦ
  have hvPush : vΦ = DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ t).symm (W t)
      (((Φ t).symm : M → M) x) :=
    hvΦ.trans (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (Φ t).symm (W t) x).symm
  have hderiv := hsymm_diff.hasMFDerivAt
  apply (hderiv.congr_mfderiv ?_).hasMFDerivWithinAt
  apply ContinuousLinearMap.ext_ring
  calc
    mfderiv 𝓘(ℝ, ℝ) I
        (fun s : ℝ => ((Φ s).symm : M → M) x) t (1 : ℝ) = vΦ := rfl
    _ = DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ t).symm (W t)
        (((Φ t).symm : M → M) x) := hvPush
    _ = ((1 : ℝ →L[ℝ] ℝ).smulRight
        (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ t).symm (W t)
          (((Φ t).symm : M → M) x))) (1 : ℝ) := by
      simp

end DifferentialGeometry.Analysis.ODE
