module

public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Immersion
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E F H H' M N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace H] [TopologicalSpace H']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
variable [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

theorem mfderiv_comp_open_val (U : Opens N) (f : M → U)
    (hf : ContMDiff I J ∞ f) (x : M) :
    mfderiv I J (Subtype.val ∘ f) x = mfderiv I J f x := by
  have h := mfderiv_comp x
    ((contMDiff_subtype_val (I := J) (U := U) (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [DifferentialGeometry.mfderiv_subtype_val] at h
  exact h

theorem mfderiv_restrict_open (U : Opens M) (f : M → N)
    (hf : ContMDiff I J ∞ f) (x : U) :
    mfderiv I J (f ∘ (Subtype.val : U → M)) x = mfderiv I J f x.val := by
  have h := mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp))
  rw [DifferentialGeometry.mfderiv_subtype_val] at h
  exact h

theorem mfderiv_injective_of_subtype
    (D : Opens M) (f : M → N) (y : D)
    (hf : MDifferentiableAt I J f y.1)
    (h : Function.Injective (mfderiv I J (fun x : D => f x.1) y)) :
    Function.Injective (mfderiv I J f y.1) := by
  have hv := DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := I) D y
  let e := hv.mfderivToContinuousLinearEquiv (by decide)
  have hcomp : mfderiv I J (fun x : D => f x.1) y =
      (mfderiv I J f y.1).comp (mfderiv I I (Subtype.val : D → M) y) :=
    mfderiv_comp y hf (hv.mdifferentiableAt (by decide))
  intro v1 v2 hv12
  have h1 : (mfderiv I I (Subtype.val : D → M) y) (e.symm v1) = v1 := e.apply_symm_apply v1
  have h2 : (mfderiv I I (Subtype.val : D → M) y) (e.symm v2) = v2 := e.apply_symm_apply v2
  have := h (a₁ := e.symm v1) (a₂ := e.symm v2) (by
    rw [hcomp]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [h1, h2]; exact hv12)
  rw [← h1, ← h2, this]

theorem injective_mfderiv_of_open_embedding
    (f : M → N) (U : Opens M)
    (hF : ContMDiffOn I J ∞ f U)
    (hemb : _root_.Manifold.IsSmoothEmbedding I J ∞ (fun x : U => f x)) :
    ∀ y ∈ U, Function.Injective (mfderiv I J f y) := by
  intro y hy v w hvw
  have h0 := hemb.isImmersion.mfderiv_injective (by simp) (⟨y, hy⟩ : U)
  apply h0
  have hfd : MDifferentiableAt I J f y :=
    (hF.contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt (by decide)
  have hsub : MDifferentiableAt I I (Subtype.val : U → M) (⟨y, hy⟩ : U) :=
    ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hcomp : mfderiv I J (fun z : U => f z) (⟨y, hy⟩ : U) =
      (mfderiv I J f y).comp (mfderiv I I (Subtype.val : U → M) (⟨y, hy⟩ : U)) :=
    mfderiv_comp (⟨y, hy⟩ : U) hfd hsub
  have hval : ∀ v : TangentSpace I (⟨y, hy⟩ : U),
      mfderiv I J (fun z : U => f z) (⟨y, hy⟩ : U) v = mfderiv I J f y v := by
    intro v
    rw [hcomp, ContinuousLinearMap.comp_apply,
      DifferentialGeometry.mfderiv_subtype_val_apply]
  exact (hval v).trans (hvw.trans (hval w).symm)

end DifferentialGeometry.Topology.Manifold
