import DifferentialGeometry.Geometry.Metric.Construction.TensorBumpExtension
import DifferentialGeometry.Geometry.TensorField.Coordinates.Derivative
import DifferentialGeometry.Geometry.TensorField.Evaluation
import DifferentialGeometry.Geometry.Bundle.Section.BumpTimeExtension
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.RawRestriction

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance bumpTimeC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem exists_tensor_bump_time_tower (U : TopologicalSpace.Opens M) (r : ℕ)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := U) (n := ∞) r)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ (U : Set M))
    (J : Set ℝ) (hA : ∀ q t, t ∈ J → ∀ x : U,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) J t) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r,
      (∀ q t, ∀ x : M, ∀ hx : x ∈ U, ∀ v : Fin r → TangentSpace I x,
        B q t x v = χ x * A q t ⟨x, hx⟩ v) ∧
      (∀ q t, ∀ x : M, x ∉ U → B q t x = 0) ∧
      ∀ q t, t ∈ J → ∀ x : M, HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) J t := by
  classical
  let R : ℕ → ℝ → (x : M) → Tensor0SSpace r I x :=
    fun q t x => if hx : x ∈ U then A q t ⟨x, hx⟩ else 0
  have hRmem : ∀ q t (x : M) (hx : x ∈ U), R q t x = A q t ⟨x, hx⟩ :=
    fun q t x hx => dite_eq_left hx
  have hRsmooth : ∀ q t, ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (fun x : M => (⟨x, R q t x⟩ :
        TotalSpace (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x))) U := by
    intro q t x hx
    exact (DifferentialGeometry.CheegerGromovCompactness.raw_contMDiffAt_of_open_tensor
      U r (R q t) (A q t) (fun y v => by
        rw [hRmem q t (y : M) y.2]
        rfl) ⟨x, hx⟩).contMDiffWithinAt
  have hRderiv : ∀ q t, t ∈ J → ∀ x : M,
      HasDerivWithinAt (fun s => R q s x) (R (q + 1) t x) J t := by
    intro q t ht x
    by_cases hx : x ∈ U
    · let basis := Module.finBasis ℝ (TangentSpace I x)
      apply tensor0S_hasDerivWithinAt_of_components basis
      intro slots
      let v : Fin r → TangentSpace I x := fun k => basis (slots k)
      change HasDerivWithinAt (fun s => R q s x v) (R (q + 1) t x v) J t
      have hd := (tensor0SEvalCLM (I := I) (M := U) (x := ⟨x, hx⟩) v).hasFDerivAt.comp_hasDerivWithinAt
        t (hA q t ht ⟨x, hx⟩)
      have hv : HasDerivWithinAt (fun s => A q s ⟨x, hx⟩ v) (A (q + 1) t ⟨x, hx⟩ v) J t := hd
      have h1 : (fun s => R q s x v) = fun s => A q s ⟨x, hx⟩ v := by
        funext s
        exact congrArg (fun z => z v) (hRmem q s x hx)
      have h2 : R (q + 1) t x v = A (q + 1) t ⟨x, hx⟩ v :=
        congrArg (fun z => z v) (hRmem (q + 1) t x hx)
      rw [h1, h2]
      exact hv
    · have hzero : ∀ (j : ℕ) (s : ℝ), R j s x = 0 := fun j s => dite_eq_right hx
      refine HasDerivWithinAt.congr
        (HasDerivWithinAt.congr_deriv
          (hasDerivWithinAt_const (c := (0 : Tensor0SSpace r I x)) (s := J) (x := t))
          (hzero (q + 1) t).symm) ?_ ?_
      · intro s _
        exact hzero q s
      · exact hzero q t
  obtain ⟨B, hBsm, hBmem, hBout, hBderiv⟩ :=
    ContMDiffSection.exists_time_deriv_eq_smul_on_open_of_tsupport_subset
      (I := I) (F := Tensor0SModel r ℝ E) (V := fun x : M => Tensor0SSpace r I x)
      (totalSpaceTopology := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r)
      (fiberBundle := tensor0SBundleFiber (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r)
      (vectorBundle := tensor0SBundle_vector (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r)
      (n := ∞) U R hRsmooth χ hχ hsupp J (fun q t ht x hx => hRderiv q t ht x)
  refine ⟨fun q t => ⟨B q t, hBsm q t⟩, ?_, ?_, ?_⟩
  · intro q t x hx v
    change B q t x v = χ x * A q t ⟨x, hx⟩ v
    have h1 : B q t x = χ x • R q t x := hBmem q t x hx
    rw [h1, Tensor0SSpace.smul_apply, smul_eq_mul]
    congr 1
    exact congrArg (fun z => z v) (hRmem q t x hx)
  · intro q t x hx
    exact hBout q t x hx
  · exact hBderiv

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
