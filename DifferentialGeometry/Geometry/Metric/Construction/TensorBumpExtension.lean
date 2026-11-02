import DifferentialGeometry.Geometry.Metric.Construction.BumpExtension
import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Evaluation
import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.OpenRestriction
import DifferentialGeometry.Geometry.Bundle.Section.SectionBumpExtension

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance tensorBumpC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem exists_tensor_bump_extension (U : TopologicalSpace.Opens M) (r : ℕ)
    (A : Tensor0SField (I := I) (M := U) (n := ∞) r)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ (U : Set M)) :
    ∃ B : Tensor0SField (I := I) (M := M) (n := ∞) r,
      (∀ x : M, ∀ hx : x ∈ U, ∀ v : Fin r → TangentSpace I x,
        B x v = χ x * A ⟨x, hx⟩ v) ∧
      ∀ x : M, x ∉ U → B x = 0 := by
  classical
  let l : (x : M) → Tensor0SSpace r I x :=
    fun x => if hx : x ∈ U then A ⟨x, hx⟩ else 0
  have hl : ∀ x : U, l (x : M) = A x := fun x => dite_eq_left x.property
  let _ := tensor0SBundleTopology (𝕜 := ℝ) (I := I) (M := M) r
  have hl_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (fun x : M => (⟨x, l x⟩ : TotalSpace (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x))) (U : Set M) := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_section]
    let xu : U := ⟨x, hx⟩
    have hA := A.contMDiff.contMDiffAt (x := xu)
    rw [contMDiffAt_section] at hA
    apply (contMDiffAt_subtype_iff (U := U) (x := xu)).mp
    apply hA.congr_of_eventuallyEq
    have hnb : {y : U | (y : M) ∈ (chartAt H x).source} ∈ 𝓝 xu :=
      ((chartAt H x).open_source.preimage continuous_subtype_val).mem_nhds
        (mem_chart_source H x)
    filter_upwards [hnb] with y hy
    rw [hl]
    exact (tensor0SModelAt_opens r xu y hy (A y)).symm
  obtain ⟨B, hBsm, hBmem, hBout⟩ :=
    ContMDiffSection.exists_eq_smul_on_open_of_tsupport_subset
      (I := I) (F := Tensor0SModel r ℝ E) (V := fun x : M => Tensor0SSpace r I x)
      (n := ∞) (U : Set M) U.isOpen l hl_smooth χ hχ hsupp
  refine ⟨⟨B, hBsm⟩, ?_, ?_⟩
  · intro x hx v
    change B x v = χ x * A ⟨x, hx⟩ v
    have h1 : B x = χ x • l x := hBmem x hx
    rw [h1, Tensor0SSpace.smul_apply, smul_eq_mul]
    congr 1
    exact congrArg (fun z => z v) (hl ⟨x, hx⟩)
  · intro x hx
    exact hBout x hx

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
