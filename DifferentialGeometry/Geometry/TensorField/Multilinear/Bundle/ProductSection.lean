module

public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.ModelProduct

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Tensor
namespace Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

omit [IsManifold IP ∞ P] in
theorem contMDiffOn_tensor0SProduct_section
    {b : P → M} (hb : ContMDiff IP I ∞ b) {p q : ℕ}
    (Y : ∀ x : P, Tensor0SBundle.Tensor0SSpace p I (b x))
    (K : ∀ x : P, Tensor0SBundle.Tensor0SSpace q I (b x))
    {s : Set P}
    (hY : ContMDiffOn IP (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel p ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace p I z) (b x) (Y x)) s)
    (hK : ContMDiffOn IP (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel q ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel q ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace q I z) (b x) (K x)) s) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (p + q) ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (p + q) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (p + q) I z) (b x)
        (Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := b x)
          (_root_.Bundle.continuousMultilinearMap.modelProduct p q
            (Tensor0SBundle.Tensor0SSpace.toModel (Y x))
            (Tensor0SBundle.Tensor0SSpace.toModel (K x))))) s := by
  classical
  intro p₀ hp₀
  let x₀ := b p₀
  rw [_root_.Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨(hb p₀).contMDiffWithinAt, ?_⟩
  let eY := trivializationAt (Tensor0SBundle.Tensor0SModel p ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace p I z) x₀
  let eK := trivializationAt (Tensor0SBundle.Tensor0SModel q ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace q I z) x₀
  let eT := trivializationAt (Tensor0SBundle.Tensor0SModel (p + q) ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace (p + q) I z) x₀
  have hY' := (_root_.Bundle.contMDiffWithinAt_totalSpace_iff
    (F := Tensor0SBundle.Tensor0SModel p ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace p I z)).mp (hY p₀ hp₀)
  have hK' := (_root_.Bundle.contMDiffWithinAt_totalSpace_iff
    (F := Tensor0SBundle.Tensor0SModel q ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace q I z)).mp (hK p₀ hp₀)
  have hCombine : ContMDiffWithinAt IP 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (p + q) ℝ E) ∞
      (fun x : P => ((_root_.Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) p q)
        ((eY ⟨b x, Y x⟩).2)) ((eK ⟨b x, K x⟩).2)) s p₀ :=
    ((contMDiffWithinAt_const (c := _root_.Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) p q)).clm_apply
      hY'.2).clm_apply hK'.2
  have hpointwise : ∀ x : P, b x ∈ eT.baseSet →
      (eT ⟨b x, Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := b x)
        (_root_.Bundle.continuousMultilinearMap.modelProduct p q
          (Tensor0SBundle.Tensor0SSpace.toModel (Y x))
          (Tensor0SBundle.Tensor0SSpace.toModel (K x)))⟩).2 =
      ((_root_.Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) p q)
        ((eY ⟨b x, Y x⟩).2)) ((eK ⟨b x, K x⟩).2) := by
    intro x hx
    apply ContinuousMultilinearMap.ext
    intro v
    rw [_root_.Bundle.continuousMultilinearMap.modelProductL_apply,
      _root_.Bundle.continuousMultilinearMap.modelProduct_apply]
    set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ (b x) with hsymmL
    change (Tensor0SBundle.Tensor0SSpace.toModel (Y x))
        (fun i => symmL ((v ∘ Fin.castAdd q) i)) *
      (Tensor0SBundle.Tensor0SSpace.toModel (K x))
        (fun i => symmL ((v ∘ Fin.natAdd p) i)) =
      (_root_.Bundle.continuousMultilinearMap.modelProduct p q
        (Tensor0SBundle.Tensor0SSpace.toModel (Y x))
        (Tensor0SBundle.Tensor0SSpace.toModel (K x))) (fun i => symmL (v i))
    rfl
  refine hCombine.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ x : P in nhdsWithin p₀ s, b x ∈ eT.baseSet :=
      hb.continuous.continuousWithinAt.eventually
        (eT.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with x hx
    exact hpointwise x hx
  · exact hpointwise p₀ (by
      rw [show eT = trivializationAt (Tensor0SBundle.Tensor0SModel (p + q) ℝ E)
        (fun z : M => Tensor0SBundle.Tensor0SSpace (p + q) I z) x₀ from rfl]
      rw [show x₀ = b p₀ from rfl]
      exact mem_baseSet_trivializationAt _ _ (b p₀))

end Bundle
end Tensor
end DifferentialGeometry
