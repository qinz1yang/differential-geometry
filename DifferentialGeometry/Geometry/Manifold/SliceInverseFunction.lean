module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import DifferentialGeometry.Topology.Manifold.ImmersionInterior
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold TopologicalSpace
open DifferentialGeometry.Topology.Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

theorem exists_mem_slice_image_of_injective_mfderiv
    {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
    (Theta : ℝ × M → D) (U : Opens (ℝ × M))
    (hTheta : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ Theta U)
    {sigma : ℝ} {x : M} (hx : (sigma, x) ∈ U)
    (hinj : Function.Injective (mfderiv I I (fun y => Theta (sigma, y)) x))
    {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 (sigma, x), ∃ y ∈ V, (sigma, y) ∈ U ∧ Theta (sigma, y) = Theta q := by
  classical
  let W : Opens M := ⟨(fun y : M => (sigma, y)) ⁻¹' (U : Set (ℝ × M)),
    U.isOpen.preimage (continuous_const.prodMk continuous_id)⟩
  have hxW : x ∈ W := hx
  have hsl : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (sigma, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hsliceOn : ContMDiffOn I I ∞ (fun y : M => Theta (sigma, y)) W :=
    hTheta.comp (hsl.contMDiffOn.mono (fun y _ => Set.mem_univ y)) (fun y hy => hy)
  have hslice : ContMDiff I I ∞ (fun y : W => Theta (sigma, y)) := by
    intro y
    exact (hsliceOn.contMDiffAt (W.isOpen.mem_nhds y.2)).comp y
      (contMDiff_subtype_val (I := I) (U := W) y)
  have hsliceAt : ContMDiffAt I I ∞ (fun y : M => Theta (sigma, y)) x :=
    hsliceOn.contMDiffAt (W.isOpen.mem_nhds hxW)
  have hsub : MDifferentiableAt I I (Subtype.val : W → M) ⟨x, hxW⟩ :=
    (contMDiff_subtype_val (I := I) (U := W)).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hcomp := mfderiv_comp (I := I) (I' := I) (I'' := I) (⟨x, hxW⟩ : W)
    (hsliceAt.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)) hsub
  have hinj' : Function.Injective
      (mfderiv I I (fun y : W => Theta (sigma, y)) ⟨x, hxW⟩) := by
    intro a b hab
    change mfderiv I I ((fun y : M => Theta (sigma, y)) ∘ (Subtype.val : W → M))
        ⟨x, hxW⟩ a = mfderiv I I ((fun y : M => Theta (sigma, y)) ∘
          (Subtype.val : W → M)) ⟨x, hxW⟩ b at hab
    rw [hcomp] at hab
    simp only [ContinuousLinearMap.comp_apply] at hab
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := I) W ⟨x, hxW⟩ a,
      DifferentialGeometry.mfderiv_subtype_val_apply (I := I) W ⟨x, hxW⟩ b] at hab
    exact hinj hab
  have hloc := isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv
    (I := I) (J := I) hslice (BoundarylessManifold.isInteriorPoint (I := I)) rfl hinj'
  let L := hloc.localInverse
  have hLx : (L (Theta (sigma, x)) : W) = ⟨x, hxW⟩ :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hLxM : (L (Theta (sigma, x)) : M) = x := congrArg Subtype.val hLx
  have hLcont : ContinuousAt (fun y : D => (L y : M)) (Theta (sigma, x)) :=
    continuous_subtype_val.continuousAt.comp hloc.continuousAt_localInverse
  have hVpre : (fun y : D => (L y : M)) ⁻¹' V ∈ 𝓝 (Theta (sigma, x)) := by
    apply hLcont.preimage_mem_nhds
    rw [hLxM]
    exact hV
  have hLsource : L.source ∈ 𝓝 (Theta (sigma, x)) :=
    hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
  have hTheta_cont : ContinuousAt Theta (sigma, x) :=
    (hTheta.contMDiffAt (U.isOpen.mem_nhds hx)).continuousAt
  filter_upwards [hTheta_cont.preimage_mem_nhds hLsource,
    hTheta_cont.preimage_mem_nhds hVpre] with q hqsrc hqV
  refine ⟨(L (Theta q) : M), hqV, (L (Theta q)).2, ?_⟩
  exact hloc.localInverse_right_inv hqsrc

end DifferentialGeometry.Geometry
