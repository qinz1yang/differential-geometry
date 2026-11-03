module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Bundle

open scoped Manifold Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
  [(x : M) → TopologicalSpace (V x)] [(x : M) → AddCommGroup (V x)]
  [(x : M) → Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {W : M → Type*} [TopologicalSpace (Bundle.TotalSpace G W)]
  [(x : M) → TopologicalSpace (W x)] [(x : M) → AddCommGroup (W x)]
  [(x : M) → Module ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {n : WithTop ℕ∞} {s : Set M}

theorem contMDiff_section_iff_comp_continuousLinearEquiv
  (φ : ∀ x, V x ≃L[ℝ] W x)
  (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
    (fun x => TotalSpace.mk' (F →L[ℝ] G)
      (E := fun x => V x →L[ℝ] W x) x (φ x)) s)
  (hφinv : ContMDiffOn I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
    (fun x => TotalSpace.mk' (G →L[ℝ] F)
      (E := fun x => W x →L[ℝ] V x) x ((φ x).symm)) s)
  (u : Π x : M, V x) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F (E := V) x (u x)) s ↔
    ContMDiffOn I (I.prod 𝓘(ℝ, G)) n
      (fun x => TotalSpace.mk' G (E := W) x (φ x (u x))) s := by
  constructor
  · intro hu
    exact (hφ.clm_bundle_apply hu).congr fun x _ => rfl
  · intro hu
    refine (hφinv.clm_bundle_apply hu).congr fun x _ => ?_
    simp


theorem contMDiffAt_section_iff_comp_continuousLinearEquiv
    {x : M} (φ : ∀ x, V x ≃L[ℝ] W x)
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x => TotalSpace.mk' (F →L[ℝ] G)
        (E := fun x => V x →L[ℝ] W x) x (φ x)) x)
    (hφinv : ContMDiffAt I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
      (fun x => TotalSpace.mk' (G →L[ℝ] F)
        (E := fun x => W x →L[ℝ] V x) x ((φ x).symm)) x)
    (u : Π x : M, V x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F (E := V) x (u x)) x ↔
    ContMDiffAt I (I.prod 𝓘(ℝ, G)) n
      (fun x => TotalSpace.mk' G (E := W) x (φ x (u x))) x := by
  constructor
  · intro hu
    simpa using hφ.clm_bundle_apply hu
  · intro hu
    refine (hφinv.clm_bundle_apply hu).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp

theorem mdifferentiableAt_section_iff_comp_continuousLinearEquiv
    {x : M} (φ : ∀ x, V x ≃L[ℝ] W x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun x => TotalSpace.mk' (F →L[ℝ] G)
        (E := fun x => V x →L[ℝ] W x) x (φ x)) x)
    (hφinv : MDifferentiableAt I (I.prod 𝓘(ℝ, G →L[ℝ] F))
      (fun x => TotalSpace.mk' (G →L[ℝ] F)
        (E := fun x => W x →L[ℝ] V x) x ((φ x).symm)) x)
    (u : Π x : M, V x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun x => TotalSpace.mk' F (E := V) x (u x)) x ↔
    MDifferentiableAt I (I.prod 𝓘(ℝ, G))
      (fun x => TotalSpace.mk' G (E := W) x (φ x (u x))) x := by
  constructor
  · intro hu
    simpa using hφ.clm_bundle_apply hu
  · intro hu
    simpa using hφinv.clm_bundle_apply hu

theorem contMDiffAt_model_iff_comp_continuousLinearEquiv
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : M → F) (x : M) :
    ContMDiffAt I 𝓘(ℝ, F) n f x ↔
    ContMDiffAt I 𝓘(ℝ, G) n (fun y => e (f y)) x := by
  constructor
  · intro hf
    exact e.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hf
  · intro hf
    refine (e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hf).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp

theorem mdifferentiableAt_model_iff_comp_continuousLinearEquiv
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : M → F) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, F) f x ↔
    MDifferentiableAt I 𝓘(ℝ, G) (fun y => e (f y)) x := by
  constructor
  · intro hf
    exact e.toContinuousLinearMap.mdifferentiable.mdifferentiableAt.comp x hf
  · intro hf
    exact (e.symm.toContinuousLinearMap.mdifferentiable.mdifferentiableAt.comp x hf).congr_of_eventuallyEq
      (by filter_upwards with y; simp)

theorem contMDiffOn_continuousLinearEquiv_symm
    [CompleteSpace F]
    (φ : ∀ x, V x ≃L[ℝ] W x)
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x => TotalSpace.mk' (F →L[ℝ] G)
        (E := fun x => V x →L[ℝ] W x) x (φ x)) s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
      (fun x => TotalSpace.mk' (G →L[ℝ] F)
        (E := fun x => W x →L[ℝ] V x) x ((φ x).symm)) s := by
  intro x₀ hx₀
  have hφ_at := hφ x₀ hx₀
  rw [contMDiffWithinAt_hom_bundle] at hφ_at
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_id, ?_⟩
  let Fcoord : M → F →L[ℝ] G :=
    fun x => ContinuousLinearMap.inCoordinates F V G W x₀ x x₀ x (φ x)
  let Gcoord : M → G →L[ℝ] F :=
    fun x => ContinuousLinearMap.inCoordinates G W F V x₀ x x₀ x ((φ x).symm)
  have hF : ContMDiffWithinAt I 𝓘(ℝ, F →L[ℝ] G) n Fcoord s x₀ := hφ_at.2
  have hV : ∀ᶠ x in 𝓝[s] x₀,
      x ∈ (trivializationAt F V x₀).baseSet :=
    (trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀) |> Filter.Eventually.filter_mono nhdsWithin_le_nhds
  have hW : ∀ᶠ x in 𝓝[s] x₀,
      x ∈ (trivializationAt G W x₀).baseSet :=
    (trivializationAt G W x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt G W x₀) |> Filter.Eventually.filter_mono nhdsWithin_le_nhds
  have hG_eq : Gcoord =ᶠ[𝓝[s] x₀] fun x => (Fcoord x).inverse := by
    filter_upwards [hV, hW] with x hxV hxW
    dsimp only [Fcoord, Gcoord]
    rw [ContinuousLinearMap.inCoordinates_eq hxV hxW,
      ContinuousLinearMap.inCoordinates_eq hxW hxV]
    refine (ContinuousLinearMap.inverse_eq ?_ ?_).symm
    · ext v
      simp [Trivialization.symm_apply_apply_mk _ hxV,
        Trivialization.apply_mk_symm _ hxW,
        ContinuousLinearEquiv.apply_symm_apply]
    · ext v
      simp [Trivialization.symm_apply_apply_mk _ hxW,
        Trivialization.apply_mk_symm _ hxV,
        ContinuousLinearEquiv.symm_apply_apply]
  have hInv : (Fcoord x₀).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := Gcoord x₀) ?_ ?_
    · dsimp only [Fcoord, Gcoord]
      rw [ContinuousLinearMap.inCoordinates_eq
          (mem_baseSet_trivializationAt F V x₀)
          (mem_baseSet_trivializationAt G W x₀),
        ContinuousLinearMap.inCoordinates_eq
          (mem_baseSet_trivializationAt G W x₀)
          (mem_baseSet_trivializationAt F V x₀)]
      ext v
      simp [Trivialization.symm_apply_apply_mk _
          (mem_baseSet_trivializationAt F V x₀),
        Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt G W x₀),
        ContinuousLinearEquiv.apply_symm_apply]
    · dsimp only [Fcoord, Gcoord]
      rw [ContinuousLinearMap.inCoordinates_eq
          (mem_baseSet_trivializationAt F V x₀)
          (mem_baseSet_trivializationAt G W x₀),
        ContinuousLinearMap.inCoordinates_eq
          (mem_baseSet_trivializationAt G W x₀)
          (mem_baseSet_trivializationAt F V x₀)]
      ext v
      simp [Trivialization.symm_apply_apply_mk _
          (mem_baseSet_trivializationAt G W x₀),
        Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F V x₀),
        ContinuousLinearEquiv.symm_apply_apply]
  have hGinv : ContMDiffWithinAt I 𝓘(ℝ, G →L[ℝ] F) n
      (fun x => (Fcoord x).inverse) s x₀ := by
    simpa [Function.comp_def] using
      (hInv.contDiffAt_map_inverse (n := n)).comp_contMDiffWithinAt hF
  exact hGinv.congr_of_eventuallyEq hG_eq (hG_eq.self_of_nhdsWithin hx₀)

end DifferentialGeometry
