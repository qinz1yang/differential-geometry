module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Topology.Manifold.Orientation

public section

open Bundle Manifold Set
open scoped Bundle Manifold Topology

namespace ContinuousOn

variable {E F H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace X]

theorem mfderiv_apply_tangentFamily {O : Set M} {G : M → F} {S : Set X}
    {φ : X → M} {v : (y : X) → TangentSpace I (φ y)}
    (hO : IsOpen O) (hG : ContMDiffOn I 𝓘(ℝ, F) 1 G O)
    (hφO : MapsTo φ S O)
    (hv : ContinuousOn (fun y : X => (⟨φ y, v y⟩ : TangentBundle I M)) S) :
    ContinuousOn (fun y : X => mfderiv I 𝓘(ℝ, F) G (φ y) (v y)) S := by
  have h1 := hG.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn
  have h2 : ContinuousOn (fun y : X => tangentMapWithin I 𝓘(ℝ, F) G O
      (⟨φ y, v y⟩ : TangentBundle I M)) S :=
    h1.comp hv (fun y hy => hφO hy)
  have h3 : ContinuousOn (fun y : X => (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, F) (tangentMapWithin I 𝓘(ℝ, F) G O
      (⟨φ y, v y⟩ : TangentBundle I M))).2) S :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp_continuousOn h2)
  refine h3.congr fun y hy => ?_
  change _ = ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F))
    (tangentMapWithin I 𝓘(ℝ, F) G O (⟨φ y, v y⟩ : TangentBundle I M))).2
  rw [tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn _ (hφO hy))
    ((hG.contMDiffAt (hO.mem_nhds (hφO hy))).mdifferentiableAt (by simp))]
  rfl

end ContinuousOn

namespace ContMDiffOn

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem continuousOn_mfderiv_apply {r : F → M} {U : Set F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I 1 r U) (hU : IsOpen U) (v : G) :
    ContinuousOn (fun q : F × (G →L[ℝ] F) =>
      TotalSpace.mk' E (r q.1) (mfderiv 𝓘(ℝ, F) I r q.1 (q.2 v))) (Prod.fst ⁻¹' U) := by
  have ht := hr.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn
  have hv : Continuous (fun q : F × (G →L[ℝ] F) =>
      (TotalSpace.mk' F q.1 (q.2 v) : TangentBundle 𝓘(ℝ, F) F)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.clm_apply continuous_const))
  have hcomp := ht.comp hv.continuousOn (fun q (hq : q ∈ Prod.fst ⁻¹' U) => hq)
  apply hcomp.congr
  intro q hq
  dsimp only [Function.comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hq)]

end ContMDiffOn

section

noncomputable section

open Function
open scoped ContDiff

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffOn_source_tangentMapWithin {r : V → M} {U : Set V}
    {m n : WithTop ℕ∞} (hU : UniqueDiffOn ℝ U)
    (hr : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) n r U) (hmn : m + 1 ≤ n) :
    ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) m
      (fun p : V × V =>
        TotalSpace.mk' E (r p.1) (mfderivWithin 𝓘(ℝ, V) 𝓘(ℝ, E) r U p.1 p.2)) (U ×ˢ univ) := by
  have htr := hr.contMDiffOn_tangentMapWithin hmn hU.uniqueMDiffOn
  have hv : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) m
      (fun p : V × V => (TotalSpace.mk' V p.1 p.2 : TangentBundle 𝓘(ℝ, V) V)) := by
    intro p
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_fst, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_snd : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) m
        (fun q : V × V => q.2) p)
  exact htr.comp hv.contMDiffOn (fun p hp => hp.1)

theorem contMDiffOn_source_partialWithin {r : V → M} {U : Set V}
    {m n : WithTop ℕ∞} (hU : UniqueDiffOn ℝ U)
    (hr : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) n r U) (hmn : m + 1 ≤ n) (v : V) :
    ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) m
      (fun z => TotalSpace.mk' E (r z) (mfderivWithin 𝓘(ℝ, V) 𝓘(ℝ, E) r U z v)) U :=
  (contMDiffOn_source_tangentMapWithin hU hr hmn).comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hz => ⟨hz, mem_univ _⟩)

theorem continuous_tangentFibre_real :
    Continuous fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ => (v.2 : ℝ) :=
  continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous

theorem tangentChartEquiv_plane (p x : ℂ)
    (hx : x ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) p).baseSet) :
    tangentChartEquiv 𝓘(ℝ, ℂ) ℂ p x hx = LinearEquiv.refl ℝ ℂ := by
  apply LinearEquiv.ext
  intro v
  have h1 := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) p) hx v
  rw [TangentBundle.continuousLinearMapAt_model_space] at h1
  exact h1.symm

end DifferentialGeometry.Geometry

end

end
