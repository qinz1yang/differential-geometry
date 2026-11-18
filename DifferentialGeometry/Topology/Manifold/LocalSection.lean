module

public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E F HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

theorem exists_continuousOn_section_of_surjective_mvfderiv {f : M → F} {p : M}
    (hp : I.IsInteriorPoint p) (hf : ContMDiffAt I 𝓘(ℝ, F) 1 f p)
    (hs : Surjective (mvfderiv I f p)) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V : Set F, IsOpen V ∧ f p ∈ V ∧ ∃ s : F → M, ContinuousOn s V ∧
      ∀ y ∈ V, s y ∈ N ∧ f (s y) = y := by
  have hrange : range I ∈ 𝓝 (extChartAt I p p) := range_mem_nhds_isInteriorPoint hp
  have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_of_superset (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hp)) interior_subset
  have hgc : ContDiffAt ℝ 1 (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p) := by
    have h := (contMDiffAt_iff.mp hf).2
    exact h.contDiffAt hrange
  have hmd : MDifferentiableAt I 𝓘(ℝ, F) f p := hf.mdifferentiableAt one_ne_zero
  have hsg : Surjective (fderiv ℝ (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) := by
    have h := hs
    rw [hmd.mvfderiv, fderivWithin_of_mem_nhds hrange] at h
    exact h
  have hN' : (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' N ∈ 𝓝 (extChartAt I p p) := by
    refine inter_mem htarget ?_
    refine (continuousAt_extChartAt_symm p).preimage_mem_nhds ?_
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hN
  obtain ⟨V, hV, hVp, s, hsc, hspec⟩ :=
    DifferentialGeometry.Analysis.exists_continuousOn_section_of_surjective_fderiv hgc hsg hN'
  have hfp : f ((extChartAt I p).symm (extChartAt I p p)) = f p := by
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
  refine ⟨V, hV, hfp ▸ hVp, fun y => (extChartAt I p).symm (s y), ?_, fun y hy => ?_⟩
  · exact (continuousOn_extChartAt_symm p).comp hsc fun y hy => (hspec y hy).1.1
  · exact ⟨(hspec y hy).1.2, (hspec y hy).2⟩


theorem exists_continuousOn_section_of_ne_zero_mvfderiv {t : M → ℝ} {p : M} (hp : I.IsInteriorPoint p)
    (ht : ContMDiffAt I 𝓘(ℝ, ℝ) 1 t p) (hne : mvfderiv I t p ≠ 0) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V : Set ℝ, IsOpen V ∧ t p ∈ V ∧ ∃ s : ℝ → M, ContinuousOn s V ∧
      ∀ y ∈ V, s y ∈ N ∧ t (s y) = y := by
  refine DifferentialGeometry.Topology.Manifold.exists_continuousOn_section_of_surjective_mvfderiv hp ht ?_ hN
  obtain ⟨v, hv⟩ : ∃ v, mvfderiv I t p v ≠ 0 := by
    by_contra h
    exact hne (ContinuousLinearMap.ext fun v => by_contra fun hv => h ⟨v, hv⟩)
  intro y
  refine ⟨(y / mvfderiv I t p v) • v, ?_⟩
  rw [map_smul]
  change y / mvfderiv I t p v * mvfderiv I t p v = y
  field_simp

theorem exists_continuousOn_section_of_surjective_pair {u t : M → ℝ} {p : M} (hp : I.IsInteriorPoint p)
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) 1 u p) (ht : ContMDiffAt I 𝓘(ℝ, ℝ) 1 t p)
    (hs : Surjective fun v : TangentSpace I p => (mvfderiv I u p v, mvfderiv I t p v))
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (u p, t p) ∈ V ∧ ∃ s : ℝ × ℝ → M, ContinuousOn s V ∧
      ∀ y ∈ V, s y ∈ N ∧ u (s y) = y.1 ∧ t (s y) = y.2 := by
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) 1 (fun x => (u x, t x)) p := hu.prodMk_space ht
  have hmu : MDifferentiableAt I 𝓘(ℝ, ℝ) u p := hu.mdifferentiableAt one_ne_zero
  have hmt : MDifferentiableAt I 𝓘(ℝ, ℝ) t p := ht.mdifferentiableAt one_ne_zero
  have hpair : ∀ v : TangentSpace I p,
      mvfderiv I (fun x => (u x, t x)) p v = (mvfderiv I u p v, mvfderiv I t p v) := by
    intro v
    have hP : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (fun x => (u x, t x)) p := hmu.prodMk_space hmt
    have h1 := DifferentialGeometry.Analysis.mvfderiv_clm_comp (Iint := I)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) hP v
    have h2 := DifferentialGeometry.Analysis.mvfderiv_clm_comp (Iint := I)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) hP v
    exact Prod.ext h1.symm h2.symm
  have hsurj : Surjective (mvfderiv I (fun x => (u x, t x)) p) := by
    intro w
    obtain ⟨v, hv⟩ := hs w
    exact ⟨v, (hpair v).trans hv⟩
  obtain ⟨V, hV, hVp, s, hsc, hspec⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_continuousOn_section_of_surjective_mvfderiv hp hf hsurj hN
  refine ⟨V, hV, hVp, s, hsc, fun y hy => ⟨(hspec y hy).1, ?_, ?_⟩⟩
  · exact congrArg Prod.fst (hspec y hy).2
  · exact congrArg Prod.snd (hspec y hy).2

end DifferentialGeometry.Topology.Manifold
