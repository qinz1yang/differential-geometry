module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem differentiableAt_of_mem_source {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) {x : E} (hx : x ∈ p.source) :
    DifferentiableAt ℝ p x :=
  ((contMDiffOn_iff_contDiffOn.mp p.contMDiffOn_toFun).contDiffAt
    (p.open_source.mem_nhds hx)).differentiableAt (by simp)

theorem det_fderiv_ne_zero_of_mem_source {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) {x : E}
    (hx : x ∈ p.source) : (fderiv ℝ p x).det ≠ 0 := by
  have hd := differentiableAt_of_mem_source p hx
  have hdi : DifferentiableAt ℝ p.symm (p x) :=
    differentiableAt_of_mem_source p.symm (p.map_source hx)
  have heq : (p.symm ∘ p) =ᶠ[𝓝 x] id := by
    filter_upwards [p.open_source.mem_nhds hx] with y hy
    exact p.left_inv hy
  have hcomp : (fderiv ℝ p.symm (p x)).comp (fderiv ℝ p x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hdi hd, heq.fderiv_eq, fderiv_id]
  intro h0
  have hdet := congrArg (fun L : E →L[ℝ] E => LinearMap.det (L : E →ₗ[ℝ] E)) hcomp
  change LinearMap.det (((fderiv ℝ p.symm (p x)) : E →ₗ[ℝ] E).comp
    ((fderiv ℝ p x) : E →ₗ[ℝ] E)) = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  change _ * (fderiv ℝ p x).det = 1 at hdet
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

theorem surjective_mfderiv_comp_diffeomorph_symm {E H E' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (e : M ≃ₘ⟮I, I'⟯ N) {O : Set M} (hO : IsOpen O) {p : M → Circle}
    (hp : ContMDiffOn I (𝓡 1) ∞ p O)
    (hsub : ∀ x ∈ O, Surjective (mfderiv I (𝓡 1) p x)) (y : N) (hy : y ∈ e '' O) :
    Surjective (mfderiv I' (𝓡 1) (p ∘ e.symm) y) := by
  have hyO : e.symm y ∈ O := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  have h1 : MDifferentiableAt I (𝓡 1) p (e.symm y) :=
    (hp.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I' I e.symm y := e.symm.mdifferentiable (by simp) _
  have hbij : Surjective (mfderiv I' I e.symm y) := by
    have h := (e.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
    rw [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] at h
    exact h.2
  rw [mfderiv_comp y h1 h2, ContinuousLinearMap.coe_comp]
  exact Surjective.comp (hsub _ hyO) hbij


theorem image_symm_frontier_closure {E H E' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (φ : PartialDiffeomorph I I' M N ∞)
    {A : Set N} (hA : IsOpen A) (hcl : closure A ⊆ φ.target)
    (hcpt : IsCompact (closure A)) :
    closure (φ.symm '' A) = φ.symm '' closure A ∧
      frontier (φ.symm '' A) = φ.symm '' frontier A := by
  have hcl' : closure A ⊆ (φ.toOpenPartialHomeomorph.toPartialHomeomorph).target := hcl
  have hsymm : ((φ.toOpenPartialHomeomorph.toPartialHomeomorph).symm :
      N → M) = φ.symm := rfl
  have hc : closure (φ.symm '' A) = φ.symm '' closure A := by
    simpa only [hsymm] using PartialHomeomorph.closure_image_symm
      (φ.toOpenPartialHomeomorph.toPartialHomeomorph) hA hcl' hcpt
  have hAt : A ⊆ φ.target := subset_closure.trans hcl
  have ho : IsOpen (φ.symm '' A) :=
    φ.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source hA hAt
  refine ⟨hc, ?_⟩
  rw [frontier, frontier, hc, ho.interior_eq, hA.interior_eq]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hnx⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨x', hx', he⟩
    exact hnx (φ.symm.injOn (hAt hx') (hcl hx) he ▸ hx')

theorem contMDiffOn_of_comp_diffeomorph {E F H K M N Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace Q]
    [ChartedSpace H M] [ChartedSpace H N] [ChartedSpace K Q]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    (a : M ≃ₘ⟮I, I⟯ N)
    (e : OpenPartialHomeomorph M Q)
    (hs : ContMDiffOn I J ∞ (a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e)
      (a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).source) :
    ContMDiffOn I J ∞ e e.source := by
  intro x hx
  have hm : a x ∈ (a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).source := by
    refine ⟨mem_univ _, ?_⟩
    change a.symm (a x) ∈ e.source
    rwa [a.symm_apply_apply]
  have h := (hs.contMDiffAt
    ((a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).open_source.mem_nhds hm)).comp x
      a.contMDiff.contMDiffAt
  apply h.contMDiffWithinAt.congr
  · intro y hy
    change e y = e (a.symm (a y))
    rw [a.symm_apply_apply]
  · change e x = e (a.symm (a x))
    rw [a.symm_apply_apply]

theorem contMDiffOn_symm_of_comp_diffeomorph {E F H K M N Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace Q]
    [ChartedSpace H M] [ChartedSpace H N] [ChartedSpace K Q]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    (a : M ≃ₘ⟮I, I⟯ N)
    (e : OpenPartialHomeomorph M Q)
    (hs : ContMDiffOn J I ∞ (a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).symm
      (a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).target) :
    ContMDiffOn J I ∞ e.symm e.target := by
  intro q hq
  have hm : q ∈ (a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).target := by
    exact ⟨hq, mem_univ _⟩
  have h := a.symm.contMDiff.contMDiffAt.comp q
    (hs.contMDiffAt
      ((a.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).open_target.mem_nhds hm))
  apply h.contMDiffWithinAt.congr
  · intro y hy
    change e.symm y = a.symm (a (e.symm y))
    rw [a.symm_apply_apply]
  · change e.symm q = a.symm (a (e.symm q))
    rw [a.symm_apply_apply]

namespace PartialDiffeomorph

theorem mfderiv_apply_mfderiv_symm_apply {E H E' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (p : PartialDiffeomorph I I' M N ∞) {x : M} (hx : x ∈ p.source) (v : E) :
    mfderiv I' I p.symm (p x) (mfderiv I I' p x v) = v := by
  have hc := mfderiv_comp x (p.symm.mdifferentiableAt (by simp) (p.map_source hx))
    (p.mdifferentiableAt (by simp) hx)
  have hev : (p.symm ∘ p) =ᶠ[𝓝 x] id := by
    filter_upwards [p.open_source.mem_nhds hx] with y hy
    exact p.left_inv hy
  rw [hev.mfderiv_eq, mfderiv_id] at hc
  exact (congrArg (fun L => L v) hc).symm

end PartialDiffeomorph

end DifferentialGeometry.Analysis
