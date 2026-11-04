module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem contMDiffOn_openEmbedding_chart_trans
    {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace X]
    (e : OpenPartialHomeomorph M X) (hsrc : e.source = univ)
    (f g : OpenPartialHomeomorph M H)
    (hfg : ContMDiffOn I I ∞ (f.symm.trans g) (f.symm.trans g).source) :
    ContMDiffOn I I ∞ ((f.symm.trans e).trans (g.symm.trans e).symm)
      ((f.symm.trans e).trans (g.symm.trans e).symm).source := by
  have he : Topology.IsOpenEmbedding e := e.isOpenEmbedding hsrc
  let P : OpenPartialHomeomorph H X := f.symm.trans e
  let Q : OpenPartialHomeomorph H X := g.symm.trans e
  change ContMDiffOn I I ∞ (P.trans Q.symm) (P.trans Q.symm).source
  have hP_source : P.source = f.target := by
    simp [P, hsrc]
  have hP_apply : ∀ y ∈ f.target, P y = e (f.symm y) := by
    intro y hy
    simp [P, OpenPartialHomeomorph.trans_apply]
  have hQ_source : Q.source = g.target := by
    simp [Q, hsrc]
  have hQ_target : Q.target = e '' g.source := by
    change (g.symm.trans e).target = e '' g.source
    rw [OpenPartialHomeomorph.trans_target'', OpenPartialHomeomorph.symm_target]
    simp only [hsrc, Set.univ_inter]
  have hQ_symm_apply : ∀ x ∈ g.source, Q.symm (e x) = g x := by
    intro x hx
    have hQx : Q (g x) = e x := by
      simp [Q, OpenPartialHomeomorph.trans_apply, hx]
    have hsrcQ : g x ∈ Q.source := by
      rw [hQ_source]
      exact g.map_source hx
    calc
      Q.symm (e x) = Q.symm (Q (g x)) := by rw [hQx]
      _ = g x := Q.left_inv hsrcQ
  have hsource : (P.trans Q.symm).source ⊆ (f.symm.trans g).source := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have hyP : y ∈ f.target := by
      rw [← hP_source]
      exact hy.1
    have hyQ : P y ∈ Q.target := hy.2
    rw [hQ_target] at hyQ
    obtain ⟨x, hx, hxeq⟩ := hyQ
    have hfx : f.symm y = x := by
      apply he.injective
      rw [← hP_apply y hyP, hxeq]
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hyP, by change f.symm y ∈ g.source; rw [hfx]; exact hx⟩
  have happly : ∀ y (hy : y ∈ (P.trans Q.symm).source),
      (P.trans Q.symm) y = (f.symm.trans g) y := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have hyP : y ∈ f.target := by
      rw [← hP_source]
      exact hy.1
    have hyQ : P y ∈ Q.target := hy.2
    rw [hQ_target] at hyQ
    obtain ⟨x, hx, hxeq⟩ := hyQ
    have hfx : f.symm y = x := by
      apply he.injective
      rw [← hP_apply y hyP, hxeq]
    rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
    change Q.symm (P y) = g (f.symm y)
    rw [hP_apply y hyP, hfx]
    exact hQ_symm_apply x hx
  exact (hfg.mono hsource).congr (fun y hy => (happly y hy))

end DifferentialGeometry.Topology.Manifold
