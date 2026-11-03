module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Topology.Diffeomorph.QuadraticCapProjection
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Embedding.GraphChartNeighborhood

@[expose] public section

open Set Manifold Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.ODE (quadraticLevelScaling)

namespace Manifold.IsSmoothEmbedding

theorem exists_isOpen_inter_range_eq_paraboloid
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ E) (ψ : ℝ ≃ ℝ)
    {a d b m r : ℝ} (hdb : d ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {A : Set E} (hA : IsClosed A)
    (hwall : (G '' sphere 0 r \ A) ×ˢ Ioo a d ⊆ range e) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ Q '' ((G '' sphere 0 r \ A) ×ˢ Ioo a d) ⊆ W ∧
      W ∩ range (Q ∘ e) = W ∩ {z : E × ℝ | z.2 = m - ‖z.1‖ ^ 2 / 2} := by
  let q : E → ℝ := fun y => m - ‖y‖ ^ 2 / 2
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)
  let O : Set E := {y | ψ a < q y ∧ q y < ψ d ∧ (Q.symm (y, q y)).1 ∉ A}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const hq.continuous).inter
      ((isOpen_lt hq.continuous continuous_const).inter
        (hA.isOpen_compl.preimage (Q.symm.continuous.comp (continuous_id.prodMk hq.continuous)).fst))
  have hψdb : ψ d ≤ b := by simpa only [hψb] using hψ.monotone hdb
  have himage := Diffeomorph.image_reference_cylinder Q G ψ hbm hr hrsq hψ hψb hQfull (j := a)
  have hQheight (z : E × ℝ) (hz : z.2 ≤ b) : (Q z).2 = ψ z.2 :=
    congrArg Prod.snd (hQfull z.2 hz z.1)
  have hgraphO : (fun y => (y, q y)) '' O ⊆ range (Q ∘ e) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hQz⟩ := himage.symm.subset
      (show (y, q y) ∈ {p : E × ℝ | ψ a ≤ p.2 ∧ p.2 ≤ b ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}
        from ⟨hy.1.le, hy.2.1.le.trans hψdb, rfl⟩)
    have htime : ψ z.2 = q y := (hQheight z hz.2.2).symm.trans (congrArg Prod.snd hQz)
    have hzA : z.1 ∉ A := by
      have hsymm : Q.symm (y, q y) = z := by rw [← hQz, Q.symm_apply_apply]
      rw [← hsymm]
      exact hy.2.2
    have hzt : z.2 ∈ Ioo a d := by
      constructor
      · exact hψ.lt_iff_lt.mp (by rw [htime]; exact hy.1)
      · exact hψ.lt_iff_lt.mp (by rw [htime]; exact hy.2.1)
    obtain ⟨x, hx⟩ := hwall ⟨⟨hz.1, hzA⟩, hzt⟩
    exact ⟨x, (congrArg Q hx).trans hQz⟩
  obtain ⟨W, hW, hgraphW, _, hWeq⟩ := (he.diffeomorph_comp Q).exists_isOpen_inter_range_eq_graph
    hO hq.contDiffOn hdim hgraphO
  refine ⟨W, hW, ?_, hWeq⟩
  rintro _ ⟨z, hz, rfl⟩
  have hlevel : (Q z).2 = q (Q z).1 :=
    (himage.subset ⟨z, ⟨hz.1.1, hz.2.1.le, hz.2.2.le.trans hdb⟩, rfl⟩).2.2
  apply hgraphW
  refine ⟨(Q z).1, ?_, Prod.ext rfl hlevel.symm⟩
  change ψ a < q (Q z).1 ∧ q (Q z).1 < ψ d ∧ (Q.symm ((Q z).1, q (Q z).1)).1 ∉ A
  rw [← hlevel]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQheight z (hz.2.2.le.trans hdb)]
    exact hψ hz.2.1
  · rw [hQheight z (hz.2.2.le.trans hdb)]
    exact hψ hz.2.2
  · simpa only [Prod.eta, Q.symm_apply_apply] using hz.1.2

end Manifold.IsSmoothEmbedding
