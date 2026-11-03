module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Geometry.Boundary.FullRankFactorization

@[expose] public section

open Set Function
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E E' E'' H H' H'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {K : ModelWithCorners ℝ E'' H''}
  [HasSmoothBoundary E H I] [HasSmoothBoundary E'' H'' K]
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  [CompactSpace P]

theorem nonempty_diffeomorph_of_injective_immersion
    (F : M → N) (hF : ContMDiff I J ∞ F) (hinj : Injective F)
    (hd : ∀ p, Injective (mfderiv I J F p))
    (ι : P → N) (hι : ContMDiff K J ∞ ι) (hinjι : Injective ι)
    (hdι : ∀ p, Bijective (mfderiv K J ι p)) (hrange : Set.range F = Set.range ι)
    (hMN : Module.finrank ℝ E = Module.finrank ℝ E')
    (hPN : Module.finrank ℝ E'' = Module.finrank ℝ E') :
    Nonempty (M ≃ₘ⟮I, K⟯ P) := by
  have hFemb : Topology.IsEmbedding F :=
    (hF.continuous.isClosedEmbedding hinj).isEmbedding
  have hPemb : Topology.IsEmbedding ι :=
    (hι.continuous.isClosedEmbedding hinjι).isEmbedding
  let e : M ≃ₜ P :=
    hFemb.toHomeomorph.trans
      ((Homeomorph.setCongr hrange).trans hPemb.toHomeomorph.symm)
  have he (x : M) : ι (e x) = F x := by
    have hx := hPemb.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr hrange) (hFemb.toHomeomorph x))
    exact congrArg Subtype.val hx
  have hei (y : P) : F (e.symm y) = ι y := by
    rw [← he, e.apply_symm_apply]
  let D : Diffeomorph I K M P ∞ :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := by
        apply (contMDiff_iff_comp_of_fullRank_embedding hι hPemb
          (fun p => (hdι p).1) hPN (e : M → P)).mpr
        rw [show ι ∘ (e : M → P) = F from funext he]
        exact hF
      contMDiff_invFun := by
        apply (contMDiff_iff_comp_of_fullRank_embedding hF hFemb hd hMN
          (e.symm : P → M)).mpr
        rw [show F ∘ (e.symm : P → M) = ι from funext hei]
        exact hι }
  exact ⟨D⟩

end DifferentialGeometry.Topology.Manifold
