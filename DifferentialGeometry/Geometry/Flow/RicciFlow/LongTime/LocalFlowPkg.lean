module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackError
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ImmersionRange
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Manifold.Embedding.OpenRange
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion

public section

section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open DifferentialGeometry.RicciFlow
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section FlowOnU

variable (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

section Main

variable [T2Space N] [SigmaCompactSpace N]

theorem exists_solutionOn_pullbackRestrict {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := N)) (hS : IsSolutionOn (I := 𝓡 3) S D)
    (f : H.Carrier → N) (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hemb : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x)) :
    ∃ S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := U), IsSolutionOn (I := 𝓡 3) S' D ∧
      ∀ r : ℝ, S'.metric r = pullbackRestrict H (S.metric r) f U hF
        (DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_open_embedding
          (I := 𝓡 3) (J := 𝓡 3) f U hF hemb) := by
  obtain ⟨V, Φ, hΦ⟩ :=
    DifferentialGeometry.Geometry.Manifold.exists_diffeomorph_onto_open_of_isSmoothEmbedding f U hemb
  have : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) V.isOpen)
  have : SigmaCompactSpace U := Φ.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let S1 := solutionOnRestrictOpen (I := 𝓡 3) S V
  refine ⟨solutionOnPullback (I := 𝓡 3) S1 Φ,
    isSolutionOn_pullback (I := 𝓡 3) S1 (isSolutionOn_restrictOpen (I := 𝓡 3) S hS V) Φ, ?_⟩
  intro r
  ext x v w
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hfun : (fun z : U => f z) = (Subtype.val : V → N) ∘ (Φ : U → V) :=
    funext fun z => (hΦ z).symm
  have hd : ∀ u : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) (𝓡 3) (fun z : U => f z) x u =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → N) (Φ x) (mfderiv (𝓡 3) (𝓡 3) (Φ : U → V) x u) := by
    intro u
    rw [hfun]
    exact mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) x
      ((contMDiff_subtype_val (I := 𝓡 3) (U := V)).mdifferentiableAt hinf)
      (Φ.contMDiff.mdifferentiableAt hinf) (v := u)
  change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := 𝓡 3) ((S.metric r).restrictOpen V) Φ).inner x v w = _
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    pullbackRestrict, SmoothRiemannianMetric.pullbackOfImmersion_inner, hd v, hd w]
  have hx : ((Φ x : V) : N) = f x := hΦ x
  have key : ∀ y y' : N, y = y' → ∀ a b : EuclideanSpace ℝ (Fin 3),
      (S.metric r).inner y a b = (S.metric r).inner y' a b := by
    rintro y y' rfl a b
    rfl
  rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 3) V (Φ x)
      (mfderiv (𝓡 3) (𝓡 3) (Φ : U → V) x v),
    DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 3) V (Φ x)
      (mfderiv (𝓡 3) (𝓡 3) (Φ : U → V) x w)]
  exact key _ _ hx _ _

end Main

end FlowOnU

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow
open Set Filter TopologicalSpace Bundle
open Manifold
open scoped Manifold ContDiff ENNReal Topology
universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem isSmoothEmbedding_phi (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (φ : H.Carrier → N) (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) (hφinj : Set.InjOn φ U) :
    Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) := by
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv
    (f := fun x : U => φ x) ?_ ?_ ?_ rfl
  · exact Geometry.Metric.Pullback.contMDiff_restrict φ U hF
  · intro x y hxy
    exact Subtype.ext (hφinj x.2 y.2 hxy)
  · intro x v w hvw
    exact hinj x x.2 (by
      rw [← Geometry.Metric.Pullback.mfderiv_comp_val φ U hF x v, ← Geometry.Metric.Pullback.mfderiv_comp_val φ U hF x w]
      exact hvw)

theorem localFlow_package (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (φ : H.Carrier → N) (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) (hφinj : Set.InjOn φ U)
    (t : ℝ) (D : Analysis.TimeInterval.RealTimeInterval) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := N)) (hG : IsSolutionOn (I := 𝓡 3) G D)
    (hreg : Icc t (2 * t) ⊆ D.regular)
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3))
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun q : ℝ × N => (⟨q.2, (G.metric q.1).inner q.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ)))
      (Icc t (2 * t) ×ˢ (Set.univ : Set N)))
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) N) (hgG : ∀ r ∈ Icc t (2 * t), G.metric r = g r) :
    ∃ (D' : Analysis.TimeInterval.RealTimeInterval) (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := U)),
      IsSolutionOn (I := 𝓡 3) S' D' ∧ Icc t (2 * t) ⊆ D'.regular ∧
      (∀ (x₀ : U) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × U => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
            (S'.metric p.1) x₀ p.2 i j)
          (Icc t (2 * t) ×ˢ
            (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
      (∀ r ∈ Icc t (2 * t),
        S'.metric r = pullbackRestrict H (g r) φ U hF hinj) := by
  have hemb := isSmoothEmbedding_phi H φ U hF hinj hφinj
  obtain ⟨S', hS', hmet⟩ := exists_solutionOn_pullbackRestrict H G hG φ U hF hemb
  refine ⟨D, S', hS', hreg, ?_, ?_⟩
  · intro x₀ i j
    refine DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback G.metric (Icc t (2 * t)) hjoint
      S'.metric (fun x : U => φ x) (Geometry.Metric.Pullback.contMDiff_restrict φ U hF) ?_ x₀ i j
    intro r _ x u v
    rw [hmet r]
    simp only [pullbackRestrict, SmoothRiemannianMetric.pullbackOfImmersion_inner]
  · intro r hr
    rw [hmet r, hgG r hr]

end DifferentialGeometry.RicciFlow.LongTime

end
