module

public import Batteries.Tactic.Alias
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Comparison.CompactGeodesicCarrier
public import DifferentialGeometry.Geometry.Comparison.Soul.Defs
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Geometry.Curvature.Nonnegative
public import DifferentialGeometry.Geometry.Submanifold.NormalBundle.Point

@[expose] public section

section CheegerGromoll

set_option autoImplicit false

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry

def cheegerGromollSoulTheorem {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) : Prop :=
  ConnectedSpace M → NoncompactSpace M → BoundarylessManifold I M →
    RiemannianMetricComplete g → hasNonnegativeSectionalCurvature g →
    ∃ (S : Set M) (d : ℕ) (c : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
      letI := c
      let IS := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      ∃ (m : IsManifold IS ∞ S),
        letI := m
        ∃ (gS : SmoothRiemannianMetric IS S),
          Nonempty (Soul gS g (Subtype.val : S → M)) ∧
          (let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))
           let ν : S → Type _ := fun x ↦ Submanifold.normalSpaceAt IS g (Subtype.val : S → M) x
           ∃ (t : TopologicalSpace (TotalSpace F ν)),
             letI := t
             ∃ (b : FiberBundle F ν),
               letI := b
               ∃ (v : VectorBundle ℝ F ν),
                 letI := v
                 ContMDiffVectorBundle ∞ F ν IS ∧
                   IsSmoothEmbedding (IS.prod 𝓘(ℝ, F)) I.tangent ∞
                     (fun z : TotalSpace F ν ↦
                       (⟨(z.proj : M), z.snd.val⟩ : TangentBundle I M)) ∧
                   ∃ Phi : TotalSpace F ν ≃ₘ⟮IS.prod 𝓘(ℝ, F), I⟯ M,
                     ∀ x : S, Phi (Bundle.zeroSection F ν x) = (x : M))


section SoulNormalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_outward_field_and_proper_function [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, IsCompact S ∧ ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ℓ : ℝ, 0 < ℓ ∧
      ∃ u : M → ℝ, Continuous u ∧ (∀ T, IsCompact {x | u x ≤ T}) ∧ (∀ q ∈ S, u q = 0) ∧
        ∀ T₀, ℓ < T₀ → ∃ Wu : Set M, IsOpen Wu ∧ {x | T₀ ≤ u x} ⊆ Wu ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u Wu ∧
          ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) Wu ∧
          ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x) := by
  obtain ⟨S, -, -, -, hScomp, V, -, ℓ, hℓ, -, -, -, -, -, -, u, hu, hucpt, -, hzero, hsmooth,
    hdu, -⟩ := exists_point_outward_normalFlow_radius g hEnorm hsec p
  refine ⟨S, hScomp, V, ℓ, hℓ, u, hu, hucpt, hzero, fun T₀ hT₀ => ?_⟩
  refine ⟨{x | 0 < u x}, isOpen_lt continuous_const hu, fun x hx => ?_, hsmooth,
    V.contMDiff.contMDiffOn, fun x hx => ?_⟩
  · exact lt_of_lt_of_le (lt_trans hℓ hT₀) hx
  · rw [hdu x (lt_of_lt_of_le hT₀ hx)]
    exact one_pos

end SoulNormalFlow

section SoulNormalFlowDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_soul_normal_diffeomorph_outward_rays
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : DifferentialGeometry.Geometry.Topology.IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ϕ : Flow ℝ M, ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A₂ : ℝ, 0 < A₂ ∧
        (∀ q, IsMIntegralCurve (fun t => ϕ t q) V) ∧
        (∀ q, A₂ ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Collapse.inwardMinimizingDirections (I := I) g hEnorm p q,
          g.inner q (V q) w ≤ -(1 / 4)) ∧
        let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
        let _ := embeddedSliceChartedSpace hS
        let a := normalBundlePrebundle g hEnorm hconv hB
        let _ := a.totalSpaceTopology
        let _ := a.toFiberBundle
        let _ := a.toVectorBundle
        ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S) ≃ₘ⟮
              (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
          (∀ q : S, e ⟨q, 0⟩ = q.1) ∧
          ∀ (q : S) (v : normalBundleFiber (I := I) g S q), g.inner q.1 v.1 v.1 = 1 →
            ∀ t : ℝ, ℓ < t → e ⟨q, t • v⟩ = ϕ (t - ℓ) (e ⟨q, ℓ • v⟩) := by
  let ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, _, _, hIntegral, hpoint, e, he,
    hezero⟩ := exists_point_outward_normalFlow_diffeomorph (I := I) g hEnorm hsec p
  refine ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, hIntegral, hpoint, e, hezero, ?_⟩
  intro q v hv t ht
  rw [he, he]
  exact normalFlowMap_ray (I := I) g hEnorm S ϕ hℓ.le ht q v hv

end SoulNormalFlowDiffeomorph

end DifferentialGeometry.Geometry

end CheegerGromoll

section Point

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)]

theorem subsingleton_of_compact_connected_geodesic_preserving_isometric_immersion
    [CompactSpace N] [ConnectedSpace N]
    [ConnectedSpace M] [NoncompactSpace M]
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E)
    (iota : N → M)
    (hisom : IsRiemannianIsometricImmersion gN gM iota)
    (hgeodesic : preservesGeodesics gN gM iota) :
    Subsingleton N := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ EN) with hdimN | hdimN
  · exact DifferentialGeometry.subsingleton_of_preconnected_of_finrank_eq_zero IN hdimN
  · exfalso
    exact no_compact_positive_dimensional_geodesic_preserving_isometric_immersion
      gN gM hcomplete hsec hdimM iota hisom hgeodesic hdimN

theorem subsingleton_of_compact_connected_vanishingSecondFundamentalForm_isometric_immersion
    [CompactSpace N] [ConnectedSpace N] [T2Space N]
    [ConnectedSpace M] [NoncompactSpace M]
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E)
    (iota : N → M)
    (hisom : IsRiemannianIsometricImmersion gN gM iota)
    (hII : hisom.hasVanishingSecondFundamentalForm) :
    Subsingleton N := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ EN) with hdimN | hdimN
  · exact DifferentialGeometry.subsingleton_of_preconnected_of_finrank_eq_zero IN hdimN
  · exfalso
    exact
      no_compact_positive_dimensional_vanishingSecondFundamentalForm_isometric_immersion
        gN gM hcomplete hsec hdimM iota hisom hII hdimN

namespace GeodesicPreservingSoul

theorem subsingleton
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : GeodesicPreservingSoul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E) :
    Subsingleton N := by
  let _ : Nonempty N := soul.nonempty
  let _ : CompactSpace N := soul.compactSpace
  let _ : ConnectedSpace N := soul.connectedSpace
  exact subsingleton_of_compact_connected_geodesic_preserving_isometric_immersion
    gN gM hcomplete hsec hdimM iota soul.isometricImmersion
      soul.preservesGeodesics

theorem range_eq_singleton
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : GeodesicPreservingSoul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E) :
    ∃ p : M, Set.range iota = {p} := by
  let _ : Subsingleton N := soul.subsingleton hcomplete hsec hdimM
  let _ : Nonempty N := soul.nonempty
  obtain ⟨x0⟩ := soul.nonempty
  refine ⟨iota x0, Set.range_eq_singleton ?_⟩
  intro x
  rw [Subsingleton.elim x x0]

end GeodesicPreservingSoul

namespace Soul

theorem subsingleton
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : Soul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E) :
    Subsingleton N := by
  let _ : Nonempty N := soul.nonempty
  let _ : CompactSpace N := soul.compactSpace
  let _ : ConnectedSpace N := soul.connectedSpace
  let _ : T2Space N := soul.isSmoothEmbedding.isEmbedding.t2Space
  exact
    subsingleton_of_compact_connected_vanishingSecondFundamentalForm_isometric_immersion
      gN gM hcomplete hsec hdimM iota soul.isometricImmersion
        soul.vanishingSecondFundamentalForm

theorem range_eq_singleton
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : Soul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E) :
    ∃ p : M, Set.range iota = {p} := by
  let _ : Subsingleton N := soul.subsingleton hcomplete hsec hdimM
  let _ : Nonempty N := soul.nonempty
  obtain ⟨x0⟩ := soul.nonempty
  refine ⟨iota x0, Set.range_eq_singleton ?_⟩
  intro x
  rw [Subsingleton.elim x x0]

end Soul

theorem isSoul.eq_singleton
    [ConnectedSpace M] [NoncompactSpace M]
    {g : SmoothRiemannianMetric I M} {S : Set M} (hS : isSoul g S)
    (hcomplete : RiemannianMetricComplete g)
    (hsec : hasPositiveSectionalCurvature g)
    (hdim : 2 ≤ Module.finrank ℝ E) : ∃ p : M, S = {p} := by
  obtain ⟨d, c, m, gS, soul⟩ := hS
  let _ := c
  let _ := m
  simpa using soul.range_eq_singleton hcomplete hsec hdim

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.GeodesicPreservingSoulData

end DifferentialGeometry.Geometry.GeodesicPreservingSoulData

namespace DifferentialGeometry.Geometry.VanishingSecondFundamentalFormSoulData

end DifferentialGeometry.Geometry.VanishingSecondFundamentalFormSoulData

end

end Point

set_option autoImplicit false

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem diffeomorphic_euclidean_of_tangentSpace_diffeomorph
    (p : M)
    (Phi : TangentSpace I p ≃ₘ⟮𝓘(ℝ, TangentSpace I p), I⟯ M) :
    Nonempty
      (M ≃ₘ⟮I,
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  let e : TangentSpace I p ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) p).trans
      (toEuclidean (E := E))
  exact ⟨Phi.symm.trans e.toDiffeomorph⟩

omit [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem diffeomorphic_euclidean_three_of_tangentSpace_diffeomorph
    (p : M) (hdim : Module.finrank ℝ E = 3)
    (Phi : TangentSpace I p ≃ₘ⟮𝓘(ℝ, TangentSpace I p), I⟯ M) :
    Nonempty
      (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
        EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨e⟩ :=
    diffeomorphic_euclidean_of_tangentSpace_diffeomorph (I := I) p Phi
  rw [hdim] at e
  exact ⟨e⟩

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

section PointNormalBundle

variable {EN HN N E H M F : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [Subsingleton N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold IN ∞ N] in
theorem IsRiemannianIsometricImmersion.diffeomorphic_euclidean_of_normalBundle_diffeomorph
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    [TopologicalSpace (Bundle.TotalSpace F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x))]
    [FiberBundle F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)]
    [VectorBundle ℝ F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)] (x0 : N)
    (Phi : Bundle.TotalSpace F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)
      ≃ₘ⟮IN.prod 𝓘(ℝ, F), I⟯ M) :
    Nonempty
      (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  diffeomorphic_euclidean_of_tangentSpace_diffeomorph (iota x0)
    ((IsRiemannianIsometricImmersion.normalBundleDiffeomorphTangentSpaceAt (IN := IN) (gM := gM) (iota := iota) F x0).symm.trans Phi)

end PointNormalBundle

section ConditionalSoulAssembly

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)]

theorem GeodesicPreservingSoul.range_eq_singleton_and_diffeomorphic_euclidean
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : GeodesicPreservingSoul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E) (x0 : N)
    (Phi : TangentSpace I (iota x0) ≃ₘ⟮𝓘(ℝ, TangentSpace I (iota x0)), I⟯ M)
    (hzero : Phi 0 = iota x0) :
    Set.range iota = {Phi 0} ∧
      Nonempty
        (M ≃ₘ⟮I,
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  let _ : Nonempty N := ⟨x0⟩
  have hsource : Subsingleton N := soul.subsingleton hcomplete hsec hdimM
  have hrange : Set.range iota = {iota x0} :=
    Set.range_eq_singleton (fun x ↦ congrArg iota (hsource.elim x x0))
  refine ⟨?_, diffeomorphic_euclidean_of_tangentSpace_diffeomorph
    (I := I) (iota x0) Phi⟩
  simpa only [hzero] using hrange

theorem GeodesicPreservingSoul.range_eq_singleton_and_diffeomorphic_euclidean_three
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : GeodesicPreservingSoul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : Module.finrank ℝ E = 3) (x0 : N)
    (Phi : TangentSpace I (iota x0) ≃ₘ⟮𝓘(ℝ, TangentSpace I (iota x0)), I⟯ M)
    (hzero : Phi 0 = iota x0) :
    Set.range iota = {Phi 0} ∧
      Nonempty
        (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
          EuclideanSpace ℝ (Fin 3)) := by
  let _ : Nonempty N := ⟨x0⟩
  have hdimTwo : 2 ≤ Module.finrank ℝ E := by omega
  have hsource : Subsingleton N := soul.subsingleton hcomplete hsec hdimTwo
  have hrange : Set.range iota = {iota x0} :=
    Set.range_eq_singleton (fun x ↦ congrArg iota (hsource.elim x x0))
  refine ⟨?_, diffeomorphic_euclidean_three_of_tangentSpace_diffeomorph
    (I := I) (iota x0) hdimM Phi⟩
  simpa only [hzero] using hrange

theorem Soul.range_eq_singleton_and_diffeomorphic_euclidean
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : Soul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E) (x0 : N)
    (Phi : TangentSpace I (iota x0) ≃ₘ⟮𝓘(ℝ, TangentSpace I (iota x0)), I⟯ M)
    (hzero : Phi 0 = iota x0) :
    Set.range iota = {Phi 0} ∧
      Nonempty
        (M ≃ₘ⟮I,
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  let _ : Nonempty N := ⟨x0⟩
  have hsource : Subsingleton N := soul.subsingleton hcomplete hsec hdimM
  have hrange : Set.range iota = {iota x0} :=
    Set.range_eq_singleton (fun x ↦ congrArg iota (hsource.elim x x0))
  refine ⟨?_, diffeomorphic_euclidean_of_tangentSpace_diffeomorph
    (I := I) (iota x0) Phi⟩
  simpa only [hzero] using hrange

theorem Soul.range_eq_singleton_and_diffeomorphic_euclidean_three
    [ConnectedSpace M] [NoncompactSpace M]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : Soul gN gM iota)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : Module.finrank ℝ E = 3) (x0 : N)
    (Phi : TangentSpace I (iota x0) ≃ₘ⟮𝓘(ℝ, TangentSpace I (iota x0)), I⟯ M)
    (hzero : Phi 0 = iota x0) :
    Set.range iota = {Phi 0} ∧
      Nonempty
        (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
          EuclideanSpace ℝ (Fin 3)) := by
  let _ : Nonempty N := ⟨x0⟩
  have hdimTwo : 2 ≤ Module.finrank ℝ E := by omega
  have hsource : Subsingleton N := soul.subsingleton hcomplete hsec hdimTwo
  have hrange : Set.range iota = {iota x0} :=
    Set.range_eq_singleton (fun x ↦ congrArg iota (hsource.elim x x0))
  refine ⟨?_, diffeomorphic_euclidean_three_of_tangentSpace_diffeomorph
    (I := I) (iota x0) hdimM Phi⟩
  simpa only [hzero] using hrange

theorem Soul.range_eq_singleton_and_diffeomorphic_euclidean_of_normalBundle_diffeomorph
    [ConnectedSpace M] [NoncompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : Soul gN gM iota)
    [TopologicalSpace (Bundle.TotalSpace F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x))]
    [FiberBundle F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)]
    [VectorBundle ℝ F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)]
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E) (x0 : N)
    (Phi : Bundle.TotalSpace F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)
      ≃ₘ⟮IN.prod 𝓘(ℝ, F), I⟯ M)
    (hzero : ∀ x, Phi (Bundle.zeroSection F
      (fun y ↦ Submanifold.normalSpaceAt IN gM iota y) x) = iota x) :
    Set.range iota = {Phi (Bundle.zeroSection F
      (fun y ↦ Submanifold.normalSpaceAt IN gM iota y) x0)} ∧
      Nonempty
        (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  let _ : Subsingleton N := soul.subsingleton hcomplete hsec hdimM
  let _ : Nonempty N := ⟨x0⟩
  refine ⟨?_, IsRiemannianIsometricImmersion.diffeomorphic_euclidean_of_normalBundle_diffeomorph
    (gM := gM) (iota := iota) (F := F) x0 Phi⟩
  rw [hzero]
  exact Set.range_eq_singleton fun x ↦ congrArg iota (Subsingleton.elim x x0)

theorem Soul.range_eq_singleton_and_diffeomorphic_euclidean_three_of_normalBundle_diffeomorph
    [ConnectedSpace M] [NoncompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {gN : SmoothRiemannianMetric IN N}
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (soul : Soul gN gM iota)
    [TopologicalSpace (Bundle.TotalSpace F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x))]
    [FiberBundle F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)]
    [VectorBundle ℝ F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)]
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : Module.finrank ℝ E = 3) (x0 : N)
    (Phi : Bundle.TotalSpace F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)
      ≃ₘ⟮IN.prod 𝓘(ℝ, F), I⟯ M)
    (hzero : ∀ x, Phi (Bundle.zeroSection F
      (fun y ↦ Submanifold.normalSpaceAt IN gM iota y) x) = iota x) :
    Set.range iota = {Phi (Bundle.zeroSection F
      (fun y ↦ Submanifold.normalSpaceAt IN gM iota y) x0)} ∧
      Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)) := by
  have hdimTwo : 2 ≤ Module.finrank ℝ E := by omega
  have h := soul.range_eq_singleton_and_diffeomorphic_euclidean_of_normalBundle_diffeomorph
    (E := E) (I := I) (IN := IN)
    hcomplete hsec hdimTwo x0 Phi hzero
  obtain ⟨hrange, ⟨e⟩⟩ := h
  rw [hdimM] at e
  exact ⟨hrange, ⟨e⟩⟩

end ConditionalSoulAssembly

section CheegerGromollConsequences

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)] [ConnectedSpace M] [NoncompactSpace M]
  {g : SmoothRiemannianMetric I M}

theorem exists_point_soul_and_tangentSpace_diffeomorph_of_cheegerGromoll
    (hCG : cheegerGromollSoulTheorem g)
    (hcomplete : RiemannianMetricComplete g)
    (hsec : hasPositiveSectionalCurvature g)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ p : M, isSoul g {p} ∧
      ∃ Phi : TangentSpace I p ≃ₘ⟮𝓘(ℝ, TangentSpace I p), I⟯ M, Phi 0 = p := by
  obtain ⟨S, d, c, m, gS, hSoul, t, b, v, _, _, Phi, hzero⟩ :=
    hCG inferInstance inferInstance inferInstance hcomplete hsec.toNonnegative
  let soul : Soul gS g (Subtype.val : S → M) := Classical.choice hSoul
  let _ := c
  let _ := m
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))
  let _ := t
  let _ := b
  let _ := v
  let _ : Subsingleton S := soul.subsingleton hcomplete hsec hdim
  let _ : Nonempty S := soul.nonempty
  obtain ⟨x⟩ := soul.nonempty
  have hS : isSoul g S := ⟨d, c, m, gS, soul⟩
  have hpoint : S = {(x : M)} := by
    simpa using (Set.range_eq_singleton
      (f := (Subtype.val : S → M)) (fun y ↦ congrArg Subtype.val (Subsingleton.elim y x)))
  refine ⟨x, hpoint ▸ hS,
    (IsRiemannianIsometricImmersion.normalBundleDiffeomorphTangentSpaceAt (IN := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (gM := g) (iota := (Subtype.val : S → M)) F x).symm.trans Phi, ?_⟩
  change Phi ((IsRiemannianIsometricImmersion.normalBundleDiffeomorphTangentSpaceAt (IN := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (gM := g) (iota := (Subtype.val : S → M)) F x).symm 0) = x
  exact (congrArg Phi
    (IsRiemannianIsometricImmersion.normalBundleDiffeomorphTangentSpaceAt_symm_zero (IN := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (gM := g) (iota := (Subtype.val : S → M)) F x)).trans (hzero x)

theorem diffeomorphic_euclidean_of_cheegerGromoll
    (hCG : cheegerGromollSoulTheorem g)
    (hcomplete : RiemannianMetricComplete g)
    (hsec : hasPositiveSectionalCurvature g)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  obtain ⟨p, _, Phi, _⟩ :=
    exists_point_soul_and_tangentSpace_diffeomorph_of_cheegerGromoll hCG hcomplete hsec hdim
  exact diffeomorphic_euclidean_of_tangentSpace_diffeomorph p Phi

theorem diffeomorphic_euclidean_three_of_cheegerGromoll
    (hCG : cheegerGromollSoulTheorem g)
    (hcomplete : RiemannianMetricComplete g)
    (hsec : hasPositiveSectionalCurvature g)
    (hdim : Module.finrank ℝ E = 3) :
    Nonempty (M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)) := by
  have hdimTwo : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨e⟩ := diffeomorphic_euclidean_of_cheegerGromoll hCG hcomplete hsec hdimTwo
  rw [hdim] at e
  exact ⟨e⟩

end CheegerGromollConsequences

end DifferentialGeometry.Geometry
