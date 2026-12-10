module

public import DifferentialGeometry.Geometry.Curvature.Cylinder.CylinderNullPlane
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitSurface
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderDeckRepresentation
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderDeckRecentering
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderFreeGroupClassification
public import DifferentialGeometry.Geometry.Metric.UniversalCover.CylinderDescent
public import DifferentialGeometry.Topology.Covering.TwoPointDeckHomeomorphs
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
public import DifferentialGeometry.Topology.ProjectiveSpace.AntipodalCylinderOrientation
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section
section x_descaf_design_111_15

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
abbrev CylinderI := (𝓡 2).prod (𝓘(ℝ, ℝ))
local notation "OrthogonalThree" => SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient
local notation "LineIsometry" => ℝ ≃ᵃⁱ[ℝ] ℝ
local notation "CylinderIsometry" => OrthogonalThree × LineIsometry
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)
local notation "antipodal" => DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2)
  (LinearIsometryEquiv.neg ℝ : OrthogonalThree)

private theorem ancientDeck_identity_action (p : SphereTwo × ℝ) :
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (1 : CylinderIsometry).1 p.1,
      (1 : CylinderIsometry).2 p.2) = p := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · rfl

section ActualFibres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

omit [IsManifold I ∞ M] in
private theorem ancientDeck_proj_eq_iff_exists
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮KappaSolutions.CylinderI, I⟯ UniversalCover M)
    (rho : FundamentalGroup M (default : M) →* CylinderIsometry)
    (hdeck : ∀ (gamma : FundamentalGroup M (default : M)) (x : SphereTwo) (s : ℝ),
      gamma • Psi (x, s) = Psi (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rho gamma).1 x, (rho gamma).2 s))
    (p q : SphereTwo × ℝ) :
    UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
      ∃ gamma : FundamentalGroup M (default : M),
        q = (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rho gamma).1 p.1, (rho gamma).2 p.2) := by
  constructor
  · intro h
    obtain ⟨gamma, hgamma⟩ := (UniversalCover.proj_eq_iff_smul (Psi p) (Psi q)).mp h
    refine ⟨gamma, ?_⟩
    exact (Psi.injective ((hdeck gamma p.1 p.2).symm.trans hgamma)).symm
  · rintro ⟨gamma, hgamma⟩
    apply (UniversalCover.proj_eq_iff_smul (Psi p) (Psi q)).mpr
    refine ⟨gamma, ?_⟩
    rw [hgamma]
    exact hdeck gamma p.1 p.2

omit [IsManifold I ∞ M] in
private theorem ancientDeck_proj_eq_iff_two_elements
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮KappaSolutions.CylinderI, I⟯ UniversalCover M)
    (rho : FundamentalGroup M (default : M) →* CylinderIsometry)
    (hdeck : ∀ (gamma : FundamentalGroup M (default : M)) (x : SphereTwo) (s : ℝ),
      gamma • Psi (x, s) = Psi (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rho gamma).1 x, (rho gamma).2 s))
    (gamma₀ : FundamentalGroup M (default : M))
    (helements : ∀ gamma : FundamentalGroup M (default : M), gamma = 1 ∨ gamma = gamma₀)
    (p q : SphereTwo × ℝ) :
    UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
      q = p ∨ q = (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rho gamma₀).1 p.1, (rho gamma₀).2 p.2) := by
  rw [ancientDeck_proj_eq_iff_exists Psi rho hdeck p q]
  constructor
  · rintro ⟨gamma, hgamma⟩
    rcases helements gamma with rfl | rfl
    · left
      simpa only [map_one, ancientDeck_identity_action] using hgamma
    · exact Or.inr hgamma
  · rintro (h | h)
    · refine ⟨1, ?_⟩
      simpa only [map_one, ancientDeck_identity_action] using h
    · exact ⟨gamma₀, h⟩

end ActualFibres

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance ancientDeckClassificationBaseTopology : TopologicalSpace F.M := F.topology
local instance ancientDeckClassificationBaseCharted : ChartedSpace H F.M := F.charted
local instance ancientDeckClassificationBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientDeckClassificationBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance ancientDeckClassificationBaseT2 : T2Space F.M := F.t2
local instance ancientDeckClassificationBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientDeckClassificationBaseLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance ancientDeckClassificationBaseSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem ancientKappa_fixed_cylinder_deck_fibres {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (T : ℝ) (hT : 0 < T)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮KappaSolutions.CylinderI, I⟯ UniversalCover F.M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (x, s))
          (mfderiv KappaSolutions.CylinderI I Psi (x, s) (v, a))
          (mfderiv KappaSolutions.CylinderI I Psi (x, s) (w, b)) =
        (2 * (T - t)) * (sphereMetric).inner x v w + a * b) :
    Function.Surjective (fun p : SphereTwo × ℝ => UniversalCover.proj (Psi p)) ∧
      (((∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1) ∧
        ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔ q = p) ∨
      ((∃ gamma₀ : FundamentalGroup F.M (default : F.M),
          gamma₀ ≠ 1 ∧ gamma₀ * gamma₀ = 1 ∧
            ∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1 ∨ gamma = gamma₀) ∧
        ((∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, p.2)) ∨
        ∃ c : ℝ, ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, 2 * c - p.2)))) := by
  classical
  let _ : ConnectedSpace F.M := hF.connected
  let _ : PathConnectedSpace F.M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨rho, hinjective, hdeck, hfree, hnoTranslation⟩ :=
    ancientKappa_exists_cylinderDeckRepresentation F hF hdim T hT Psi hproduct
  constructor
  · intro y
    let _ : PathConnectedSpace F.M := PathConnectedSpace.of_locallyPathConnectedSpace
    let y' : UniversalCover F.M :=
      ⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : F.M) y)⟩
    refine ⟨Psi.symm y', ?_⟩
    change UniversalCover.proj (Psi (Psi.symm y')) = y
    rw [Psi.apply_symm_apply]
    rfl
  · by_cases htrivial : ∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1
    · left
      refine ⟨htrivial, ?_⟩
      intro p q
      rw [ancientDeck_proj_eq_iff_exists Psi rho hdeck p q]
      constructor
      · rintro ⟨gamma, hgamma⟩
        simpa only [htrivial gamma, map_one, ancientDeck_identity_action] using hgamma
      · intro h
        refine ⟨1, ?_⟩
        simpa only [map_one, ancientDeck_identity_action] using h
    · push Not at htrivial
      obtain ⟨gamma₀, hgamma₀⟩ := htrivial
      have hmem : rho gamma₀ ∈ rho.range := MonoidHom.mem_range.mpr ⟨gamma₀, rfl⟩
      have hne : rho gamma₀ ≠ 1 := by
        intro h
        exact hgamma₀ (hinjective (h.trans rho.map_one.symm))
      have htwo := Metric.Cylinder.cylinderFreeGroup_eq_zpowers_and_two_elements
        rho.range hfree hnoTranslation (rho gamma₀) hmem hne
      have hsquare : gamma₀ * gamma₀ = 1 := by
        apply hinjective
        rw [map_mul, map_one]
        exact htwo.2.1
      have helements (gamma : FundamentalGroup F.M (default : F.M)) :
          gamma = 1 ∨ gamma = gamma₀ := by
        rcases (htwo.2.2 (rho gamma)).mp (MonoidHom.mem_range.mpr ⟨gamma, rfl⟩) with h | h
        · exact Or.inl (hinjective (h.trans rho.map_one.symm))
        · exact Or.inr (hinjective h)
      have hsphere := Metric.Cylinder.cylinderFreeGroup_sphere_eq_antipodal
        rho.range hfree hnoTranslation (rho gamma₀) hmem hne
      have hfibres := ancientDeck_proj_eq_iff_two_elements Psi rho hdeck gamma₀ helements
      right
      refine ⟨⟨gamma₀, hgamma₀, hsquare, helements⟩, ?_⟩
      rcases Metric.Cylinder.cylinderFreeGroup_line_eq_one_or_reflection
        rho.range hnoTranslation (rho gamma₀) hmem with hline | ⟨c, hline⟩
      · left
        intro p q
        simpa [hsphere, hline] using hfibres p q
      · right
        refine ⟨c, ?_⟩
        have hreflection (s : ℝ) : AffineIsometryEquiv.pointReflection ℝ c s = 2 * c - s := by
          change (c - s) + c = 2 * c - s
          ring
        intro p q
        simpa only [hsphere, hline, hreflection] using hfibres p q

theorem ancientKappa_null_plane_fixed_cylinder_deck_fibres {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∃ T : ℝ, 0 < T ∧ ∃ Psi : (SphereTwo × ℝ) ≃ₘ⟮KappaSolutions.CylinderI, I⟯ UniversalCover F.M,
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (x, s))
            (mfderiv KappaSolutions.CylinderI I Psi (x, s) (v, a))
            (mfderiv KappaSolutions.CylinderI I Psi (x, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner x v w + a * b) ∧
      Function.Surjective (fun p : SphereTwo × ℝ => UniversalCover.proj (Psi p)) ∧
      (((∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1) ∧
        ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔ q = p) ∨
      ((∃ gamma₀ : FundamentalGroup F.M (default : F.M),
          gamma₀ ≠ 1 ∧ gamma₀ * gamma₀ = 1 ∧
            ∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1 ∨ gamma = gamma₀) ∧
        ((∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, p.2)) ∨
        ∃ c : ℝ, ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, 2 * c - p.2)))) := by
  obtain ⟨T, hT, Psi, hproduct⟩ := ancientKappa_null_plane_fixed_round_cylinder
    F hF hdim t₀ ht₀ x₀ v₀ w₀ hplane hnull
  exact ⟨T, hT, Psi, hproduct,
    ancientKappa_fixed_cylinder_deck_fibres F hF hdim T hT Psi hproduct⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end x_descaf_design_111_15

set_option autoImplicit false

noncomputable section

section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientPositiveTopology : TopologicalSpace F.M := F.topology
local instance ancientPositiveCharted : ChartedSpace H F.M := F.charted
local instance ancientPositiveSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientPositiveT2 : T2Space F.M := F.t2

def AncientPositiveCurvatureOperator : Prop :=
  ∀ t : ℝ, t ≤ 0 → ∀ x : F.M, CurvatureOperatorPositiveAt (F.S.metric t) x

omit [I.Boundaryless] in
private theorem ancientKappa_positive_or_null_plane {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3) :
    AncientPositiveCurvatureOperator F ∨
      ∃ t : ℝ, t ≤ 0 ∧ ∃ x : F.M, ∃ a b : TangentSpace I x,
        0 < (F.S.metric t).inner x a a * (F.S.metric t).inner x b b -
          ((F.S.metric t).inner x a b) ^ 2 ∧
        F.S.rm04 t x (vec4 (I := I) a b b a) = 0 := by
  classical
  by_cases hpositive : AncientPositiveCurvatureOperator F
  · exact Or.inl hpositive
  · right
    change ¬ ∀ t : ℝ, t ≤ 0 → ∀ x : F.M,
      CurvatureOperatorPositiveAt (F.S.metric t) x at hpositive
    push Not at hpositive
    obtain ⟨t, ht, x, hx⟩ := hpositive
    have hR : metricAlgebraicCurvatureTensorAt (I := I) (M := F.M)
        (F.S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
      apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
      intro n c v w
      simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
        tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using
        hF.nonnegativeCurvatureOperator t (by simpa using ht) x n c v w
    obtain ⟨a, b, hgram, hzero⟩ :=
      (DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorPositiveAt_or_exists_nullPlane
        (I := I) (M := F.M) (F.S.metric t) x hdim hR).resolve_left hx
    refine ⟨t, ht, x, a, b, hgram, ?_⟩
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using hzero

omit [I.Boundaryless] in
private theorem ancientPositiveCurvatureOperator_not_null_plane
    (hF : AncientPositiveCurvatureOperator F) (hdim : Module.finrank ℝ E = 3)
    (t : ℝ) (ht : t ≤ 0) (x : F.M) (a b : TangentSpace I x)
    (hgram : 0 <
      (F.S.metric t).inner x a a * (F.S.metric t).inner x b b -
        ((F.S.metric t).inner x a b) ^ 2)
    (hnull : F.S.rm04 t x (vec4 (I := I) a b b a) = 0) : False := by
  have hpos := (curvatureOperatorPositiveAt_iff_sectional
    (F.S.metric t) x hdim).mp (hF t ht x) a b hgram
  exact (ne_of_gt hpos) hnull

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

private theorem fixedCylinder_antipodal (x : SphereTwo) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ : SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient)
        x = -x := by
  apply Subtype.ext
  rfl

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

private local instance fixedCylinderTopology : TopologicalSpace F.M := F.topology
private local instance fixedCylinderCharted : ChartedSpace H F.M := F.charted
private local instance fixedCylinderSmooth : IsManifold I ∞ F.M := F.smooth
private local instance fixedCylinderInhabited : Inhabited F.M := ⟨F.basepoint⟩
private local instance fixedCylinderT2 : T2Space F.M := F.t2
private local instance fixedCylinderSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance fixedCylinderLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
private local instance fixedCylinderSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

private theorem fixedCylinder_local
    (Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M) :
    IsLocalDiffeomorph CylinderI I ∞
      (fun p : Cylinder => UniversalCover.proj (Psi p)) :=
  isLocalDiffeomorph_comp (UniversalCover.proj_localDiffeo (I := I) (M := F.M))
    Psi.isLocalDiffeomorph

private theorem fixedCylinder_covering
    (Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M) :
    IsCoveringMap (fun p : Cylinder => UniversalCover.proj (Psi p)) :=
  (UniversalCover.proj_isCoveringMap (X := F.M)).comp_homeomorph Psi.toHomeomorph

private theorem ancientKappa_null_plane_fixed_cylinder_smooth_models {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∃ T : ℝ, 0 < T ∧ ∃ Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M,
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (x, s))
            (mfderiv CylinderI I Psi (x, s) (v, a))
            (mfderiv CylinderI I Psi (x, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner x v w + a * b) ∧
      IsLocalDiffeomorph CylinderI I ∞ (fun p : Cylinder => UniversalCover.proj (Psi p)) ∧
      IsCoveringMap (fun p : Cylinder => UniversalCover.proj (Psi p)) ∧
      Function.Surjective (fun p : Cylinder => UniversalCover.proj (Psi p)) ∧
      (((∃ d : Cylinder ≃ₘ⟮CylinderI, I⟯ F.M,
          ∀ p : Cylinder, d p = UniversalCover.proj (Psi p)) ∧
        (∀ p q : Cylinder, UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
          q = p)) ∨
      ((∃ d : (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient × ℝ) ≃ₘ⟮CylinderI, I⟯ F.M,
          ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection p) =
            UniversalCover.proj (Psi p)) ∧
        (∀ p q : Cylinder, UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
          q = p ∨ q = (-p.1, p.2))) ∨
      ((∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient ≃ₘ⟮CylinderI, I⟯ F.M,
          ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj p) =
            UniversalCover.proj (Psi p)) ∧
        (∀ p q : Cylinder, UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
          q = p ∨ q = (-p.1, -p.2)))) := by
  obtain ⟨T, hT, Psi, hproduct, hsurj, hcases⟩ :=
    ancientKappa_null_plane_fixed_cylinder_deck_fibres F hF hdim
      t₀ ht₀ x₀ v₀ w₀ hplane hnull
  refine ⟨T, hT, ?_⟩
  have hlocal := fixedCylinder_local F Psi
  have hcover := fixedCylinder_covering F Psi
  rcases hcases with ⟨_, hsingle⟩ | ⟨_, hsphere | ⟨c, hdiagonal⟩⟩
  · refine ⟨Psi, hproduct, hlocal, hcover, hsurj, Or.inl ?_⟩
    have hinj : Function.Injective (fun p : Cylinder => UniversalCover.proj (Psi p)) :=
      fun p q hpq => ((hsingle p q).mp hpq).symm
    obtain ⟨d, hd⟩ := Metric.cylinderCover_exists_diffeomorph_of_injective Psi hinj hsurj
    exact ⟨⟨d, hd⟩, hsingle⟩
  · have hfibres : ∀ p q : Cylinder,
        UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
          q = p ∨ q = (-p.1, p.2) := by
      simpa only [fixedCylinder_antipodal] using hsphere
    refine ⟨Psi, hproduct, hlocal, hcover, hsurj, Or.inr (Or.inl ⟨?_, hfibres⟩)⟩
    obtain ⟨d, hd⟩ := DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.exists_product_homeomorph
      (fun p : Cylinder => UniversalCover.proj (Psi p))
      hlocal.contMDiff.continuous hlocal.isOpenMap hsurj hfibres
    have hq : IsLocalDiffeomorph CylinderI CylinderI ∞
        DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection :=
      Topology.Manifold.isLocalDiffeomorph_prod_real DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj
        DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.isLocalDiffeomorph_proj
    obtain ⟨D, hD⟩ := Topology.Manifold.exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
      DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection hq
      DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.surjective_productProjection
      (fun p : Cylinder => UniversalCover.proj (Psi p)) hlocal d hd
    refine ⟨D, ?_⟩
    intro p
    rw [hD]
    exact hd p
  · let Psi' : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M :=
      (Metric.Cylinder.cylinderLineTranslation c).trans Psi
    have hlocal' := fixedCylinder_local F Psi'
    have hcover' := fixedCylinder_covering F Psi'
    have hsurj' := Metric.Cylinder.cylinderDeck_recenter_surjective Psi hsurj c
    have hfibres : ∀ p q : Cylinder,
        UniversalCover.proj (Psi' p) = UniversalCover.proj (Psi' q) ↔
          q = p ∨ q = (-p.1, -p.2) := by
      simpa only [fixedCylinder_antipodal] using
        Metric.Cylinder.cylinderDeck_recenter_fibres Psi c hdiagonal
    have hproduct' := Metric.Cylinder.cylinderLineTranslation_trans_pullback
      F.S.metric T Psi hproduct c
    refine ⟨Psi', hproduct', hlocal', hcover', hsurj', Or.inr (Or.inr ⟨?_, hfibres⟩)⟩
    obtain ⟨d, hd⟩ := DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.exists_homeomorph
      (fun p : Cylinder => UniversalCover.proj (Psi' p))
      hlocal'.contMDiff.continuous hlocal'.isOpenMap hsurj' hfibres
    obtain ⟨D, hD⟩ := Topology.Manifold.exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.isLocalDiffeomorph_proj
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.surjective_proj
      (fun p : Cylinder => UniversalCover.proj (Psi' p)) hlocal' d hd
    refine ⟨D, ?_⟩
    intro p
    rw [hD]
    exact hd p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => S × ℝ
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

universe u uE uH

section General

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance cylinderBranchTopology : TopologicalSpace F.M := F.topology
local instance cylinderBranchCharted : ChartedSpace H F.M := F.charted
local instance cylinderBranchSmooth : IsManifold I ∞ F.M := F.smooth
local instance cylinderBranchInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance cylinderBranchT2 : T2Space F.M := F.t2
local instance cylinderBranchLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance cylinderBranchSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

structure ShrinkingCylinderCover where
  extinctionTime : ℝ
  extinctionTime_pos : 0 < extinctionTime
  parametrization : Cylinder ≃ₘ⟮CI, I⟯ UniversalCover F.M
  metric : ∀ t : ℝ, t ≤ 0 → ∀ (y : S) (s : ℝ)
    (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
    (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner
        (parametrization (y, s))
        (mfderiv CI I parametrization (y, s) (v, a))
        (mfderiv CI I parametrization (y, s) (w, b)) =
      (2 * (extinctionTime - t)) * (gS).inner y v w + a * b
  surjective : Function.Surjective
    (fun p : Cylinder => UniversalCover.proj (parametrization p))

namespace ShrinkingCylinderCover

variable {F} (C : ShrinkingCylinderCover F)

def projection : Cylinder → F.M :=
  fun p => UniversalCover.proj (C.parametrization p)

theorem projection_local : IsLocalDiffeomorph CI I ∞ C.projection :=
  isLocalDiffeomorph_comp (UniversalCover.proj_localDiffeo (I := I) (M := F.M))
    C.parametrization.isLocalDiffeomorph

theorem projection_covering : IsCoveringMap C.projection :=
  (UniversalCover.proj_isCoveringMap (X := F.M)).comp_homeomorph
    C.parametrization.toHomeomorph

theorem projection_metric (t : ℝ) (ht : t ≤ 0) (y : S) (s : ℝ)
    (v w : TangentSpace (𝓡 2) y) (a b : ℝ) :
    (F.S.metric t).inner (C.projection (y, s))
        (mfderiv CI I C.projection (y, s) (v, a))
        (mfderiv CI I C.projection (y, s) (w, b)) =
      (2 * (C.extinctionTime - t)) * (gS).inner y v w + a * b :=
  (Metric.cylinderCover_projection_inner (F.S.metric t) C.parametrization
    (y, s) (v, a) (w, b)).trans (C.metric t ht y s v w a b)

def TrivialModel : Prop :=
  (∃ d : Cylinder ≃ₘ⟮CI, I⟯ F.M, ∀ p : Cylinder, d p = C.projection p) ∧
    ∀ d : Cylinder ≃ₜ Cylinder,
      C.projection ∘ d = C.projection ↔ d = Homeomorph.refl Cylinder

def AntipodalProductModel : Prop :=
  (∃ d : (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient × ℝ) ≃ₘ⟮CI, I⟯ F.M,
      ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection p) = C.projection p) ∧
    ∀ d : Cylinder ≃ₜ Cylinder, C.projection ∘ d = C.projection ↔
      d = Homeomorph.refl Cylinder ∨ d = ProjectiveSpace.cylinderAntipodalProductDiffeomorph.toHomeomorph

def DiagonalModel : Prop :=
  (∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient ≃ₘ⟮CI, I⟯ F.M,
      ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj p) = C.projection p) ∧
    ∀ d : Cylinder ≃ₜ Cylinder, C.projection ∘ d = C.projection ↔
      d = Homeomorph.refl Cylinder ∨ d = DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph.toHomeomorph

include C in
private theorem not_positive (hdim : Module.finrank ℝ E = 3) :
    ¬ AncientPositiveCurvatureOperator F := by
  obtain ⟨x, a, b, hgram, hnull⟩ := cylinderCover_exists_null_plane
    (F.S.metric 0) (2 * (C.extinctionTime - 0))
    (mul_pos (by norm_num) (sub_pos.mpr C.extinctionTime_pos))
    C.parametrization (C.metric 0 le_rfl)
  intro hpos
  exact ancientPositiveCurvatureOperator_not_null_plane F hpos hdim
    0 le_rfl x a b hgram hnull

end ShrinkingCylinderCover

def AncientCylinderBranch : Prop :=
  ∃ C : ShrinkingCylinderCover F,
    C.TrivialModel ∨ C.AntipodalProductModel ∨ C.DiagonalModel

theorem ancientKappa_null_plane_cylinder_branch {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (t : ℝ) (ht : t ≤ 0) (x : F.M) (a b : TangentSpace I x)
    (hgram : 0 < (F.S.metric t).inner x a a *
      (F.S.metric t).inner x b b - ((F.S.metric t).inner x a b) ^ 2)
    (hnull : F.S.rm04 t x (vec4 (I := I) a b b a) = 0) :
    AncientCylinderBranch F := by
  obtain ⟨T, hT, Psi, hmetric, _, hcover, hsurj, hcases⟩ :=
    ancientKappa_null_plane_fixed_cylinder_smooth_models F hF hdim
      t ht x a b hgram hnull
  let _ : PreconnectedSpace S := Subtype.preconnectedSpace
    (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp :
        1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let _ : Nonempty S := ⟨ProjectiveSpace.sphereEquator 0⟩
  let C : ShrinkingCylinderCover F := ⟨T, hT, Psi, hmetric, hsurj⟩
  refine ⟨C, ?_⟩
  rcases hcases with ⟨hmodel, hfibres⟩ | ⟨hmodel, hfibres⟩ | ⟨hmodel, hfibres⟩
  · refine Or.inl ⟨hmodel, ?_⟩
    intro d
    constructor
    · intro hd
      apply Homeomorph.ext
      intro p
      exact (hfibres p (d p)).mp (congrFun hd p).symm
    · rintro rfl
      rfl
  · refine Or.inr (Or.inl ⟨hmodel, ?_⟩)
    intro d
    exact Topology.Covering.covering_deck_iff_self_or_fibre_swap C.projection hcover
      ProjectiveSpace.cylinderAntipodalProductDiffeomorph.toHomeomorph hfibres d
  · refine Or.inr (Or.inr ⟨hmodel, ?_⟩)
    intro d
    exact Topology.Covering.covering_deck_iff_self_or_fibre_swap C.projection hcover
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph.toHomeomorph hfibres d

theorem ancientKappa_three_dimensional_split_branch {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3) :
    Xor (AncientPositiveCurvatureOperator F) (AncientCylinderBranch F) := by
  apply (xor_iff_or_and_not_and _ _).mpr
  constructor
  · rcases ancientKappa_positive_or_null_plane F hF hdim with hpos | hnull
    · exact Or.inl hpos
    · obtain ⟨t, ht, x, a, b, hgram, hzero⟩ := hnull
      exact Or.inr (ancientKappa_null_plane_cylinder_branch F hF hdim
        t ht x a b hgram hzero)
  · rintro ⟨hpos, C, _⟩
    exact C.not_positive hdim hpos

end General

section Oriented

variable (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) Neck.ancientTimeInterval)

local instance orientedCylinderTopology : TopologicalSpace F.M := F.topology
local instance orientedCylinderCharted : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace F.M := F.charted
local instance orientedCylinderSmooth : IsManifold ThreeModel ∞ F.M := F.smooth

theorem ShrinkingCylinderCover.not_antipodalProductModel
    (C : ShrinkingCylinderCover F) (o : TangentOrientationSection F.M) :
    ¬ C.AntipodalProductModel := by
  intro hmodel
  have hdeck := (hmodel.2 ProjectiveSpace.cylinderAntipodalProductDiffeomorph.toHomeomorph).mpr
    (Or.inr rfl)
  exact ProjectiveSpace.not_antipodal_product_localDiffeomorph o C.projection C.projection_local
    (fun p => congrFun hdeck p)

private theorem ancientKappa_three_dimensional_split_branch_oriented {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (horientable : Nonempty (TangentOrientationSection F.M)) :
    Xor (AncientPositiveCurvatureOperator F)
      (∃ C : ShrinkingCylinderCover F, C.TrivialModel ∨ C.DiagonalModel) := by
  obtain ⟨o⟩ := horientable
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have h := (xor_iff_or_and_not_and _ _).mp
    (ancientKappa_three_dimensional_split_branch F hF hdim)
  apply (xor_iff_or_and_not_and _ _).mpr
  constructor
  · rcases h.1 with hpos | ⟨C, hmodel⟩
    · exact Or.inl hpos
    · right
      refine ⟨C, ?_⟩
      rcases hmodel with htrivial | hantipodal | hdiagonal
      · exact Or.inl htrivial
      · exact (ShrinkingCylinderCover.not_antipodalProductModel F C o hantipodal).elim
      · exact Or.inr hdiagonal
  · rintro ⟨hpos, C, _⟩
    exact C.not_positive hdim hpos

end Oriented

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
