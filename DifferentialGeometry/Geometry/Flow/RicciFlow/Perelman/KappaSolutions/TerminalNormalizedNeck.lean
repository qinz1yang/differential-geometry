module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CylinderExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderBranch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitSurface
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderDeckRepresentation
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderFreeGroupClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderScalarNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedScalarConvergence
public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedLine
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderDeckRecentering
public import DifferentialGeometry.Geometry.Metric.UniversalCover.CylinderDescent
public import DifferentialGeometry.Geometry.Neck.SpatialNeckDetection
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
public import DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

namespace SpatialNeckWitness

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness.ofScaleMetric {h : SmoothRiemannianMetric I M}
    {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere} {p : M} {epsilon : ℝ}
    (c : ℝ) (hc : 0 < c)
    (W : DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness (scaleMetric c hc h) yStar p epsilon) :
    DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness h yStar p epsilon := by
  have hR : 0 < metricScalarAt (I := I) h p := by
    have hpos := W.scalar_pos
    rw [metricScalarAt_scaleMetric] at hpos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc)).mp hpos
  have hcomplete : RiemannianMetricComplete (I := I) h :=
    W.complete.of_lower (inv_pos.mpr hc) (fun x v => by
      rw [scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  refine {
    dimension_three := W.dimension_three
    complete := hcomplete
    epsilon_pos := W.epsilon_pos
    scalar_pos := hR
    embedding := W.embedding
    smooth_embedding := W.smooth_embedding
    marked := W.marked
    normalizedMetric := W.normalizedMetric
    normalized_inner := ?_
    closeness := W.closeness }
  intro x V Z
  rw [W.normalized_inner, DifferentialGeometry.Geometry.Neck.spatialNeckScale_inv_sq _ _ W.scalar_pos,
    DifferentialGeometry.Geometry.Neck.spatialNeckScale_inv_sq _ _ hR, scaleMetric_inner, metricScalarAt_scaleMetric]
  field_simp [hc.ne']

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness.ofScaleMetric_embedding {h : SmoothRiemannianMetric I M}
    {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere} {p : M} {epsilon : ℝ}
    (c : ℝ) (hc : 0 < c)
    (W : DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness (scaleMetric c hc h) yStar p epsilon) :
    (W.ofScaleMetric c hc).embedding = W.embedding := rfl

end SpatialNeckWitness

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

section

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
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

private theorem ancientCylinderModels_antipodal (x : SphereTwo) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ : SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient)
        x = -x := by
  apply Subtype.ext
  rfl

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance ancientCylinderModelsTopology : TopologicalSpace F.M := F.topology
local instance ancientCylinderModelsCharted : ChartedSpace H F.M := F.charted
local instance ancientCylinderModelsSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientCylinderModelsInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance ancientCylinderModelsT2 : T2Space F.M := F.t2
local instance ancientCylinderModelsSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientCylinderModelsLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance ancientCylinderModelsSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

private theorem ancientCylinderModels_local
    (Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M) :
    IsLocalDiffeomorph CylinderI I ∞
      (fun p : Cylinder => UniversalCover.proj (Psi p)) :=
  isLocalDiffeomorph_comp (UniversalCover.proj_localDiffeo (I := I) (M := F.M))
    Psi.isLocalDiffeomorph

private theorem ancientCylinderModels_metric (T : ℝ)
    (Psi : Cylinder ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 * (T - t)) * (sphereMetric).inner x v w + a * b) :
    ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (F.S.metric t).inner (UniversalCover.proj (Psi (x, s)))
          (mfderiv CylinderI I (fun p : Cylinder => UniversalCover.proj (Psi p))
            (x, s) (v, a))
          (mfderiv CylinderI I (fun p : Cylinder => UniversalCover.proj (Psi p))
            (x, s) (w, b)) =
        (2 * (T - t)) * (sphereMetric).inner x v w + a * b := by
  intro t ht x s v w a b
  exact (Metric.cylinderCover_projection_inner (F.S.metric t) Psi
    (x, s) (v, a) (w, b)).trans (hproduct t ht x s v w a b)

private theorem ancientKappa_null_plane_cylinder_topological_models {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∃ T : ℝ, 0 < T ∧ ∃ pi : Cylinder → F.M,
      IsLocalDiffeomorph CylinderI I ∞ pi ∧ Function.Surjective pi ∧
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (F.S.metric t).inner (pi (x, s))
            (mfderiv CylinderI I pi (x, s) (v, a))
            (mfderiv CylinderI I pi (x, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner x v w + a * b) ∧
      ((∃ d : Cylinder ≃ₘ⟮CylinderI, I⟯ F.M, ∀ p : Cylinder, d p = pi p) ∨
        (∃ d : (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient × ℝ) ≃ₜ F.M,
          ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection p) = pi p) ∨
        ∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient ≃ₜ F.M,
          ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj p) = pi p) := by
  obtain ⟨T, hT, Psi, hproduct, hsurjective, hcases⟩ :=
    ancientKappa_null_plane_fixed_cylinder_deck_fibres F hF hdim
      t₀ ht₀ x₀ v₀ w₀ hplane hnull
  have hlocal := ancientCylinderModels_local F Psi
  rcases hcases with ⟨_, hsingle⟩ | ⟨_, hsphere | ⟨c, hdiagonal⟩⟩
  · have hinjective : Function.Injective
        (fun p : Cylinder => UniversalCover.proj (Psi p)) :=
      fun p q hpq => ((hsingle p q).mp hpq).symm
    obtain ⟨d, hd⟩ := Metric.cylinderCover_exists_diffeomorph_of_injective
      Psi hinjective hsurjective
    exact ⟨T, hT, _, hlocal, hsurjective,
      ancientCylinderModels_metric F T Psi hproduct, Or.inl ⟨d, hd⟩⟩
  · have hfibres : ∀ p q : Cylinder,
        UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
          q = p ∨ q = (-p.1, p.2) := by
      simpa only [ancientCylinderModels_antipodal] using hsphere
    obtain ⟨d, hd⟩ := DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.exists_product_homeomorph
      (fun p : Cylinder => UniversalCover.proj (Psi p))
      hlocal.contMDiff.continuous hlocal.isOpenMap hsurjective hfibres
    exact ⟨T, hT, _, hlocal, hsurjective,
      ancientCylinderModels_metric F T Psi hproduct, Or.inr (Or.inl ⟨d, hd⟩)⟩
  · let Psi' := (Metric.Cylinder.cylinderLineTranslation c).trans Psi
    have hlocal' := ancientCylinderModels_local F Psi'
    have hsurjective' := Metric.Cylinder.cylinderDeck_recenter_surjective Psi hsurjective c
    have hfibres : ∀ p q : Cylinder,
        UniversalCover.proj (Psi' p) = UniversalCover.proj (Psi' q) ↔
          q = p ∨ q = (-p.1, -p.2) := by
      simpa only [ancientCylinderModels_antipodal] using
        Metric.Cylinder.cylinderDeck_recenter_fibres Psi c hdiagonal
    obtain ⟨d, hd⟩ := DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.exists_homeomorph
      (fun p : Cylinder => UniversalCover.proj (Psi' p))
      hlocal'.contMDiff.continuous hlocal'.isOpenMap hsurjective' hfibres
    have hproduct' := Metric.Cylinder.cylinderLineTranslation_trans_pullback
      F.S.metric T Psi hproduct c
    exact ⟨T, hT, _, hlocal', hsurjective',
      ancientCylinderModels_metric F T Psi' hproduct', Or.inr (Or.inr ⟨d, hd⟩)⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance ancientCylinderSmoothTopology : TopologicalSpace F.M := F.topology
local instance ancientCylinderSmoothCharted : ChartedSpace H F.M := F.charted
local instance ancientCylinderSmoothManifold : IsManifold I ∞ F.M := F.smooth
local instance ancientCylinderSmoothT2 : T2Space F.M := F.t2

private theorem ancientKappa_null_plane_cylinder_smooth_models {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∃ T : ℝ, 0 < T ∧ ∃ pi : Cylinder → F.M,
      IsLocalDiffeomorph CylinderI I ∞ pi ∧ Function.Surjective pi ∧
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (F.S.metric t).inner (pi (x, s))
            (mfderiv CylinderI I pi (x, s) (v, a))
            (mfderiv CylinderI I pi (x, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner x v w + a * b) ∧
      ((∃ d : Cylinder ≃ₘ⟮CylinderI, I⟯ F.M, ∀ p : Cylinder, d p = pi p) ∨
        (∃ d : (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient × ℝ) ≃ₘ⟮CylinderI, I⟯ F.M,
          ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection p) = pi p) ∨
        ∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient ≃ₘ⟮CylinderI, I⟯ F.M,
          ∀ p : Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj p) = pi p) := by
  obtain ⟨T, hT, pi, hlocal, hsurj, hmetric, hcases⟩ :=
    ancientKappa_null_plane_cylinder_topological_models F hF hdim
      t₀ ht₀ x₀ v₀ w₀ hplane hnull
  refine ⟨T, hT, pi, hlocal, hsurj, hmetric, ?_⟩
  rcases hcases with htrivial | ⟨d, hd⟩ | ⟨d, hd⟩
  · exact Or.inl htrivial
  · have hq : IsLocalDiffeomorph CylinderI CylinderI ∞
        DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection :=
      Topology.Manifold.isLocalDiffeomorph_prod_real DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj
        DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.isLocalDiffeomorph_proj
    obtain ⟨D, hD⟩ := Topology.Manifold.exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
      DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.productProjection hq
      DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.surjective_productProjection pi hlocal d hd
    refine Or.inr (Or.inl ⟨D, ?_⟩)
    intro p
    rw [hD]
    exact hd p
  · obtain ⟨D, hD⟩ := Topology.Manifold.exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.isLocalDiffeomorph_proj
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.surjective_proj pi hlocal d hd
    refine Or.inr (Or.inr ⟨D, ?_⟩)
    intro p
    rw [hD]
    exact hd p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (G : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance terminalCylinderSourceTopology : TopologicalSpace F.M := F.topology
local instance terminalCylinderSourceCharted : ChartedSpace H F.M := F.charted
local instance terminalCylinderSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalCylinderLimitTopology : TopologicalSpace G.M := G.topology
local instance terminalCylinderLimitCharted : ChartedSpace H G.M := G.charted
local instance terminalCylinderLimitSmooth : IsManifold I ∞ G.M := G.smooth
local instance terminalCylinderLimitT2 : T2Space G.M := G.t2

theorem exists_cylinder_of_terminalCurvatureNormalizedFlowSeq_limit
    {kappa : ℝ} (hK : KLim kappa F) (hG : IsAncientKappaSolution (I := I) kappa G)
    (hdim : Module.finrank ℝ E = 3)
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto
      (fun i => (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)) (G.atTime 0) psi)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k =
      Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k)
    (hEuclidean : Nonempty (F.M ≃ₘ⟮I, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))) :
    ∃ T : ℝ, 0 < T ∧ ∃ d : Cylinder ≃ₘ⟮CylinderI, I⟯ G.M,
      ∀ t : ℝ, t ≤ 0 → ∀ (y : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
        (G.S.metric t).inner (d (y, s))
            (mfderiv CylinderI I d (y, s) (v, a))
            (mfderiv CylinderI I d (y, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner y v w + a * b := by
  have hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcanonical k]
    rfl
  obtain ⟨v, w, hplane, hnull⟩ :=
    exists_null_plane_of_terminalCurvatureNormalizedFlowSeq_limit
      F hK (by omega : 2 ≤ Module.finrank ℝ E) p x hQ hescape hscaled hpsi Phi C
      hcanonical hreference (hG.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
      hG.connected G.basepoint
  have hnull' : G.S.rm04 0 G.basepoint (vec4 (I := I) v w w v) = 0 := by
    change metricRm04StandardAt (I := I) (G.S.metric 0) G.basepoint v w w v = 0 at hnull
    exact hnull
  obtain ⟨T, hT, pi, _, _, hmetric, hcases⟩ :=
    ancientKappa_null_plane_cylinder_smooth_models G hG hdim 0 le_rfl G.basepoint v w
      hplane hnull'
  obtain ⟨eSource⟩ := hEuclidean
  have hexclude := Compactness.CheegerGromov.Pointed.pointedLimit_not_nontrivialCylinderQuotient_diffeomorph
    Phi (fun _ => eSource)
  rcases hcases with ⟨d, hd⟩ | ⟨d, _⟩ | ⟨d, _⟩
  · refine ⟨T, hT, d, ?_⟩
    have hfun : (d : Cylinder → G.M) = pi := funext hd
    rw [hfun]
    exact hmetric
  · exact False.elim (hexclude.1 ⟨d⟩)
  · exact False.elim (hexclude.2 ⟨d⟩)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (G : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance terminalNeckSourceTopology : TopologicalSpace F.M := F.topology
local instance terminalNeckSourceCharted : ChartedSpace H F.M := F.charted
local instance terminalNeckSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalNeckSourceT2 : T2Space F.M := F.t2
local instance terminalNeckSourceSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance terminalNeckLimitTopology : TopologicalSpace G.M := G.topology
local instance terminalNeckLimitCharted : ChartedSpace H G.M := G.charted
local instance terminalNeckLimitSmooth : IsManifold I ∞ G.M := G.smooth
private local instance terminalNeckLimitT2 : T2Space G.M := G.t2
private local instance terminalNeckLimitSigma : SigmaCompactSpace G.M := G.sigmaCompact

theorem terminalCurvatureNormalizedFlowSeq_limit_eventually_spatialNeckWitness
    {kappa : ℝ} (hK : KLim kappa F) (hG : IsAncientKappaSolution (I := I) kappa G)
    (hdim : Module.finrank ℝ E = 3)
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto
      (fun i => (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)) (G.atTime 0) psi)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k =
      Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k)
    (hEuclidean : Nonempty (F.M ≃ₘ⟮I, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))) :
    ∃ (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere)
      (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, I⟯ G.M),
      e (yStar, 0) = G.basepoint ∧
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (G.S.metric 0) e = Metric.Cylinder.doubleSphereCylinderMetric ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
        ∃ W : Neck.SpatialNeck.SpatialNeckWitness (F.S.metric 0) yStar (x (psi k)) epsilon,
          ∀ z : Neck.SpatialNeck.spatialNeckBuffer epsilon,
            W.embedding z = Phi.map k
              (e (Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) (by positivity)
                (z : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) := by
  obtain ⟨T, hT, d, hproduct⟩ :=
    exists_cylinder_of_terminalCurvatureNormalizedFlowSeq_limit
      F G hK hG hdim p x hQ hescape hscaled hpsi Phi C hcanonical hEuclidean
  have hscalar :=
    terminalCurvatureNormalizedFlowSeq_limit_scalar_base_one F hK x hQ Phi C hcanonical
  change metricScalarAt (I := I) (G.S.metric 0) G.basepoint = 1 at hscalar
  obtain ⟨yStar, e, hmarked, hmetric, _⟩ := exists_marked_normalized_cylinder
    G.S.metric T hT d hproduct G.basepoint hscalar
  refine ⟨yStar, e, hmarked, hmetric, ?_⟩
  intro epsilon hepsilon
  obtain ⟨k0, hk0⟩ := DifferentialGeometry.Geometry.Neck.pointedCylinderLimit_eventually_spatialNeckWitness
    Phi C hcanonical hdim
    (fun k => (terminalCurvatureNormalizedFlowSeq_complete F hK x hQ).complete_on
      k 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
    (terminalCurvatureNormalizedFlowSeq_scalar_base F hK x hQ)
    yStar e hmarked hmetric epsilon hepsilon
  refine ⟨k0, fun k hk => ?_⟩
  have hscaledWitness :
      ∃ W : Neck.SpatialNeck.SpatialNeckWitness
          (scaleMetric (F.S.scalar 0 (x (psi k))) (hQ (psi k)) (F.S.metric 0))
          yStar (x (psi k)) epsilon,
        ∀ z : Neck.SpatialNeck.spatialNeckBuffer epsilon,
          W.embedding z = Phi.map k
            (e (Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) (by positivity)
              (z : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) := by
    rw [← terminalCurvatureNormalizedFlowSeq_metric F hK x hQ (psi k)]
    exact hk0 k hk
  obtain ⟨W, hW⟩ := hscaledWitness
  exact ⟨W.ofScaleMetric (F.S.scalar 0 (x (psi k))) (hQ (psi k)), hW⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
