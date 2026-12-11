module

public import DifferentialGeometry.Geometry.Hyperbolic.DeckGroup
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.ThinRegionMetric
public import DifferentialGeometry.Geometry.Hyperbolic.ProjectionMetric
public import DifferentialGeometry.Geometry.Metric.Distance.Topology

public section

noncomputable section

open scoped Manifold ContDiff Bundle ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.Covering (UniversalCover SemilocallySimplyConnectedSpace
  manifold_semilocallySimplyConnectedSpace)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds (thinRegion)

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "H₃" => DifferentialGeometry.Hyperbolic.HUpper 3
local notation "B₃" => _root_.DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.BoundaryH 3

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₃ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
  (κ : ℝ) (hκ : κ < 0) (x₀ : M)
  (hsec : ∀ (x : M) (X Y : TangentSpace I x),
    Curvature.metricRm04StandardAt g x X Y Y X =
      κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem min_le_riemannianEDistOf_of_thinRegion_scalar :
    letI : Inhabited M := ⟨x₀⟩
    letI : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
    letI : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
    letI : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let gN := scaleMetric (-κ) (neg_pos.mpr hκ) g
    let ĝ := UniversalCover.liftedMetric (I := I) gN
    let hĝ : RiemannianMetricComplete ĝ := UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
    letI : IsManifold I 1 (UniversalCover M) :=
      IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
    letI : TopologicalSpace.MetrizableSpace (UniversalCover M) := Manifold.metrizableSpace I (UniversalCover M)
    letI : T3Space (UniversalCover M) := inferInstance
    letI : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) := ⟨ĝ.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
      ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace (UniversalCover M) := EMetricSpace.ofRiemannianMetric I (UniversalCover M)
    letI : PseudoEMetricSpace (UniversalCover M) :=
      (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
    letI : CompleteSpace (UniversalCover M) := hĝ.complete
    ∀ (i : E₃ ≃ₗᵢ[ℝ] TangentSpace I (UniversalCover.basePoint (X := M))),
      let ρ := normalizedUniversalCoverDeckRepresentation g hg κ hκ x₀ hsec i
      let σ := (Hyperboloid.projectiveOrthogonalGroupEquiv 2 :
        (Hyperboloid E₃ ≃ᵢ Hyperboloid E₃) →* DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.PO 3 1).comp ρ
      let pH := normalizedUniversalCoverProjection g hg κ hκ x₀ hsec i
      ∀ (r : ℝ) (S : Set B₃) (p q : H₃) (R : ℝ),
        p ∈ interior (thinRegion (by decide : 1 ≤ 3) σ.range r S) →
        q ∈ interior (thinRegion (by decide : 1 ≤ 3) σ.range r S) →
        riemannianBallOf g (pH p) R ⊆ pH '' interior (thinRegion (by decide : 1 ≤ 3) σ.range r S) →
        ∀ (b : H₃ → ℝ), LipschitzWith 1 b →
        (∀ γ : LorentzModel.Cusps.CrossSections.endStabilizer (by decide : 1 ≤ 3) σ.range S, ∀ z : H₃,
          b ((LorentzModel.poMulAction (by decide : 1 ≤ 3)).smul (γ : DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.PO 3 1) z) = b z) →
        ENNReal.ofReal (min R (|b q - b p| / Real.sqrt (-κ))) ≤ riemannianEDistOf g (pH p) (pH q) := by
  let _ : Inhabited M := ⟨x₀⟩
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let gN := scaleMetric (-κ) (neg_pos.mpr hκ) g
  let ĝ := UniversalCover.liftedMetric (I := I) gN
  let hĝ : RiemannianMetricComplete ĝ := UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
  let _ : IsManifold I 1 (UniversalCover M) :=
    IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace (UniversalCover M) := Manifold.metrizableSpace I (UniversalCover M)
  let _ : T3Space (UniversalCover M) := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) := ⟨ĝ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
    ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace (UniversalCover M) := EMetricSpace.ofRiemannianMetric I (UniversalCover M)
  let _ : PseudoEMetricSpace (UniversalCover M) :=
    (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
  let _ : CompleteSpace (UniversalCover M) := hĝ.complete
  dsimp only
  intro i r S p q R hp hq hball b hLip hinv
  let ρ := normalizedUniversalCoverDeckRepresentation g hg κ hκ x₀ hsec i
  let σ := (Hyperboloid.projectiveOrthogonalGroupEquiv 2 :
    (Hyperboloid E₃ ≃ᵢ Hyperboloid E₃) →* DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.PO 3 1).comp ρ
  let pH := normalizedUniversalCoverProjection g hg κ hκ x₀ hsec i
  let _ := LorentzModel.EquivariantMaps.subAction (by decide : 1 ≤ 3) σ.range
  let piQ : H₃ → MulAction.orbitRel.Quotient σ.range H₃ := Quotient.mk _
  let F := normalizedUniversalCoverProjectiveQuotientHomeomorph g hg κ hκ x₀ hsec i
  have hF (z : H₃) : F (piQ z) = pH z :=
    normalizedUniversalCoverProjectiveQuotientHomeomorph_apply_mk g hg κ hκ x₀ hsec i z
  have hfiber {y z : H₃} (he : pH y = pH z) : piQ y = piQ z :=
    F.injective ((hF y).trans (he.trans (hF z).symm))
  let _ : DiscreteTopology ρ.range :=
    discreteTopology_range_normalizedUniversalCoverDeckRepresentation g hg κ hκ x₀ hsec i
  have hΓ : IsDiscrete (SetLike.coe σ.range) := by
    have hd : IsDiscrete (SetLike.coe ρ.range) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
    rw [show σ = (Hyperboloid.projectiveOrthogonalGroupEquiv 2 :
      (Hyperboloid E₃ ≃ᵢ Hyperboloid E₃) →* DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.PO 3 1).comp ρ from rfl,
      MonoidHom.range_comp]
    exact hd.image (Hyperboloid.projectiveOrthogonalGroupEquiv 2).toHomeomorph.isInducing
  have hmodel : piQ '' Metric.ball p (Real.sqrt (-κ) * R) ⊆
      piQ '' interior (thinRegion (by decide : 1 ≤ 3) σ.range r S) := by
    rintro z ⟨y, hy, rfl⟩
    have hyimage : pH y ∈ riemannianBallOf g (pH p) R := by
      have he := image_ball_normalizedUniversalCoverProjection_original_metric g hg κ hκ x₀ hsec i p R
      exact he ▸ ⟨y, hy, rfl⟩
    obtain ⟨u, hu, heu⟩ := hball hyimage
    exact ⟨u, hu, hfiber heu⟩
  have hlabel := LorentzModel.Orbifolds.ball_subset_interior_thinRegion_of_quotient_image_subset
    (by decide : 1 ≤ 3) σ.range hΓ r S hp hmodel
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hmetricBall (y : M) {r : ℝ} (hr : 0 < r) :
      riemannianBallOf g y r = Metric.ball y r := by
    ext z
    change edist y z < ENNReal.ofReal r ↔ dist z y < r
    rw [edist_dist, dist_comm, ENNReal.ofReal_lt_ofReal_iff hr]
  have hballImage : ∀ x r, 0 < r →
      pH '' Metric.ball x r = Metric.ball (pH x) (r / Real.sqrt (-κ)) := by
    intro x r hr
    have hs : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
    have h := image_ball_normalizedUniversalCoverProjection_original_metric
      g hg κ hκ x₀ hsec i x (r / Real.sqrt (-κ))
    rw [show Real.sqrt (-κ) * (r / Real.sqrt (-κ)) = r by field_simp [hs.ne']] at h
    rw [h, hmetricBall (pH x) (div_pos hr hs)]
  have hconst : ∀ x ∈ interior (thinRegion (by decide : 1 ≤ 3) σ.range r S),
      ∀ y ∈ interior (thinRegion (by decide : 1 ≤ 3) σ.range r S),
        pH x = pH y → b x = b y := by
    intro x hx y hy hxy
    exact LorentzModel.Orbifolds.eq_of_quotient_eq_of_mem_interior_thinRegion
      (by decide : 1 ≤ 3) σ.range hΓ r S b hinv hx hy (hfiber hxy)
  have hR : Metric.ball p (Real.sqrt (-κ) * R) ⊆
      interior (thinRegion (by decide : 1 ≤ 3) σ.range r S) := hlabel
  have hmain := min_le_dist_of_ball_image_eq_of_lipschitz_invariant
    (pi := pH) (hc := Real.sqrt_pos.mpr (neg_pos.mpr hκ))
    hballImage b hLip hconst hq hR
  have hdist : dist (pH p) (pH q) =
      (riemannianEDistOf g (pH p) (pH q)).toReal := by
    rw [dist_edist, SmoothRiemannianMetric.toPseudoMetricSpace_edist]
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g (pH p) (pH q))]
  exact ENNReal.ofReal_le_ofReal (hdist ▸ hmain)

end DifferentialGeometry.Geometry.Hyperbolic
