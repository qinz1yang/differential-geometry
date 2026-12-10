module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorTransfer
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

universe u v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section Cut

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

def regionCut (a : ℝ) : TopologicalSpace.Opens W.Carrier :=
  ⟨{x | ENNReal.ofReal a < distanceToBoundary W g x}, isOpen_lt_distanceToBoundary W g a⟩

variable [ConnectedSpace W.Carrier] (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem completion_isometric_cut {a : ℝ}
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) :
    have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
    ((regionCut W g a : Set W.Carrier) ⊆ (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm.source) ∧
    ∀ x ∈ (regionCut W g a : Set W.Carrier), ∀ v w : TangentSpace W.model x,
      g.inner x v w = ĝ.inner ((DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x)
        (mfderiv W.model (𝓡 3) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x v)
        (mfderiv W.model (𝓡 3) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x w) := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  have hint : ∀ x ∈ (regionCut W g a : Set W.Carrier), x ∈ W.model.interior W.Carrier :=
    fun x hx => mem_interior_of_distanceToBoundary_pos W g
      (lt_of_le_of_lt zero_le (show ENNReal.ofReal a < distanceToBoundary W g x from hx))
  refine ⟨fun x hx => DifferentialGeometry.Geometry.Boundary.mem_interiorInclusion_target W (hint x hx), fun x hx v w => ?_⟩
  have hsrc : x ∈ (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm.source :=
    DifferentialGeometry.Geometry.Boundary.mem_interiorInclusion_target W (hint x hx)
  have hd : ENNReal.ofReal a ≤ distanceToBoundary W g ((DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x) := by
    rw [DifferentialGeometry.Geometry.Boundary.val_interiorInclusion_symm W (hint x hx)]
    exact (show ENNReal.ofReal a < distanceToBoundary W g x from hx).le
  rw [heq _ hd]
  exact DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_isometric W g x hsrc v w

theorem image_val_riemannianBallOf_cut {a : ℝ} (ha : 0 ≤ a)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (q : W.pieceInterior ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hq : ENNReal.ofReal (r + a) ≤ distanceToBoundary W g q) :
    Subtype.val '' riemannianBallOf ĝ q r = riemannianBallOf g q.val r := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_cut W g ĝ heq
  have hball : riemannianBallOf g q.val r ⊆ (regionCut W g a : Set W.Carrier) :=
    riemannianBallOf_subset_lt_distanceToBoundary W g hr ha hq
  have himage := image_riemannianBallOf_of_isometricOnOpen g ĝ
    (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm hsrc hiso hball
  rw [DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W q] at himage
  rw [← himage, Set.image_image]
  refine (Set.image_congr fun y hy => ?_).trans (Set.image_id _)
  exact DifferentialGeometry.Geometry.Boundary.val_interiorInclusion_symm W (mem_interior_of_distanceToBoundary_pos W g
    (lt_of_le_of_lt zero_le (hball hy)))

theorem riemannianEDistOf_cut_eq {a : ℝ} (ha : 0 ≤ a)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (q : W.pieceInterior ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hq : ENNReal.ofReal (r + a) ≤ distanceToBoundary W g q) {x y : W.pieceInterior ⊤}
    (hx : x ∈ riemannianBallOf ĝ q (r / 4)) (hy : y ∈ riemannianBallOf ĝ q (r / 4)) :
    riemannianEDistOf ĝ x y = riemannianEDistOf g x.val y.val := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_cut W g ĝ heq
  have hball : riemannianBallOf g q.val r ⊆ (regionCut W g a : Set W.Carrier) :=
    riemannianBallOf_subset_lt_distanceToBoundary W g hr ha hq
  have hq4 : ENNReal.ofReal (r / 4 + a) ≤ distanceToBoundary W g q :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hq
  have hb4 := image_val_riemannianBallOf_cut W g ĝ ha heq q (by linarith) hq4
  have hx' : x.val ∈ riemannianBallOf g q.val (r / 4) := hb4 ▸ ⟨x, hx, rfl⟩
  have hy' : y.val ∈ riemannianBallOf g q.val (r / 4) := hb4 ▸ ⟨y, hy, rfl⟩
  have h := riemannianEDistOf_of_isometricOnOpen g ĝ (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm hsrc
    hiso hball hx' hy'
  rwa [DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W x, DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W y] at h

theorem scaledSplittingRank_cut_eq {a : ℝ} (ha : 0 ≤ a)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ x, 0 < ρ x) (β : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hβR : ∀ k ≤ 3, (β k)⁻¹ ≤ R) (q : W.pieceInterior ⊤)
    (hq : ENNReal.ofReal (4 * (R * ρ q) + a) ≤ distanceToBoundary W g q) :
    have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
    @scaledSplittingRank.{u, v} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
        (fun x => ρ x) (fun x => hρ x) β q =
      @scaledSplittingRank.{u, v} W.Carrier (inducedMetricSpace g) ρ hρ β q.val := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  have hRρ : 0 ≤ R * ρ q := (mul_pos hR (hρ q)).le
  have hq1 : ENNReal.ofReal (R * ρ q + a) ≤ distanceToBoundary W g q :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hq
  have hball := image_val_riemannianBallOf_cut W g ĝ ha heq q hRρ hq1
  have hballN : @Metric.ball (W.pieceInterior ⊤) (inducedMetricSpace ĝ).toPseudoMetricSpace q
      (R * ρ q) = riemannianBallOf ĝ q (R * ρ q) := inducedMetricSpace_ball ĝ q _
  have hballW : @Metric.ball W.Carrier (inducedMetricSpace g).toPseudoMetricSpace q.val
      (R * ρ q) = riemannianBallOf g q.val (R * ρ q) := inducedMetricSpace_ball g q.val _
  refine DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_eq_of_ballIsometry (inducedMetricSpace g) (inducedMetricSpace ĝ)
    Subtype.val rfl ρ hρ (fun x => ρ x) (fun x => hρ x) rfl β hR hβR ?_ ?_
  · intro x hx y hy
    rw [hballN] at hx hy
    have h4 : R * ρ q = 4 * (R * ρ q) / 4 := by ring
    rw [h4] at hx hy
    have h := riemannianEDistOf_cut_eq W g ĝ ha heq q (by linarith) hq hx hy
    rw [inducedMetricSpace_dist g, inducedMetricSpace_dist ĝ, h]
  · rw [hballN, hballW, hball]

omit [ConnectedSpace W.Carrier] in
private theorem completion_cut_metric_transfer_BDRY1
    [ConnectedSpace (W.pieceInterior ⊤)]
    (g₁ : SmoothRiemannianMetric W.model W.Carrier)
    (h₁ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (U : TopologicalSpace.Opens W.Carrier)
    (hsrc : (U : Set W.Carrier) ⊆ (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm.source)
    (hiso : ∀ x ∈ (U : Set W.Carrier), ∀ v w : TangentSpace W.model x,
      g₁.inner x v w = h₁.inner ((DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x)
        (mfderiv W.model (𝓡 3) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x v)
        (mfderiv W.model (𝓡 3) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x w)) :
    (∀ x : W.pieceInterior ⊤, x.val ∈ U → ∀ κ : ℝ,
      SectionalBoundedBelowAt h₁ x κ ↔ SectionalBoundedBelowAt g₁ x.val κ) ∧
    (∀ x : W.pieceInterior ⊤, x.val ∈ U → ∀ k : ℕ,
      curvatureDerivativeNorm h₁ k x = curvatureDerivativeNorm g₁ k x.val) ∧
    ∀ (q : W.pieceInterior ⊤) (r : ℝ), riemannianBallOf g₁ q.val r ⊆ U →
      DifferentialGeometry.Geometry.Measure.ballVolume h₁ q r = DifferentialGeometry.Geometry.Measure.ballVolume g₁ q.val r := by
  refine ⟨fun x hx κ => ?_, fun x hx k => ?_, fun q r hball => ?_⟩
  · have h := Naturality.Pullback.sectionalBoundedBelowAt_iff_of_isometricOnOpen g₁ h₁
      (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm U.isOpen hsrc hiso hx (κ := κ)
    exact Eq.ndrec
      (motive := fun y => SectionalBoundedBelowAt h₁ y κ ↔ SectionalBoundedBelowAt g₁ x.val κ)
      h.symm (DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W x)
  · have h := curvatureDerivativeNorm_of_isometricOnOpen g₁ h₁
      (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm U hsrc hiso k hx
    exact Eq.ndrec
      (motive := fun y => curvatureDerivativeNorm h₁ k y = curvatureDerivativeNorm g₁ k x.val)
      h.symm (DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W x)
  · have h := DifferentialGeometry.Geometry.Measure.ballVolume_of_isometricOnOpen g₁ h₁ (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm
      U.isOpen hsrc hiso hball
    exact Eq.ndrec (motive := fun y => DifferentialGeometry.Geometry.Measure.ballVolume h₁ y r = DifferentialGeometry.Geometry.Measure.ballVolume g₁ q.val r)
      h (DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W q)

theorem completion_cut_local_data {a : ℝ} (ha : 0 ≤ a)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ x : W.pieceInterior ⊤, ENNReal.ofReal a < distanceToBoundary W g x → ∀ κ : ℝ,
      (SectionalBoundedBelowAt ĝ x κ ↔ SectionalBoundedBelowAt g x.val κ) ∧
      (SectionalBoundedBelowAt (normalizedCenterMetric ĝ ρ hρ) x κ ↔
        SectionalBoundedBelowAt (normalizedCenterMetric g ρ hρ) x.val κ)) ∧
    (∀ x : W.pieceInterior ⊤, ENNReal.ofReal a < distanceToBoundary W g x → ∀ k : ℕ,
      curvatureDerivativeNorm ĝ k x = curvatureDerivativeNorm g k x.val ∧
      curvatureDerivativeNorm (normalizedCenterMetric ĝ ρ hρ) k x =
        curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k x.val) ∧
    ∀ (q : W.pieceInterior ⊤) {r : ℝ}, 0 ≤ r →
      ENNReal.ofReal (r * ρ + a) ≤ distanceToBoundary W g q →
      DifferentialGeometry.Geometry.Measure.ballVolume ĝ q (r * ρ) = DifferentialGeometry.Geometry.Measure.ballVolume g q.val (r * ρ) ∧
        DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric ĝ ρ hρ) q r =
          DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric g ρ hρ) q.val r := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_cut W g ĝ heq
  have hisoN := scaleMetric_isometricOn g ĝ _ hiso (inv_pos.mpr (sq_pos_of_pos hρ))
  have h := completion_cut_metric_transfer_BDRY1 W g ĝ (regionCut W g a) hsrc hiso
  have hN := completion_cut_metric_transfer_BDRY1 W (normalizedCenterMetric g ρ hρ)
    (normalizedCenterMetric ĝ ρ hρ) (regionCut W g a) hsrc hisoN
  refine ⟨fun x hx κ => ⟨h.1 x hx κ, hN.1 x hx κ⟩,
    fun x hx k => ⟨h.2.1 x hx k, hN.2.1 x hx k⟩, fun q r hr hq => ?_⟩
  have hball : riemannianBallOf g q.val (r * ρ) ⊆ (regionCut W g a : Set W.Carrier) :=
    riemannianBallOf_subset_lt_distanceToBoundary W g (mul_nonneg hr hρ.le) ha hq
  have hballN : riemannianBallOf (normalizedCenterMetric g ρ hρ) q.val r ⊆
      (regionCut W g a : Set W.Carrier) := by
    rw [normalizedCenterMetric_ball]
    exact hball
  exact ⟨h.2.2 q (r * ρ) hball, hN.2.2 q r hballN⟩

theorem exists_interior_completion_four_ranks (ρ : W.Carrier → ℝ) (hρ : ∀ x, 0 < ρ x)
    (β : ℕ → ℝ) {R : ℝ} (hR : 0 < R) (hβR : ∀ k ≤ 3, (β k)⁻¹ ≤ R) :
    have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
    ∃ ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤),
      (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
        ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) ∧
      (letI := inducedMetricSpace ĝ
      CompleteSpace (W.pieceInterior ⊤)) ∧
      ∀ q : W.pieceInterior ⊤, ENNReal.ofReal (4 * (R * ρ q) + 4) ≤ distanceToBoundary W g q →
        @scaledSplittingRank.{u, v} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
            (fun x => ρ x) (fun x => hρ x) β q =
          @scaledSplittingRank.{u, v} W.Carrier (inducedMetricSpace g) ρ hρ β q.val := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨ĝ, hcomplete, -, ⟨O, -, hKO, heqO⟩, -, -⟩ :=
    DifferentialGeometry.Geometry.Boundary.exists_complete_metric_eqOn_ge_distanceToBoundary W g
      (a := 4) (by norm_num : (0 : ℝ) < 4)
  have heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x := fun x hx => heqO x (hKO hx)
  refine ⟨ĝ, heq, ?_, fun q hq => scaledSplittingRank_cut_eq W g ĝ (by norm_num) heq ρ hρ β
    hR hβR q hq⟩
  let := inducedMetricSpace ĝ
  let : RiemannianBundle (fun x : W.pieceInterior ⊤ => TangentSpace (𝓡 3) x) :=
    ⟨ĝ.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : W.pieceInterior ⊤ => TangentSpace (𝓡 3) x) :=
    ⟨ĝ.inner, ĝ.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact hcomplete.complete

end Cut

end DifferentialGeometry.Geometry.Collapse
