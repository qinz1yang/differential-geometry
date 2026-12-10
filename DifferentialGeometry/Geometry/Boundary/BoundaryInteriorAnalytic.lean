module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCut
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryHeightBudget

public section

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Boundary

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem normalizedBall_image_eq_and_subset_of_eq_on_distance_ge_four
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ Collapse.distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ}
    (hbcp : ∀ p, 0 < Collapse.distanceToBoundary W g p →
      n * (Collapse.distanceToBoundary W g p).toReal / ((Collapse.distanceToBoundary W g p).toReal + 3) <
        (Collapse.distanceToBoundary W g p).toReal / ρ p)
    (q : W.pieceInterior ⊤) (hq : ENNReal.ofReal 5 < Collapse.distanceToBoundary W g q)
    {R : ℝ} (hR : 0 ≤ R) (hRn : 8 * R ≤ n) :
    Subtype.val '' riemannianBallOf (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) q R =
        riemannianBallOf (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) q.val R ∧
      riemannianBallOf (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) q.val R ⊆
        {x | ENNReal.ofReal 4 < Collapse.distanceToBoundary W g x} := by
  have hC : (0 : ℝ) ≤ R / 3 := by positivity
  have hn : 24 * (R / 3) ≤ n := by linarith
  have hbud := Collapse.ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp hC hn q hq
  have hr : 3 * (R / 3) * ρ q = R * ρ q := by ring
  rw [hr] at hbud
  have himg := Collapse.image_val_ball_of_budget W g ĝ heq ρ hρ hbcp hC hn q hq
  rw [hr] at himg
  rw [Collapse.normalizedCenterMetric_ball, Collapse.normalizedCenterMetric_ball]
  exact ⟨himg, Collapse.riemannianBallOf_subset_lt_distanceToBoundary W g
    (mul_nonneg hR (hρ q).le) (by norm_num) hbud.le⟩

theorem normalizedBall_bounds_and_volume_eq_of_eq_on_distance_ge_four
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ Collapse.distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ}
    (hbcp : ∀ p, 0 < Collapse.distanceToBoundary W g p →
      n * (Collapse.distanceToBoundary W g p).toReal / ((Collapse.distanceToBoundary W g p).toReal + 3) <
        (Collapse.distanceToBoundary W g p).toReal / ρ p)
    (q : W.pieceInterior ⊤) (hq : ENNReal.ofReal 5 < Collapse.distanceToBoundary W g q)
    {R : ℝ} (hR : 0 ≤ R) (hRn : 8 * R ≤ n) {κ : ℝ}
    (hsec : ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) q.val R,
      SectionalBoundedBelowAt (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) y κ)
    {K : ℕ} {bound : ℝ}
    (hder : ∀ k ≤ K, ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) q.val R,
      curvatureDerivativeNorm (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) k y ≤ bound) :
    (∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) q R,
      SectionalBoundedBelowAt (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) y κ) ∧
    (∀ k ≤ K, ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) q R,
      curvatureDerivativeNorm (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) k y ≤ bound) ∧
    DifferentialGeometry.Geometry.Measure.ballVolume (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) q R =
      DifferentialGeometry.Geometry.Measure.ballVolume (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) q.val R := by
  obtain ⟨himg, hsub⟩ := normalizedBall_image_eq_and_subset_of_eq_on_distance_ge_four W g ĝ heq ρ hρ hbcp q hq hR hRn
  have hdata := Collapse.completion_cut_local_data W g ĝ (by norm_num) heq (hρ q)
  have hmem : ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) q R,
      y.val ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) q.val R ∧
        ENNReal.ofReal 4 < Collapse.distanceToBoundary W g y := fun y hy => by
    have hy' : y.val ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ q) (hρ q)) q.val R :=
      himg ▸ ⟨y, hy, rfl⟩
    exact ⟨hy', hsub hy'⟩
  refine ⟨fun y hy => ?_, fun k hk y hy => ?_, ?_⟩
  · obtain ⟨hy', hd⟩ := hmem y hy
    exact ((hdata.1 y hd κ).2).mpr (hsec _ hy')
  · obtain ⟨hy', hd⟩ := hmem y hy
    rw [((hdata.2.1 y hd k).2)]
    exact hder k hk _ hy'
  · have hC : (0 : ℝ) ≤ R / 3 := by positivity
    have hbud := Collapse.ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp hC (by linarith) q hq
    have hr : 3 * (R / 3) * ρ q = R * ρ q := by ring
    rw [hr] at hbud
    exact (hdata.2.2 q hR hbud.le).2

end DifferentialGeometry.Geometry.Boundary
