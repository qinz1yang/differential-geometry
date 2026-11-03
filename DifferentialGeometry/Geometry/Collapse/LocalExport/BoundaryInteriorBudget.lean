module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCut

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem buffer_lt_of_distance_ratio {d ρ n C : ℝ} (hd : 5 < d) (hρ : 0 < ρ)
    (hn : 24 * C ≤ n) (hbcp : n * d / (d + 3) < d / ρ) : 3 * C * ρ + 4 < d := by
  have hd0 : 0 < d := by linarith
  have hd3 : 0 < d + 3 := by linarith
  have hnρ : n * ρ < d + 3 := by
    rw [div_lt_div_iff₀ hd3 hρ] at hbcp
    nlinarith
  have h24 : 24 * C * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right hn hρ.le
  nlinarith

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem ofReal_buffer_lt_distanceToBoundary (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p)
    {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    {C : ℝ} (hC : 0 ≤ C) (hn : 24 * C ≤ n) (p : W.Carrier)
    (hp : ENNReal.ofReal 5 < distanceToBoundary W g p) :
    ENNReal.ofReal (3 * C * ρ p + 4) < distanceToBoundary W g p := by
  have hpos : 0 < distanceToBoundary W g p := lt_of_le_of_lt zero_le hp
  have h := hbcp p hpos
  have htop : distanceToBoundary W g p ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h
    simp at h
  have hd : 5 < (distanceToBoundary W g p).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) htop).mp hp
  rw [← ENNReal.ofReal_toReal htop]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by nlinarith [hρ p])).mpr
    (buffer_lt_of_distance_ratio hd (hρ p) hn h)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem image_val_ball_of_budget [ConnectedSpace W.Carrier]
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    {C : ℝ} (hC : 0 ≤ C) (hn : 24 * C ≤ n) (q : W.pieceInterior ⊤)
    (hq : ENNReal.ofReal 5 < distanceToBoundary W g q) :
    Subtype.val '' riemannianBallOf ĝ q (3 * C * ρ q) = riemannianBallOf g q.val (3 * C * ρ q) :=
  image_val_riemannianBallOf_cut W g ĝ (by norm_num) heq q
    (mul_nonneg (mul_nonneg (by norm_num) hC) (hρ q).le)
    (ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp hC hn q hq).le

end DifferentialGeometry.Geometry.Collapse
