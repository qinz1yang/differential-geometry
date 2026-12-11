module

public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanOne
public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Analysis.LinearAlgebra.Basic
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.AffineHeightDual
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeight
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import DifferentialGeometry.Geometry.Geodesic.MinimizingArm
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCut

public section

set_option autoImplicit false

noncomputable section

section BoundaryAffineHeightNormalized

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Normalized

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem differential_normalized (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {m : ℕ} {Y : Type*} [MetricSpace Y] {p : M} {a : Y} {β : ℝ}
    (ψ : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), a)) β)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (φc : M → EuclideanSpace ℝ (Fin m)) (U : M → ℝ)
    {θ L r rx rfar sep γ E δN R : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hβ : β ≤ 1 / 10000)
    (hL : 2 ≤ L) (hLr : L + r + 1 ≤ β⁻¹ / 2) (hrx : r ≤ rx) (hfar : L + r + 1 ≤ rfar)
    (hsep : sep + 1 ≤ L) (hγ : 0 ≤ γ) (hE : 0 ≤ E) (hδN : 0 ≤ δN) (hR : 0 ≤ R)
    (hbud : δN + γ + R * (L + 1) + γ + 2 * E + 5 * β ≤ θ ^ 2 / 100000)
    (hraw : ∀ y, dist y p < L + r + 1 → |U y - A (ψ.toFun y).fst 0| < E)
    (htest : ∀ x ∈ ball p rx, ∀ z ∈ ball p rfar, sep < dist x z →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x z) = z →
      ‖mvfderiv I φc x w - (dist x z)⁻¹ • ((ψ.toFun z).fst - (ψ.toFun x).fst)‖ < γ)
    (hnc : ∀ x ∈ ball p r, ∀ u : TangentSpace I x,
      ‖mvfderiv I φc x u‖ ≤ (1 + γ) * Real.sqrt (g.inner x u u))
    (hnU : ∀ x ∈ ball p r, ∀ u : TangentSpace I x,
      |mvfderiv I U x u| ≤ (1 + δN) * Real.sqrt (g.inner x u u))
    (htay : ∀ x ∈ ball p r, ∀ w : TangentSpace I x, g.inner x w w = 1 →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ L + 1 →
      |mvfderiv I U x w - (U (intrinsicGeodesic g hEnorm x w ℓ) - U x) / ℓ| ≤ R * ℓ)
    (x : M) (hx : x ∈ ball p r) :
    ∃ θ' < θ, ∀ u : TangentSpace I x,
      |mvfderiv I U x u - A (mvfderiv I φc x u) 0| ≤ θ' * Real.sqrt (g.inner x u u) := by
  have hβpos := ψ.error_pos
  obtain ⟨y, hy, hxy, hAy, hΔ⟩ := exists_axis_witness_raw ψ hβ A hA
    (by linarith only [hL]) hLr U hraw x
    (mem_ball.mp hx)
  have hℓ := abs_le.mp hxy
  have hℓ1 : 1 ≤ dist x y := by linarith only [hℓ.1, hL, hβ]
  have hℓpos : 0 < dist x y := lt_of_lt_of_le zero_lt_one hℓ1
  have hxy' : x ≠ y := fun h => by rw [h, dist_self] at hℓpos; exact lt_irrefl 0 hℓpos
  obtain ⟨w, hw, hgeo⟩ :=
    DifferentialGeometry.Geometry.Geodesic.exists_unit_geodesic_eq g hEnorm x y hxy'
  have hrxx : x ∈ ball p rx := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx) hrx)
  have hyfar : y ∈ ball p rfar := mem_ball.mpr (by linarith only [hy, hfar, hβ])
  have hsepxy : sep < dist x y := by linarith only [hsep, hℓ.1, hβ]
  have ht := htest x hrxx y hyfar hsepxy w hw hgeo
  have hAn := _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA
  have hrow := DifferentialGeometry.Analysis.abs_row_sub_div_le A hAn (mvfderiv I φc x w) (ψ.toFun x).fst (ψ.toFun y).fst
    (dist x y)
  have htay' := htay x hx w hw (dist x y) hℓpos (by linarith only [hℓ.2, hβ])
  rw [hgeo] at htay'
  let h : TangentSpace I x →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (A.comp (mvfderiv I φc x))
  have hh : ∀ u : TangentSpace I x, h u = A (mvfderiv I φc x u) 0 := fun u => rfl
  have hΔa : A ((ψ.toFun y).fst - (ψ.toFun x).fst) 0 =
      A (ψ.toFun y).fst 0 - A (ψ.toFun x).fst 0 := by
    simp only [map_sub, PiLp.sub_apply]
  obtain ⟨θ', hθ', hle⟩ := differential_of_witness g x (mvfderiv I U x) h
    (δ₀ := δN + γ) (δ₁ := R * dist x y) (β := β) (L := L) hθ hθ1 (add_nonneg hδN hγ)
    (mul_nonneg hR hℓpos.le) hγ hE hβpos.le (by
      have : R * dist x y ≤ R * (L + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hℓ.2, hβ]) hR
      linarith only [hbud, this])
    (fun u => (hnU x hx u).trans (mul_le_mul_of_nonneg_right (by linarith only [hγ])
      (Real.sqrt_nonneg _)))
    (fun u => by
      rw [hh]
      exact (DifferentialGeometry.Analysis.abs_row_apply_le A hAn _).trans ((hnc x hx u).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hδN]) (Real.sqrt_nonneg _))))
    w hw hℓ1 hxy htay' (by rw [hh, hΔa]; exact le_of_lt (lt_of_le_of_lt hrow ht)) hΔ hAy.le
  exact ⟨θ', hθ', fun u => by rw [← hh]; exact hle u⟩

theorem differential_normalized_circle (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Y : Type*} [MetricSpace Y] {p : M} {a : Y} {β : ℝ}
    (ψ : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), a)) β)
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (φc : M → EuclideanSpace ℝ (Fin 2)) (U : M → ℝ) {θ γ E δN R : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hγ : 0 ≤ γ) (hE : 0 ≤ E) (hδN : 0 ≤ δN) (hR : 0 ≤ R) (hγθ : γ ≤ θ ^ 2 / 10000000)
    (hEθ : E ≤ θ ^ 2 / 10000000) (hβθ : β ≤ θ ^ 2 / 10000000) (hδNθ : δN ≤ θ ^ 2 / 10000000)
    (hRθ : R ≤ θ ^ 2 / 10000000000)
    (hraw : ∀ y, dist y p < 411 → |U y - A (ψ.toFun y).fst 0| < E)
    (htest : ∀ x ∈ ball p 200, ∀ z ∈ ball p (201 * 10000), 201 < dist x z →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x z) = z →
      ‖mvfderiv I φc x w - (dist x z)⁻¹ • ((ψ.toFun z).fst - (ψ.toFun x).fst)‖ < γ)
    (hnc : ∀ x ∈ ball p 10, ∀ u : TangentSpace I x,
      ‖mvfderiv I φc x u‖ ≤ (1 + γ) * Real.sqrt (g.inner x u u))
    (hnU : ∀ x ∈ ball p 10, ∀ u : TangentSpace I x,
      |mvfderiv I U x u| ≤ (1 + δN) * Real.sqrt (g.inner x u u))
    (htay : ∀ x ∈ ball p 10, ∀ w : TangentSpace I x, g.inner x w w = 1 →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 401 →
      |mvfderiv I U x w - (U (intrinsicGeodesic g hEnorm x w ℓ) - U x) / ℓ| ≤ R * ℓ)
    (x : M) (hx : x ∈ ball p 10) :
    ∃ θ' < θ, ∀ u : TangentSpace I x,
      |mvfderiv I U x u - A (mvfderiv I φc x u) 0| ≤ θ' * Real.sqrt (g.inner x u u) := by
  have hβpos := ψ.error_pos
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  have hβs : β ≤ 1 / 10000 := by linarith
  have hβi : 10000000 ≤ β⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hβpos]
    linarith
  refine differential_normalized g hEnorm ψ A hA φc U (L := 400) (r := 10) (rx := 200)
    (rfar := 201 * 10000) (sep := 201) hθ hθ1 hβs (by norm_num) (by linarith) (by norm_num)
    (by norm_num) (by norm_num) hγ hE hδN hR ?_ (fun y hy => hraw y (by linarith)) htest hnc hnU
    (fun x hx w hw ℓ hℓ hℓ' => htay x hx w hw ℓ hℓ (by linarith)) x hx
  have hθ0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  nlinarith

end Normalized

end DifferentialGeometry.Geometry.Collapse

end BoundaryAffineHeightNormalized

section BoundaryInteriorBudget

open Set Manifold
open scoped ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem image_val_ball_of_budget [ConnectedSpace W.Carrier]
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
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

end BoundaryInteriorBudget
