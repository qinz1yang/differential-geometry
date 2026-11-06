module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBalls
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarLocalization
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightOnePoint

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.one_le_curvatureRadius_of_pinching (e : CuspEmbedding W g K δ X)
    (hδ : δ ≤ 1 / 100)
    (hlow : ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 → ∀ u w : TangentSpace W.model (e.toFun q),
      -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
        metricRm04StandardAt g (e.toFun q) u w w u)
    {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) : 1 ≤ curvatureRadius g (e.toFun p) := by
  refine one_le_curvatureRadius_of_sectional_ball g (e.toFun p) fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := e.riemannianBallOf_subset_image_height_lt hδ hp le_rfl hy
  have hqd : q ∈ cuspDomain := lt_trans (show q.2.val 0 < 98 from hq) (by norm_num [cuspDepth])
  intro v w
  have h := hlow q hqd (le_of_lt hq) v w
  have hcs := DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g (e.toFun q) v w
  linarith

theorem curvatureRadius_lt_three_of_sectional_le (g : SmoothRiemannianMetric W.model W.Carrier)
    (x : W.Carrier)
    (hup : ∀ u w : TangentSpace W.model x, metricRm04StandardAt g x u w w u ≤
      -(1 / 8) * (g.inner x u u * g.inner x w w - g.inner x u w ^ 2)) :
    curvatureRadius g x < 3 := by
  obtain ⟨v, w, hgram⟩ := exists_carrier_gram_pos W g x
  exact curvatureRadius_lt_three_of_negative_plane g x v w hgram (hup v w)

theorem CuspEmbedding.curvatureRadius_lt_three_of_pinching (e : CuspEmbedding W g K δ X)
    (hup : ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 → ∀ u w : TangentSpace W.model (e.toFun q),
      metricRm04StandardAt g (e.toFun q) u w w u ≤
        -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2))
    {p : CuspHalfSpace} (hpd : p ∈ cuspDomain) (hp : p.2.val 0 ≤ 98) :
    curvatureRadius g (e.toFun p) < 3 :=
  curvatureRadius_lt_three_of_sectional_le g _ (hup p hpd hp)

theorem CuspEmbedding.curvatureRadius_mem_Ico (e : CuspEmbedding W g K δ X) (hδ : δ ≤ 1 / 100)
    (hpinch : ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 → ∀ u w : TangentSpace W.model (e.toFun q),
      -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
          metricRm04StandardAt g (e.toFun q) u w w u ∧
        metricRm04StandardAt g (e.toFun q) u w w u ≤
          -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2))
    {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) :
    1 ≤ curvatureRadius g (e.toFun p) ∧ curvatureRadius g (e.toFun p) < 3 := by
  have hpd : p ∈ cuspDomain := lt_of_le_of_lt hp (by norm_num [cuspDepth])
  exact ⟨e.one_le_curvatureRadius_of_pinching hδ (fun q hq hz u w => (hpinch q hq hz u w).1) hp,
    e.curvatureRadius_lt_three_of_pinching (fun q hq hz u w => (hpinch q hq hz u w).2) hpd
      (by linarith)⟩

theorem NearlyCuspidalBoundary.one_le_curvatureRadius_of_distanceToBoundary_le_ten
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100)
    (hlow : ∀ (i : Fin B.count), ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar i).toFun q),
        -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
          metricRm04StandardAt g ((B.collar i).toFun q) u w w u)
    {p : W.Carrier} (hp : distanceToBoundary W g p ≤ ENNReal.ofReal 10) :
    1 ≤ curvatureRadius g p := by
  obtain ⟨i, x, z, hz0, hz, rfl⟩ := B.exists_collar_height_lt_eleven hδ hp
  refine (B.collar i).one_le_curvatureRadius_of_pinching hδ (hlow i) ?_
  change (halfSpaceOneLift z).val 0 ≤ 96
  rw [halfSpaceOneLift_val_zero, max_eq_left hz0]
  linarith

theorem halfSpaceOneLift_one_mem_cuspDomain (x : Topology.Torus) :
    ((x, halfSpaceOneLift 1) : CuspHalfSpace) ∈ cuspDomain ∧
      ((x, halfSpaceOneLift 1) : CuspHalfSpace).2.val 0 ≤ 98 := by
  have h1 : ((x, halfSpaceOneLift 1) : CuspHalfSpace).2.val 0 = 1 := by
    change (halfSpaceOneLift 1).val 0 = 1
    rw [halfSpaceOneLift_val_zero, max_eq_left zero_le_one]
  refine ⟨?_, by rw [h1]; norm_num⟩
  change ((x, halfSpaceOneLift 1) : CuspHalfSpace).2.val 0 < cuspDepth
  rw [h1]
  norm_num [cuspDepth]

theorem NearlyCuspidalBoundary.curvatureRadius_le_distanceToBoundary_add_three_of_pinching
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100)
    (hup : ∀ (i : Fin B.count), ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar i).toFun q),
        metricRm04StandardAt g ((B.collar i).toFun q) u w w u ≤
          -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2))
    (p : W.Carrier) :
    curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3 :=
  B.curvatureRadius_le_distanceToBoundary_add_three hδ (fun i x u w =>
    hup i _ (halfSpaceOneLift_one_mem_cuspDomain x).1 (halfSpaceOneLift_one_mem_cuspDomain x).2
      u w) p

end DifferentialGeometry.Geometry.Collapse
