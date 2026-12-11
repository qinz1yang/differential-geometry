module

public import DifferentialGeometry.Topology.Attachment.Restriction
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedFactorBallChart
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.TriplePunctured

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v

section FactorBallPairContent

variable {M : ConnectedClosedOrientedManifold.{u} 3} {N : ConnectedClosedOrientedManifold.{v} 3}
  (m : OrientedBallChart M.toClosedOrientedManifold) (e : OrientedBallChart N.toClosedOrientedManifold)
  (a : BoundaryAttachment)

theorem exists_orientedBallChart_pair_inr
    (c d : OrientedBallChart N.toClosedOrientedManifold)
    (hc : Disjoint (c.chart '' Metric.closedBall 0 2) (e.chart '' Metric.closedBall 0 1))
    (hd : Disjoint (d.chart '' Metric.closedBall 0 2) (e.chart '' Metric.closedBall 0 1))
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)) :
    ∃ c' d' : OrientedBallChart (smoothConnectedSum M N m e a).toConnectedClosedOrientedManifold.toClosedOrientedManifold,
      (∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, ∃ hx,
        c'.chart x = inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨c.chart x, hx⟩) ∧
      (∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, ∃ hx,
        d'.chart x = inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨d.chart x, hx⟩) ∧
      Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2) := by
  obtain ⟨c', hc'⟩ := exists_orientedBallChart_inr m e a c (fun x hx => Set.disjoint_left.mp hc ⟨x, hx, rfl⟩)
  obtain ⟨d', hd'⟩ := exists_orientedBallChart_inr m e a d (fun x hx => Set.disjoint_left.mp hd ⟨x, hx, rfl⟩)
  refine ⟨c', d', hc', hd', Set.disjoint_left.mpr ?_⟩
  rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
  obtain ⟨hx', hcx⟩ := hc' x hx
  obtain ⟨hz', hdz⟩ := hd' z hz
  rw [hcx, hdz] at hzx
  have heq := congrArg (fun q : e.Punctured => q.val) (inr_injective m.toBallChart e.toBallChart a.val.toHomeomorph hzx)
  exact Set.disjoint_left.mp hcd ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩

variable (c : OrientedBallChart N.toClosedOrientedManifold)
  (c' : OrientedBallChart (smoothConnectedSum M N m e a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hc' : ∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, ∃ hx,
    c'.chart x = inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨c.chart x, hx⟩)

include hc' in
theorem chart_image_ball_eq_inr_image :
    c'.chart '' Metric.ball 0 1 =
      inr m.toBallChart e.toBallChart a.val.toHomeomorph ''
        {x : e.Punctured | x.val ∈ c.chart '' Metric.ball 0 1} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx', hmap⟩ := hc' x (_root_.Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hx))
    exact ⟨⟨c.chart x, hx'⟩, ⟨x, hx, rfl⟩, hmap.symm⟩
  · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    obtain ⟨hz', hmap⟩ := hc' z (_root_.Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hz))
    exact ⟨z, hz, hmap.trans (congrArg (inr m.toBallChart e.toBallChart a.val.toHomeomorph) (Subtype.ext hzx))⟩

end FactorBallPairContent

variable {M : ConnectedClosedOrientedManifold.{u} 3} {N : ConnectedClosedOrientedManifold.{v} 3}
  (m : OrientedBallChart M.toClosedOrientedManifold) (e c d : OrientedBallChart N.toClosedOrientedManifold)
  (a : BoundaryAttachment)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (c' d' : OrientedBallChart (smoothConnectedSum M N m e a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hc' : ∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, ∃ hx,
    c'.chart x = inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨c.chart x, hx⟩)
  (hd' : ∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, ∃ hx,
    d'.chart x = inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨d.chart x, hx⟩)

include hec hed in
theorem boundary_mem_firstRestriction (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    e.boundaryMap (a.val z) ∈ e.toBallChart.firstRestriction c.toBallChart d.toBallChart := by
  rintro (h | h)
  · exact e.toBallChart.chart_sphere_not_mem_other_ball c.toBallChart hec (a.val z) h
  · exact e.toBallChart.chart_sphere_not_mem_other_ball d.toBallChart hed (a.val z) h

include hc' hd' in
private theorem retained_pair_holes :
    adjunctionLower (i := m.toBallChart.boundaryMap) (e.toBallChart.boundaryMap ∘ a.val.toHomeomorph) ''
      (e.toBallChart.firstRestriction c.toBallChart d.toBallChart)ᶜ =
        c'.chart '' Metric.ball 0 1 ∪ d'.chart '' Metric.ball 0 1 := by
  rw [chart_image_ball_eq_inr_image m e a c c' hc', chart_image_ball_eq_inr_image m e a d d' hd']
  erw [← Set.image_union]
  congr 1
  ext x
  simp only [BallChart.firstRestriction, mem_compl_iff, mem_ofPred_eq, not_not, mem_union]

def puncturedPairHomeomorph :
    AdjunctionSpace m.toBallChart.boundaryMap
      (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) ≃ₜ
        c'.toBallChart.DoublePunctured d'.toBallChart := by
  let T := e.toBallChart.firstRestriction c.toBallChart d.toBallChart
  let φ := e.toBallChart.boundaryMap ∘ a.val.toHomeomorph
  let hT : IsClosed T := e.toBallChart.isClosed_firstRestriction c.toBallChart d.toBallChart
  let hφT : ∀ z, φ z ∈ T := boundary_mem_firstRestriction e c d a hec hed
  let H := adjunctionClosedRestrictionHomeomorph m.toBallChart.boundaryMap φ
    m.toBallChart.boundaryMap_injective (e.toBallChart.boundaryMap_injective.comp a.val.injective)
    m.toBallChart.continuous_boundaryMap (e.toBallChart.continuous_boundaryMap.comp a.val.continuous) T hT hφT
  let E := adjunctionSpaceHomeomorphOfHomeomorph
    m.toBallChart.boundaryMap (fun z => (⟨φ z, hφT z⟩ : T))
    m.toBallChart.boundaryMap
    (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
    (Homeomorph.refl _) (Homeomorph.refl _)
    (e.toBallChart.firstRestrictionHomeomorph c.toBallChart d.toBallChart)
    (fun _ => rfl) (fun _ => rfl)
  let C : {q : ConnectedSumQuotient m.toBallChart e.toBallChart a.val.toHomeomorph //
      q ∉ adjunctionLower (i := m.toBallChart.boundaryMap) φ '' Tᶜ} ≃ₜ
      c'.toBallChart.DoublePunctured d'.toBallChart :=
    Homeomorph.setCongr (s := (adjunctionLower (i := m.toBallChart.boundaryMap) φ '' Tᶜ)ᶜ) (by
      rw [retained_pair_holes m e c d a c' d' hc' hd']
      rfl)
  exact (E.symm.trans H).trans C

theorem puncturedPairHomeomorph_cell (x : m.Punctured) :
    (puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionCell m.toBallChart.boundaryMap
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) x)).val =
      inl m.toBallChart e.toBallChart a.val.toHomeomorph x := rfl

theorem puncturedPairHomeomorph_lower (x : e.toBallChart.TriplePunctured c.toBallChart d.toBallChart) :
    (puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) x)).val =
      inr m.toBallChart e.toBallChart a.val.toHomeomorph (e.toBallChart.tripleToFirst c.toBallChart d.toBallChart x) := rfl

end DifferentialGeometry.Topology.ConnectedSumQuotient
