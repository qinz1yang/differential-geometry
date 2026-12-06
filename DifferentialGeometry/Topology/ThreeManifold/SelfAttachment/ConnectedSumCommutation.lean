module

public import DifferentialGeometry.Topology.Attachment.Commutation
public import DifferentialGeometry.Topology.Attachment.Restriction
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Collar
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.PuncturedPair
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.QuotientTransport
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.TriplePunctured
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Collar
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

@[expose] public section

section RetainedBallFold

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SelfAttachment

abbrev RetainedBall.E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace RetainedBall.E3 M]
  (c d : BallChart 3 (𝓡 3) M)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (a : Sphere (n := 3) ≃ₜ Sphere (n := 3))
  [ChartedSpace RetainedBall.E3 (SelfAttachment.Quotient c d hcd a)]
  (e : BallChart 3 (𝓡 3) M) (e' : BallChart 3 (𝓡 3) (SelfAttachment.Quotient c d hcd a))
  (he : ∀ x ∈ Metric.closedBall (0 : RetainedBall.E3) 2,
    ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
      e'.chart x = coreInclusion c d hcd a ⟨e.chart x, hx⟩)

private theorem ball_subset_closedBall_two {x : RetainedBall.E3} (hx : x ∈ Metric.ball (0 : RetainedBall.E3) 1) :
    x ∈ Metric.closedBall (0 : RetainedBall.E3) 2 :=
  Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hx)

include he in
theorem preimage_coreInclusion_retained_ball :
    coreInclusion c d hcd a ⁻¹' (e'.chart '' Metric.ball 0 1) =
      {x : c.DoublePunctured d | x.val ∈ e.chart '' Metric.ball 0 1} := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨hz', hmap⟩ := he z (ball_subset_closedBall_two hz)
    rw [hmap] at hzx
    have hh := coreInclusion_injective c d hcd a hzx
    exact ⟨z, hz, congrArg (fun y : c.DoublePunctured d => y.val) hh⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨hz', hmap⟩ := he z (ball_subset_closedBall_two hz)
    exact ⟨z, hz, hmap.trans (congrArg (coreInclusion c d hcd a) (Subtype.ext hzx))⟩

include he in
theorem preimage_bandInclusion_retained_ball
    (havoid : ∀ x ∈ Metric.closedBall (0 : RetainedBall.E3) 2,
      e.chart x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1) :
    bandInclusion c d hcd a ⁻¹' (e'.chart '' Metric.ball 0 1) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p
  rintro ⟨z, hz, hzp⟩
  obtain ⟨hz', hmap⟩ := he z (ball_subset_closedBall_two hz)
  rw [hmap] at hzp
  obtain ⟨⟨b, w⟩, _, hbw⟩ := (bandInclusion_eq_coreInclusion_iff c d hcd a p ⟨e.chart z, hz'⟩).mp hzp.symm
  have hbw' := congrArg (fun y : c.DoublePunctured d => y.val) hbw
  cases b
  · exact havoid z (ball_subset_closedBall_two hz) (Or.inl
      ⟨w, Metric.sphere_subset_closedBall w.property, hbw'⟩)
  · exact havoid z (ball_subset_closedBall_two hz) (Or.inr
      ⟨a w, Metric.sphere_subset_closedBall (a w).property, hbw'⟩)

include he in
theorem retained_ball_eq_coreInclusion_image :
    e'.chart '' Metric.ball 0 1 =
      coreInclusion c d hcd a '' {x : c.DoublePunctured d | x.val ∈ e.chart '' Metric.ball 0 1} := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz', hmap⟩ := he z (ball_subset_closedBall_two hz)
    exact ⟨⟨e.chart z, hz'⟩, ⟨z, hz, rfl⟩, hmap.symm⟩
  · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    obtain ⟨hz', hmap⟩ := he z (ball_subset_closedBall_two hz)
    exact ⟨z, hz, hmap.trans (congrArg (coreInclusion c d hcd a) (Subtype.ext hzx))⟩

include he in
theorem preimage_coreInclusion_retained_closedBall :
    coreInclusion c d hcd a ⁻¹' (e'.chart '' Metric.closedBall 0 1) =
      {x : c.DoublePunctured d | x.val ∈ e.chart '' Metric.closedBall 0 1} := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨hz', hmap⟩ := he z (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hz)
    rw [hmap] at hzx
    have hh := coreInclusion_injective c d hcd a hzx
    exact ⟨z, hz, congrArg (fun y : c.DoublePunctured d => y.val) hh⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨hz', hmap⟩ := he z (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hz)
    exact ⟨z, hz, hmap.trans (congrArg (coreInclusion c d hcd a) (Subtype.ext hzx))⟩

include he in
theorem preimage_bandInclusion_retained_closedBall
    (havoid : ∀ x ∈ Metric.closedBall (0 : RetainedBall.E3) 2,
      e.chart x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1) :
    bandInclusion c d hcd a ⁻¹' (e'.chart '' Metric.closedBall 0 1) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p
  rintro ⟨z, hz, hzp⟩
  obtain ⟨hz', hmap⟩ := he z (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hz)
  rw [hmap] at hzp
  obtain ⟨⟨b, w⟩, _, hbw⟩ := (bandInclusion_eq_coreInclusion_iff c d hcd a p ⟨e.chart z, hz'⟩).mp hzp.symm
  have hbw' := congrArg (fun y : c.DoublePunctured d => y.val) hbw
  cases b
  · exact havoid z (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hz) (Or.inl
      ⟨w, Metric.sphere_subset_closedBall w.property, hbw'⟩)
  · exact havoid z (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hz) (Or.inr
      ⟨a w, Metric.sphere_subset_closedBall (a w).property, hbw'⟩)

end DifferentialGeometry.Topology.SelfAttachment
end
end RetainedBallFold

section TriplePuncturedCollarFold

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.BallChart

abbrev TriplePuncturedCollar.E3 := EuclideanSpace ℝ (Fin 3)
abbrev TriplePuncturedCollar.S2 := Metric.sphere (0 : TriplePuncturedCollar.E3) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace TriplePuncturedCollar.E3 M] (e c d : BallChart 3 (𝓡 3) M)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))

def tripleRadialFirst (z : TriplePuncturedCollar.S2) (r : ℝ) (hr : r ∈ Icc 1 2) : e.TriplePunctured c d := by
  have hmem : e.chart (r • z.val) ∈ e.chart '' Metric.closedBall 0 2 :=
    ⟨r • z.val, by rw [Metric.mem_closedBall, dist_zero_right, norm_radial z (by linarith [hr.1])]; exact hr.2, rfl⟩
  exact ⟨e.chart (r • z.val), (e.radialMap z r hr).property,
    fun h => Set.disjoint_left.mp hec hmem (Set.image_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))) h),
    fun h => Set.disjoint_left.mp hed hmem (Set.image_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))) h)⟩

theorem tripleRadialFirst_val (z : TriplePuncturedCollar.S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    (tripleRadialFirst e c d hec hed z r hr).val = e.chart (r • z.val) := rfl

theorem tripleToFirst_tripleRadialFirst (z : TriplePuncturedCollar.S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    tripleToFirst e c d (tripleRadialFirst e c d hec hed z r hr) = e.radialMap z r hr := rfl

end DifferentialGeometry.Topology.BallChart
end
end TriplePuncturedCollarFold

section PuncturedBallFold

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SelfAttachment

abbrev PuncturedBall.E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := Metric.sphere (0 : PuncturedBall.E3) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace PuncturedBall.E3 M] [T2Space M] [CompactSpace M]
  (e c d : BallChart 3 (𝓡 3) M)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (a : S2 ≃ₜ S2)

def tripleAttachingMap : Bool × S2 → e.TriplePunctured c d
  | (false, z) => e.tripleBoundarySecond c d hec hcd z
  | (true, z) => e.tripleBoundaryThird c d hed hcd (a z)

omit [T2Space M] [CompactSpace M] in
include hec hed in
theorem attaching_mem_pairRestriction (q : Bool × S2) :
    attachingMap c d hcd a q ∈ e.pairRestriction c d := by
  rcases q with ⟨b, z⟩
  cases b
  · exact c.chart_sphere_not_mem_other_ball e hec.symm z
  · exact d.chart_sphere_not_mem_other_ball e hed.symm (a z)

variable [ChartedSpace PuncturedBall.E3 (SelfAttachment.Quotient c d hcd a)]
  (e' : BallChart 3 (𝓡 3) (SelfAttachment.Quotient c d hcd a))
  (he' : ∀ x ∈ Metric.closedBall (0 : PuncturedBall.E3) 2,
    ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
      e'.chart x = coreInclusion c d hcd a ⟨e.chart x, hx⟩)

omit [T2Space M] [CompactSpace M] in
include he' in
private theorem retained_ball_hole :
    adjunctionLower (i := boundaryInclusion) (attachingMap c d hcd a) '' (e.pairRestriction c d)ᶜ =
      e'.chart '' Metric.ball 0 1 := by
  rw [retained_ball_eq_coreInclusion_image c d hcd a e e' he']
  congr 1
  ext x
  simp only [BallChart.pairRestriction, mem_compl_iff, mem_ofPred_eq, not_not]

def puncturedBallHomeomorph :
    AdjunctionSpace boundaryInclusion (tripleAttachingMap e c d hec hed hcd a) ≃ₜ e'.Punctured := by
  let T := e.pairRestriction c d
  let φ := attachingMap c d hcd a
  let hT : IsClosed T := e.isClosed_pairRestriction c d
  let hφT : ∀ q, φ q ∈ T := attaching_mem_pairRestriction e c d hec hed hcd a
  let H := adjunctionClosedRestrictionHomeomorph boundaryInclusion φ boundaryInclusion_injective
    (attachingMap_injective c d hcd a) continuous_boundaryInclusion (continuous_attachingMap c d hcd a)
    T hT hφT
  let E := adjunctionSpaceHomeomorphOfHomeomorph boundaryInclusion (fun q => (⟨φ q, hφT q⟩ : T))
    boundaryInclusion (tripleAttachingMap e c d hec hed hcd a)
    (Homeomorph.refl _) (Homeomorph.refl _) (e.pairRestrictionHomeomorph c d)
    (fun _ => rfl) (by rintro ⟨b, z⟩; cases b <;> rfl)
  let C : {q : SelfAttachment.Quotient c d hcd a // q ∉ adjunctionLower (i := boundaryInclusion) φ '' Tᶜ} ≃ₜ e'.Punctured :=
    Homeomorph.setCongr (s := {q | q ∉ adjunctionLower (i := boundaryInclusion) φ '' Tᶜ})
      (t := {x | x ∉ e'.chart '' Metric.ball 0 1}) (by rw [retained_ball_hole e c d hcd a e' he'])
  exact (E.symm.trans H).trans C

theorem puncturedBallHomeomorph_cell (p : Band (n := 3)) :
    (puncturedBallHomeomorph e c d hec hed hcd a e' he'
      (adjunctionCell boundaryInclusion (tripleAttachingMap e c d hec hed hcd a) p)).val =
        bandInclusion c d hcd a p := rfl

theorem puncturedBallHomeomorph_lower (x : e.TriplePunctured c d) :
    (puncturedBallHomeomorph e c d hec hed hcd a e' he'
      (adjunctionLower (i := boundaryInclusion) (tripleAttachingMap e c d hec hed hcd a) x)).val =
        coreInclusion c d hcd a (e.tripleToPair c d x) := rfl

end DifferentialGeometry.Topology.SelfAttachment
end
end PuncturedBallFold

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v
abbrev ConnectedSumCommutation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ConnectedSumCommutation.S2 := Metric.sphere (0 : ConnectedSumCommutation.E3) 1

variable {M : ConnectedClosedOrientedManifold.{u} 3} {N : ConnectedClosedOrientedManifold.{v} 3}
  (m : OrientedBallChart M.toClosedOrientedManifold) (e c d : OrientedBallChart N.toClosedOrientedManifold)
  (a : BoundaryAttachment)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (c' d' : OrientedBallChart (smoothConnectedSum M N m e a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hc' : ∀ x ∈ Metric.closedBall (0 : ConnectedSumCommutation.E3) 2, ∃ hx,
    c'.chart x = ConnectedSumQuotient.inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨c.chart x, hx⟩)
  (hd' : ∀ x ∈ Metric.closedBall (0 : ConnectedSumCommutation.E3) 2, ∃ hx,
    d'.chart x = ConnectedSumQuotient.inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨d.chart x, hx⟩)
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (b : ConnectedSumCommutation.S2 ≃ₜ ConnectedSumCommutation.S2)
  [ChartedSpace ConnectedSumCommutation.E3 (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd b)]
  (e' : BallChart 3 (𝓡 3) (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd b))
  (he' : ∀ x ∈ Metric.closedBall (0 : ConnectedSumCommutation.E3) 2,
    ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
      e'.chart x = SelfAttachment.coreInclusion c.toBallChart d.toBallChart hcd b ⟨e.chart x, hx⟩)

def selfAttachmentFlatSourceHomeomorph :
    AdjunctionSpace SelfAttachment.boundaryInclusion
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) ∘
          SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) ≃ₜ
      SelfAttachment.Quotient c'.toBallChart d'.toBallChart hcd' b := by
  let H := ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
  apply adjunctionSpaceHomeomorphOfHomeomorph SelfAttachment.boundaryInclusion _
    SelfAttachment.boundaryInclusion (SelfAttachment.attachingMap c'.toBallChart d'.toBallChart hcd' b)
    (Homeomorph.refl _) (Homeomorph.refl _) H (fun _ => rfl)
  rintro ⟨q, z⟩
  apply Subtype.ext
  cases q
  · change (H (adjunctionLower _ (e.toBallChart.tripleBoundarySecond c.toBallChart d.toBallChart hec hcd z))).val = c'.chart z
    rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
    obtain ⟨hz, heq⟩ := hc' z (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp z.property]; norm_num)
    exact heq.symm
  · change (H (adjunctionLower _ (e.toBallChart.tripleBoundaryThird c.toBallChart d.toBallChart hed hcd (b z)))).val = d'.chart (b z)
    rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
    obtain ⟨hz, heq⟩ := hd' (b z) (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp (b z).property]; norm_num)
    exact heq.symm

def selfAttachmentFlatTargetHomeomorph :
    AdjunctionSpace m.toBallChart.boundaryMap
      (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) ∘
          (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)) ≃ₜ
      ConnectedSumQuotient m.toBallChart e' a.val.toHomeomorph := by
  let H := SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart
    hec hed hcd b e' he'
  apply adjunctionSpaceHomeomorphOfHomeomorph m.toBallChart.boundaryMap _ m.toBallChart.boundaryMap
    (e'.boundaryMap ∘ a.val.toHomeomorph) (Homeomorph.refl _) (Homeomorph.refl _) H (fun _ => rfl)
  intro z
  apply Subtype.ext
  rw [Homeomorph.refl_apply]
  change (H (adjunctionLower _ (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed (a.val z)))).val = e'.chart (a.val z)
  rw [SelfAttachment.puncturedBallHomeomorph_lower]
  obtain ⟨hz, heq⟩ := he' (a.val z) (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp (a.val z).property]; norm_num)
  exact heq.symm

def selfAttachmentConnectedSumHomeomorph :
    SelfAttachment.Quotient c'.toBallChart d'.toBallChart hcd' b ≃ₜ
      ConnectedSumQuotient m.toBallChart e' a.val.toHomeomorph :=
  (selfAttachmentFlatSourceHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b).symm.trans
    ((adjunctionAttachmentsHomeomorphComm m.toBallChart.boundaryMap
      (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
      SelfAttachment.boundaryInclusion
      (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)).trans
        (selfAttachmentFlatTargetHomeomorph m e c d a hec hed hcd b e' he'))

theorem selfAttachmentConnectedSumHomeomorph_band (p : SelfAttachment.Band (n := 3)) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.bandInclusion c'.toBallChart d'.toBallChart hcd' b p) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart
          hec hed hcd b e' he'
          (adjunctionCell SelfAttachment.boundaryInclusion
            (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) p)) := rfl

theorem selfAttachmentConnectedSumHomeomorph_first (p : m.Punctured) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
        (ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
          (adjunctionCell m.toBallChart.boundaryMap
            (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) p))) =
      ConnectedSumQuotient.inl m.toBallChart e' a.val.toHomeomorph p := by
  let φ := e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph
  let ψ := SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b
  let H := selfAttachmentFlatSourceHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b
  have heq : SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
      (ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
        (adjunctionCell m.toBallChart.boundaryMap φ p)) =
      H (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (adjunctionLower (i := m.toBallChart.boundaryMap) φ ∘ ψ)
        (adjunctionCell m.toBallChart.boundaryMap φ p)) := rfl
  rw [heq]
  change (selfAttachmentFlatTargetHomeomorph m e c d a hec hed hcd b e' he')
    ((adjunctionAttachmentsHomeomorphComm m.toBallChart.boundaryMap φ SelfAttachment.boundaryInclusion ψ)
      (H.symm (H _))) = _
  rw [Homeomorph.symm_apply_apply, adjunctionAttachmentsHomeomorphComm_lower_cell]
  rfl

theorem selfAttachmentConnectedSumHomeomorph_commonCore
    (x : e.toBallChart.TriplePunctured c.toBallChart d.toBallChart) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
        (ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
          (adjunctionLower (i := m.toBallChart.boundaryMap)
            (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) x))) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart
          hec hed hcd b e' he'
          (adjunctionLower (i := SelfAttachment.boundaryInclusion)
            (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) x)) := by
  let φ := e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph
  let ψ := SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b
  let H := selfAttachmentFlatSourceHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b
  let T := selfAttachmentFlatTargetHomeomorph m e c d a hec hed hcd b e' he'
  let C := adjunctionAttachmentsHomeomorphComm m.toBallChart.boundaryMap φ
    SelfAttachment.boundaryInclusion ψ
  let q := adjunctionLower (i := SelfAttachment.boundaryInclusion)
    (adjunctionLower (i := m.toBallChart.boundaryMap) φ ∘ ψ)
    (adjunctionLower (i := m.toBallChart.boundaryMap) φ x)
  change T (C (H.symm (H q))) = _
  rw [Homeomorph.symm_apply_apply, adjunctionAttachmentsHomeomorphComm_lower_lower]
  rfl

def connectedSumCoreCollar (p : ConnectedSumQuotient.CollarDomain) : c'.toBallChart.DoublePunctured d'.toBallChart :=
  if ht : 0 ≤ p.2.val then
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionCell m.toBallChart.boundaryMap
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (m.toBallChart.radialMap p.1 (1 + p.2.val) (by constructor <;> linarith [p.2.property.2])))
  else
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (e.toBallChart.tripleRadialFirst c.toBallChart d.toBallChart hec hed (a.val p.1)
          (1 - p.2.val) (by constructor <;> linarith [p.2.property.1])))

theorem connectedSumCoreCollar_val (p : ConnectedSumQuotient.CollarDomain) :
    (connectedSumCoreCollar m e c d a hec hed c' d' hc' hd' p).val =
      ConnectedSumQuotient.collarMap m.toBallChart e.toBallChart a.val p := by
  unfold connectedSumCoreCollar
  split_ifs with ht
  · rw [ConnectedSumQuotient.puncturedPairHomeomorph_cell,
      ConnectedSumQuotient.collarMap_of_nonneg m.toBallChart e.toBallChart a.val p ht]
  · rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower,
      ConnectedSumQuotient.collarMap_of_neg m.toBallChart e.toBallChart a.val p (not_le.mp ht)]
    rfl

theorem selfAttachmentConnectedSumHomeomorph_outerCollar (p : ConnectedSumQuotient.CollarDomain) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
        (connectedSumCoreCollar m e c d a hec hed c' d' hc' hd' p)) =
      ConnectedSumQuotient.collarMap m.toBallChart e' a.val p := by
  unfold connectedSumCoreCollar
  split_ifs with ht
  · rw [selfAttachmentConnectedSumHomeomorph_first,
      ConnectedSumQuotient.collarMap_of_nonneg m.toBallChart e' a.val p ht]
  · rw [selfAttachmentConnectedSumHomeomorph_commonCore,
      ConnectedSumQuotient.collarMap_of_neg m.toBallChart e' a.val p (not_le.mp ht)]
    apply congrArg (ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph)
    apply Subtype.ext
    rw [SelfAttachment.puncturedBallHomeomorph_lower]
    obtain ⟨hx, hmap⟩ := he' ((1 - p.2.val) • (a.val p.1).val) (by
      rw [Metric.mem_closedBall, dist_zero_right,
        BallChart.norm_radial (a.val p.1) (by linarith)]
      linarith [p.2.property.1])
    exact hmap.symm

def tripleRadialSecond (z : ConnectedSumCommutation.S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    e.toBallChart.TriplePunctured c.toBallChart d.toBallChart :=
  ⟨(c.toBallChart.firstRadialMap d.toBallChart hcd z r hr).val,
    fun h => (c.toBallChart.firstRadialMap e.toBallChart hec.symm z r hr).property (Or.inr h),
    (c.toBallChart.radialMap z r hr).property,
    fun h => (c.toBallChart.firstRadialMap d.toBallChart hcd z r hr).property (Or.inr h)⟩

def tripleRadialThird (z : ConnectedSumCommutation.S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    e.toBallChart.TriplePunctured c.toBallChart d.toBallChart :=
  ⟨(c.toBallChart.secondRadialMap d.toBallChart hcd z r hr).val,
    fun h => (d.toBallChart.firstRadialMap e.toBallChart hed.symm z r hr).property (Or.inr h),
    fun h => (d.toBallChart.firstRadialMap c.toBallChart hcd.symm z r hr).property (Or.inr h),
    (d.toBallChart.radialMap z r hr).property⟩

private theorem puncturedPairHomeomorph_radialSecond (z : ConnectedSumCommutation.S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (tripleRadialSecond e c d hec hcd z r hr)) =
      c'.toBallChart.firstRadialMap d'.toBallChart hcd' z r hr := by
  apply Subtype.ext
  rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
  obtain ⟨hz, hmap⟩ := hc' (r • z.val) (by
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2)
  exact hmap.symm

private theorem puncturedPairHomeomorph_radialThird (z : ConnectedSumCommutation.S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (tripleRadialThird e c d hed hcd z r hr)) =
      c'.toBallChart.secondRadialMap d'.toBallChart hcd' z r hr := by
  apply Subtype.ext
  rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
  obtain ⟨hz, hmap⟩ := hd' (r • z.val) (by
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2)
  exact hmap.symm

def innerLowerCollarPunctured (p : SelfAttachment.CollarDomain) : e'.Punctured :=
  if ht : p.2.val ≤ 0 then
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (tripleRadialSecond e c d hec hcd p.1 (1 - p.2.val) (by constructor <;> linarith [p.2.property.1])))
  else
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionCell SelfAttachment.boundaryInclusion
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (p.1, ⟨p.2.val, (not_le.mp ht).le, by linarith [p.2.property.2]⟩))

theorem innerLowerCollarPunctured_val (p : SelfAttachment.CollarDomain) :
    (innerLowerCollarPunctured e c d hec hed hcd b e' he' p).val =
      SelfAttachment.lowerCollar c.toBallChart d.toBallChart hcd b p := by
  unfold innerLowerCollarPunctured
  split_ifs with ht
  · rw [SelfAttachment.puncturedBallHomeomorph_lower,
      SelfAttachment.lowerCollar_of_nonpos c.toBallChart d.toBallChart hcd b p ht]
    rfl
  · rw [SelfAttachment.puncturedBallHomeomorph_cell,
      SelfAttachment.lowerCollar_of_pos c.toBallChart d.toBallChart hcd b p (not_le.mp ht)]

theorem selfAttachmentConnectedSumHomeomorph_lowerCollar (p : SelfAttachment.CollarDomain) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.lowerCollar c'.toBallChart d'.toBallChart hcd' b p) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (innerLowerCollarPunctured e c d hec hed hcd b e' he' p) := by
  by_cases ht : p.2.val ≤ 0
  · rw [SelfAttachment.lowerCollar_of_nonpos c'.toBallChart d'.toBallChart hcd' b p ht]
    erw [← puncturedPairHomeomorph_radialSecond m e c d a hec hed hcd c' d' hc' hd' hcd']
    rw [selfAttachmentConnectedSumHomeomorph_commonCore]
    rw [innerLowerCollarPunctured, dite_eq_left ht]
  · rw [SelfAttachment.lowerCollar_of_pos c'.toBallChart d'.toBallChart hcd' b p (not_le.mp ht),
      selfAttachmentConnectedSumHomeomorph_band, innerLowerCollarPunctured, dite_eq_right ht]

def innerUpperCollarPunctured (p : SelfAttachment.CollarDomain) : e'.Punctured :=
  if ht : 0 ≤ p.2.val then
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (tripleRadialThird e c d hed hcd (b p.1) (1 + p.2.val) (by constructor <;> linarith [p.2.property.2])))
  else
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionCell SelfAttachment.boundaryInclusion
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (p.1, ⟨1 + p.2.val, by constructor <;> linarith [p.2.property.1]⟩))

theorem innerUpperCollarPunctured_val (p : SelfAttachment.CollarDomain) :
    (innerUpperCollarPunctured e c d hec hed hcd b e' he' p).val =
      SelfAttachment.upperCollar c.toBallChart d.toBallChart hcd b p := by
  unfold innerUpperCollarPunctured
  split_ifs with ht
  · rw [SelfAttachment.puncturedBallHomeomorph_lower,
      SelfAttachment.upperCollar_of_nonneg c.toBallChart d.toBallChart hcd b p ht]
    rfl
  · rw [SelfAttachment.puncturedBallHomeomorph_cell,
      SelfAttachment.upperCollar_of_neg c.toBallChart d.toBallChart hcd b p (not_le.mp ht)]

theorem selfAttachmentConnectedSumHomeomorph_upperCollar (p : SelfAttachment.CollarDomain) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.upperCollar c'.toBallChart d'.toBallChart hcd' b p) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (innerUpperCollarPunctured e c d hec hed hcd b e' he' p) := by
  by_cases ht : 0 ≤ p.2.val
  · rw [SelfAttachment.upperCollar_of_nonneg c'.toBallChart d'.toBallChart hcd' b p ht]
    erw [← puncturedPairHomeomorph_radialThird m e c d a hec hed hcd c' d' hc' hd' hcd']
    rw [selfAttachmentConnectedSumHomeomorph_commonCore]
    rw [innerUpperCollarPunctured, dite_eq_left ht]
  · rw [SelfAttachment.upperCollar_of_neg c'.toBallChart d'.toBallChart hcd' b p (not_le.mp ht),
      selfAttachmentConnectedSumHomeomorph_band, innerUpperCollarPunctured, dite_eq_right ht]

end DifferentialGeometry.Topology
