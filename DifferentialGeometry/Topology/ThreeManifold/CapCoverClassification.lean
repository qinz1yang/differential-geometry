module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Neck.PositiveComponent
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Globalization
public import DifferentialGeometry.Topology.Connected.PuncturedConnected
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalPresentation
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapGluing
public import DifferentialGeometry.Topology.ThreeManifold.TwoBallCover
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import DifferentialGeometry.Topology.Manifold.BallChartOrientation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SphereChartReparametrization
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.ConnectingCylinderRealization
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardSumClosure
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

abbrev PoincareStandardCylinderCover.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PoincareStandardCylinderCover.S2 := Metric.sphere (0 : PoincareStandardCylinderCover.E3) 1
abbrev PoincareStandardCylinderCover.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

universe u
variable {M N : ConnectedClosedOrientedManifold.{u} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold)
  {P : Type u} [TopologicalSpace P] [ChartedSpace PoincareStandardCylinderCover.E3 P]

theorem isPoincareStandard_of_outer_caps_cylinder_cover
    [T2Space P]
    (F₀ : PartialDiffeomorph (𝓡 3) (𝓡 3) M.Carrier P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.Carrier P ∞)
    (T : PartialDiffeomorph PoincareStandardCylinderCover.CollarModel (𝓡 3) (PoincareStandardCylinderCover.S2 × ℝ) P ∞)
    (hF₀ : ∀ x : outerPunctured c, x.val.val ∈ F₀.source)
    (hF₁ : ∀ x : outerPunctured d, x.val.val ∈ F₁.source)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hdisj : Disjoint (range (fun x : outerPunctured c => F₀ x.val.val))
      (range (fun x : outerPunctured d => F₁ x.val.val)))
    (hcross₀ : ∀ (q : PoincareStandardCylinderCover.S2 × unitInterval) (x : outerPunctured c),
      T (q.1,q.2.val) = F₀ x.val.val → q.2 = 0 ∧ outerLeftBoundary c q.1 = x)
    (hcross₁ : ∀ (q : PoincareStandardCylinderCover.S2 × unitInterval) (x : outerPunctured d),
      T (q.1,q.2.val) = F₁ x.val.val → q.2 = 1 ∧ outerRightBoundary d boundaryAttachment q.1 = x)
    (hcover : range (fun q : PoincareStandardCylinderCover.S2 × unitInterval => T (q.1,q.2.val)) ∪
      (range (fun x : outerPunctured c => F₀ x.val.val) ∪
        range (fun x : outerPunctured d => F₁ x.val.val)) = univ)
    (hzero : ∀ z : PoincareStandardCylinderCover.S2, T (z,0) = F₀ (outerLeftBoundary c z).val.val)
    (hone : ∀ z : PoincareStandardCylinderCover.S2, T (z,1) = F₁ (outerRightBoundary d boundaryAttachment z).val.val)
    (hM : isPoincareStandard M.Carrier) (hN : isPoincareStandard N.Carrier) :
    isPoincareStandard P := by
  obtain ⟨_, _, _, _, D, _, _, _, _, _, _⟩ :=
    exists_diffeomorph_of_outer_caps_cylinder_cover c d boundaryAttachment F₀ F₁ T
      hF₀ hF₁ hTs hdisj hcross₀ hcross₁ hcover hzero hone
  exact isPoincareStandard_of_diffeomorph D.symm
    (isPoincareStandard_smoothConnectedSum M N c d hM hN)

end DifferentialGeometry.Topology.ConnectedSumQuotient
end
end
section

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

abbrev ThreeManifold.CapCoverClassification.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ThreeManifold.CapCoverClassification.E4 := EuclideanSpace ℝ (Fin 4)
abbrev ThreeManifold.CapCoverClassification.S2 := Metric.sphere (0 : CapCoverClassification.E3) 1
abbrev ThreeManifold.CapCoverClassification.S3 := Metric.sphere (0 : CapCoverClassification.E4) 1
abbrev CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

universe u

open ConnectedSumQuotient

section ScaledCaps

open _root_.Metric

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold) (b : ThreeManifold.CapCoverClassification.E3 → M.Carrier)
  (hchart : ∀ x, c.chart x = b ((4 / 5 : ℝ) • x))

private theorem scaled_ball_image (b : ThreeManifold.CapCoverClassification.E3 → M.Carrier) :
    (fun x => b ((4 / 5 : ℝ) • x)) '' ball (0 : ThreeManifold.CapCoverClassification.E3) (5 / 4) = b '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1 := by
  change (b ∘ fun x : ThreeManifold.CapCoverClassification.E3 => (4 / 5 : ℝ) • x) '' ball 0 (5 / 4) = _
  rw [image_comp, Metric.smul_image_ball (by norm_num : (4 / 5 : ℝ) ≠ 0)]
  norm_num

include hchart

private theorem chart_image_ball_five_fourths_eq_of_scaled :
    c.chart '' ball (0 : ThreeManifold.CapCoverClassification.E3) (5 / 4) = b '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1 := by
  have hfun : (c.chart : ThreeManifold.CapCoverClassification.E3 → M.Carrier) = (fun x => b ((4 / 5 : ℝ) • x)) := funext hchart
  rw [hfun]
  exact scaled_ball_image b

private theorem mem_outerPunctured_iff_of_scaled (x : c.toBallChart.Punctured) :
    x ∈ outerPunctured c ↔ x.val ∈ (b '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ := by
  change x.val ∉ c.chart '' ball (0 : ThreeManifold.CapCoverClassification.E3) (5 / 4) ↔ _
  rw [chart_image_ball_five_fourths_eq_of_scaled c b hchart]
  rfl

private theorem exists_outerPunctured_iff_of_scaled (x : M.Carrier) :
    (∃ y : outerPunctured c, y.val.val = x) ↔ x ∈ (b '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (mem_outerPunctured_iff_of_scaled c b hchart y.val).mp y.property
  · intro hx
    have hx' : x ∉ c.chart '' ball (0 : ThreeManifold.CapCoverClassification.E3) (5 / 4) := by
      rwa [chart_image_ball_five_fourths_eq_of_scaled c b hchart]
    have hp : x ∉ c.chart '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1 := by
      exact fun h => hx' ((image_mono (_root_.Metric.ball_subset_ball (by norm_num))) h)
    exact ⟨⟨⟨x,hp⟩,hx'⟩,rfl⟩

private theorem range_outerPunctured_val_of_scaled :
    range (fun x : outerPunctured c => x.val.val) = (b '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ := by
  ext x
  exact exists_outerPunctured_iff_of_scaled c b hchart x

private theorem range_outerPunctured_map_of_scaled {P : Type*} (F : M.Carrier → P) :
    range (fun x : outerPunctured c => F x.val.val) = F '' (b '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ := by
  rw [← range_outerPunctured_val_of_scaled c b hchart]
  exact range_comp F (fun x : outerPunctured c => x.val.val)

private theorem outerLeftBoundary_val_of_scaled (z : ThreeManifold.CapCoverClassification.S2) :
    (outerLeftBoundary c z).val.val = b z.val := by
  change c.chart ((5 / 4 : ℝ) • z.val) = _
  rw [hchart,smul_smul]
  norm_num

private theorem outerRightBoundary_val_of_scaled (a : BoundaryAttachment) (z : ThreeManifold.CapCoverClassification.S2) :
    (outerRightBoundary c a z).val.val = b (a.val z).val :=
  outerLeftBoundary_val_of_scaled c b hchart (a.val z)

end ScaledCaps

private theorem standard_of_marked_ball_complements
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (c : OrientedBallChart M.toClosedOrientedManifold)
    (d : OrientedBallChart N.toClosedOrientedManifold)
    (b₀ : ThreeManifold.CapCoverClassification.E3 → M.Carrier) (b₁ : ThreeManifold.CapCoverClassification.E3 → N.Carrier)
    (hc : ∀ x, c.chart x = b₀ ((4 / 5 : ℝ) • x))
    (hd : ∀ x, d.chart x = b₁ ((4 / 5 : ℝ) • x))
    {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeManifold.CapCoverClassification.E3 P] [T2Space P]
    (F₀ : PartialDiffeomorph (𝓡 3) (𝓡 3) M.Carrier P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.Carrier P ∞)
    (T : PartialDiffeomorph CollarModel (𝓡 3) (ThreeManifold.CapCoverClassification.S2 × ℝ) P ∞)
    (hF₀ : (b₀ '' Metric.ball 0 1)ᶜ ⊆ F₀.source)
    (hF₁ : (b₁ '' Metric.ball 0 1)ᶜ ⊆ F₁.source)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hdisj : Disjoint (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ)
      (F₁ '' (b₁ '' Metric.ball 0 1)ᶜ))
    (hcross₀ : ∀ q : ThreeManifold.CapCoverClassification.S2 × unitInterval,
      T (q.1, q.2.val) ∈ F₀ '' (b₀ '' Metric.ball 0 1)ᶜ → q.2 = 0)
    (hcross₁ : ∀ q : ThreeManifold.CapCoverClassification.S2 × unitInterval,
      T (q.1, q.2.val) ∈ F₁ '' (b₁ '' Metric.ball 0 1)ᶜ → q.2 = 1)
    (hcover : range (fun q : ThreeManifold.CapCoverClassification.S2 × unitInterval => T (q.1, q.2.val)) ∪
      (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ ∪ F₁ '' (b₁ '' Metric.ball 0 1)ᶜ) = univ)
    (hzero : ∀ z : ThreeManifold.CapCoverClassification.S2, F₀ (b₀ z) = T (z, 0))
    (hone : ∀ z : ThreeManifold.CapCoverClassification.S2, F₁ (b₁ (boundaryAttachment.val z)) = T (z, 1))
    (hM : isPoincareStandard M.Carrier) (hN : isPoincareStandard N.Carrier) :
    isPoincareStandard P := by
  have hcmem (x : outerPunctured c) : x.val.val ∈ (b₀ '' Metric.ball 0 1)ᶜ :=
    (mem_outerPunctured_iff_of_scaled c b₀ hc x.val).mp x.property
  have hdmem (x : outerPunctured d) : x.val.val ∈ (b₁ '' Metric.ball 0 1)ᶜ :=
    (mem_outerPunctured_iff_of_scaled d b₁ hd x.val).mp x.property
  have hz (z : ThreeManifold.CapCoverClassification.S2) : T (z, 0) = F₀ (outerLeftBoundary c z).val.val := by
    rw [outerLeftBoundary_val_of_scaled c b₀ hc]
    exact (hzero z).symm
  have ho (z : ThreeManifold.CapCoverClassification.S2) : T (z, 1) = F₁ (outerRightBoundary d boundaryAttachment z).val.val := by
    rw [outerRightBoundary_val_of_scaled d b₁ hd]
    exact (hone z).symm
  apply isPoincareStandard_of_outer_caps_cylinder_cover c d F₀ F₁ T
    (fun x => hF₀ (hcmem x)) (fun x => hF₁ (hdmem x)) hTs
    ?_ ?_ ?_ ?_ hz ho hM hN
  · simpa only [range_outerPunctured_map_of_scaled c b₀ hc,
      range_outerPunctured_map_of_scaled d b₁ hd] using hdisj
  · intro q x h
    have ht := hcross₀ q ⟨x.val.val, hcmem x, h.symm⟩
    refine ⟨ht, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply F₀.toPartialEquiv.injOn (hF₀ (hcmem _)) (hF₀ (hcmem x))
    rw [← hz]
    simpa [ht] using h
  · intro q x h
    have ht := hcross₁ q ⟨x.val.val, hdmem x, h.symm⟩
    refine ⟨ht, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply F₁.toPartialEquiv.injOn (hF₁ (hdmem _)) (hF₁ (hdmem x))
    rw [← ho]
    simpa [ht] using h
  · simpa only [range_outerPunctured_map_of_scaled c b₀ hc,
      range_outerPunctured_map_of_scaled d b₁ hd] using hcover

private theorem sphere_image_subset_ball_complement
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeManifold.CapCoverClassification.E3 Z]
    (b : BallChart 3 (𝓡 3) Z) :
    b.chart '' Metric.sphere (0 : ThreeManifold.CapCoverClassification.E3) 1 ⊆ (b.chart '' Metric.ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ := by
  rintro x ⟨q, hq, rfl⟩
  exact (b.boundaryMap ⟨q, hq⟩).property

theorem isPoincareStandard_of_projective_ball_complements_cylinder_cover
    {Z₀ Z₁ P : Type u}
    [TopologicalSpace Z₀] [ChartedSpace ThreeManifold.CapCoverClassification.E3 Z₀] [IsManifold (𝓡 3) ∞ Z₀]
    [TopologicalSpace Z₁] [ChartedSpace ThreeManifold.CapCoverClassification.E3 Z₁] [IsManifold (𝓡 3) ∞ Z₁]
    [TopologicalSpace P] [ChartedSpace ThreeManifold.CapCoverClassification.E3 P] [T2Space P]
    (p₀ : ThreeManifold.CapCoverClassification.S3 → Z₀) (p₁ : ThreeManifold.CapCoverClassification.S3 → Z₁)
    (hp₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p₀)
    (hp₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p₁)
    (hsurj₀ : Surjective p₀) (hsurj₁ : Surjective p₁)
    (hfibers₀ : ∀ x y : ThreeManifold.CapCoverClassification.S3, p₀ x = p₀ y ↔ x = y ∨ (x : ThreeManifold.CapCoverClassification.E4) = -(y : ThreeManifold.CapCoverClassification.E4))
    (hfibers₁ : ∀ x y : ThreeManifold.CapCoverClassification.S3, p₁ x = p₁ y ↔ x = y ∨ (x : ThreeManifold.CapCoverClassification.E4) = -(y : ThreeManifold.CapCoverClassification.E4))
    (b₀ : PartialDiffeomorph (𝓡 3) (𝓡 3) ThreeManifold.CapCoverClassification.E3 Z₀ ∞)
    (b₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) ThreeManifold.CapCoverClassification.E3 Z₁ ∞)
    (hb₀ : Metric.closedBall 0 2 ⊆ b₀.source)
    (hb₁ : Metric.closedBall 0 2 ⊆ b₁.source)
    (F₀ : PartialDiffeomorph (𝓡 3) (𝓡 3) Z₀ P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) Z₁ P ∞)
    (T : PartialDiffeomorph CollarModel (𝓡 3) (ThreeManifold.CapCoverClassification.S2 × ℝ) P ∞)
    (hF₀ : (b₀ '' Metric.ball 0 1)ᶜ ⊆ F₀.source)
    (hF₁ : (b₁ '' Metric.ball 0 1)ᶜ ⊆ F₁.source)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hdisj : Disjoint (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ)
      (F₁ '' (b₁ '' Metric.ball 0 1)ᶜ))
    (hcross₀ : ∀ q : ThreeManifold.CapCoverClassification.S2 × unitInterval,
      T (q.1, q.2.val) ∈ F₀ '' (b₀ '' Metric.ball 0 1)ᶜ → q.2 = 0)
    (hcross₁ : ∀ q : ThreeManifold.CapCoverClassification.S2 × unitInterval,
      T (q.1, q.2.val) ∈ F₁ '' (b₁ '' Metric.ball 0 1)ᶜ → q.2 = 1)
    (hcover : range (fun q : ThreeManifold.CapCoverClassification.S2 × unitInterval => T (q.1, q.2.val)) ∪
      (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ ∪ F₁ '' (b₁ '' Metric.ball 0 1)ᶜ) = univ)
    (hboundary₀ : F₀ '' (b₀ '' Metric.sphere (0 : ThreeManifold.CapCoverClassification.E3) 1) =
      range (fun q : ThreeManifold.CapCoverClassification.S2 => T (q, 0)))
    (hboundary₁ : F₁ '' (b₁ '' Metric.sphere (0 : ThreeManifold.CapCoverClassification.E3) 1) =
      range (fun q : ThreeManifold.CapCoverClassification.S2 => T (q, 1))) :
    isPoincareStandard P := by
  obtain ⟨o₀, e₀, _, _, _⟩ :=
    SphericalSpaceFormGroup.exists_oriented_antipodal_diffeomorph_of_presentation
      p₀ hp₀ hsurj₀ hfibers₀
  obtain ⟨o₁, e₁, _, _, _⟩ :=
    SphericalSpaceFormGroup.exists_oriented_antipodal_diffeomorph_of_presentation
      p₁ hp₁ hsurj₁ hfibers₁
  let : T2Space Z₀ := e₀.toHomeomorph.t2Space
  let : T2Space Z₁ := e₁.toHomeomorph.t2Space
  let : CompactSpace Z₀ := e₀.toHomeomorph.compactSpace
  let : CompactSpace Z₁ := e₁.toHomeomorph.compactSpace
  let : ConnectedSpace Z₀ := e₀.surjective.connectedSpace e₀.continuous
  let : ConnectedSpace Z₁ := e₁.surjective.connectedSpace e₁.continuous
  let M : ConnectedClosedOrientedManifold 3 := { Carrier := Z₀, orientation := o₀ }
  let N : ConnectedClosedOrientedManifold 3 := { Carrier := Z₁, orientation := o₁ }
  let B₀ : BallChart 3 (𝓡 3) Z₀ := ⟨b₀, hb₀⟩
  let B₁ : BallChart 3 (𝓡 3) Z₁ := ⟨b₁, hb₁⟩
  obtain ⟨_, b₀', _, _, _, himage₀, hsource₀, hzero⟩ :=
    Manifold.exists_sphere_chart_reparametrization_of_cylinder_boundary b₀ F₀ T
      B₀.sphere_subset_source
      ((sphere_image_subset_ball_complement B₀).trans hF₀)
      (fun q => hTs ⟨mem_univ q, by norm_num⟩) hboundary₀
  obtain ⟨_, b₁', _, _, _, himage₁, hsource₁, _, hone⟩ :=
    Manifold.exists_sphere_chart_reparametrization_of_cylinder_slice b₁ F₁ T
      boundaryAttachment.val 1 B₁.sphere_subset_source
      ((sphere_image_subset_ball_complement B₁).trans hF₁)
      (fun q => hTs ⟨mem_univ q, by norm_num⟩) hboundary₁
  let B₀' : BallChart 3 (𝓡 3) M.Carrier := ⟨b₀', hsource₀ 2 hb₀⟩
  let B₁' : BallChart 3 (𝓡 3) N.Carrier := ⟨b₁', hsource₁ 2 hb₁⟩
  have hM : isPoincareStandard Z₀ :=
    isPoincareStandard_of_antipodal_presentation p₀ hp₀ hsurj₀ hfibers₀
  have hN : isPoincareStandard Z₁ :=
    isPoincareStandard_of_antipodal_presentation p₁ hp₁ hsurj₁ hfibers₁
  have hF₀' : (b₀' '' Metric.ball 0 1)ᶜ ⊆ F₀.source := by
    rwa [himage₀]
  have hF₁' : (b₁' '' Metric.ball 0 1)ᶜ ⊆ F₁.source := by
    rwa [himage₁]
  have hdisj' : Disjoint (F₀ '' (b₀' '' Metric.ball 0 1)ᶜ)
      (F₁ '' (b₁' '' Metric.ball 0 1)ᶜ) := by
    rwa [himage₀, himage₁]
  have hcross₀' : ∀ q : ThreeManifold.CapCoverClassification.S2 × unitInterval,
      T (q.1, q.2.val) ∈ F₀ '' (b₀' '' Metric.ball 0 1)ᶜ → q.2 = 0 := by
    simpa only [himage₀] using hcross₀
  have hcross₁' : ∀ q : ThreeManifold.CapCoverClassification.S2 × unitInterval,
      T (q.1, q.2.val) ∈ F₁ '' (b₁' '' Metric.ball 0 1)ᶜ → q.2 = 1 := by
    simpa only [himage₁] using hcross₁
  have hcover' : range (fun q : ThreeManifold.CapCoverClassification.S2 × unitInterval => T (q.1, q.2.val)) ∪
      (F₀ '' (b₀' '' Metric.ball 0 1)ᶜ ∪ F₁ '' (b₁' '' Metric.ball 0 1)ᶜ) = univ := by
    rwa [himage₀, himage₁]
  rcases B₀'.exists_oriented_scaled (4 / 5) (by norm_num) (by norm_num) with
    ⟨c, hc⟩ | ⟨c, hc⟩ <;>
    rcases B₁'.exists_oriented_scaled (4 / 5) (by norm_num) (by norm_num) with
      ⟨d, hd⟩ | ⟨d, hd⟩
  · exact standard_of_marked_ball_complements (M := M) (N := N) c d b₀' b₁' hc hd F₀ F₁ T
      hF₀' hF₁' hTs hdisj' hcross₀' hcross₁' hcover' hzero hone hM hN
  · exact standard_of_marked_ball_complements (M := M) (N := N.opposite) c d b₀' b₁' hc hd F₀ F₁ T
      hF₀' hF₁' hTs hdisj' hcross₀' hcross₁' hcover' hzero hone hM hN
  · exact standard_of_marked_ball_complements (M := M.opposite) (N := N) c d b₀' b₁' hc hd F₀ F₁ T
      hF₀' hF₁' hTs hdisj' hcross₀' hcross₁' hcover' hzero hone hM hN
  · exact standard_of_marked_ball_complements (M := M.opposite) (N := N.opposite) c d b₀' b₁' hc hd F₀ F₁ T
      hF₀' hF₁' hTs hdisj' hcross₀' hcross₁' hcover' hzero hone hM hN

end DifferentialGeometry.Topology

open Metric Manifold

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem exists_scaled_ball_chart (b : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hb : closedBall (0 : E) 2 ⊆ b.source) :
    ∃ R > 1, ∃ b' : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      closedBall (0 : E) (2 * R) ⊆ b.source ∧
      closedBall (0 : E) 2 ⊆ b'.source ∧
      (∀ x, b' x = b (R • x)) ∧
      b' '' ball (0 : E) 1 = b '' ball (0 : E) R ∧
      b' '' sphere (0 : E) 1 = b '' sphere (0 : E) R := by
  obtain ⟨δ, hδ, hδsub⟩ :=
    (isCompact_closedBall (0 : E) 2).exists_cthickening_subset_open b.open_source hb
  let r := δ + 2
  have hr : 2 < r := by dsimp [r]; linarith
  have hsub : closedBall (0 : E) r ⊆ b.source := by
    simpa only [cthickening_closedBall hδ.le (by norm_num : (0 : ℝ) ≤ 2)] using hδsub
  let R := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hR1 : 1 < R := by dsimp [R]; linarith
  have hrad : 2 * R = r := by dsimp [R]; ring
  have hsource : closedBall (0 : E) (2 * R) ⊆ b.source := by rwa [hrad]
  let D := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E)
    (Units.mk0 R hR.ne')).toDiffeomorph
  let b' := D.toPartialDiffeomorph.trans b
  refine ⟨R, hR1, b', hsource, ?_, fun _ => rfl, ?_, ?_⟩
  · intro x hx
    refine ⟨mem_univ _, hsource ?_⟩
    change R • x ∈ closedBall (0 : E) (2 * R)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hn := mem_closedBall_zero_iff.mp hx
    nlinarith
  · change (fun x : E => b (R • x)) '' ball (0 : E) 1 = _
    rw [← Set.image_image]
    congr 1
    simpa only [smul_zero, Real.norm_of_nonneg hR.le, mul_one] using
      Metric.smul_image_ball hR.ne' (0 : E) 1
  · change (fun x : E => b (R • x)) '' sphere (0 : E) 1 = _
    rw [← Set.image_image]
    congr 1
    simpa only [smul_zero, Real.norm_of_nonneg hR.le, mul_one] using
      Metric.smul_image_sphere hR.ne' (0 : E) 1

end PartialDiffeomorph

namespace DifferentialGeometry.Topology.ThreeManifold

private theorem compl_image_ball_subset {E Z : Type*} [PseudoMetricSpace E]
    (b : E → Z) (c : E) {r R : ℝ} (h : r ≤ R) :
    (b '' ball c R)ᶜ ⊆ (b '' ball c r)ᶜ :=
  compl_subset_compl.mpr (image_mono (_root_.Metric.ball_subset_ball h))

private theorem compl_image_ball_eq_union_annulus {E Z : Type*} [PseudoMetricSpace E]
    (b : E → Z) (c : E) {r R : ℝ} (h : r ≤ R)
    (hb : InjOn b (closedBall c R)) :
    (b '' ball c r)ᶜ = (b '' ball c R)ᶜ ∪ b '' (closedBall c R \ ball c r) := by
  have hsub : ball c r ⊆ closedBall c R :=
    (_root_.Metric.ball_subset_ball h).trans ball_subset_closedBall
  rw [hb.image_sdiff_subset hsub]
  ext z
  constructor
  · intro hz
    by_cases hzR : z ∈ b '' ball c R
    · exact Or.inr ⟨image_mono ball_subset_closedBall hzR, hz⟩
    · exact Or.inl hzR
  · rintro (hz | hz)
    · exact compl_image_ball_subset b c h hz
    · exact hz.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  {E' E'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H} {J : ModelWithCorners ℝ E'' H'}
  {Z P : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
  [TopologicalSpace P] [ChartedSpace H' P]

private theorem ballComplementRadialCollar_image_unit_slab
    (b : PartialDiffeomorph 𝓘(ℝ, E) I E Z ∞)
    (F : PartialDiffeomorph I J Z P ∞)
    (v : sphere (0 : E) 1) {R : ℝ} (hR : 1 < R) :
    DifferentialGeometry.Topology.Manifold.ballComplementRadialCollar (n := n) b F v R hR.ne' '' (univ ×ˢ Icc (0 : ℝ) 1) =
      F '' (b '' (closedBall (0 : E) R \ ball (0 : E) 1)) := by
  ext y
  constructor
  · rintro ⟨⟨z, t⟩, ht, rfl⟩
    have hr : R + (1 - R) * t ∈ Icc (1 : ℝ) R := by
      constructor <;> nlinarith [ht.2.1, ht.2.2]
    have hn : ‖(R + (1 - R) * t) • (z : E)‖ = R + (1 - R) * t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1]),
        norm_eq_of_mem_sphere, mul_one]
    rw [DifferentialGeometry.Topology.Manifold.ballComplementRadialCollar_apply]
    refine ⟨b ((R + (1 - R) * t) • (z : E)),
      ⟨(R + (1 - R) * t) • (z : E), ?_, rfl⟩, rfl⟩
    simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, hn]
    exact ⟨hr.2, not_lt_of_ge hr.1⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hnx : 1 ≤ ‖x‖ := by
      simpa only [mem_ball_zero_iff, not_lt] using hx.2
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx.1
    have hx0 : x ≠ 0 := by
      intro hzero
      simp only [hzero, norm_zero] at hnx
      linarith
    let t : ℝ := (R - ‖x‖) / (R - 1)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hxR) (sub_nonneg.mpr hR.le)
      · exact (div_le_one (sub_pos.mpr hR)).mpr (by linarith)
    have heq : R + (1 - R) * t = ‖x‖ := by
      dsimp [t]
      field_simp [sub_ne_zero.mpr hR.ne']
      ring
    refine ⟨(DifferentialGeometry.Topology.Manifold.sphereDirection v x, t), ⟨mem_univ _, ht⟩, ?_⟩
    rw [DifferentialGeometry.Topology.Manifold.ballComplementRadialCollar_apply, heq, DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection v hx0]

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  {E' E'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H} {J : ModelWithCorners ℝ E'' H'}
  {Z P : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
  [TopologicalSpace P] [ChartedSpace H' P]

private theorem sphere_image_mem_ball_complement
    (b : PartialDiffeomorph 𝓘(ℝ, E) I E Z ∞) {R : ℝ} (hR : 1 ≤ R)
    (hb : closedBall (0 : E) R ⊆ b.source) {w : E} (hw : w ∈ sphere (0 : E) 1) :
    b w ∈ (b '' ball (0 : E) 1)ᶜ := by
  rintro ⟨u, hu, heq⟩
  have hus : u ∈ b.source :=
    hb ((_root_.Metric.closedBall_subset_closedBall hR) (ball_subset_closedBall hu))
  have hws : w ∈ b.source :=
    hb ((_root_.Metric.closedBall_subset_closedBall hR) (sphere_subset_closedBall hw))
  have huw := b.injOn hus hws heq
  have hlt := mem_ball_zero_iff.mp hu
  rw [huw, mem_sphere_zero_iff_norm.mp hw] at hlt
  exact lt_irrefl 1 hlt

private theorem ballComplementRadialCollar_time_eq_zero_of_mem_outer_complement
    (b : PartialDiffeomorph 𝓘(ℝ, E) I E Z ∞)
    (F : PartialDiffeomorph I J Z P ∞)
    (v : sphere (0 : E) 1) {R : ℝ} (hR : 1 < R)
    (hb : closedBall (0 : E) R ⊆ b.source)
    (hF : (b '' ball (0 : E) 1)ᶜ ⊆ F.source)
    (q : sphere (0 : E) 1 × ℝ) (hq : q.2 ∈ Icc (0 : ℝ) 1)
    (hmem : DifferentialGeometry.Topology.Manifold.ballComplementRadialCollar (n := n) b F v R hR.ne' q ∈
      F '' (b '' ball (0 : E) R)ᶜ) : q.2 = 0 := by
  have hr : 1 ≤ R + (1 - R) * q.2 := by nlinarith [hq.2]
  have hn : ‖(R + (1 - R) * q.2) • (q.1 : E)‖ = R + (1 - R) * q.2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
      norm_eq_of_mem_sphere, mul_one]
  have hqs : b ((R + (1 - R) * q.2) • (q.1 : E)) ∈ F.source :=
    (DifferentialGeometry.Topology.Manifold.unit_slab_subset_ballComplementRadialCollar_source (n := n) b F v hR hb hF
      ⟨mem_univ _, hq⟩).2
  rcases hmem with ⟨y, hy, heq⟩
  have hys : y ∈ F.source := hF (fun hy1 =>
    hy ((image_mono (_root_.Metric.ball_subset_ball hR.le)) hy1))
  have hyq := F.injOn hys hqs heq
  by_contra hne
  have ht : 0 < q.2 := lt_of_le_of_ne hq.1 (Ne.symm hne)
  apply hy
  rw [hyq]
  refine ⟨_, ?_, rfl⟩
  rw [mem_ball_zero_iff, hn]
  nlinarith

private theorem ballComplementRadialCollar_time_eq_one_of_mem_inner_sphere
    (b : PartialDiffeomorph 𝓘(ℝ, E) I E Z ∞)
    (F : PartialDiffeomorph I J Z P ∞)
    (v : sphere (0 : E) 1) {R : ℝ} (hR : 1 < R)
    (hb : closedBall (0 : E) R ⊆ b.source)
    (hF : (b '' ball (0 : E) 1)ᶜ ⊆ F.source)
    (q : sphere (0 : E) 1 × ℝ) (hq : q.2 ∈ Icc (0 : ℝ) 1)
    (hmem : DifferentialGeometry.Topology.Manifold.ballComplementRadialCollar (n := n) b F v R hR.ne' q ∈
      F '' (b '' sphere (0 : E) 1)) : q.2 = 1 := by
  have hr : R + (1 - R) * q.2 ∈ Icc (1 : ℝ) R := by
    constructor <;> nlinarith [hq.1, hq.2]
  have hn : ‖(R + (1 - R) * q.2) • (q.1 : E)‖ = R + (1 - R) * q.2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1]),
      norm_eq_of_mem_sphere, mul_one]
  have hqs : b ((R + (1 - R) * q.2) • (q.1 : E)) ∈ F.source :=
    (DifferentialGeometry.Topology.Manifold.unit_slab_subset_ballComplementRadialCollar_source (n := n) b F v hR hb hF
      ⟨mem_univ _, hq⟩).2
  rcases hmem with ⟨_, ⟨w, hw, rfl⟩, heq⟩
  have hws : w ∈ b.source :=
    hb ((_root_.Metric.closedBall_subset_closedBall hR.le) (sphere_subset_closedBall hw))
  have hbqs : (R + (1 - R) * q.2) • (q.1 : E) ∈ b.source := by
    apply hb
    rw [mem_closedBall_zero_iff, hn]
    exact hr.2
  have hwq := b.injOn hws hbqs
    (F.injOn (hF (sphere_image_mem_ball_complement b hR.le hb hw)) hqs heq)
  have hnw := mem_sphere_zero_iff_norm.mp hw
  rw [hwq, hn] at hnw
  nlinarith

private theorem disjoint_image_outer_ball_complement_image_inner_sphere
    (b : PartialDiffeomorph 𝓘(ℝ, E) I E Z ∞)
    (F : PartialDiffeomorph I J Z P ∞) {R : ℝ} (hR : 1 < R)
    (hb : closedBall (0 : E) 1 ⊆ b.source)
    (hF : (b '' ball (0 : E) 1)ᶜ ⊆ F.source) :
    Disjoint (F '' (b '' ball (0 : E) R)ᶜ) (F '' (b '' sphere (0 : E) 1)) := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, heq⟩
  have hys : y ∈ F.source := hF (fun hy1 =>
    hy ((image_mono (_root_.Metric.ball_subset_ball hR.le)) hy1))
  have hwy := F.injOn (hF (sphere_image_mem_ball_complement b le_rfl hb hw)) hys heq
  apply hy
  rw [← hwy]
  exact ⟨w, (sphere_subset_ball hR) hw, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology

universe u

private abbrev SharedE3 := EuclideanSpace ℝ (Fin 3)

private theorem compact_ball_complement
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace SharedE3 Z] [CompactSpace Z]
    (b : PartialDiffeomorph (𝓡 3) (𝓡 3) SharedE3 Z ∞)
    (hb : closedBall (0 : SharedE3) 1 ⊆ b.source) :
    IsCompact (b '' ball (0 : SharedE3) 1)ᶜ :=
  (b.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hb)).isClosed_compl.isCompact

private theorem frontier_ball_complement_image
    {Z P : Type*} [TopologicalSpace Z] [ChartedSpace SharedE3 Z] [CompactSpace Z] [T2Space Z]
    [TopologicalSpace P] [ChartedSpace SharedE3 P] [T2Space P]
    (b : PartialDiffeomorph (𝓡 3) (𝓡 3) SharedE3 Z ∞)
    (F : PartialDiffeomorph (𝓡 3) (𝓡 3) Z P ∞)
    (hb : closedBall (0 : SharedE3) 1 ⊆ b.source)
    (hF : (b '' ball (0 : SharedE3) 1)ᶜ ⊆ F.source) :
    F '' (b '' sphere (0 : SharedE3) 1) = frontier (F '' (b '' ball (0 : SharedE3) 1)ᶜ) :=
  Manifold.image_sphere_eq_frontier_of_ball_complement b F hb
    (compact_ball_complement b hb) hF

theorem isPoincareStandard_of_projective_ball_complement_cover
    {Z₀ Z₁ P : Type u}
    [TopologicalSpace Z₀] [ChartedSpace ThreeManifold.CapCoverClassification.E3 Z₀] [IsManifold (𝓡 3) ∞ Z₀]
    [TopologicalSpace Z₁] [ChartedSpace ThreeManifold.CapCoverClassification.E3 Z₁] [IsManifold (𝓡 3) ∞ Z₁]
    [TopologicalSpace P] [ChartedSpace ThreeManifold.CapCoverClassification.E3 P] [T2Space P]
    (p₀ : ThreeManifold.CapCoverClassification.S3 → Z₀) (p₁ : ThreeManifold.CapCoverClassification.S3 → Z₁)
    (hp₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p₀)
    (hp₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p₁)
    (hsurj₀ : Surjective p₀) (hsurj₁ : Surjective p₁)
    (hfibers₀ : ∀ x y : ThreeManifold.CapCoverClassification.S3, p₀ x = p₀ y ↔ x = y ∨ (x : ThreeManifold.CapCoverClassification.E4) = -(y : ThreeManifold.CapCoverClassification.E4))
    (hfibers₁ : ∀ x y : ThreeManifold.CapCoverClassification.S3, p₁ x = p₁ y ↔ x = y ∨ (x : ThreeManifold.CapCoverClassification.E4) = -(y : ThreeManifold.CapCoverClassification.E4))
    (b₀ : PartialDiffeomorph (𝓡 3) (𝓡 3) ThreeManifold.CapCoverClassification.E3 Z₀ ∞)
    (b₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) ThreeManifold.CapCoverClassification.E3 Z₁ ∞)
    (hb₀ : Metric.closedBall 0 2 ⊆ b₀.source)
    (hb₁ : Metric.closedBall 0 2 ⊆ b₁.source)
    (F₀ : PartialDiffeomorph (𝓡 3) (𝓡 3) Z₀ P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) (𝓡 3) Z₁ P ∞)
    (hF₀ : (b₀ '' Metric.ball 0 1)ᶜ ⊆ F₀.source)
    (hF₁ : (b₁ '' Metric.ball 0 1)ᶜ ⊆ F₁.source)
    (hinter : (F₁ '' (b₁ '' Metric.ball 0 1)ᶜ) ∩ (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ) =
      frontier (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ))
    (hfrontier : frontier (F₁ '' (b₁ '' Metric.ball 0 1)ᶜ) =
      frontier (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ))
    (hcover : (F₀ '' (b₀ '' Metric.ball 0 1)ᶜ) ∪
      (F₁ '' (b₁ '' Metric.ball 0 1)ᶜ) = univ) :
    isPoincareStandard P := by
  obtain ⟨e₀, _, _⟩ := SphericalSpaceFormGroup.exists_antipodal_diffeomorph_of_presentation
    p₀ hp₀ hsurj₀ hfibers₀
  obtain ⟨e₁, _, _⟩ := SphericalSpaceFormGroup.exists_antipodal_diffeomorph_of_presentation
    p₁ hp₁ hsurj₁ hfibers₁
  let : T2Space Z₀ := e₀.toHomeomorph.t2Space
  let : T2Space Z₁ := e₁.toHomeomorph.t2Space
  let : CompactSpace Z₀ := e₀.toHomeomorph.compactSpace
  let : CompactSpace Z₁ := e₁.toHomeomorph.compactSpace
  let : Fact (Module.finrank ℝ ThreeManifold.CapCoverClassification.E3 = 2 + 1) := ⟨by simp⟩
  have hb₀1 : closedBall (0 : ThreeManifold.CapCoverClassification.E3) 1 ⊆ b₀.source :=
    (_root_.Metric.closedBall_subset_closedBall (by norm_num)).trans hb₀
  have hb₁1 : closedBall (0 : ThreeManifold.CapCoverClassification.E3) 1 ⊆ b₁.source :=
    (_root_.Metric.closedBall_subset_closedBall (by norm_num)).trans hb₁
  have hfr₀ := frontier_ball_complement_image b₀ F₀ hb₀1 hF₀
  have hfr₁ := frontier_ball_complement_image b₁ F₁ hb₁1 hF₁
  obtain ⟨R,hR,bR,hbRsrc,hbR,hbRapply,hbRball,hbRsphere⟩ :=
    PartialDiffeomorph.exists_scaled_ball_chart b₀ hb₀
  have hb₀R : closedBall (0 : ThreeManifold.CapCoverClassification.E3) R ⊆ b₀.source :=
    (_root_.Metric.closedBall_subset_closedBall (by linarith)).trans hbRsrc
  have hsub : (b₀ '' ball (0 : ThreeManifold.CapCoverClassification.E3) R)ᶜ ⊆ (b₀ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ :=
    ThreeManifold.compl_image_ball_subset b₀ 0 hR.le
  have hFR : (bR '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ ⊆ F₀.source := by
    rw [hbRball]
    exact hsub.trans hF₀
  let v : ThreeManifold.CapCoverClassification.S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let T := Manifold.ballComplementRadialCollar (n := 2) b₀ F₀ v R hR.ne'
  have hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source :=
    Manifold.unit_slab_subset_ballComplementRadialCollar_source b₀ F₀ v hR hb₀R hF₀
  have hTi : T '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ F₀ '' (b₀ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ :=
    Manifold.ballComplementRadialCollar_image_unit_slab_subset b₀ F₀ v hR hb₀R
  have hTr : range (fun q : ThreeManifold.CapCoverClassification.S2 × unitInterval => T (q.1,q.2.val)) =
      T '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(q.1,q.2.val),⟨mem_univ _,q.2.property⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q.1,⟨q.2,hq.2⟩),rfl⟩
  have hdis : Disjoint (F₀ '' (bR '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ)
      (F₁ '' (b₁ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ) := by
    rw [hbRball,disjoint_left]
    intro y hy₀ hy₁
    have hyK : y ∈ F₀ '' (b₀ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ := image_mono hsub hy₀
    have hys : y ∈ F₀ '' (b₀ '' sphere (0 : ThreeManifold.CapCoverClassification.E3) 1) := by
      rw [hfr₀,← hinter]
      exact ⟨hy₁,hyK⟩
    exact (disjoint_left.mp
      (ThreeManifold.disjoint_image_outer_ball_complement_image_inner_sphere b₀ F₀ hR hb₀1 hF₀)) hy₀ hys
  have hc₀ (q : ThreeManifold.CapCoverClassification.S2 × unitInterval)
      (hq : T (q.1,q.2.val) ∈ F₀ '' (bR '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ) : q.2 = 0 := by
    apply Subtype.ext
    exact ThreeManifold.ballComplementRadialCollar_time_eq_zero_of_mem_outer_complement
      b₀ F₀ v hR hb₀R hF₀ (q.1,q.2.val) q.2.property (by simpa only [hbRball] using hq)
  have hc₁ (q : ThreeManifold.CapCoverClassification.S2 × unitInterval)
      (hq : T (q.1,q.2.val) ∈ F₁ '' (b₁ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ) : q.2 = 1 := by
    apply Subtype.ext
    apply ThreeManifold.ballComplementRadialCollar_time_eq_one_of_mem_inner_sphere (n := 2)
      b₀ F₀ v hR hb₀R hF₀ (q.1,q.2.val) q.2.property
    rw [hfr₀,← hinter]
    exact ⟨hq,hTi ⟨(q.1,q.2.val),⟨mem_univ _,q.2.property⟩,rfl⟩⟩
  have hdecomp : F₀ '' (b₀ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ =
      (F₀ '' (bR '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ) ∪ range (fun q : ThreeManifold.CapCoverClassification.S2 × unitInterval => T (q.1,q.2.val)) := by
    rw [hbRball,hTr,ThreeManifold.ballComplementRadialCollar_image_unit_slab b₀ F₀ v hR]
    rw [ThreeManifold.compl_image_ball_eq_union_annulus b₀ 0 hR.le (b₀.injOn.mono hb₀R),image_union]
  have hcov : range (fun q : ThreeManifold.CapCoverClassification.S2 × unitInterval => T (q.1,q.2.val)) ∪
      (F₀ '' (bR '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ ∪ F₁ '' (b₁ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ) = univ := by
    rw [hdecomp] at hcover
    calc
      _ = (F₀ '' (bR '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ ∪ range (fun q : ThreeManifold.CapCoverClassification.S2 × unitInterval => T (q.1,q.2.val))) ∪
          F₁ '' (b₁ '' ball (0 : ThreeManifold.CapCoverClassification.E3) 1)ᶜ := by rw [union_left_comm, ← union_assoc]
      _ = univ := hcover
  have hbd₀ : F₀ '' (bR '' sphere (0 : ThreeManifold.CapCoverClassification.E3) 1) = range (fun q : ThreeManifold.CapCoverClassification.S2 => T (q,0)) := by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨⟨z,hz⟩,?_⟩
      change F₀ (b₀ ((R+(1-R)*0) • z)) = F₀ (bR z)
      rw [hbRapply,mul_zero,add_zero]
    · rintro ⟨z,rfl⟩
      refine ⟨bR z,⟨z,z.property,rfl⟩,?_⟩
      change F₀ (bR z) = F₀ (b₀ ((R+(1-R)*0) • z.val))
      rw [hbRapply,mul_zero,add_zero]
  have hbd₁ : F₁ '' (b₁ '' sphere (0 : ThreeManifold.CapCoverClassification.E3) 1) = range (fun q : ThreeManifold.CapCoverClassification.S2 => T (q,1)) := by
    rw [hfr₁,hfrontier,← hfr₀]
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨⟨z,hz⟩,Manifold.ballComplementRadialCollar_apply_one b₀ F₀ v ⟨z,hz⟩ R hR.ne'⟩
    · rintro ⟨z,rfl⟩
      exact ⟨b₀ z,⟨z,z.property,rfl⟩,
        (Manifold.ballComplementRadialCollar_apply_one b₀ F₀ v z R hR.ne').symm⟩
  exact isPoincareStandard_of_projective_ball_complements_cylinder_cover
    p₀ p₁ hp₀ hp₁ hsurj₀ hsurj₁ hfibers₀ hfibers₁ bR b₁ hbR hb₁ F₀ F₁ T
    hFR hF₁ hTs hdis hc₀ hc₁ hcov hbd₀ hbd₁

end DifferentialGeometry.Topology
end
end

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Topology.SphericalCapping

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Topology.Homotopy.LoopModel

open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

section

variable [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

private theorem isLocalDiffeomorph_quotient_of_projectivePresentation
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
    [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ Z] (pr : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation Z) :
    IsLocalDiffeomorph (𝓡 3) ThreeManifold.CapCore.ThreeSpaceModel ∞ pr.quotient := by
  intro x
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ x) pr.smooth.contMDiffOn
  exact ⟨(LinearEquiv.ofBijective (mfderiv (𝓡 3) ThreeManifold.CapCore.ThreeSpaceModel pr.quotient x).toLinearMap
    (pr.local_diffeo x)).toContinuousLinearEquiv, rfl⟩

theorem nonempty_positiveComponent_of_ball_cap_cover
    {K : Set M} (B : PartialDiffeomorph ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞)
    (hB : Metric.closedBall (0 : ThreeSpace) 1 ⊆ B.source)
    (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K)
    (hcover : B '' Metric.closedBall (0 : ThreeSpace) 1 ∪ K = univ) :
    Nonempty (Geometry.Neck.PositiveComponent (univ : Set M)) := by
  have hBK : IsConnected (B '' Metric.closedBall (0 : ThreeSpace) 1) :=
    DifferentialGeometry.Topology.ThreeManifold.capCore_isConnected_image_closedBall B hB
  have hK := cap.isConnected_carrier
  have hclosedK : IsClosed K := cap.isCompact_carrier.isClosed
  have hmeet : (B '' Metric.closedBall (0 : ThreeSpace) 1 ∩ K).Nonempty := by
    by_contra hn
    have hdisj : Disjoint (B '' Metric.closedBall (0 : ThreeSpace) 1) K :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn)
    have heq : (B '' Metric.closedBall (0 : ThreeSpace) 1)ᶜ = K := by
      ext x
      constructor
      · intro hx
        have hh : x ∈ B '' Metric.closedBall (0 : ThreeSpace) 1 ∪ K := hcover.symm ▸ Set.mem_univ x
        exact hh.resolve_left hx
      · intro hx hxb
        exact Set.disjoint_left.mp hdisj hxb hx
    have hopen : IsOpen (B '' Metric.closedBall (0 : ThreeSpace) 1) := by
      rw [← isClosed_compl_iff, heq]
      exact hclosedK
    have hclosed : IsClosed (B '' Metric.closedBall (0 : ThreeSpace) 1) :=
      ((isCompact_closedBall (0 : ThreeSpace) 1).image_of_continuousOn
        (B.contMDiffOn_toFun.continuousOn.mono hB)).isClosed
    have hfront : frontier (B '' Metric.closedBall (0 : ThreeSpace) 1) = ∅ :=
      IsClopen.frontier_eq ⟨hclosed, hopen⟩
    have he := B.image_frontier_of_isCompact (isCompact_closedBall (0 : ThreeSpace) 1) hB
    rw [frontier_closedBall _ one_ne_zero, hfront] at he
    have hz : (EuclideanSpace.single 0 1 : ThreeSpace) ∈ Metric.sphere 0 1 := by simp
    have hmem := Set.mem_image_of_mem B hz
    rw [he] at hmem
    exact hmem
  let _ : PreconnectedSpace M := ⟨hcover ▸ (hBK.union hmeet hK).isPreconnected⟩
  cases cap with
  | ball A hA hK =>
    obtain ⟨e, _⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_sphere_diffeomorph_of_ball_chart_cover
        A B hA hB (hK.symm ▸ hcover)
    exact ⟨Geometry.Neck.positiveComponentOfDiffeomorphSphereThree e.symm⟩
  | projective Z pr b hb F hF hK =>
    have hb1 : Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    rcases DifferentialGeometry.Topology.ThreeManifold.exists_sphere_or_projective_diffeomorph_of_cap_cover
      pr.quotient (isLocalDiffeomorph_quotient_of_projectivePresentation pr) pr.onto pr.fibers b F B hb1 hF hB
      (hK.symm ▸ hcover) with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨Geometry.Neck.positiveComponentOfDiffeomorphSphereThree e.symm⟩
    · exact ⟨Geometry.Neck.positiveComponentOfDiffeomorphProjective Z pr e.symm⟩

end

theorem isPoincareStandard_of_positiveComponent
    (W : Geometry.Neck.PositiveComponent (univ : Set M)) : isPoincareStandard M := by
  cases W with
  | sphere F hs ht =>
    let e := Manifold.globalDiffeomorphOfUniv F hs ht
    exact isPoincareStandard_of_diffeomorph
      (e.symm.trans standardThreeSphereLiftDiffeomorph) isPoincareStandard_sphere
  | projective Z pr F hs ht =>
    let e := Manifold.globalDiffeomorphOfUniv F hs ht
    exact isPoincareStandard_of_diffeomorph e.symm
      (isPoincareStandard_of_antipodal_presentation
        pr.quotient (isLocalDiffeomorph_quotient_of_projectivePresentation pr) pr.onto pr.fibers)

variable [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.SphericalCapping
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold CapCore.ThreeSpaceModel ∞ M] [T2Space M]

private theorem isPoincareStandard_of_ball_cap_cover_generic
    {K : Set M} (B : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ThreeSpace M ∞)
    (hB : Metric.closedBall (0 : ThreeSpace) 1 ⊆ B.source)
    (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K)
    (hcover : B '' Metric.closedBall (0 : ThreeSpace) 1 ∪ K = univ) :
    isPoincareStandard M := by
  obtain ⟨W⟩ := nonempty_positiveComponent_of_ball_cap_cover B hB cap hcover
  exact isPoincareStandard_of_positiveComponent W

theorem isPoincareStandard_of_capCore_cover
    {K L : Set M} (capK : DifferentialGeometry.Topology.ThreeManifold.CapCore K) (capL : DifferentialGeometry.Topology.ThreeManifold.CapCore L)
    (hinter : L ∩ K = frontier K)
    (hcover : K ∪ L = univ) : isPoincareStandard M := by
  have hfrontier : frontier L = frontier K := by
    have hL : L = (interior K)ᶜ := by
      ext x
      constructor
      · intro hx hxint
        have hxf : x ∈ frontier K := hinter ▸ ⟨hx, interior_subset hxint⟩
        exact (mem_interior_iff_notMem_frontier (interior_subset hxint)).mp hxint hxf
      · intro hx
        have hxu : x ∈ K ∪ L := hcover.symm ▸ mem_univ x
        rcases hxu with hxK | hxL
        · have hxf : x ∈ frontier K := (mem_frontier_iff_notMem_interior hxK).mpr hx
          exact ((hinter.symm ▸ hxf : x ∈ L ∩ K)).1
        · exact hxL
    rw [hL, frontier_compl, frontier, capK.closure_interior_carrier, interior_interior,
      capK.isCompact_carrier.isClosed.frontier_eq]
  cases capK with
  | ball B hB hK =>
    exact isPoincareStandard_of_ball_cap_cover_generic B hB capL (hK.symm ▸ hcover)
  | projective Z₀ pr₀ b₀ hb₀ F₀ hF₀ hK =>
    cases capL with
    | ball B hB hL =>
      have cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K := DifferentialGeometry.Topology.ThreeManifold.CapCore.projective Z₀ pr₀ b₀ hb₀ F₀ hF₀ hK
      apply isPoincareStandard_of_ball_cap_cover_generic B hB cap
      rw [hL, union_comm]
      exact hcover
    | projective Z₁ pr₁ b₁ hb₁ F₁ hF₁ hL =>
      apply isPoincareStandard_of_projective_ball_complement_cover
        pr₀.quotient pr₁.quotient (isLocalDiffeomorph_quotient_of_projectivePresentation pr₀) (isLocalDiffeomorph_quotient_of_projectivePresentation pr₁)
        pr₀.onto pr₁.onto pr₀.fibers pr₁.fibers b₀ b₁ hb₀ hb₁ F₀ F₁ hF₀ hF₁
      · rwa [hK, hL]
      · rwa [hK, hL]
      · rwa [hK, hL]

end DifferentialGeometry.Topology.ThreeManifold
