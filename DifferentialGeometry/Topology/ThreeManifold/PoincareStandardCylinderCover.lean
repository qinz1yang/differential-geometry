module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.ConnectingCylinderRealization
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardSumClosure

@[expose] public section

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
