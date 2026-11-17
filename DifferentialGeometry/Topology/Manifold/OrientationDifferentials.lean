module

public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E F V H K X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]

theorem orientationMap_differentials_iff [PreconnectedSpace X] {f : X → Y}
    (hf : ContMDiff I J ∞ f) {hbf : ∀ x, Bijective (mfderiv I J f x)} {g : X → V}
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) {hbg : ∀ x, Bijective (mfderiv I 𝓘(ℝ, V) g x)} {n : ℕ}
    {oY : ManifoldOrientation J Y n} {oV : Orientation ℝ V (Fin n)} (x y : X) :
    Orientation.map (Fin n) ((differentialEquivOfBijective I J f hbf x).symm.trans
        (differentialEquivOfBijective I 𝓘(ℝ, V) g hbg x)).toLinearEquiv
        (oY.orientation (f x)) = oV ↔
      Orientation.map (Fin n) ((differentialEquivOfBijective I J f hbf y).symm.trans
        (differentialEquivOfBijective I 𝓘(ℝ, V) g hbg y)).toLinearEquiv
        (oY.orientation (f y)) = oV := by
  have hd := oY.dimension_eq
  subst hd
  have hFV : Module.finrank ℝ F = Module.finrank ℝ V :=
    ((differentialEquivOfBijective I J f hbf x).symm.trans
      (differentialEquivOfBijective I 𝓘(ℝ, V) g hbg x)).toLinearEquiv.finrank_eq
  let sY := smoothOrientationOfManifoldOrientation J oY
  let s₁ := pullbackSmoothOrientation I J f hf hbf sY
  let s₂ := pullbackSmoothOrientation I 𝓘(ℝ, V) g hg hbg
    (euclideanSmoothOrientation V (Orientation.reindex ℝ V (finCongr hFV) oV))
  have hc := (smoothOrientation_agreement_locallyConstant I s₁ s₂).apply_eq_of_preconnectedSpace
    x y
  have key : ∀ z : X, (s₁.val z = s₂.val z) ↔
      Orientation.map (Fin (Module.finrank ℝ F))
        ((differentialEquivOfBijective I J f hbf z).symm.trans
          (differentialEquivOfBijective I 𝓘(ℝ, V) g hbg z)).toLinearEquiv
        (oY.orientation (f z)) = oV := by
    intro z
    have htr := tangentOrientationEquiv_trans
      (differentialEquivOfBijective I J f hbf z).symm.toLinearEquiv
      (differentialEquivOfBijective I 𝓘(ℝ, V) g hbg z).toLinearEquiv (oY.orientation (f z))
    rw [← (tangentOrientationEquiv (differentialEquivOfBijective I 𝓘(ℝ, V) g hbg
      z).toLinearEquiv).injective.eq_iff, pullbackSmoothOrientation_pushforward]
    change tangentOrientationEquiv (differentialEquivOfBijective I 𝓘(ℝ, V) g hbg z).toLinearEquiv
      (tangentOrientationEquiv (differentialEquivOfBijective I J f hbf z).symm.toLinearEquiv
        (oY.orientation (f z))) = Orientation.reindex ℝ V (finCongr hFV) oV ↔ _
    rw [← htr]
    exact (Orientation.reindex ℝ V (finCongr hFV)).injective.eq_iff
  exact (key x).symm.trans ((Iff.of_eq hc).trans (key y))

end DifferentialGeometry.Topology.Manifold
