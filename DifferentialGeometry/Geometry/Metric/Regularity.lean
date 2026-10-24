import Mathlib.Geometry.Manifold.Riemannian.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Basic

set_option autoImplicit false

noncomputable section

open Bundle
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I (∞ : ℕ∞ω) X]

def weaken (g : SmoothRiemannianMetric I X) (n : ℕ∞ω) (hn : n ≤ (∞ : ℕ∞ω)) :
    Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : X → Type _) where
  inner := g.inner
  symm := g.symm
  pos := g.pos
  isVonNBounded := g.isVonNBounded
  contMDiff := g.contMDiff.of_le hn

noncomputable def riemannianEDistOfRegular {n : ℕ∞ω}
    (g : Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : X → Type _)) (a b : X) : ENNReal :=
  letI : RiemannianBundle (TangentSpace I : X → Type _) := ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist I a b

theorem riemannianEDistOfRegular_weaken (g : SmoothRiemannianMetric I X) (n : ℕ∞ω)
    (hn : n ≤ (∞ : ℕ∞ω)) (a b : X) :
    riemannianEDistOfRegular (weaken g n hn) a b = riemannianEDistOf g a b := rfl

theorem riemannianEDistOfRegular_eq (g : SmoothRiemannianMetric I X) (a b : X) :
    riemannianEDistOfRegular g a b = riemannianEDistOf g a b := rfl

theorem riemannianEDistOf_weaken (g : SmoothRiemannianMetric I X) (n : ℕ∞ω)
    (hn : n ≤ (∞ : ℕ∞ω)) (a b : X) :
    riemannianEDistOfRegular (weaken g n hn) a b = riemannianEDistOf g a b :=
  riemannianEDistOfRegular_weaken g n hn a b

variable [MetricSpace X]

theorem isRiemannianManifold_weaken (g : SmoothRiemannianMetric I X) (n : ℕ∞ω)
    (hn : n ≤ (∞ : ℕ∞ω))
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    letI : RiemannianBundle (TangentSpace I : X → Type _) :=
      ⟨(weaken g n hn).toRiemannianMetric⟩
    IsRiemannianManifold I X := by
  let instRB : RiemannianBundle (TangentSpace I : X → Type _) :=
    ⟨(weaken g n hn).toRiemannianMetric⟩
  constructor
  intro a b
  change edist a b = riemannianEDistOf g a b
  rw [edist_dist, hmetric]

end DifferentialGeometry.Geometry.Riemannian
