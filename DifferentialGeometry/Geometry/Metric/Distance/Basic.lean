module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

noncomputable def riemannianEDistOf
    (g : SmoothRiemannianMetric I M) (x y : M) : ℝ≥0∞ :=
  letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist I x y

theorem riemannianEDistOf_self
    (g : SmoothRiemannianMetric I M) (x : M) :
    riemannianEDistOf (I := I) g x x = 0 := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I x x = 0
  exact Manifold.riemannianEDist_self

theorem edistOf_iInf
    (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianEDistOf (I := I) g x y =
      ⨅ (γ : Path x y) (_ : CMDiff 1 γ),
        ∫⁻ t, ENNReal.ofReal (Real.sqrt
          (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I x y = _
  rw [Manifold.riemannianEDist]
  refine iInf_congr fun γ => ?_
  refine iInf_congr fun hγ => ?_
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

section

variable [FiniteDimensional ℝ E] [T2Space M]

theorem riemannianEDistOf_restrictOpen_self_le (g : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hUV : (U : Set M) ⊆ V) (x : U) :
    riemannianEDistOf (g.restrictOpen U) x x ≤
      riemannianEDistOf (g.restrictOpen V) ⟨x.1, hUV x.2⟩ ⟨x.1, hUV x.2⟩ := by
  rw [riemannianEDistOf_self]
  exact zero_le

end

theorem riemannianEDistOf_eq_top_of_isEmpty_path (g : SmoothRiemannianMetric I M)
    {x y : M} (h : IsEmpty (Path x y)) : riemannianEDistOf g x y = ⊤ := by
  rw [edistOf_iInf]
  exact le_antisymm le_top (le_iInf fun γ => (h.false γ).elim)

theorem riemannianEDistOf_comm
    (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianEDistOf (I := I) g x y = riemannianEDistOf (I := I) g y x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_comm

theorem riemannianEDistOf_triangle
    (g : SmoothRiemannianMetric I M) (x y z : M) :
    riemannianEDistOf (I := I) g x z ≤
      riemannianEDistOf (I := I) g x y + riemannianEDistOf (I := I) g y z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle

theorem riemannianEDistOf_toReal_triangle
    (g : SmoothRiemannianMetric I M) (x y z : M)
    (hxy : riemannianEDistOf g x y ≠ ⊤) (hyz : riemannianEDistOf g y z ≠ ⊤) :
    (riemannianEDistOf g x z).toReal ≤
      (riemannianEDistOf g x y).toReal + (riemannianEDistOf g y z).toReal := by
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
    (riemannianEDistOf_triangle g x y z)
  rwa [ENNReal.toReal_add hxy hyz] at hreal

theorem edist_eq_of_heq {α : Type*} {β : α → Type*} [∀ a, EDist (β a)]
    {a a' : α} (h : a = a') {x y : β a} {x' y' : β a'}
    (hx : HEq x x') (hy : HEq y y') : edist x y = edist x' y' := by
  subst h
  rw [eq_of_heq hx, eq_of_heq hy]

section RadialShell

variable {X : Type*} [MetricSpace X]

theorem isOpen_radialShell (p : X) (a b : ℝ) : IsOpen {x : X | a < dist x p ∧ dist x p < b} :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

end RadialShell

end DifferentialGeometry

end
