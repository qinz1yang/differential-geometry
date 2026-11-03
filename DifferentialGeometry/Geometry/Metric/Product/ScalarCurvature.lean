module

public import DifferentialGeometry.Geometry.Curvature.Product

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local instance productScalarC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis Idx ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) :
    metricScalarAt (I := I) g x =
      ∑ i : Idx, ∑ j : Idx,
        metricRm04At (I := I) g x (vec4 (b j) (b i) (b i) (b j)) := by
  let curvature := metricCurvatureSections (I := I) g
  have hLower : Rm04LowersRm13At (I := I) g x
      (metricRm13 (I := I) g x) (metricRm04 (I := I) g x) :=
    rm04LowersRm13At_of_realizes (I := I) g (metricCov (I := I) g)
      (metricRm13 (I := I) g) (metricRm04 (I := I) g)
      curvature.rm13Realizes curvature.rm04Realizes x
  have hRic := ricci_apply_eq_sum_riemannCurvature_diag_of_orthonormal
    (I := I) g b (metricRicci (I := I) g) (metricRm13 (I := I) g)
      (metricRm04 (I := I) g) curvature.ricciRealizes hLower hb
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g b hb
  rw [metricScalarAt_def,
    metricTracePair0SAt_eq_sum_basis (I := I) g b _ hinv]
  calc
    _ = ∑ i : Idx, metricRicciAt (I := I) g x (vec2 (b i) (b i)) := by
      simp [identityInvMetric, diagonalInvMetric]
    _ = _ := Finset.sum_congr rfl (fun i _ => hRic i i)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private def productScalar_basis {Idx : Type*} {x : M}
    (b : Module.Basis Idx ℝ (TangentSpace I x)) (s : ℝ) :
    Module.Basis (Idx ⊕ Unit) ℝ (TangentSpace (I.prod 𝓘(ℝ, ℝ)) (x, s)) := by
  with_unfolding_all exact b.prod (Module.Basis.singleton Unit ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem productScalar_basis_inl {Idx : Type*} {x : M}
    (b : Module.Basis Idx ℝ (TangentSpace I x)) (s : ℝ) (i : Idx) :
    productScalar_basis b s (Sum.inl i) = (b i, 0) :=
  Prod.ext (b.prod_apply_inl_fst (Module.Basis.singleton Unit ℝ) i)
    (b.prod_apply_inl_snd (Module.Basis.singleton Unit ℝ) i)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem productScalar_basis_inr {Idx : Type*} {x : M}
    (b : Module.Basis Idx ℝ (TangentSpace I x)) (s : ℝ) (i : Unit) :
    productScalar_basis b s (Sum.inr i) = (0, 1) :=
  Prod.ext (b.prod_apply_inr_fst (Module.Basis.singleton Unit ℝ) i)
    ((b.prod_apply_inr_snd (Module.Basis.singleton Unit ℝ) i).trans
      (Module.Basis.singleton_apply Unit ℝ i))

variable [I.Boundaryless]

theorem metricScalarAt_product_real_of_inner_eq
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (hproduct : ∀ (x : M) (s : ℝ) (v w : TangentSpace I x) (a b : ℝ),
      gP.inner (x, s) (v, a) (w, b) = h.inner x v w + a * b)
    (x : M) (s : ℝ) :
    metricScalarAt (I := I.prod 𝓘(ℝ, ℝ)) gP (x, s) =
      metricScalarAt (I := I) h x := by
  have hgP : gP = h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x' v w
    have h1 : gP.inner x' v w = h.inner x'.1 v.1 w.1 + v.2 * w.2 :=
      hproduct x'.1 x'.2 v.1 w.1 v.2 w.2
    have h3 : (euclideanMetric (E := ℝ)).inner x'.2 v.2 w.2 = w.2 * v.2 := rfl
    have h2 : (h.prod (euclideanMetric (E := ℝ))).inner x' v w =
        h.inner x'.1 v.1 w.1 + (euclideanMetric (E := ℝ)).inner x'.2 v.2 w.2 :=
      SmoothRiemannianMetric.prod_inner (I := I) (J := 𝓘(ℝ, ℝ)) h
        (euclideanMetric (E := ℝ)) x' v w
    calc gP.inner x' v w
        = h.inner x'.1 v.1 w.1 + v.2 * w.2 := h1
      _ = h.inner x'.1 v.1 w.1 + (euclideanMetric (E := ℝ)).inner x'.2 v.2 w.2 := by
          rw [h3]; ring
      _ = (h.prod (euclideanMetric (E := ℝ))).inner x' v w := h2.symm
  rw [hgP, metricScalarAt_productMetric,
    metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp)]
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
