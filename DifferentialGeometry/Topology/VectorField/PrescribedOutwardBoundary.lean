module

public import DifferentialGeometry.Topology.VectorField.PrescribedBoundaryComponents
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Order.FiniteSeparation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Filter Manifold TopologicalSpace
open scoped ContDiff Topology
namespace DifferentialGeometry.VectorField

theorem exists_outward_with_prescribed_tangential_component
    {E H B : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B] [CompactSpace B]
    {J : ModelWithCorners ℝ E H} [IsManifold J 1 B]
    {n : ℕ} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
    {ε δ : ℝ} [Fact ((0 : ℝ) < ε)] (hδ : 0 < δ) :
    let I := 𝓡∂ (n + 1)
    let S : Opens (B × Icc (0 : ℝ) ε) :=
      ⟨{q | q.2.val < δ}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
    ∀ (Y : Opens M), I.boundary M ⊆ Y →
    ∀ e : Diffeomorph (J.prod (𝓡∂ 1)) I S Y ∞,
      (∀ q : S, 0 < q.val.2.val → I.IsInteriorPoint (e q).val) →
      (∀ q : S, q.val.2.val = 0 → I.IsBoundaryPoint (e q).val) →
    ∀ V : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) →
      (∀ x, I.IsBoundaryPoint x → (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V x) < 0) →
    ∀ T : ∀ p : B, TangentSpace J p,
      ContMDiff J J.tangent ∞ (fun p => (⟨p, T p⟩ : TangentBundle J B)) →
    ∃ G : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, G x⟩ : TangentBundle I M)) ∧
      (∀ x, I.IsBoundaryPoint x → (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (G x) < 0) ∧
      {x | G x = 0} = {x | V x = 0} ∧
      (∀ x, V x = 0 → G =ᶠ[𝓝 x] V) ∧
      ∀ q : S, q.val.2.val = 0 →
        _root_.VectorField.mpullback (J.prod (𝓡∂ 1)) I e (fun y : Y => G y.val) q =
          (T q.val.1, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc q.val.2).symm (-1)) := by
  intro I S Y hY e hi hzero V hV hout T hT
  subst I
  have hb : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun _ : B => (-1 : ℝ)) := contMDiff_const
  have hsign : ∀ q : S, q.val.2.val = 0 →
      0 < DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc q.val.2
        (_root_.VectorField.mpullback (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) e (fun y : Y => V y.val) q).2 * (-1) := by
    intro q hq
    let W := _root_.VectorField.mpullback (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) e (fun y : Y => V y.val)
    obtain ⟨c, hc, hnormal⟩ :=
      DifferentialGeometry.Manifold.BoundaryCollar.collar_normal_eq_pos_mul_proj S Y e hq (hzero q hq)
    have hpush : mfderiv (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) e q (W q) = V (e q).val :=
      (Diffeomorph.isInvertible_mfderiv e (by simp) (x := q)).self_apply_inverse _
    have hcoord : DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc q.val.2 (W q).2 =
        c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V (e q).val) := by
      rw [hnormal (W q), hpush]
    have hneg : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V (e q).val) < 0 :=
      hout (e q).val (hzero q hq)
    rw [hcoord]
    nlinarith
  obtain ⟨G, hG, hz, hgerm, hcomp⟩ :=
    exists_with_prescribed_boundary_components hδ Y hY e hi hzero V hV T (fun _ : B => (-1 : ℝ)) hT hb hsign
  refine ⟨G, hG, ?_, hz, hgerm, ?_⟩
  · intro x hx
    let y : Y := ⟨x, hY hx⟩
    let q := e.symm y
    have he : (e q).val = x := congrArg Subtype.val (e.apply_symm_apply y)
    have hqb : (𝓡∂ (n + 1)).IsBoundaryPoint (e q).val := he.symm ▸ hx
    have hq0 : q.val.2.val = 0 := by
      apply le_antisymm _ q.val.2.property.1
      by_contra h
      exact ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint (e q).val).mp hqb (hi q (lt_of_not_ge h))
    let u : TangentSpace (J.prod (𝓡∂ 1)) q :=
      (T q.val.1, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc q.val.2).symm (-1))
    have hu : DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc q.val.2 u.2 < 0 := by
      change DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc q.val.2
        ((DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc q.val.2).symm (-1)) < 0
      rw [ContinuousLinearEquiv.apply_symm_apply]
      norm_num
    have hv := DifferentialGeometry.Manifold.BoundaryCollar.proj_collar_pushforward_neg S Y e hq0 hqb u hu
    have hcompq' : (mfderiv (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) e q).inverse (G (e q).val) = u := by
      have hq := hcomp q hq0
      change (mfderiv (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) e q).inverse (G (e q).val) = u at hq
      exact hq
    have hval : mfderiv (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) e q u = G (e q).val := by
      rw [← hcompq']
      exact (Diffeomorph.isInvertible_mfderiv e (by simp) (x := q)).self_apply_inverse _
    rw [hval] at hv
    erw [he] at hv
    exact hv
  · intro q hq
    simpa using hcomp q hq

end DifferentialGeometry.VectorField
