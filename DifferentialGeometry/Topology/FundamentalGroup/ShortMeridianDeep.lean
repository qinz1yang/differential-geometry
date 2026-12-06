module

public import DifferentialGeometry.Geometry.Geodesic.ShortGeodesicScale
public import DifferentialGeometry.Geometry.Exponential.Flat.ShortMeridianClassMain
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

public section

open DifferentialGeometry.Geometry.Riemannian.Geodesic

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology

theorem quotient_map_trans {A : Type*} {C : Type*} [TopologicalSpace A] [TopologicalSpace C]
    {a₀ a₁ a₂ : A} (p : Path.Homotopic.Quotient a₀ a₁)
    (q : Path.Homotopic.Quotient a₁ a₂) (f : C(A, C)) :
    Path.Homotopic.Quotient.map (p.trans q) f =
      (Path.Homotopic.Quotient.map p f).trans (Path.Homotopic.Quotient.map q f) := by
  induction p, q using Path.Homotopic.Quotient.ind₂ with
  | mk p q => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

private theorem quotient_map_symm {A : Type*} {C : Type*} [TopologicalSpace A] [TopologicalSpace C]
    {a₀ a₁ : A} (p : Path.Homotopic.Quotient a₀ a₁) (f : C(A, C)) :
    Path.Homotopic.Quotient.map p.symm f = (Path.Homotopic.Quotient.map p f).symm := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl

private theorem changeBasepoint_map {A : Type*} {C : Type*} [TopologicalSpace A] [TopologicalSpace C]
    {a₀ a₁ : A} (f : C(A, C)) (q : Path a₀ a₁) (g : FundamentalGroup A a₁) :
    fundamentalGroupChangeBasepoint (q.map f.continuous) (FundamentalGroup.map f a₁ g) =
      FundamentalGroup.map f a₀ (fundamentalGroupChangeBasepoint q g) := by
  rw [fundamentalGroupChangeBasepoint_apply, fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  change (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (q.map f.continuous))
      (Path.Homotopic.Quotient.map g.toPath f)).trans
        (Path.Homotopic.Quotient.mk (q.map f.continuous)).symm =
    Path.Homotopic.Quotient.map
      (((Path.Homotopic.Quotient.mk q).trans g.toPath).trans (Path.Homotopic.Quotient.mk q).symm) f
  rw [quotient_map_trans, quotient_map_trans, quotient_map_symm,
    Path.Homotopic.Quotient.mk_map]

theorem mem_ker_of_changeBasepoint {Y : Type*} [TopologicalSpace Y] (φ : C(Torus, Y))
    (u v : freeLoop Torus) (β : Path (v 0) (u 0))
    (h : fundamentalGroupChangeBasepoint β (loopDegreeClass u 1) = loopDegreeClass v 1)
    (hk : loopDegreeClass u 1 ∈ (FundamentalGroup.map φ (u 0)).ker) :
    loopDegreeClass v 1 ∈ (FundamentalGroup.map φ (v 0)).ker := by
  rw [MonoidHom.mem_ker] at hk ⊢
  rw [← h, ← changeBasepoint_map φ β, hk, map_one]

theorem exists_meridian_deepCusp_of_class (H : HyperbolicCusp) (γ : freeLoop Torus)
    (hprim : ∃ e : FundamentalGroup Torus (γ 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
      e (loopDegreeClass γ 1) = (Multiplicative.ofAdd 1, 1)) :
    ∃ loop : freeLoop Torus,
      _root_.Topology.IsEmbedding loop ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
      (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) ∧
      (∃ β : Path (loop 0) (γ 0),
        fundamentalGroupChangeBasepoint β (loopDegreeClass γ 1) = loopDegreeClass loop 1) ∧
      ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b →
        DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
          (deepCusp H b).torusMetric (loopLift loop) ∧
        ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ s : ℝ,
          let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1;
          (deepCusp H b).torusMetric.inner (loopLift loop s) v v ≤ L ^ 2 := by
  obtain ⟨loop, hemb, hsm, hgeo, hprim', hβ⟩ :=
    DifferentialGeometry.Geometry.Riemannian.Exponential.exists_closed_geodesic_of_primitive_class
      H.torusMetric H.torus_flat γ hprim
  obtain ⟨c₀, hc₀, hc⟩ := exists_scale_short_geodesic H.torusMetric loop hsm hgeo
  refine ⟨loop, hemb, hsm, hprim', hβ, -Real.log c₀, fun b hb => ?_⟩
  have hle : Real.exp (-b) ≤ c₀ := by
    calc Real.exp (-b) ≤ Real.exp (Real.log c₀) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = c₀ := Real.exp_log hc₀
  exact hc (Real.exp (-b)) (Real.exp_pos _) hle

end DifferentialGeometry.Topology
