module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.FiniteJetCongruence
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalSplitting
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RiemannianEDistIsometry
public import DifferentialGeometry.Geometry.Hyperbolic.CkError
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Inverse
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section


open DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem CkCloseInAtlas_congr {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {A : CkAtlas (𝓡 3) M} {D O : Set M}
    (hO : IsOpen O) (hDO : D ⊆ O) {k : ℕ} {ε : ℝ} {Φ Φ' : M → M} (hEq : EqOn Φ Φ' O)
    (h : CkCloseInAtlas A D k ε Φ) : CkCloseInAtlas A D k ε Φ' := by
  intro i x hx hxD
  obtain ⟨h1, h2⟩ := h i x hx hxD
  have hxO : (extChartAt (𝓡 3) (A.ctr i)).symm x ∈ O := hDO hxD
  refine ⟨by rw [← hEq hxO]; exact h1, fun j hj => ?_⟩
  have hev : chartDisplacement (I := 𝓡 3) (A.ctr i) Φ =ᶠ[𝓝 x]
      chartDisplacement (I := 𝓡 3) (A.ctr i) Φ' := by
    have hxt : x ∈ (extChartAt (𝓡 3) (A.ctr i)).target := A.closedBall_sub i hx
    have hcont : ContinuousAt (extChartAt (𝓡 3) (A.ctr i)).symm x :=
      continuousAt_extChartAt_symm'' hxt
    filter_upwards [hcont.preimage_mem_nhds (hO.mem_nhds hxO)] with y hy
    simp only [chartDisplacement]
    rw [hEq hy]
  rw [← (hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h2 j hj

theorem of_single
    (hSM : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier)
      (A : CkAtlas (𝓡 3) H.Carrier) (D2 : Set H.Carrier), IsCompact D2 → D2 ⊆ A.cover →
      ∀ (k : ℕ) (ρ ε : ℝ), 0 < ρ → 0 < ε →
      ∃ R θ δ : ℝ, 0 < R ∧ 0 < θ ∧ 0 < δ ∧ ∃ m : ℕ, ∃ O : Set H.Carrier, IsOpen O ∧ D2 ⊆ O ∧
        O ⊆ riemannianBallOf H.metric o R ∧
        ∀ (U : TopologicalSpace.Opens H.Carrier) (Ψ : H.Carrier → H.Carrier),
          riemannianBallOf H.metric o (2 * R) ⊆ U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ U →
          Set.InjOn Ψ U →
          (∀ j : ℕ, j ≤ m → ∀ p ∈ riemannianBallOf H.metric o (2 * R),
            Geometry.Hyperbolic.ckErr H H.metric 1 Ψ j p < δ) →
          (∀ p ∈ riemannianBallOf H.metric o R,
            riemannianEDistOf H.metric p (Ψ p) < ENNReal.ofReal θ) →
          (∀ p ∈ O, riemannianEDistOf H.metric p (Ψ p) < ENNReal.ofReal ρ) ∧
          CkCloseInAtlas A D2 k ε Ψ ∧
          O ⊆ Ψ '' (U : Set H.Carrier) ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Function.invFunOn Ψ U) O ∧
          (∀ p ∈ O, riemannianEDistOf H.metric p (Function.invFunOn Ψ U p) < ENNReal.ofReal ρ) ∧
          CkCloseInAtlas A D2 k ε (Function.invFunOn Ψ U)) :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier)
    (A : CkAtlas (𝓡 3) H.Carrier) (D2 : Set H.Carrier), IsCompact D2 → D2 ⊆ A.cover →
    ∀ (k : ℕ) (ρ ε : ℝ), 0 < ρ → 0 < ε →
    ∃ R θ δ : ℝ, 0 < R ∧ 0 < θ ∧ 0 < δ ∧ ∃ m : ℕ, ∃ O : Set H.Carrier, IsOpen O ∧ D2 ⊆ O ∧
      O ⊆ riemannianBallOf H.metric o R ∧
      ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (e : H.Carrier ≃ H'.Carrier),
        ContMDiff (𝓡 3) (𝓡 3) ∞ e → ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm →
        (∀ p, localPullInner H'.metric e p = H.metric.inner p) →
      ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
        riemannianBallOf H.metric o (2 * R) ⊆ U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
        (∀ j : ℕ, j ≤ m → ∀ p ∈ riemannianBallOf H.metric o (2 * R),
          Geometry.Hyperbolic.ckErr H H'.metric 1 f j p < δ) →
        (∀ p ∈ riemannianBallOf H.metric o R,
          riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal θ) →
        (∀ p ∈ O, riemannianEDistOf H.metric p (e.symm (f p)) < ENNReal.ofReal ρ) ∧
        CkCloseInAtlas A D2 k ε (fun p => e.symm (f p)) ∧
        e '' O ⊆ f '' (U : Set H.Carrier) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun p => Function.invFunOn f U (e p)) O ∧
        (∀ p ∈ O, riemannianEDistOf H.metric p (Function.invFunOn f U (e p)) <
          ENNReal.ofReal ρ) ∧
        CkCloseInAtlas A D2 k ε (fun p => Function.invFunOn f U (e p)) := by
  intro H o A D2 hD2 hD2A k ρ ε hρ hε
  obtain ⟨R, θ, δ, hR, hθ, hδ, m, O, hO, hD2O, hOR, hP⟩ := hSM H o A D2 hD2 hD2A k ρ ε hρ hε
  refine ⟨R, θ, δ, hR, hθ, hδ, m, O, hO, hD2O, hOR, ?_⟩
  intro H' e he he' hiso U f hU hf hemb herr hclose
  have hinj : InjOn f U := fun x hx y hy hxy =>
    congrArg Subtype.val (hemb.isEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hinjΨ : InjOn (fun q => e.symm (f q)) U := fun x hx y hy hxy =>
    hinj hx hy (e.symm.injective hxy)
  have hΨs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun q => e.symm (f q)) U := he'.comp_contMDiffOn hf
  have herrΨ : ∀ j : ℕ, j ≤ m → ∀ p ∈ riemannianBallOf H.metric o (2 * R),
      Geometry.Hyperbolic.ckErr H H.metric 1 (fun q => e.symm (f q)) j p < δ := fun j hj p hp => by
    rw [ckErr_comp_isometry_target H H H' e he he' hiso U f hf 1 j p (hU hp)]
    exact herr j hj p hp
  have hd : ∀ p, riemannianEDistOf H.metric p (e.symm (f p)) =
      riemannianEDistOf H'.metric (e p) (f p) := fun p => by
    rw [← riemannianEDistOf_isometry H H' e he he' hiso p (e.symm (f p)),
      Equiv.apply_symm_apply]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP U (fun q => e.symm (f q)) hU hΨs hinjΨ herrΨ
    (fun p hp => (hd p).symm ▸ hclose p hp)
  have hinv : EqOn (fun p => Function.invFunOn f U (e p))
      (Function.invFunOn (fun q => e.symm (f q)) U) O := fun p hp =>
    invFunOn_comp_equiv e U f hinj (h3 hp)
  refine ⟨h1, h2, ?_, h4.congr fun p hp => hinv hp, fun p hp => by
      have h := hinv hp
      dsimp only at h
      rw [h]
      exact h5 p hp,
    CkCloseInAtlas_congr hO hD2O (fun p hp => (hinv hp).symm) h6⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hxU, hx⟩ := h3 hp
  exact ⟨x, hxU, (Equiv.symm_apply_eq e).1 hx⟩

end DifferentialGeometry.RicciFlow.LongTime
