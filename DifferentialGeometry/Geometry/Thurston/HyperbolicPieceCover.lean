module

public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Geometry.Thurston.HyperbolicPrime
public import DifferentialGeometry.Geometry.Exponential.CartanHadamard
public import DifferentialGeometry.Geometry.Curvature.Comparison.Nonpositive

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.HyperbolicPiece

open DifferentialGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection in
theorem inner_riemannOp_le_zero_of_hyperbolic' (g : GeometricStructure (𝓡 3) N)
    (hg : g.model = .hyperbolic) (x : N) (v Y : TangentSpace (𝓡 3) x) :
    g.metric.inner x (riemannOp (leviCivitaConnection (I := 𝓡 3) g.metric)
      (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := 𝓡 3) g.metric)
      x v Y Y) v ≤ 0 := by
  have hA : HasThurstonAtlas g.metric .hyperbolic := hg ▸ g.atlas
  exact inner_riemannOp_le_zero_of_hasConstantSectionalCurvature_nonpos
    (hasConstantSectionalCurvature_of_hasThurstonAtlas_hyperbolic hA) (by norm_num) x v Y

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_isCoveringMap_of_hyperbolic' [ConnectedSpace N] [Nonempty N]
    (g : GeometricStructure (𝓡 3) N) (hg : g.model = .hyperbolic) :
    ∃ p : E3 → N, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p := by
  let : IsManifold (𝓡 3) 1 N :=
    IsManifold.of_le (I := 𝓡 3) (M := N) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace (𝓡 3) N
  let : T3Space N := inferInstance
  let : RiemannianBundle (fun x : N => TangentSpace (𝓡 3) x) :=
    ⟨g.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E3 (fun x : N => TangentSpace (𝓡 3) x) :=
    ⟨⟨g.metric.inner, g.metric.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 3) N
  let : CompleteSpace N := g.complete.complete
  have hEg : IsMetricNorm (I := 𝓡 3) (M := N) g.metric := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓡 3) g.metric z v
  have hR := inner_riemannOp_le_zero_of_hyperbolic' g hg
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  exact ⟨_, framedExpMap_isCoveringMap_of_nonpos g.metric hEg x₀ hR,
    framedExpMap_surjective g.metric hEg x₀,
    framedExpMap_isLocalDiffeomorph_of_nonpos g.metric hEg x₀ hR⟩

end DifferentialGeometry.Geometry.HyperbolicPiece

namespace DifferentialGeometry.Geometry.HyperbolicPiece

open DifferentialGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] {p : E3 → N}

theorem isQuotientCoveringMap_deck (hp : IsCoveringMap p) (hsurj : Function.Surjective p) :
    IsQuotientCoveringMap p (coveringDeckGroup p) :=
  isQuotientCoveringMap_coveringDeckGroup hp hsurj

theorem properlyDiscontinuousSMul_deck [T2Space N] (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) :
    ProperlyDiscontinuousSMul (coveringDeckGroup p) E3 :=
  coveringDeckGroup_properlyDiscontinuousSMul hp hsurj

def fundamentalGroupEquivDeck' (hp : IsCoveringMap p) (hsurj : Function.Surjective p) {x : N}
    (e : p ⁻¹' {x}) : FundamentalGroup N x ≃* coveringDeckGroup p :=
  ((isQuotientCoveringMap_deck hp hsurj).fundamentalGroupEquiv e).trans
    (MulEquiv.inv' (coveringDeckGroup p)).symm

theorem fundamentalGroupEquivDeck'_smul (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {x : N} (e : p ⁻¹' {x}) (γ : FundamentalGroup N x) :
    (fundamentalGroupEquivDeck' hp hsurj e γ)⁻¹ • (e : E3) = hp.monodromy γ e := by
  have h := (isQuotientCoveringMap_deck hp hsurj).unop_fundamentalGroupToMulOpposite_smul
    (e := e) (γ := γ)
  simp only [fundamentalGroupEquivDeck', MulEquiv.trans_apply, MulEquiv.inv'_symm_apply]
  exact h

end DifferentialGeometry.Geometry.HyperbolicPiece
