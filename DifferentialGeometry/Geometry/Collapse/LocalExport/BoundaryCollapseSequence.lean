module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem boundaryCounterexampleRatio_zero {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    boundaryCounterexampleRatio δ₀ 0 = 0 := by
  have hω := euclideanThreeUnitBallVolume_pos
  unfold boundaryCounterexampleRatio
  have h8 : (0 : ℝ) ≤ euclideanThreeUnitBallVolume / 8 := div_nonneg hω.le (by norm_num)
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    div_zero, min_eq_right h8, min_eq_right hδ₀.le]

theorem isEmpty_nearlyCuspidalBoundary_zero (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) :
    IsEmpty (NearlyCuspidalBoundary W g K 0) := by
  refine ⟨fun B => ?_⟩
  let i : Fin B.count := ⟨0, B.count_pos⟩
  let a : Circle := Circle.exp Real.pi
  let b : Circle := 1
  have hab : a ≠ b := by
    intro h
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    simp only [a, b, Circle.coe_exp, Circle.coe_one] at h'
    rw [Complex.exp_pi_mul_I] at h'
    norm_num at h'
  let t₁ : Topology.Torus := (a, 1)
  let t₂ : Topology.Torus := (b, 1)
  have hmem : ∀ t : Topology.Torus, (t, halfZero) ∈ cuspDomain := fun t => by
    change (halfZero : EuclideanHalfSpace 1).val 0 < cuspDepth
    simp [halfZero, halfSpacePoint, cuspDepth]
  have himg : ∀ t : Topology.Torus, (B.collar i).toFun (t, halfZero) ∈ B.component i := fun t =>
    (B.collar i).boundary_image.subset ⟨t, rfl⟩
  have hd := B.diameter i _ (himg t₁) _ (himg t₂)
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hd
  let := inducedEMetricSpace g
  have heq : (B.collar i).toFun (t₁, halfZero) = (B.collar i).toFun (t₂, halfZero) :=
    edist_eq_zero.mp hd
  have hinj := (B.collar i).isEmbedding.injective
  have := @hinj ⟨(t₁, halfZero), hmem t₁⟩ ⟨(t₂, halfZero), hmem t₂⟩ heq
  have h1 := congrArg (fun p : cuspDomain => p.1.1.1) this
  exact hab h1

theorem isEmpty_boundarySequence_ratio {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (K : ℕ)
    (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier) :
    IsEmpty (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) := by
  refine ⟨fun B => ?_⟩
  have h0 := B 0
  rw [boundaryCounterexampleRatio_zero hδ₀] at h0
  exact (isEmpty_nearlyCuspidalBoundary_zero (W 0) (g 0) K).false h0

theorem exists_boundarySequence_succ_of_members (K : ℕ) (A : ℝ → ℝ) (δ₀ : ℝ)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ (W : CompactCarrier.{u}) (_ : ConnectedSpace W.Carrier)
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (_ : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio δ₀ m)),
      boundaryVolumeCollapsed W g (boundaryCounterexampleRatio δ₀ m) ∧
        curvatureDerivativesControlled g K A (boundaryCounterexampleRatio δ₀ m)) :
    ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (_ : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀
            (n + 1))) := by
  choose W hW g B hg using fun n : ℕ => h (n + 1) (Nat.le_add_left 1 n)
  exact ⟨W, hW, g, B, fun n => (hg n).1, fun n => (hg n).2⟩

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

end DifferentialGeometry.Geometry.Collapse
