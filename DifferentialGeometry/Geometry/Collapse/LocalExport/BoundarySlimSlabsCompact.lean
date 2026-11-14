module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
public import DifferentialGeometry.Geometry.Fibration.OriginalSlabs
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelInputs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem BoundarySupplyCore.isCompact_slimSlabs (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ
    b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) (hΔ : 0 < Δ) :
    IsCompact S.slimSlabs := by
  let := inducedMetricSpace S.completion.metric
  let := S.completion.complete
  have hfin := S.family.slim.finite_centres
  have heq : S.slimSlabs = ⋃ j ∈ S.family.slim.centres,
      {x | x ∈ ball j (1000000 * Δ * S.rho j) ∧ |S.slimEta j x| ≤ 350000 * Δ} := by
    ext q
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact mem_iUnion₂.mpr ⟨j, hj, mem_ball.mpr h1, h2⟩
    · intro hq
      obtain ⟨j, hj, h1, h2⟩ := mem_iUnion₂.mp hq
      exact ⟨j, hj, mem_ball.mp h1, h2⟩
  rw [heq]
  refine hfin.isCompact_biUnion fun j hj => ?_
  have hη : (fun x => |S.slimEta j x|) =
      fun x => |(S.family.slim.centre j hj).coord x| := by
    funext x
    unfold Collapse.BoundarySupplyCore.slimEta
    rw [dite_eq_left hj]
  have hset : {x | x ∈ ball j (1000000 * Δ * S.rho j) ∧ |S.slimEta j x| ≤ 350000 * Δ} =
      {x | x ∈ ball j (10 ^ 6 * Δ * S.rho j) ∧ |(S.family.slim.centre j hj).coord x| ≤
        350000 * Δ} := by
    ext x
    simp only [mem_ofPred_eq]
    have h1 : (1000000 : ℝ) = 10 ^ 6 := by norm_num
    rw [h1, congrFun hη x]
  rw [hset]
  exact (S.family.slim.centre j hj).isCompact_slab (by nlinarith)

theorem BoundarySupplyCore.isCompact_val_slimSlabs (S : BoundarySupplyCore K A β βd εN Λ w Δ
    σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) (hΔ : 0 < Δ) :
    IsCompact (Subtype.val '' S.slimSlabs) :=
  (S.isCompact_slimSlabs hΔ).image continuous_subtype_val

end DifferentialGeometry.Geometry.Collapse
