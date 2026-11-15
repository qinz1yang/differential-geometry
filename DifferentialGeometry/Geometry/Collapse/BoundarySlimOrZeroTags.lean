module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.BoundaryMarkerCloud

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

def inSlimOrZeroBlock : BlockTag L Z → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def slimOrZeroTags : Finset (BlockTag L Z) :=
  Finset.univ.filter fun t => inSlimOrZeroBlock L Z t = true


theorem blockProjection_apply_of_mem {t : Finset (BlockTag L Z)} {a : BlockTag L Z}
    (ha : a ∈ t) (p : X) : DifferentialGeometry.Geometry.Collapse.projectedGlobalMap L Z t p a = globalBlockMap L Z p a := by
  simp only [DifferentialGeometry.Geometry.Collapse.projectedGlobalMap, blockRestrict_apply, ha, ite_true]

theorem cgpProjMap_apply_of_notMem {t : Finset (BlockTag L Z)} {a : BlockTag L Z}
    (ha : a ∉ t) (p : X) : DifferentialGeometry.Geometry.Collapse.projectedGlobalMap L Z t p a = 0 := by
  simp only [DifferentialGeometry.Geometry.Collapse.projectedGlobalMap, blockRestrict_apply, ha, ite_false]

theorem slimTag_mem_slimOrZeroTags (j : L.slim.finite_centres.toFinset) :
    (.inr (.inl j) : BlockTag L Z) ∈ slimOrZeroTags L Z := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem zeroTag_mem_slimOrZeroTags (k : Z.finite_centres.toFinset) :
    (.inr (.inr (.inr (.inl k))) : BlockTag L Z) ∈ slimOrZeroTags L Z := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

end DifferentialGeometry.Geometry.Collapse
