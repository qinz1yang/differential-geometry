module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel.ZeroModelRow
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.TwistedZeroModels
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.LoopSpace.FamilySphere
import all DifferentialGeometry.Topology.Attachment.CappingComponents
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold

universe uB uF uV uN

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Type uB} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem surface_soul_twisted [CompactSpace B] [ConnectedSpace B] [T2Space B]
    (hd : finrank ℝ (E2 × F) = 2 + 1)
    (oN : SmoothOrientation ((𝓡 2).prod 𝓘(ℝ, F)) (TotalSpace F V))
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : B → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w)
    {N : Type uN} [MetricSpace N] [ProperSpace N] (e : TotalSpace F V ≃ₜ N)
    (hLC77 : ∀ K : Set N, IsCompact K → ∀ a b : N,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b) :
    (∃ ν : S2 → TotalSpace F V, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
      (∀ x, ‖(ν x).2‖ = 1) ∧ Injective ν ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, ν x = z) ∧
      (∀ x, ν (-x) = ⟨(ν x).proj, -(ν x).2⟩) ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x => (ν x).proj)) ∨
    (∃ ν : T2 → TotalSpace F V, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, F)) ∞ ν ∧
      (∀ p, ‖(ν p).2‖ = 1) ∧ Injective ν ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) ∧
      (∀ x y : AddCircle (1 : ℝ),
        ν (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = ⟨(ν (x, y)).proj, -(ν (x, y)).2⟩) ∧
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun p => (ν p).proj)) := by
  let contMetric_LFR54ROW : IsContinuousRiemannianBundle F V :=
    RankOneQuotient.isContinuousRiemannianBundle_of_contMDiff (EB := E2)
  have sphereConnected_LFR54ROW : ConnectedSpace S2 :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  obtain ⟨-, -, hS⟩ := oriented_finite_soul_bundle_types.{0, 0, 0, uB, uF, uV}
  obtain ⟨-, -, -, -, h5⟩ := twisted_core_identifications_and_ends.{0, uB, uF, uV, uN, 0}
  rcases hS hd oN hn k hK with ⟨-, Ψ, hΨ, -⟩ | ⟨-, -, Ψ, hΨ, -⟩ |
      ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc, -⟩ | ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc, -⟩
  · exfalso
    obtain ⟨⟨K, hKc, a, b, ha, hb, hne⟩, -⟩ := h5 Ψ.toHomeomorph hΨ e
    exact hne (hLC77 K hKc a b ha hb)
  · exfalso
    obtain ⟨⟨K, hKc, a, b, ha, hb, hne⟩, -⟩ := h5 Ψ.toHomeomorph hΨ e
    exact hne (hLC77 K hKc a b ha hb)
  · exact Or.inl ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc⟩
  · exact Or.inr ⟨ν, hν, hνS, hνinj, hνsurj, hνneg, hνloc⟩

end DifferentialGeometry.Geometry.Collapse.ZeroModel
