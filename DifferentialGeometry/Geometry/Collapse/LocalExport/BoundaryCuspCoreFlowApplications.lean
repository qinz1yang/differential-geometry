module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreFlowW

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ}

namespace BoundaryCollar

theorem originalBoundaryU_V_cuspCore_relative_flow (P : BoundaryCollar W g K A w₀ ε)
    (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    ∃ (K' : Set W.Carrier) (Φ : ℝ → Diffeomorph W.model W.model W.Carrier W.Carrier ∞),
      IsCompact K' ∧
      (∀ x ∈ K', x ∈ P.collarBand b ∧ 38 < P.height b x ∧ P.height b x < 42) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod W.model) W.model ∞ (fun q : ℝ × W.Carrier => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
      (∀ t x, P.coreLevelT b (P.originalBoundaryU b) (Real.smoothTransition t)
        (Φ t x) = P.level b x) ∧
      Φ 1 '' {x | P.level b x ≤ 40} =
        P.cuspCore b P.originalBoundaryU P.originalBoundaryV ∧
      Φ 1 '' {x | P.level b x = 40} =
        P.cuspFront b P.originalBoundaryU P.originalBoundaryV := by
  obtain ⟨K', Φ, hK', hK'N, hjoint, h0, hoff, -, hlev, -, -, hcore, hfront⟩ :=
    cuspCore_relative_flow hε (P.contMDiff_originalBoundaryU b)
      (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
      (P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b) (P.originalBoundaryV_eq_one_of_mem_safeBand b)
      (P.original (by norm_num) b)
  exact ⟨K', Φ, hK', hK'N, hjoint, h0, hoff, hlev, hcore, hfront⟩

end BoundaryCollar

local instance connectedSpace_annulusCircleCarrier_relative_flow :
    ConnectedSpace annulusCircleCarrier.{u}.Carrier :=
  connectedSpace_productSet (Or.inl rfl)

theorem doubleCusp_cuspCore_relative_flow (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryCollarWithProductOrSeparation annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K A
          (1 / 6408) (1 / 1000),
        P.cusp.count = 2 ∧ ∀ b,
          ∃ (K' : Set annulusCircleCarrier.{u}.Carrier)
            (Φ : ℝ → Diffeomorph annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.model
              annulusCircleCarrier.{u}.Carrier annulusCircleCarrier.{u}.Carrier ∞),
            IsCompact K' ∧ (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
            Φ 1 '' {x | P.level b x ≤ 40} =
              P.cuspCore b P.originalBoundaryU P.originalBoundaryV ∧
            Φ 1 '' {x | P.level b x = 40} =
              P.cuspFront b P.originalBoundaryU P.originalBoundaryV := by
  obtain ⟨a, ha, A, hA, P, hc⟩ := exists_doubleCuspBoundaryExport.{u} K hK (1 / 6408) (1 / 1000)
    (by norm_num) le_rfl (by norm_num) le_rfl
  refine ⟨a, ha, A, hA, P, hc, fun b => ?_⟩
  obtain ⟨K', Φ, hK', -, -, h0, hoff, -, hcore, hfront⟩ :=
    P.toBoundaryCollar.originalBoundaryU_V_cuspCore_relative_flow le_rfl b
  exact ⟨K', Φ, hK', h0, hoff, hcore, hfront⟩

end DifferentialGeometry.Geometry.Collapse
