import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreFlowW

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

namespace BoundaryCollarPacket

theorem original_cuspCore_relative_flow_BCG6K (P : BoundaryCollarPacket W g K A w₀ ε)
    (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    ∃ (K' : Set W.Carrier) (Φ : ℝ → Diffeomorph W.model W.model W.Carrier W.Carrier ∞),
      IsCompact K' ∧
      (∀ x ∈ K', x ∈ P.collarBand_BAUGA b ∧ 38 < P.height b x ∧ P.height b x < 42) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod W.model) W.model ∞ (fun q : ℝ × W.Carrier => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
      (∀ t x, P.coreLevelT_BCG6K b (P.originalBoundaryU_BCG6K b) (Real.smoothTransition t)
        (Φ t x) = P.level b x) ∧
      Φ 1 '' {x | P.level b x ≤ 40} =
        P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K ∧
      Φ 1 '' {x | P.level b x = 40} =
        P.cuspFront_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K := by
  obtain ⟨K', Φ, hK', hK'N, hjoint, h0, hoff, -, hlev, -, -, hcore, hfront⟩ :=
    cuspCore_relative_flow_BCG6K hε (P.contMDiff_originalBoundaryU_BCG6K b)
      (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
      (P.original_BI_BCG6K (by norm_num) b) (P.original_BFM_BCG6K b)
      (P.original_BD_BCG6K (by norm_num) b)
  exact ⟨K', Φ, hK', hK'N, hjoint, h0, hoff, hlev, hcore, hfront⟩

end BoundaryCollarPacket

local instance connectedSpace_annulusCircleCarrier_flow_BCG6K :
    ConnectedSpace annulusCircleCarrier.{u}.Carrier :=
  connectedSpace_productSet (Or.inl rfl)

theorem doubleCusp_cuspCore_relative_flow_BCG6K (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryExportPacket annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K A
          (1 / 6408) (1 / 1000),
        P.cusp.count = 2 ∧ ∀ b,
          ∃ (K' : Set annulusCircleCarrier.{u}.Carrier)
            (Φ : ℝ → Diffeomorph annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.model
              annulusCircleCarrier.{u}.Carrier annulusCircleCarrier.{u}.Carrier ∞),
            IsCompact K' ∧ (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
            Φ 1 '' {x | P.level b x ≤ 40} =
              P.cuspCore_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K ∧
            Φ 1 '' {x | P.level b x = 40} =
              P.cuspFront_BCG6K b P.originalBoundaryU_BCG6K P.originalBoundaryV_BCG6K := by
  obtain ⟨a, ha, A, hA, P, hc⟩ := exists_doubleCuspBoundaryExport.{u} K hK (1 / 6408) (1 / 1000)
    (by norm_num) le_rfl (by norm_num) le_rfl
  refine ⟨a, ha, A, hA, P, hc, fun b => ?_⟩
  obtain ⟨K', Φ, hK', -, -, h0, hoff, -, hcore, hfront⟩ :=
    P.toBoundaryCollarPacket.original_cuspCore_relative_flow_BCG6K le_rfl b
  exact ⟨K', Φ, hK', h0, hoff, hcore, hfront⟩

end DifferentialGeometry.Geometry.Collapse
