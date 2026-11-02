import DifferentialGeometry.Topology.Manifold.OpenTarget
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPieces
import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelPieces

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold Manifold
open DifferentialGeometry.Manifold.RegularLevel
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Local

variable (W : CompactCarrier.{u}) (f : W.Carrier → ℝ) (c : ℝ)
  (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
  (hint : ∀ x, f x = c → x ∈ W.interior)

def carrierSublevelOpenPart (hfc : Continuous f) : TopologicalSpace.Opens {x : W.Carrier // f x ≤ c} :=
  ⟨{y | f y.1 < c}, isOpen_lt (hfc.comp continuous_subtype_val) continuous_const⟩

def carrierStrictSublevel (hfc : Continuous f) : TopologicalSpace.Opens W.Carrier :=
  ⟨{x | f x < c}, isOpen_lt hfc continuous_const⟩

def carrierSublevelOpenPartDiffeomorph :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    carrierSublevelOpenPart W f c hf.continuous ≃ₘ⟮𝓡∂ 3, W.model⟯
      carrierStrictSublevel W f c hf.continuous := by
  letI := carrierSublevelChartedSpace W f c hf hreg hint
  exact
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun x => ⟨⟨x.1, le_of_lt x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun :=
        (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
          (carrierStrictSublevel W f c hf.continuous) _).mp
          ((carrierSublevel_contMDiff_val W f c hf hreg hint).comp contMDiff_subtype_val)
      contMDiff_invFun :=
        (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
          (carrierSublevelOpenPart W f c hf.continuous) _).mp
          ((slice_contMDiff_iff (d := 2) (carrierSublevel_sliceCharts W f c hf hreg hint)
            le_rfl).mpr contMDiff_subtype_val) }

theorem isLocalDiffeomorphAt_carrierSublevel_val (y : {x : W.Carrier // f x ≤ c})
    (hy : f y.1 < c) :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞
      (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) y :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_regularSublevel_val
    W f c hf hreg hint y hy

theorem carrierSublevelPiece_isLocalDiffeomorphAt
    (i : ConnectedComponents {x : W.Carrier // f x ≤ c})
    (q : (carrierSublevelPiece W f c hf hreg hint i).Piece)
    (hq : f ((carrierSublevelPiece W f c hf hreg hint i).map q) < c) :
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (carrierSublevelPiece W f c hf hreg hint i).map q :=
  DifferentialGeometry.Topology.Manifold.regularSublevelPiece_isLocalDiffeomorphAt
    W f c hf hreg hint i q hq

end Local

theorem exists_pieces_of_regular_sublevel_isLocalDiffeomorphAt (W : CompactCarrier.{u})
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = c → x ∈ W.interior) :
    ∃ (m : ℕ) (P : Fin m → PieceEmbedding W),
      (⋃ k, range (P k).map) = {x | f x ≤ c} ∧
      Pairwise (fun k k' => Disjoint (range (P k).map) (range (P k').map)) ∧
      (∀ k q, (𝓡∂ 3).IsBoundaryPoint q ↔
        (W.model.IsBoundaryPoint ((P k).map q) ∨ f ((P k).map q) = c)) ∧
      (∀ k q, f ((P k).map q) < c → IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (P k).map q) ∧
      ∀ k q, W.model.IsBoundaryPoint ((P k).map q) →
        IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (P k).map q :=
  DifferentialGeometry.Topology.Manifold.exists_pieces_of_regular_sublevel_isLocalDiffeomorphAt
    W f c hf hreg hint

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
