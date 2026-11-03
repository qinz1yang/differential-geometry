module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreMove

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

structure BoundaryCuspCoreSpecWithRelativeMove (P : BoundaryCollar W g K A w₀ ε)
    (u v : Fin P.cusp.count → W.Carrier → ℝ) {ζ : Type*} (Zb : ζ → Set W.Carrier) : Prop
    extends BoundaryCuspCoreSpec P u v Zb where
  relative_move : ∀ b,
    letI := interiorCharted W
    ∃ (K' : Set (W.pieceInterior ⊤))
      (Φ : Diffeomorph (𝓡 3) (𝓡 3) (W.pieceInterior ⊤) (W.pieceInterior ⊤) ∞),
      IsCompact K' ∧
      (∀ x ∈ K', (x : W.Carrier) ∈ P.collarBand b ∧ 38 < P.height b x ∧
        P.height b x < 42) ∧
      (∀ x, x ∉ K' → Φ x = x) ∧
      (fun x => (Φ x : W.Carrier)) '' {x : W.pieceInterior ⊤ | P.level b x ≤ 40} =
        P.cuspCore b u v ∩
          ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) ∧
      (fun x => (Φ x : W.Carrier)) '' {x : W.pieceInterior ⊤ | P.level b x = 40} =
        P.cuspFront b u v

theorem boundaryCuspCoreSpecWithRelativeMove_of_approximate_boundary_coordinates (P : BoundaryCollar W g K A w₀ ε) (hε : ε ≤ 1 / 1000)
    {u v : Fin P.cusp.count → W.Carrier → ℝ} (hu : ∀ b, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u b))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ b x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ b, ∀ x ∈ P.safeBand b, v b x = 1)
    (hBD : ∀ b, ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u b y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w))
    (hsep : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {ζ : Type*} (Zb : ζ → Set W.Carrier)
    (hZ : ∀ j (i : Fin P.cusp.count),
      Disjoint (Zb j) ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) :
    BoundaryCuspCoreSpecWithRelativeMove P u v Zb :=
  { toBoundaryCuspCoreSpec :=
      boundaryCuspCoreSpec P hε hu hεd hc₃0 hc₃ hBI hBFM hBD hsep Zb hZ
    relative_move := fun b =>
      cuspCore_relative_move hε (hu b) hεd hc₃0 (register_R hεd hc₃) (hBI b)
        (hBFM b) (hBD b) }

theorem originalBoundaryU_V_cuspCore_relative_move (P : BoundaryCollar W g K A w₀ ε)
    (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    letI := interiorCharted W
    ∃ (K' : Set (W.pieceInterior ⊤))
      (Φ : Diffeomorph (𝓡 3) (𝓡 3) (W.pieceInterior ⊤) (W.pieceInterior ⊤) ∞),
      IsCompact K' ∧
      (∀ x ∈ K', (x : W.Carrier) ∈ P.collarBand b ∧ 38 < P.height b x ∧
        P.height b x < 42) ∧
      (∀ x, x ∉ K' → Φ x = x) ∧
      (fun x => (Φ x : W.Carrier)) '' {x : W.pieceInterior ⊤ | P.level b x ≤ 40} =
        P.cuspCore b P.originalBoundaryU P.originalBoundaryV ∩
          ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) ∧
      (fun x => (Φ x : W.Carrier)) '' {x : W.pieceInterior ⊤ | P.level b x = 40} =
        P.cuspFront b P.originalBoundaryU P.originalBoundaryV :=
  cuspCore_relative_move hε (P.contMDiff_originalBoundaryU b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b) (P.originalBoundaryV_eq_one_of_mem_safeBand b)
    (P.original (by norm_num) b)

end BoundaryCollar

local instance connectedSpace_annulusCircleCarrier_relative_move :
    ConnectedSpace annulusCircleCarrier.{u}.Carrier :=
  connectedSpace_productSet (Or.inl rfl)

theorem doubleCusp_cuspCore_relative_move (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryCollarWithProductOrSeparation annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K A
          (1 / 6408) (1 / 1000),
        P.cusp.count = 2 ∧ ∀ b,
          letI := interiorCharted annulusCircleCarrier.{u}
          ∃ (K' : Set (annulusCircleCarrier.{u}.pieceInterior ⊤))
            (Φ : Diffeomorph (𝓡 3) (𝓡 3) (annulusCircleCarrier.{u}.pieceInterior ⊤)
              (annulusCircleCarrier.{u}.pieceInterior ⊤) ∞),
            IsCompact K' ∧ (∀ x, x ∉ K' → Φ x = x) ∧
            (fun x => (Φ x : annulusCircleCarrier.{u}.Carrier)) ''
                {x : annulusCircleCarrier.{u}.pieceInterior ⊤ | P.level b x = 40} =
              P.cuspFront b P.originalBoundaryU P.originalBoundaryV := by
  obtain ⟨a, ha, A, hA, P, hc⟩ := exists_doubleCuspBoundaryExport.{u} K hK (1 / 6408) (1 / 1000)
    (by norm_num) le_rfl (by norm_num) le_rfl
  refine ⟨a, ha, A, hA, P, hc, fun b => ?_⟩
  obtain ⟨K', Φ, hK', -, hid, -, hfront⟩ :=
    P.toBoundaryCollar.originalBoundaryU_V_cuspCore_relative_move le_rfl b
  exact ⟨K', Φ, hK', hid, hfront⟩

end DifferentialGeometry.Geometry.Collapse
