module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Topology.Manifold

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

theorem boundaryGeometricOutput_of_collar
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz oM)
    (hgeometry :
      letI := inducedMetricSpace M.metric
      letI := M.complete
      letI := F.instMetricN
      letI := F.instChartedN
      letI := F.instMetricC
      LabelledWholeProduct P ∨
        ((∀ i j : Fin P.cusp.count, i ≠ j →
          Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
            ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
          Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
          ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
            ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
        (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
          Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
            ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
        Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
            riemannianBallOf g z.val (F.zero.zero z hz).radius)
          (⋃ i, tsupport (P.toBoundaryCollar.block i)))) :
    BoundaryCollar.BoundaryGeometricOutput P.toBoundaryCollar
      (chainBoundaryU (BoundaryMap.boundaryOriginalMap P.toBoundaryCollar M Bscale F))
      (chainBoundaryV (BoundaryMap.boundaryOriginalMap P.toBoundaryCollar M Bscale F))
      (zeroBall (M := M) (Bscale := Bscale) (F := F)) := by
  obtain ⟨hU, hV⟩ :=
    P.toBoundaryCollar.chainBoundary_original_eq (BoundaryMap.interiorMapW M Bscale F)
  have eU : chainBoundaryU (BoundaryMap.boundaryOriginalMap P.toBoundaryCollar M Bscale F) =
      P.toBoundaryCollar.originalBoundaryU := hU
  have eV : chainBoundaryV (BoundaryMap.boundaryOriginalMap P.toBoundaryCollar M Bscale F) =
      P.toBoundaryCollar.originalBoundaryV := hV
  rw [eU, eV]
  exact boundaryGeometricOutput_of_components P M Bscale F hgeometry
    (fun i => P.toBoundaryCollar.contMDiff_originalBoundaryU i)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (fun i => P.toBoundaryCollar.originalBoundaryU_V_abs_sub_block_lt (by norm_num) i)
    (fun i => P.toBoundaryCollar.originalBoundaryV_eq_one_of_mem_safeBand i)
    (fun i => P.toBoundaryCollar.original (by norm_num) i)

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem supply_original_boundaryGeometricOutput :
    BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU S.boundaryOriginalMap) (chainBoundaryV S.boundaryOriginalMap)
      S.zeroBall := by
  rw [S.boundaryOriginalMap_eq_component]
  exact Collapse.boundaryGeometricOutput_of_collar S.collar S.boundaryCompletion S.scale S.charts
    S.geometricCases

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
