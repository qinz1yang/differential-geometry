/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.NonseparatingPolygonCarrier
public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.TopologicalSolidTorusHomology
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration

public section

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLHomeomorphInto.carriesFundamentalGroupOnto_of_image
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u : E3 → M} {P J : Set E3} (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P)
    (hJ : IsPolyhedron J) (hJP : J ⊆ P)
    (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (u '' J) (u '' P)) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto J P := by
  have huJ : IsPLHomeomorphInto 3 u J :=
    (hu.isPLOn.mono_of_isPolyhedron hJ hJP).isPLHomeomorphInto_of_isCompact
      hJ.isCompact (hu.injOn.mono hJP)
  let eP := hu.compactModelHomeomorph hP
  let eJ := huJ.compactModelHomeomorph hJ.isCompact
  refine ⟨hJP, fun hsub x γ => ?_⟩
  let i : C(J, P) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  let j : C(u '' J, u '' P) :=
    ⟨inclusion (image_mono hsub), continuous_inclusion (image_mono hsub)⟩
  have hmap (a : FundamentalGroup J x) :
      FundamentalGroup.map j (eJ x) (FundamentalGroup.map (eJ : C(J, u '' J)) x a) =
        FundamentalGroup.map (eP : C(P, u '' P)) (i x) (FundamentalGroup.map i x a) := by
    obtain ⟨a⟩ := a
    refine Quotient.inductionOn a ?_
    intro p
    rfl
  obtain ⟨β, hβ⟩ := hcarry.2 (image_mono hsub) (eJ x)
    (FundamentalGroup.map (eP : C(P, u '' P)) (i x) γ)
  obtain ⟨α, hα⟩ := (bijective_fundamentalGroupMap_homeomorph eJ x).2 β
  refine ⟨α, (bijective_fundamentalGroupMap_homeomorph eP (i x)).1 ?_⟩
  rw [← hmap, hα]
  exact hβ

theorem IsCombinatorialSolidTorus.carriesFirstHomologyOnto_of_image
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u : E3 → M} {P J : Set E3} (hP : IsCombinatorialSolidTorus P)
    (hu : IsPLHomeomorphInto 3 u P) (hJ : IsPolyhedron J) (hconn : IsPathConnected J)
    (hJP : J ⊆ P) (hcarry : CarriesFirstHomologyOnto (u '' J) (u '' P)) :
    CarriesFirstHomologyOnto J P := by
  have htop := hP.isTopologicalSolidTorus_image hu
  have htarget := htop.carriesFundamentalGroupOnto_of_carriesFirstHomologyOnto hcarry
      (hconn.image' (hu.continuousOn.mono hJP))
  have hmodel := hu.carriesFundamentalGroupOnto_of_image
    hP.isPolyhedron.isCompact hJ hJP htarget
  exact hmodel.carriesFirstHomologyOnto hconn.nonempty hP.1.isPathConnected

end DifferentialGeometry.Topology.PiecewiseLinear
