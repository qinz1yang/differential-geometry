/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Orzech
public import DifferentialGeometry.Topology.Homology.HurewiczOne
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomologyTopology
public import DifferentialGeometry.Topology.Homology.Hurewicz

@[expose] public section

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "D2" => Metric.closedBall (0 : E2) 1
local notation "S1" => Metric.sphere (0 : E2) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private noncomputable def circleSphereHomeomorph : Circle ≃ₜ S1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere (0 : ℂ) 1 ↔
      Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      Complex.orthonormalBasisOneI.repr.norm_map]

noncomputable def solidTorusCircleHomotopyEquiv
    {Y : Type u} [TopologicalSpace Y] {T : Set Y} (hT : IsTopologicalSolidTorus T) :
    T ≃ₕ S1 :=
  (Classical.choice hT).toHomotopyEquiv.trans
    ((Homeomorph.prodComm D2 S1).toHomotopyEquiv.trans
      (DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex S1 (convex_closedBall _ _)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩))

noncomputable def IsTopologicalSolidTorus.integralSingularHomologyOneEquivInt
    {Y : Type u} [TopologicalSpace Y] {T : Set Y} (hT : IsTopologicalSolidTorus T) :
    integralSingularHomology 1 T ≃ₗ[ℤ] ℤ :=
  let e : T ≃ₕ liftedHomotopySphere.{u} 0 :=
    (solidTorusCircleHomotopyEquiv hT).trans Homeomorph.ulift.symm.toHomotopyEquiv
  (integralSingularHomologyHomotopyEquiv 1 e).trans (integralLiftedSphereTopEquiv 0)

private noncomputable def IsTopologicalSolidTorus.fundamentalGroupEquivInt
    {Y : Type u} [TopologicalSpace Y] {T : Set Y} (hT : IsTopologicalSolidTorus T) (x : T) :
    FundamentalGroup T x ≃* Multiplicative ℤ :=
  let e : T ≃ₕ Circle :=
    (solidTorusCircleHomotopyEquiv hT).trans circleSphereHomeomorph.symm.toHomotopyEquiv
  (fundamentalGroupMulEquivOfHomotopyEquiv e x (e x) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e x) (1 : Circle)).trans
      fundamentalGroupCircleEquivInt)

theorem IsTopologicalSolidTorus.hurewiczOne_bijective
    {Y : Type u} [TopologicalSpace Y] {T : Set Y} (hT : IsTopologicalSolidTorus T) (x : T) :
    Function.Bijective (hurewiczOne x) := by
  let φ := Classical.choice hT
  let _ : PathConnectedSpace D2 := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : E2) 1).isPathConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  let _ : PathConnectedSpace S1 := circleSphereHomeomorph.surjective.pathConnectedSpace
    circleSphereHomeomorph.continuous
  let _ : PathConnectedSpace T := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  let e : T ≃ₕ loopCircle :=
    (solidTorusCircleHomotopyEquiv hT).trans
      ((circleSphereHomeomorph.symm.toHomotopyEquiv).trans
        (AddCircle.homeomorphCircle one_ne_zero).symm.toHomotopyEquiv)
  exact hurewiczOne_bijective_of_homotopyEquiv_circle ⟨e⟩ x

theorem IsTopologicalSolidTorus.hurewiczOne_injective {S : Set E3}
    (hS : IsTopologicalSolidTorus S) (x : S) : Function.Injective (hurewiczOne x) :=
  (hS.hurewiczOne_bijective x).1

theorem CarriesFirstHomologyOnto.carriesFundamentalGroupOnto_of_hurewiczOne_injective
    {Y : Type u} [TopologicalSpace Y] {G T : Set Y} (hH : CarriesFirstHomologyOnto G T)
    (hG : IsPathConnected G) (hT : ∀ x : T, Function.Injective (hurewiczOne x)) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto G T := by
  refine ⟨hH.1, fun hGT x γ => ?_⟩
  let i : C(G, T) := ⟨inclusion hGT, continuous_inclusion hGT⟩
  let _ : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.mp hG
  obtain ⟨a, ha⟩ := hH.2 hGT (hurewiczOne (i x) γ).toAdd
  obtain ⟨β, hβ⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  refine ⟨β, hT (i x) ?_⟩
  apply Multiplicative.toAdd.injective
  rw [hurewiczOne_map, hβ]
  exact ha

theorem IsTopologicalSolidTorus.carriesFundamentalGroupOnto_of_carriesFirstHomologyOnto
    {Y : Type u} [TopologicalSpace Y] {G T : Set Y} (hT : IsTopologicalSolidTorus T)
    (hH : CarriesFirstHomologyOnto G T) (hG : IsPathConnected G) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto G T :=
  hH.carriesFundamentalGroupOnto_of_hurewiczOne_injective hG
    fun x => (hT.hurewiczOne_bijective x).1

end DifferentialGeometry.Topology.PiecewiseLinear
