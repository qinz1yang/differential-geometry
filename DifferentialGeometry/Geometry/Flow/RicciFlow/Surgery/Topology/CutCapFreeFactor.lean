module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapReconstruction
public import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumSmooth
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FreeFactor
public import DifferentialGeometry.Topology.FundamentalGroup.SigmaFundamentalGroup
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.SphericalCutCapTransition
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.Surgery

theorem CutCapSumData.capComponent_freeFactor
    {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}
    (R : CutCapSumData E) (K : ConnectedComponents E.capped.Carrier)
    (x : (E.capped.component K).Carrier) :
    ∃ p : M.Carrier,
      DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor (FundamentalGroup (E.capped.component K).Carrier x)
        (FundamentalGroup M.Carrier p) := by
  let L := fun w => (R.factors w).map E.capped.component ++
    List.replicate (R.sphereProducts w) (sphereTwoTimesCircleLift.ulift.{0, u})
  let V := fun w => (finiteConnectedSum (L w)).Carrier
  let w := R.assign K
  have hmem : E.capped.component K ∈ L w :=
    List.mem_append_left _ (List.mem_map.mpr
      ⟨K, (R.mem_factors w K).mpr rfl, rfl⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  let y : V w := chosenPoint (finiteConnectedSum (L w))
  have hf : DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor
      (FundamentalGroup (E.capped.component K).Carrier x)
      (FundamentalGroup (V w) y) := by
    have h := finiteConnectedSum_factor (L w) i
    rw [hi] at h
    exact h x y
  let a := DifferentialGeometry.Topology.fundamentalGroupSigmaEquiv V w y
  let D : (Σ v, V v) ≃ₜ M.Carrier := R.reconstruct.toHomeomorph.symm
  let b := fundamentalGroupMulEquivOfHomotopyEquiv D.toHomotopyEquiv
    (⟨w, y⟩ : Σ v, V v) (D ⟨w, y⟩) rfl
  exact ⟨D ⟨w, y⟩, hf.congr (MulEquiv.refl _) (a.trans b)⟩

theorem capComponent_freeFactor
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
    (K : ConnectedComponents E.capped.Carrier) (x : (E.capped.component K).Carrier) :
    ∃ p : M.Carrier,
      DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor (FundamentalGroup (E.capped.component K).Carrier x)
        (FundamentalGroup M.Carrier p) := by
  obtain ⟨R⟩ := cutCapSumData E
  exact R.capComponent_freeFactor K x

def componentFundamentalGroupEquiv (M : ClosedOrientedManifold.{u} 3)
    (K : ConnectedComponents M.Carrier) (x : (M.component K).Carrier) :
    FundamentalGroup (M.component K).Carrier x ≃* FundamentalGroup M.Carrier x.val :=
  (DifferentialGeometry.Topology.fundamentalGroupSigmaEquiv (fun K => (M.component K).Carrier) K x).trans
    (fundamentalGroupMulEquivOfHomotopyEquiv M.componentUnionHomeomorph.toHomotopyEquiv
      (⟨K, x⟩ : Σ K, (M.component K).Carrier) x.val rfl)

theorem finiteCutCapTrace_freeFactor (T : FiniteCutCapTrace.{u})
    (j : Fin (T.eventCount + 1)) (q : (T.stage j).Carrier) :
    ∃ p : (T.stage 0).Carrier,
      DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor (FundamentalGroup (T.stage j).Carrier q)
        (FundamentalGroup (T.stage 0).Carrier p) := by
  induction j using Fin.induction with
  | zero => exact ⟨q, DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor.refl _⟩
  | succ i ih =>
      obtain ⟨p, hp⟩ := retained_freeFactor (T.transition i) q
      obtain ⟨p₀, h₀⟩ := ih p
      exact ⟨p₀, hp.trans h₀⟩

end DifferentialGeometry.RicciFlow.Surgery
