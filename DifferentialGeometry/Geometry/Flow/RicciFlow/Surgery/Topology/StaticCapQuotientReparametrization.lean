module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Homeomorph.Quotient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapQuotientIdentification
public import DifferentialGeometry.Geometry.Neck.StaticCap
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable (δ : ℝ) (ζ a : Sphere 2 ≃ₜ Sphere 2) (B : Topology.Manifold.ThreeBall ≃ₜ Topology.Manifold.ThreeBall)
  (hboundary : ∀ y, B (Topology.Manifold.sphereToThreeBall y) = Topology.Manifold.sphereToThreeBall (a y))

def staticCapQuotientReparametrization :
    StaticCapQuotient δ (a.trans ζ) ≃ₜ StaticCapQuotient δ ζ :=
  (quotientEqvGenHomeomorph (staticCapGluingRel δ (a.trans ζ))).symm.trans
    ((Homeomorph.Quot.congr (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B)
      (DifferentialGeometry.Geometry.Neck.staticCapGluingRel_reparametrize_iff δ ζ a B hboundary)).trans
      (quotientEqvGenHomeomorph (staticCapGluingRel δ ζ)))

@[simp] theorem staticCapQuotientReparametrization_retained (x : neckRetainedCollar δ) :
    staticCapQuotientReparametrization δ ζ a B hboundary (Quotient.mk _ (Sum.inl x)) =
      Quotient.mk _ (Sum.inl x) := rfl

@[simp] theorem staticCapQuotientReparametrization_cap (x : Topology.Manifold.ThreeBall) :
    staticCapQuotientReparametrization δ ζ a B hboundary (Quotient.mk _ (Sum.inr x)) =
      Quotient.mk _ (Sum.inr (B x)) := rfl

@[simp] theorem staticCapQuotientReparametrization_symm_retained (x : neckRetainedCollar δ) :
    (staticCapQuotientReparametrization δ ζ a B hboundary).symm (Quotient.mk _ (Sum.inl x)) =
      Quotient.mk _ (Sum.inl x) := rfl

@[simp] theorem staticCapQuotientReparametrization_symm_cap (x : Topology.Manifold.ThreeBall) :
    (staticCapQuotientReparametrization δ ζ a B hboundary).symm (Quotient.mk _ (Sum.inr x)) =
      Quotient.mk _ (Sum.inr (B.symm x)) := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology
