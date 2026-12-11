module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere.Quotient
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere.SmoothProjection
public import DifferentialGeometry.Topology.Manifold.Quotient
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary (BoundaryH poBoundaryMulAction)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Busemann (poConfFactor)
open DifferentialGeometry.AsymptoticRays (rayTo rayTo_zero)

section

variable {n : ℕ} (hn : 1 ≤ n) (P : Subgroup (PO n 1)) (ξ : BoundaryH n)

local notation "Q" => @MulAction.orbitRel.Quotient P (HUpper n) _ (EquivariantMaps.subAction hn P)

theorem quotientRay_zero
    (hfix : ∀ γ : P, (poBoundaryMulAction hn).smul (γ : PO n 1) ξ = ξ) (q : Q) :
    quotientRay hn P ξ hfix 0 q = q := by
  induction q using Quotient.inductionOn with
  | _ p => simp only [quotientRay_mk, rayTo_zero]

theorem quotientRay_add
    (hfix : ∀ γ : P, (poBoundaryMulAction hn).smul (γ : PO n 1) ξ = ξ)
    (s t : ℝ) (q : Q) :
    quotientRay hn P ξ hfix t (quotientRay hn P ξ hfix s q) =
      quotientRay hn P ξ hfix (s + t) q := by
  induction q using Quotient.inductionOn with
  | _ p => simp only [quotientRay_mk, rayTo_add]

theorem quotientBusemann_quotientRay
    (hhor : ∀ γ : P, (poBoundaryMulAction hn).smul (γ : PO n 1) ξ = ξ ∧
      poConfFactor hn (γ : PO n 1) ξ = 1) (t : ℝ) (q : Q) :
    quotientBusemann hn P ξ hhor (quotientRay hn P ξ (fun γ => (hhor γ).1) t q) =
      quotientBusemann hn P ξ hhor q - t := by
  induction q using Quotient.inductionOn with
  | _ p => exact busemann_rayTo p ξ t

end

variable {m : ℕ} (P : Subgroup (PO (m + 1) 1))

local instance : MulAction P (HUpper (m + 1)) := EquivariantMaps.subAction (by omega) P

local instance : ContinuousConstSMul P (HUpper (m + 1)) :=
  ⟨fun γ => (LorentzModel.contMDiff_po_smul m ω (γ : PO (m + 1) 1)).continuous⟩

local instance (r : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) r P (HUpper (m + 1)) :=
  ⟨fun γ => LorentzModel.contMDiff_po_smul m r (γ : PO (m + 1) 1)⟩

variable [ProperlyDiscontinuousSMul P (HUpper (m + 1))]
  [IsCancelSMul P (HUpper (m + 1))]
  (ξ : BoundaryH (m + 1))

local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
local notation "Q" => MulAction.orbitRel.Quotient P (HUpper (m + 1))
local notation "π" => Quotient.mk (MulAction.orbitRel P (HUpper (m + 1)))

private theorem isLocalDiffeomorph_prod_real_of_analytic
    (hπ : IsLocalDiffeomorph I I ω (Quotient.mk (MulAction.orbitRel P (HUpper (m + 1))))) :
    IsLocalDiffeomorph ((I).prod 𝓘(ℝ, ℝ)) ((I).prod 𝓘(ℝ, ℝ)) ω
      (fun p : HUpper (m + 1) × ℝ =>
        (Quotient.mk (MulAction.orbitRel P (HUpper (m + 1))) p.1, p.2)) := by
  intro p
  obtain ⟨d, hp, hd⟩ := hπ p.1
  let D : PartialDiffeomorph ((I).prod 𝓘(ℝ, ℝ)) ((I).prod 𝓘(ℝ, ℝ))
      (HUpper (m + 1) × ℝ) (Q × ℝ) ω := {
    toPartialEquiv := d.toPartialEquiv.prod (PartialEquiv.refl ℝ)
    open_source := d.open_source.prod isOpen_univ
    open_target := d.open_target.prod isOpen_univ
    contMDiffOn_toFun :=
      (d.contMDiffOn_toFun.comp contMDiff_fst.contMDiffOn Set.mapsTo_fst_prod).prodMk
        contMDiff_snd.contMDiffOn
    contMDiffOn_invFun :=
      (d.contMDiffOn_invFun.comp contMDiff_fst.contMDiffOn Set.mapsTo_fst_prod).prodMk
        contMDiff_snd.contMDiffOn }
  refine ⟨D, ⟨hp, Set.mem_univ _⟩, ?_⟩
  intro z hz
  exact Prod.ext (hd hz.1) rfl

theorem contMDiff_quotientBusemann
    (hhor : ∀ γ : P, (poBoundaryMulAction (by omega)).smul (γ : PO (m + 1) 1) ξ = ξ ∧
      poConfFactor (by omega) (γ : PO (m + 1) 1) ξ = 1) (r : ℕ∞ω) :
    ContMDiff I 𝓘(ℝ, ℝ) r (quotientBusemann (by omega) P ξ hhor) := by
  have hπ : IsLocalDiffeomorph I I r (Quotient.mk (MulAction.orbitRel P (HUpper (m + 1)))) :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (G := P)
      (M := HUpper (m + 1)) (n := r) I
  refine hπ.contMDiff_of_comp_of_surjective Quotient.mk_surjective ?_
  simpa only [Function.comp_def, quotientBusemann_mk] using Horosphere.contMDiff_busemann ξ r

theorem contMDiff_quotientRay
    (hfix : ∀ γ : P, (poBoundaryMulAction (by omega)).smul (γ : PO (m + 1) 1) ξ = ξ)
    (r : ℕ∞ω) :
    ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I r
      (fun z : Q × ℝ => quotientRay (by omega) P ξ hfix z.2 z.1) := by
  have hπ : IsLocalDiffeomorph I I ω (Quotient.mk (MulAction.orbitRel P (HUpper (m + 1)))) :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (G := P)
      (M := HUpper (m + 1)) (n := ω) I
  have hπp := isLocalDiffeomorph_prod_real_of_analytic P hπ
  refine (hπp.contMDiff_of_comp_of_surjective ?_ ?_).of_le le_top
  · rintro ⟨q, t⟩
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
    exact ⟨(p, t), rfl⟩
  · have hray : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ω
        (fun z : HUpper (m + 1) × ℝ => Quotient.mk (MulAction.orbitRel P (HUpper (m + 1)))
          (rayTo z.1 ξ z.2)) :=
      hπ.contMDiff.comp (contMDiff_rayTo ξ ω)
    simpa only [Function.comp_def, Prod.map_apply, quotientRay_mk] using hray

def quotientRayDiffeomorph
    (hfix : ∀ γ : P, (poBoundaryMulAction (by omega)).smul (γ : PO (m + 1) 1) ξ = ξ)
    (t : ℝ) (r : ℕ∞ω := ∞) : Q ≃ₘ^r⟮I, I⟯ Q where
  toFun := quotientRay (by omega) P ξ hfix t
  invFun := quotientRay (by omega) P ξ hfix (-t)
  left_inv q := by rw [quotientRay_add, add_neg_cancel, quotientRay_zero]
  right_inv q := by rw [quotientRay_add, neg_add_cancel, quotientRay_zero]
  contMDiff_toFun := (contMDiff_quotientRay P ξ hfix r).comp
    (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := (contMDiff_quotientRay P ξ hfix r).comp
    (contMDiff_id.prodMk contMDiff_const)

@[simp] theorem quotientRayDiffeomorph_apply_mk
    (hfix : ∀ γ : P, (poBoundaryMulAction (by omega)).smul (γ : PO (m + 1) 1) ξ = ξ)
    (t : ℝ) (r : ℕ∞ω) (p : HUpper (m + 1)) :
    quotientRayDiffeomorph P ξ hfix t r (π p) = π (rayTo p ξ t) := rfl

@[simp] theorem quotientRayDiffeomorph_symm_apply_mk
    (hfix : ∀ γ : P, (poBoundaryMulAction (by omega)).smul (γ : PO (m + 1) 1) ξ = ξ)
    (t : ℝ) (r : ℕ∞ω) (p : HUpper (m + 1)) :
    (quotientRayDiffeomorph P ξ hfix t r).symm (π p) = π (rayTo p ξ (-t)) := rfl

theorem contMDiff_quotient_retract
    (hhor : ∀ γ : P, (poBoundaryMulAction (by omega)).smul (γ : PO (m + 1) 1) ξ = ξ ∧
      poConfFactor (by omega) (γ : PO (m + 1) 1) ξ = 1) (c : ℝ) (r : ℕ∞ω) :
    ContMDiff I I r (fun q : Q => quotientRay (by omega) P ξ (fun γ => (hhor γ).1)
      (quotientBusemann (by omega) P ξ hhor q - c) q) := by
  have hπ : IsLocalDiffeomorph I I r (Quotient.mk (MulAction.orbitRel P (HUpper (m + 1)))) :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (G := P)
      (M := HUpper (m + 1)) (n := r) I
  refine hπ.contMDiff_of_comp_of_surjective Quotient.mk_surjective ?_
  simpa only [Function.comp_def, quotientBusemann_mk, quotientRay_mk, retract] using
    hπ.contMDiff.comp (contMDiff_retract ξ c r)

theorem mfderiv_quotientBusemann_ne_zero
    (hhor : ∀ γ : P, (poBoundaryMulAction (by omega)).smul (γ : PO (m + 1) 1) ξ = ξ ∧
      poConfFactor (by omega) (γ : PO (m + 1) 1) ξ = 1) (q : Q) :
    mfderiv I 𝓘(ℝ, ℝ) (quotientBusemann (by omega) P ξ hhor) q ≠ 0 := by
  induction q using Quotient.inductionOn with
  | _ p =>
    have hπ := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (G := P) (M := HUpper (m + 1)) (n := ∞) I
    have hd := mfderiv_comp («I» := I) (I' := I) (I'' := 𝓘(ℝ, ℝ)) p
      ((contMDiff_quotientBusemann P ξ hhor ∞).mdifferentiable (by simp) (π p))
      (hπ.contMDiff.mdifferentiable (by simp) p)
    intro hz
    apply Horosphere.mfderiv_busemann_ne_zero ξ p
    change mfderiv I 𝓘(ℝ, ℝ) (quotientBusemann (by omega) P ξ hhor ∘ π) p = 0
    rw [hd, hz, ContinuousLinearMap.zero_comp]

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere
