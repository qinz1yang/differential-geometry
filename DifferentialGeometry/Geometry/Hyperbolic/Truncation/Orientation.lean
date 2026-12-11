module

public import DifferentialGeometry.Geometry.Affine.Crystallographic.CocompactActions
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Hyperbolic.HorosphericalCoordinates
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.EquivariantMaps.Existence
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SeamOrientationAtlas
public import DifferentialGeometry.Topology.Manifold.QuotientOrientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere (Horizontal ofCoords)
open DifferentialGeometry.Geometry.Affine.Crystallographic (affine_eq_linear_add)
open DifferentialGeometry.Topology.Manifold (smoothOrientationOfManifoldOrientation
  pullbackSmoothOrientation smoothOrientation_eq_of_eq_at euclideanSmoothOrientation
  tangentOrientationEquiv tangentOrientationEquiv_trans tangentOrientationEquiv_symm
  tangentOrientationEquiv_self differentialEquivOfBijective)

universe u

local instance Orientation.instMulActionSubtypePOOfNatNatMemSubgroupHUpper (Δ : Subgroup (PO 3 1)) : MulAction Δ (HUpper 3) :=
  LorentzModel.EquivariantMaps.subAction (Nat.le_add_left 1 2) Δ

local notation "Q[" G "]" => MulAction.orbitRel.Quotient G (HUpper 3)
local notation "π[" G "]" => Quotient.mk (MulAction.orbitRel G (HUpper 3))

private def poSmulDiffeomorph (c : PO 3 1) : HUpper 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ HUpper 3 where
  toFun := (LorentzModel.poMulAction (Nat.le_add_left 1 2)).smul c
  invFun := (LorentzModel.poMulAction (Nat.le_add_left 1 2)).smul c⁻¹
  left_inv y := by
    let _ : MulAction (PO 3 1) (HUpper 3) := LorentzModel.poMulAction (Nat.le_add_left 1 2)
    exact inv_smul_smul c y
  right_inv y := by
    let _ : MulAction (PO 3 1) (HUpper 3) := LorentzModel.poMulAction (Nat.le_add_left 1 2)
    exact smul_inv_smul c y
  contMDiff_toFun := LorentzModel.contMDiff_po_smul 2 ∞ c
  contMDiff_invFun := LorentzModel.contMDiff_po_smul 2 ∞ c⁻¹

theorem det_pos_of_orientation (H : FiniteVolumeHyperbolicModel.{u})
    (Γ : Subgroup (PO 3 1)) (e : Q[Γ] ≃ₜ H.Carrier)
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ π[Γ]))
    (a δ : PO 3 1) (hδ : δ ∈ Γ) (f : Horizontal 2 ≃ᵃⁱ[ℝ] Horizontal 2)
    (hf : ∀ (x : Horizontal 2) (h : ℝ) (hh : 0 < h),
      (LorentzModel.poMulAction (Nat.le_add_left 1 2)).smul (a * δ * a⁻¹)
        (ofCoords x h hh) = ofCoords (f x) h hh) :
    0 < LinearMap.det
      (f.linearIsometryEquiv.toLinearEquiv : Horizontal 2 →ₗ[ℝ] Horizontal 2) := by
  classical
  let _ : MulAction (PO 3 1) (HUpper 3) := LorentzModel.poMulAction (Nat.le_add_left 1 2)
  let Ψ : (Horizontal 2 × ℝ) ≃ₘ⟮𝓘(ℝ, Horizontal 2 × ℝ), 𝓡 3⟯ HUpper 3 :=
    (Hyperboloid.horosphericalLogDiffeomorph 2).symm.trans (Hyperboloid.hUpperDiffeomorph 3).symm
  have hΨ : ∀ (x : Horizontal 2) (s : ℝ), Ψ (x, s) = ofCoords x (Real.exp s) (Real.exp_pos s) :=
    fun x s => (Hyperboloid.hUpperDiffeomorph 3).symm_apply_apply _
  let q : Horizontal 2 × ℝ → H.Carrier := (e ∘ π[Γ]) ∘ (poSmulDiffeomorph a⁻¹) ∘ Ψ
  have hq : IsLocalDiffeomorph 𝓘(ℝ, Horizontal 2 × ℝ) (𝓡 3) ∞ q :=
    isLocalDiffeomorph_comp he (isLocalDiffeomorph_comp
      (poSmulDiffeomorph a⁻¹).isLocalDiffeomorph Ψ.isLocalDiffeomorph)
  have hqT : ∀ (x : Horizontal 2) (s : ℝ), q (f x, s) = q (x, s) := by
    intro x s
    change e (π[Γ] (a⁻¹ • Ψ (f x, s))) = e (π[Γ] (a⁻¹ • Ψ (x, s)))
    rw [hΨ, hΨ, ← hf x (Real.exp s) (Real.exp_pos s)]
    congr 1
    apply Quotient.sound
    refine ⟨⟨δ, hδ⟩, ?_⟩
    change δ • (a⁻¹ • ofCoords x (Real.exp s) (Real.exp_pos s)) =
      a⁻¹ • ((a * δ * a⁻¹) • ofCoords x (Real.exp s) (Real.exp_pos s))
    simp only [mul_smul, inv_smul_smul]
  have hbij : ∀ v, Function.Bijective (mfderiv 𝓘(ℝ, Horizontal 2 × ℝ) (𝓡 3) q v) := by
    intro v
    obtain ⟨L, hL⟩ := hq.isInvertible_mfderiv (by simp) v
    rw [← hL, ContinuousLinearEquiv.coe_coe]
    exact L.bijective
  let Lin : (Horizontal 2 × ℝ) →L[ℝ] (Horizontal 2 × ℝ) :=
    (f.linearIsometryEquiv : Horizontal 2 →L[ℝ] Horizontal 2).prodMap
      (ContinuousLinearMap.id ℝ ℝ)
  let T : Horizontal 2 × ℝ → Horizontal 2 × ℝ := fun v => (f v.1, v.2)
  have hTeq : T = fun v => Lin v + (f 0, 0) := by
    funext v
    change (f v.1, v.2) = (f.linearIsometryEquiv v.1 + f 0, v.2 + 0)
    rw [affine_eq_linear_add f v.1, add_zero]
  have hT : ∀ v, HasMFDerivAt 𝓘(ℝ, Horizontal 2 × ℝ) 𝓘(ℝ, Horizontal 2 × ℝ) T v Lin := by
    intro v
    rw [hTeq]
    exact (Lin.hasFDerivAt.add_const _).hasMFDerivAt
  have hTdiff : MDifferentiable 𝓘(ℝ, Horizontal 2 × ℝ) 𝓘(ℝ, Horizontal 2 × ℝ) T :=
    fun v => (hT v).hasFDerivAt.differentiableAt.mdifferentiableAt
  have hTq : ∀ v, q (T v) = q v := fun v => hqT v.1 v.2
  let so := smoothOrientationOfManifoldOrientation (𝓡 3)
    (DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.reindexManifoldOrientation (𝓡 3)
      (finCongr H.orientation.dimension_eq.symm) H.orientation)
  have hdet := DifferentialGeometry.Topology.Manifold.det_pos_of_orientation_of_quotient_eq (I := 𝓡 3)
    hq.contMDiff hbij so hTdiff hTq 0
  have hF : HasFDerivAt T Lin 0 := hasMFDerivAt_iff_hasFDerivAt.mp (hT 0)
  have hfderiv : fderiv ℝ T 0 = Lin :=
    (hF.unique hF.differentiableAt.hasFDerivAt).symm
  rw [hfderiv] at hdet
  have hLin : (Lin : (Horizontal 2 × ℝ) →ₗ[ℝ] (Horizontal 2 × ℝ)) =
      LinearMap.prodMap (f.linearIsometryEquiv.toLinearEquiv : Horizontal 2 →ₗ[ℝ] Horizontal 2)
        LinearMap.id := LinearMap.ext fun _ => rfl
  rw [hLin, LinearMap.det_prodMap, LinearMap.det_id, mul_one] at hdet
  exact hdet

end DifferentialGeometry.Geometry.Hyperbolic
