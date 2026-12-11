module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.Correspondence
public import DifferentialGeometry.Geometry.Exponential.Flat.PlaneIsometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere (Horizontal ofCoords)
open DifferentialGeometry.Geometry.Affine.Crystallographic (linearPart translationModule affine_eq_linear_add)

local instance Truncation.instMulActionSubtypePOOfNatNatMemSubgroupHUpper (Δ : Subgroup (PO 3 1)) : MulAction Δ (HUpper 3) :=
  LorentzModel.EquivariantMaps.subAction (Nat.le_add_left 1 2) Δ

theorem linearIsometryEquiv_eq_one_of_fixed (A : Horizontal 2 ≃ₗᵢ[ℝ] Horizontal 2)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : Horizontal 2 →ₗ[ℝ] Horizontal 2))
    {v : Horizontal 2} (hv : v ≠ 0) (hAv : A v = v) : A = 1 := by
  apply LinearIsometryEquiv.ext
  intro w
  simpa using DifferentialGeometry.Geometry.Exponential.Flat.linearIsometryEquiv_eq_refl_of_fixed_vector
    (V := Horizontal 2) (by simp) A hA hv hAv w

theorem exists_fixed_of_linear_ne_one (f : Horizontal 2 ≃ᵃⁱ[ℝ] Horizontal 2)
    (hdet : 0 < LinearMap.det
      (f.linearIsometryEquiv.toLinearEquiv : Horizontal 2 →ₗ[ℝ] Horizontal 2))
    (hne : f.linearIsometryEquiv ≠ 1) : ∃ x : Horizontal 2, f x = x := by
  by_contra h
  push Not at h
  apply hne
  apply LinearIsometryEquiv.ext
  intro v
  simpa using DifferentialGeometry.Geometry.Exponential.Flat.linearIsometryEquiv_apply_eq_of_fixedPoint_free
    (V := Horizontal 2) (by simp) f hdet h v

theorem peripheral_lattice_of_det_pos
    (Γ : Subgroup (PO 3 1)) [DiscreteTopology Γ] [IsCancelSMul Γ (HUpper 3)]
    [hfd : HasFundamentalDomain Γ (PO 3 1)] (hcov : covolume Γ (PO 3 1) ≠ ⊤)
    (hdet : ∀ (a δ : PO 3 1), δ ∈ Γ → ∀ f : Horizontal 2 ≃ᵃⁱ[ℝ] Horizontal 2,
      (∀ (x : Horizontal 2) (h : ℝ) (hh : 0 < h),
        (LorentzModel.poMulAction (Nat.le_add_left 1 2)).smul (a * δ * a⁻¹)
          (ofCoords x h hh) = ofCoords (f x) h hh) →
      0 < LinearMap.det
        (f.linearIsometryEquiv.toLinearEquiv : Horizontal 2 →ₗ[ℝ] Horizontal 2))
    (ξ : LorentzModel.Boundary.BoundaryH 3)
    (hξ : LorentzModel.Cusps.IsCuspCenter (Nat.le_add_left 1 2) Γ ξ) :
    ∃ a : PO 3 1,
      (LorentzModel.Boundary.poBoundaryMulAction (Nat.le_add_left 1 2)).smul a ξ =
        LorentzModel.Boundary.MobiusTransformations.ptInfty ∧
      ∃ (Λ : Submodule ℤ (Horizontal 2)) (hΛ : DiscreteTopology Λ),
        letI := hΛ
        IsZLattice ℝ Λ ∧
          (endStabilizer (Nat.le_add_left 1 2) Γ {ξ}).map (MulAut.conj a).toMonoidHom =
            TranslationLattices.latticeGroup Λ := by
  classical
  let _ : MulAction (PO 3 1) (HUpper 3) := LorentzModel.poMulAction (Nat.le_add_left 1 2)
  have hΓ : IsDiscrete (SetLike.coe Γ) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨ε, hε, hgeom⟩ :=
    LorentzModel.Boundary.exists_margulis_geometry_constant (Nat.le_add_left 1 2)
  have hr : 0 < ε / 2 := half_pos hε
  have hrε : ε / 2 < ε := half_lt_self hε
  have hcgeom (x : HUpper 3) :=
    LorentzModel.Orbifolds.closedSmallSubgroup_geometry (Nat.le_add_left 1 2) Γ hrε x (hgeom Γ hΓ x)
  have hthin := hξ.thinRegion_nonempty hΓ hr hcgeom
  obtain ⟨a, ha, hfix, hco⟩ :=
    @LorentzModel.Cusps.exists_cobounded_chart 2 (by norm_num) Γ hΓ hfd hcov _ _ hr hrε (hgeom Γ hΓ) ξ
      hthin
  let P' := (endStabilizer (Nat.le_add_left 1 2) Γ {ξ}).map (MulAut.conj a).toMonoidHom
  have hΓ' : IsDiscrete (SetLike.coe P') :=
    DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.Lattices.isDiscrete_map_conj a (hΓ.mono inf_le_left)
  have hlin : ∀ γ : P', linearPart (LorentzModel.Cusps.HorosphericalGroups.affineAction P' hfix γ) = 1 := by
    intro γ
    obtain ⟨δ, hδ, hγ⟩ := γ.property
    change a * δ * a⁻¹ = (γ : PO 3 1) at hγ
    have hδΓ : δ ∈ Γ := (Subgroup.mem_inf.mp hδ).1
    let f := LorentzModel.Cusps.HorosphericalGroups.affineAction P' hfix γ
    have hspec : ∀ (x : Horizontal 2) (h : ℝ) (hh : 0 < h),
        (a * δ * a⁻¹) • ofCoords x h hh = ofCoords (f x) h hh := by
      intro x h hh
      rw [hγ]
      exact LorentzModel.Cusps.HorosphericalGroups.affineAction_spec P' hfix γ x h hh
    by_contra hne
    obtain ⟨x, hx⟩ := exists_fixed_of_linear_ne_one f (hdet a δ hδΓ f hspec) hne
    let q : HUpper 3 := a⁻¹ • ofCoords x 1 one_pos
    have hq : (⟨δ, hδΓ⟩ : Γ) • q = q := by
      change δ • (a⁻¹ • ofCoords x 1 one_pos) = a⁻¹ • ofCoords x 1 one_pos
      calc δ • (a⁻¹ • ofCoords x 1 one_pos)
          = a⁻¹ • ((a * δ * a⁻¹) • ofCoords x 1 one_pos) := by
            simp only [mul_smul, inv_smul_smul]
        _ = a⁻¹ • ofCoords x 1 one_pos := by rw [hspec, hx]
    have hδ1 : δ = 1 := congrArg Subtype.val (IsCancelSMul.eq_one_of_smul hq)
    have hγ1 : γ = 1 := by
      apply Subtype.ext
      rw [← hγ, hδ1, mul_one, mul_inv_cancel]
      rfl
    apply hne
    rw [hγ1, map_one, map_one]
  have hker : (linearPart.comp (LorentzModel.Cusps.HorosphericalGroups.affineAction P' hfix)).ker = ⊤ := by
    rw [eq_top_iff]
    intro γ _
    exact hlin γ
  have hmap := LorentzModel.Cusps.HorosphericalGroups.translationKernel_map_eq_latticeGroup P' hfix
  rw [hker, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at hmap
  have : DiscreteTopology (translationModule (LorentzModel.Cusps.HorosphericalGroups.affineAction P' hfix)) :=
    LorentzModel.Cusps.HorosphericalGroups.translationModule_discrete P' hfix hΓ'
  exact ⟨a, ha, _, inferInstance,
    LorentzModel.Cusps.HorosphericalGroups.translationModule_full P' hfix hco
      (LorentzModel.Cusps.HorosphericalGroups.virtuallyNilpotent_of_cobounded P' hfix hΓ' hco), hmap⟩

end DifferentialGeometry.Geometry.Hyperbolic
