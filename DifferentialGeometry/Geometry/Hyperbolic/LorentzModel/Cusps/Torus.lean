module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.SmoothCylinder
public import DifferentialGeometry.Topology.Manifold.LatticeQuotientTorus
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.HorosphereCoordinates

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary (poBoundaryMulAction)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.MobiusTransformations (ptInfty)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer)
open DifferentialGeometry.Busemann (horosphere)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Busemann (poConfFactor)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere (Horizontal ofCoords horizontal)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere (quotientHorosphereCoordinates)
open DifferentialGeometry.TranslationLattices (latticeGroup translation)

local instance instMulActionTorus {m : ℕ} : MulAction (PO (m + 1) 1) (HUpper (m + 1)) :=
  LorentzModel.poMulAction (Nat.le_add_left 1 m)

local instance Torus.instMulActionSubtypePOHAddNatOfNatMemSubgroupHUpper {m : ℕ} (Δ : Subgroup (PO (m + 1) 1)) : MulAction Δ (HUpper (m + 1)) :=
  EquivariantMaps.subAction (Nat.le_add_left 1 m) Δ

variable {Γ : Subgroup (PO 3 1)} [DiscreteTopology Γ] {r : ℝ}
  (D : FiniteCuspTruncation (Nat.le_add_left 1 2) Γ r) (ξ : D.centers)

local notation "P" => endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val)
local notation "hΓ" => (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Γ))
local notation "π" => Quotient.mk (MulAction.orbitRel P (HUpper 3))
local notation "S" => (π '' horosphere ξ.val (D.level ξ))

theorem exists_horosphere_torus_diffeomorph_of_translation_lattice
    (a : PO 3 1)
    (ha : (poBoundaryMulAction (Nat.le_add_left 1 2)).smul a ξ.val = ptInfty)
    (Λ : Submodule ℤ (Horizontal 2)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hP : (P).map (MulAut.conj a).toMonoidHom = latticeGroup Λ) :
    let _ := Cusps.isCancelSMul_of_conjugate_lattice P a Λ hP
    let _ := D.horosphereQuotientChartedSpace hΓ ξ
    ∃ b : Module.Basis (Fin 2) ℤ Λ,
      ∃ F : Diffeomorph ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Fin 2 → ℝ)
          (Circle × Circle) S ∞,
        (∀ t : Fin 2 → ℝ,
          (F (Circle.exp (2 * Real.pi * t 0), Circle.exp (2 * Real.pi * t 1))).val =
            π ((LorentzModel.poMulAction (Nat.le_add_left 1 2)).smul a⁻¹
              (ofCoords ((b.ofZLatticeBasis ℝ Λ).equivFunL.symm t)
                (Real.exp (Real.log (poConfFactor (Nat.le_add_left 1 2) a ξ.val) - D.level ξ))
                (Real.exp_pos _)))) ∧
        (∀ x, F.symm (quotientHorosphereCoordinates P ξ.val (D.level ξ) a ha x) =
          (Circle.exp (2 * Real.pi * (b.ofZLatticeBasis ℝ Λ).equivFunL x 0),
            Circle.exp (2 * Real.pi * (b.ofZLatticeBasis ℝ Λ).equivFunL x 1))) := by
  let _ := Cusps.isCancelSMul_of_conjugate_lattice P a Λ hP
  let _ := Orbifolds.properlyDiscontinuous_subAction
    (Nat.le_add_left 1 2) P ((hΓ).mono inf_le_left)
  let _ := D.horosphereQuotientChartedSpace hΓ ξ
  let q := quotientHorosphereCoordinates P ξ.val (D.level ξ) a ha
  have hq : IsLocalDiffeomorph 𝓘(ℝ, Horizontal 2) 𝓘(ℝ, Fin 2 → ℝ) ∞ q :=
    Horosphere.isLocalDiffeomorph_quotientHorosphereCoordinates
      P ξ.val (CrossSections.horospherical_endStabilizer
        (Nat.le_add_left 1 2) Γ hΓ (D.region_nonempty ξ)) (D.level ξ) a ha
  have hs : Function.Surjective q :=
    Horosphere.quotientHorosphereCoordinates_surjective P ξ.val (D.level ξ) a ha
  have hf (x y : Horizontal 2) : q x = q y ↔ x - y ∈ Λ :=
    Horosphere.quotientHorosphereCoordinates_eq_iff_sub_mem
      P ξ.val (D.level ξ) a ha Λ hP x y
  obtain ⟨b, F, hF, hFi⟩ := exists_torus_diffeomorph_of_lattice_fibers Λ q hq hs hf
  refine ⟨b, F, ?_, hFi⟩
  intro t
  rw [hF t]
  exact Horosphere.quotientHorosphereCoordinates_apply P ξ.val (D.level ξ) a ha _

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation
