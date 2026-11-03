module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.HyperbolicTruncation

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff
open MeasureTheory

namespace DifferentialGeometry.Geometry.Hyperbolic

open ProjectiveOrthogonalGroup (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open CuspCrossSections (endStabilizer)
open Horospherical (Horizontal)

universe u

local instance TruncationExistence.instMulActionSubtypePOOfNatNatMemSubgroupHUpper (Δ : Subgroup (PO 3 1)) : MulAction Δ (HUpper 3) :=
  EquivariantMap.subAction (Nat.le_add_left 1 2) Δ

local notation "Q[" G "]" => MulAction.orbitRel.Quotient G (HUpper 3)
local notation "π[" G "]" => Quotient.mk (MulAction.orbitRel G (HUpper 3))

theorem exists_truncation_of_thick_thin (H : FiniteVolumeHyperbolicModel.{u})
    {Γ : Subgroup (PO 3 1)} [DiscreteTopology Γ] [IsCancelSMul Γ (HUpper 3)] {r : ℝ}
    (D : CuspTruncation.FiniteCuspTruncation (Nat.le_add_left 1 2) Γ r)
    (e : Q[Γ] ≃ₜ H.Carrier)
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ π[Γ]))
    (hmetric : ∀ (p : HUpper 3) (v w : TangentSpace (𝓡 3) p),
      H.metric.inner ((e ∘ π[Γ]) p)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ π[Γ]) p v)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ π[Γ]) p w) =
      4 * Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) p)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p v)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p w))
    (hper : ∀ ξ : D.centers, ∃ a : PO 3 1,
      (HyperbolicBoundary.poBoundaryMulAction (Nat.le_add_left 1 2)).smul a ξ.val =
        MobiusBoundary.ptInfty ∧
      ∃ (Λ : Submodule ℤ (Horizontal 2)) (hΛ : DiscreteTopology Λ),
        letI := hΛ
        IsZLattice ℝ Λ ∧
          (endStabilizer (Nat.le_add_left 1 2) Γ {ξ.val}).map (MulAut.conj a).toMonoidHom =
            TranslationLattices.latticeGroup Λ) :
    Nonempty (HyperbolicTruncation H) := by
  choose a ha Λ hΛd hΛ hP using hper
  obtain ⟨_, _, _, _, Tr, _⟩ :=
    D.exists_hyperbolicTruncation_of_translation_lattices H e he hmetric a ha Λ hP
      (fun _ => 1) (fun _ => one_pos)
  exact ⟨Tr⟩

theorem truncation_of_hypotheses (H : FiniteVolumeHyperbolicModel.{u})
    (Γ : Subgroup (PO 3 1)) [DiscreteTopology Γ] [IsCancelSMul Γ (HUpper 3)]
    [HasFundamentalDomain Γ (PO 3 1)] (hcov : covolume Γ (PO 3 1) ≠ ⊤)
    (e : Q[Γ] ≃ₜ H.Carrier)
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ π[Γ]))
    (hmetric : ∀ (p : HUpper 3) (v w : TangentSpace (𝓡 3) p),
      H.metric.inner ((e ∘ π[Γ]) p)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ π[Γ]) p v)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ π[Γ]) p w) =
      4 * Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) p)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p v)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p w))
    (hper : ∀ ξ : HyperbolicBoundary.BoundaryH 3,
      CuspCorrespondence.IsCuspCenter (Nat.le_add_left 1 2) Γ ξ → ∃ a : PO 3 1,
        (HyperbolicBoundary.poBoundaryMulAction (Nat.le_add_left 1 2)).smul a ξ =
          MobiusBoundary.ptInfty ∧
        ∃ (Λ : Submodule ℤ (Horizontal 2)) (hΛ : DiscreteTopology Λ),
          letI := hΛ
          IsZLattice ℝ Λ ∧
            (endStabilizer (Nat.le_add_left 1 2) Γ {ξ}).map (MulAut.conj a).toMonoidHom =
              TranslationLattices.latticeGroup Λ) :
    Nonempty (HyperbolicTruncation H) := by
  have hΓ : IsDiscrete (SetLike.coe Γ) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨ε, hε, hgeom⟩ :=
    BoundaryStabilizer.exists_margulis_geometry_constant (Nat.le_add_left 1 2)
  have hr : 0 < ε / 2 := half_pos hε
  have hrε : ε / 2 < ε := half_lt_self hε
  obtain ⟨D⟩ := CuspTruncation.exists_finite_cusp_truncation (Nat.le_add_left 1 2)
    (by norm_num) Γ hΓ hcov hr hrε (hgeom Γ hΓ)
  exact exists_truncation_of_thick_thin H D e he hmetric fun ξ =>
    hper ξ.val (CuspCorrespondence.isCuspCenter_of_thinRegion (Nat.le_add_left 1 2)
      (by norm_num) Γ hΓ hcov hr hrε (hgeom Γ hΓ) (D.region_nonempty ξ))

end DifferentialGeometry.Geometry.Hyperbolic
