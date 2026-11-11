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
open Set MeasureTheory

namespace DifferentialGeometry.Geometry.Hyperbolic

open ProjectiveOrthogonalGroup (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open CuspCrossSections (endStabilizer)
open Horospherical (Horizontal)
open DifferentialGeometry.Topology.ThreeManifold

universe u

local instance DepthTower.instMulActionSubtypePOHAddNatOfNatMemSubgroupHUpper {m : ℕ} (Δ : Subgroup (PO (m + 1) 1)) : MulAction Δ (HUpper (m + 1)) :=
  EquivariantMap.subAction (Nat.le_add_left 1 m) Δ

private theorem diffeomorph_surjective_HGD
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} {M : Type*} [TopologicalSpace M] {_ : ChartedSpace H M}
    {M' : Type*} [TopologicalSpace M'] {_ : ChartedSpace H' M'} {n : WithTop ℕ∞}
    (F : Diffeomorph I I' M M' n) : Function.Surjective F :=
  F.toEquiv.surjective

local notation "Q[" G "]" => MulAction.orbitRel.Quotient G (HUpper 3)
local notation "π[" G "]" => Quotient.mk (MulAction.orbitRel G (HUpper 3))

theorem exists_depth_tower_of_thick_thin (H : FiniteVolumeHyperbolicModel.{u})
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
    ∃ Tr₀ : HyperbolicTruncation H, ∀ S : ℝ, 0 ≤ S → ∃ Tr : HyperbolicTruncation H,
      (range Tr.inclusion)ᶜ =
        ⋃ i, Tr₀.cuspMap i '' {p : CuspHalfSpace | S < p.2.val 0} := by
  classical
  have hΓ : IsDiscrete (SetLike.coe Γ) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  choose a ha Λ hΛd hΛ hP using hper
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Set H.Carrier, ∀ R, W R =
      e '' ⋃ ξ : D.centers, D.horoballCylinderMap hΓ ξ '' {q | R < q.2.val} :=
    ⟨_, fun _ => rfl⟩
  have hcompl : ∀ (Tr : HyperbolicTruncation H) (R : ℝ),
      range Tr.inclusion = e '' DifferentialGeometry.Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun _ => R) → (range Tr.inclusion)ᶜ = W R := by
    intro Tr R h
    rw [h, hW]
    unfold DifferentialGeometry.Topology.cylindricalCore
    rw [← e.image_compl, compl_compl]
  obtain ⟨_, F₀, _, _, Tr₀, σ₀, _, _, _, hcusp₀, _, _⟩ :=
    D.exists_hyperbolicTruncation_of_translation_lattices H e he hmetric a ha Λ hP
      (fun _ => 1) (fun _ => one_pos)
  have hshift : ∀ S : ℝ, 0 ≤ S →
      (⋃ i, Tr₀.cuspMap i '' {p : CuspHalfSpace | S < p.2.val 0}) = W (1 + S / 2) := by
    intro S hS
    ext x
    rw [hW]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨p, hp, rfl⟩ := hi
      refine ⟨D.horoballCylinderMap hΓ (σ₀ i)
        (F₀ (σ₀ i) p.1, ⟨1 + p.2.val 0 / 2, by
          have h0 : 0 ≤ p.2.val 0 := p.2.property
          exact add_nonneg zero_le_one (div_nonneg h0 two_pos.le)⟩),
        mem_iUnion.mpr ⟨σ₀ i, _, ?_, rfl⟩, (hcusp₀ i p).symm⟩
      have hp' : S < p.2.val 0 := hp
      change 1 + S / 2 < 1 + p.2.val 0 / 2
      linarith only [hp']
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨ξ, hξ⟩ := mem_iUnion.mp hy
      obtain ⟨⟨s, z⟩, hq, rfl⟩ := hξ
      change 1 + S / 2 < z.val at hq
      obtain ⟨i, rfl⟩ := σ₀.surjective ξ
      have hz : 0 ≤ 2 * (z.val - 1) := by linarith only [hS, hq]
      have hlift : (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift
          (2 * (z.val - 1))).val 0 = 2 * (z.val - 1) := max_eq_left hz
      obtain ⟨u, hu⟩ := diffeomorph_surjective_HGD (F₀ (σ₀ i)) s
      refine mem_iUnion.mpr ⟨i, (u,
        DifferentialGeometry.Topology.Manifold.halfSpaceOneLift (2 * (z.val - 1))),
        ?_, ?_⟩
      · change S < (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift
          (2 * (z.val - 1))).val 0
        rw [hlift]
        linarith only [hS, hq]
      · rw [hcusp₀]
        congr 2
        refine Prod.ext hu (Subtype.ext ?_)
        change 1 + (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift
          (2 * (z.val - 1))).val 0 / 2 = z.val
        rw [hlift]
        ring
  refine ⟨Tr₀, fun S hS => ?_⟩
  obtain ⟨_, _, _, _, Tr, _, _, _, hrange, _, _, _⟩ :=
    D.exists_hyperbolicTruncation_of_translation_lattices H e he hmetric a ha Λ hP
      (fun _ => 1 + S / 2) (fun _ => by linarith only [hS])
  exact ⟨Tr, (hcompl Tr (1 + S / 2) hrange).trans (hshift S hS).symm⟩

end DifferentialGeometry.Geometry.Hyperbolic
