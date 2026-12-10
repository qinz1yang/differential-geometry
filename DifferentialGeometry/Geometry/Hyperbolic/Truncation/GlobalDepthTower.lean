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
public import DifferentialGeometry.Geometry.Hyperbolic.HaarCovolume
public import DifferentialGeometry.Geometry.Hyperbolic.ThinRegionCharts
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.HyperbolicTruncation
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.Orientation
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.PeripheralLattice
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Bundle ENNReal
open MeasureTheory Set

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere (Horizontal)
open DifferentialGeometry.Topology.Covering (UniversalCover SemilocallySimplyConnectedSpace
  manifold_semilocallySimplyConnectedSpace)

universe u

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

local instance Truncation.instMulActionSubtypePOHAddNatOfNatMemSubgroupHUpper {m : ℕ} (Δ : Subgroup (PO (m + 1) 1)) : MulAction Δ (HUpper (m + 1)) :=
  LorentzModel.EquivariantMaps.subAction (Nat.le_add_left 1 m) Δ

private theorem diffeomorph_surjective
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} {M : Type*} [TopologicalSpace M] {_ : ChartedSpace H M}
    {M' : Type*} [TopologicalSpace M'] {_ : ChartedSpace H' M'} {n : WithTop ℕ∞}
    (F : Diffeomorph I I' M M' n) : Function.Surjective F :=
  F.toEquiv.surjective

local notation "Q[" G "]" => MulAction.orbitRel.Quotient G (HUpper 3)
local notation "π[" G "]" => Quotient.mk (MulAction.orbitRel G (HUpper 3))

private theorem exists_depth_tower_of_thick_thin (H : FiniteVolumeHyperbolicModel.{u})
    {Γ : Subgroup (PO 3 1)} [DiscreteTopology Γ] [IsCancelSMul Γ (HUpper 3)] {r : ℝ}
    (D : LorentzModel.Cusps.FiniteCuspTruncation (Nat.le_add_left 1 2) Γ r)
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
      (LorentzModel.Boundary.poBoundaryMulAction (Nat.le_add_left 1 2)).smul a ξ.val =
        LorentzModel.Boundary.MobiusTransformations.ptInfty ∧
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
      obtain ⟨u, hu⟩ := diffeomorph_surjective (F₀ (σ₀ i)) s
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_depth_tower (H : FiniteVolumeHyperbolicModel.{u}) :
    ∃ Tr₀ : HyperbolicTruncation H, ∀ S : ℝ, 0 ≤ S → ∃ Tr : HyperbolicTruncation H,
      (range Tr.inclusion)ᶜ =
        ⋃ i, Tr₀.cuspMap i '' {p : CuspHalfSpace | S < p.2.val 0} := by
  classical
  have hκ : (-1 / 4 : ℝ) < 0 := by norm_num
  let M := H.Carrier
  let g := H.metric
  let o := H.basepoint
  let _ : Inhabited M := ⟨o⟩
  let _ : LocallyPathConnectedSpace E₃ :=
    (𝓡 3).toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E₃ M
  let _ : SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := 𝓡 3)
  let _ : SecondCountableTopology E₃ := ModelWithCorners.secondCountableTopology (𝓡 3)
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E₃ M
  let gN := scaleMetric (-(-1 / 4 : ℝ)) (neg_pos.mpr hκ) g
  let ĝ := UniversalCover.liftedMetric (I := 𝓡 3) gN
  let hĝ : DifferentialGeometry.RiemannianMetricComplete ĝ :=
    UniversalCover.liftedMetric_complete gN (H.complete.scaleMetric _ _)
  let _ : IsManifold (𝓡 3) 1 (UniversalCover M) :=
    IsManifold.of_le (I := 𝓡 3) (M := UniversalCover M) (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace (UniversalCover M) :=
    Manifold.metrizableSpace (𝓡 3) (UniversalCover M)
  let _ : T3Space (UniversalCover M) := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : UniversalCover M → Type _) :=
    ⟨ĝ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₃ (TangentSpace (𝓡 3) : UniversalCover M → Type _) :=
    ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace (UniversalCover M) :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) (UniversalCover M)
  let _ : PseudoEMetricSpace (UniversalCover M) :=
    (EMetricSpace.ofRiemannianMetric (𝓡 3) (UniversalCover M)).toPseudoEMetricSpace
  let _ : CompleteSpace (UniversalCover M) := hĝ.complete
  let b : OrthonormalBasis (Fin 3) ℝ
      (TangentSpace (𝓡 3) (UniversalCover.basePoint (X := M))) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) (UniversalCover.basePoint (X := M)))).reindex
      (finCongr (show Module.finrank ℝ
        (TangentSpace (𝓡 3) (UniversalCover.basePoint (X := M))) = 3 from
          finrank_euclideanSpace_fin))
  let i := b.repr.symm
  have hsec := curvature_identity H
  let ρ := normalizedUniversalCoverDeckRepresentation g H.complete (-1 / 4) hκ o hsec i
  let σ := (Hyperboloid.projectiveOrthogonalGroupEquiv 2 :
    (Hyperboloid E₃ ≃ᵢ Hyperboloid E₃) →* PO 3 1).comp ρ
  have hΓ : IsDiscrete (SetLike.coe σ.range) :=
    (exists_normalizedUniversalCoverThinRegionCharts g H.complete (-1 / 4) hκ o hsec i).choose
  let _ : DiscreteTopology σ.range := isDiscrete_iff_discreteTopology.mp hΓ
  let _ : IsCancelSMul σ.range (HUpper 3) :=
    isCancelSMul_projective_range_normalizedUniversalCoverDeckRepresentation
      g H.complete (-1 / 4) hκ o hsec i
  obtain ⟨hfd, hcov⟩ := hasFundamentalDomain_and_covolume_ne_top_normalized_universal_cover
    g H.complete (-1 / 4) hκ o hsec H.finite_volume i
  let _ : HasFundamentalDomain σ.range (PO 3 1) := hfd
  have hcov' : covolume σ.range (PO 3 1) ≠ ⊤ := hcov
  let e := normalizedUniversalCoverProjectiveQuotientHomeomorph g H.complete (-1 / 4) hκ o hsec i
  have hproj : (e ∘ π[σ.range]) =
      normalizedUniversalCoverProjection g H.complete (-1 / 4) hκ o hsec i :=
    funext (normalizedUniversalCoverProjectiveQuotientHomeomorph_apply_mk
      g H.complete (-1 / 4) hκ o hsec i)
  have he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ π[σ.range]) := by
    rw [hproj]
    exact normalizedUniversalCoverProjection_isLocalDiffeomorph g H.complete (-1 / 4) hκ o hsec i
  have hmetric : ∀ (p : HUpper 3) (v w : TangentSpace (𝓡 3) p),
      H.metric.inner ((e ∘ π[σ.range]) p)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ π[σ.range]) p v)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ π[σ.range]) p w) =
      4 * Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) p)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p v)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p w) := by
    intro p v w
    rw [hproj, normalizedUniversalCoverProjection_inner g H.complete (-1 / 4) hκ o hsec i p v w]
    norm_num
  obtain ⟨ε, hε, hgeom⟩ :=
    LorentzModel.Boundary.exists_margulis_geometry_constant (Nat.le_add_left 1 2)
  have hr : 0 < ε / 2 := half_pos hε
  have hrε : ε / 2 < ε := half_lt_self hε
  obtain ⟨D⟩ := LorentzModel.Cusps.exists_finite_cusp_truncation (Nat.le_add_left 1 2)
    (by norm_num) σ.range hΓ hcov' hr hrε (hgeom σ.range hΓ)
  exact exists_depth_tower_of_thick_thin H D e he hmetric fun ξ =>
    peripheral_lattice_of_det_pos σ.range hcov'
      (fun a δ hδ f hf => det_pos_of_orientation H σ.range e he a δ hδ f hf) ξ.val
      (LorentzModel.Cusps.isCuspCenter_of_thinRegion (Nat.le_add_left 1 2)
        (by norm_num) σ.range hΓ hcov' hr hrε (hgeom σ.range hΓ) (D.region_nonempty ξ))

theorem nonempty_hyperbolicTruncation :
    ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H) :=
  fun H => ⟨(exists_depth_tower H).choose⟩

end DifferentialGeometry.Geometry.Hyperbolic
