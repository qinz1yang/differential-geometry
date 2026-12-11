module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CoreBoundary
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.SignedCylinder
public import DifferentialGeometry.Topology.Handle.TorusBoundaryTori

@[expose] public section

noncomputable section

open Set DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer)

local instance RetainedCore.instMulActionSubtypePOHAddNatOfNatMemSubgroupHUpper {m : ℕ} (Δ : Subgroup (PO (m + 1) 1)) : MulAction Δ (HUpper (m + 1)) :=
  EquivariantMaps.subAction (Nat.le_add_left 1 m) Δ

variable {Γ : Subgroup (PO (2 + 1) 1)} [DiscreteTopology Γ]
  [IsCancelSMul Γ (HUpper (2 + 1))] {r : ℝ}
  (D : FiniteCuspTruncation (Nat.le_add_left 1 2) Γ r)

local notation "hΓ" => (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Γ))
local notation "QΓ" => MulAction.orbitRel.Quotient Γ (HUpper (2 + 1))
local notation "πΓ" => Quotient.mk (MulAction.orbitRel Γ (HUpper (2 + 1)))
local notation "S" ξ =>
  (Quotient.mk (MulAction.orbitRel
    (endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton (Subtype.val ξ))) (HUpper (2 + 1)))) ''
      Busemann.horosphere (Subtype.val ξ) (D.level ξ)

local instance RetainedCore.instIsCancelSMulSubtypePOHAddNatOfNatMemSubgroupEndStabilizerSingletonBoundaryHValSetCentersHUpper (ξ : D.centers) :
    IsCancelSMul (endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val)) (HUpper (2 + 1)) :=
  LorentzModel.isCancelSMul_subAction (Nat.le_add_left 1 2)
    (show endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val) ≤ Γ from inf_le_left)

local instance RetainedCore.instChartedSpaceForallFinOfNatNatRealElemQuotientHUpperHAddOrbitRelSubtypePOMemSubgroupEndStabilizerSingletonBoundaryHValSetCentersImageMkHorosphereLevel (ξ : D.centers) : ChartedSpace (Fin 2 → ℝ) (S ξ) :=
  D.horosphereQuotientChartedSpace hΓ ξ

theorem exists_boundaryTori_cylindricalCore_image
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M]
    (O : ManifoldOrientation (𝓡 3) M 3) (e : QΓ ≃ₜ M)
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ πΓ))
    (F : ∀ ξ : D.centers, Diffeomorph torusModel 𝓘(ℝ, Fin 2 → ℝ) Topology.Torus (S ξ) ∞)
    {n : ℕ} (σ : Fin n ≃ D.centers) (R : D.centers → ℝ) (hR : ∀ ξ, 0 < R ξ) :
    let K := e '' Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) R
    ∃ (hK : IsCompact K) (A : Topology.SmoothBoundaryAtlas (𝓡 3) 3 K),
      (∀ x : K, A.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) ∧
      let C := CompactCarrier.ofBoundaryAtlas A O hK
      let _ := C.charts
      ∃ T : Geometrization.GraphPresentation.BoundaryTori C n,
        C.model.boundary C.Carrier = T.image ∧
        (∀ i q, (T.torusMap i q).val =
          e (D.horoballCylinderMap hΓ (σ i) (F (σ i) q, ⟨R (σ i), (hR (σ i)).le⟩))) ∧
        ∀ i q (t : Ico (0 : ℝ) 1),
          (T.collar i (q, halfSpacePoint t.val t.property.1)).val =
            e (D.horoballCylinderMap hΓ (σ i)
              (F (σ i) q, ⟨R (σ i) - (R (σ i) / 2) * t.val,
                by
                  change 0 ≤ R (σ i) - (R (σ i) / 2) * t.val
                  have hh := mul_lt_of_lt_one_right (half_pos (hR (σ i))) t.property.2
                  linarith [hR (σ i)]⟩)) := by
  classical
  let _ : Finite D.centers := D.finite_centers
  let _ : ∀ ξ : D.centers, CompactSpace (S ξ) := fun ξ =>
    isCompact_iff_compactSpace.mp (D.isCompact_quotient_horosphere_of_compact_core hΓ ξ)
  let K := e '' Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) R
  have hK : IsCompact K := by
    apply IsCompact.image _ e.continuous
    apply Topology.isCompact_cylindricalCore (C := fun ξ => S ξ)
      (fun ξ => D.horoballCylinderMap hΓ ξ) (D.horoballCylinderMap_isClosedEmbedding hΓ)
      (D.isOpen_image_horoballCylinderMap_pos hΓ) ?_ R (fun ξ => (hR ξ).le)
    rw [D.cylindricalCore_zero hΓ]
    exact D.isCompact_quotient
  have hregular : closure (interior K) = K := by
    change closure (interior (e '' _)) = e '' _
    rw [← e.image_interior, ← e.image_closure, D.closure_interior_cylindricalCore hΓ R hR]
  choose P hsource htarget hzero hforward hinverse using fun ξ =>
    D.exists_partialDiffeomorph_horoballCylinderMap_at_depth ξ e he (F ξ) (R ξ) (hR ξ)
  have hzero_eq (ξ : D.centers) (q : Topology.Torus) :
      P ξ (q, 0) = e (D.horoballCylinderMap hΓ ξ (F ξ q, ⟨R ξ, (hR ξ).le⟩)) := by
    simpa only [add_zero] using hforward ξ (q, 0) (by simpa only [add_zero] using hR ξ)
  have hside (ξ : D.centers) (z : Topology.Torus × ℝ) (hz : z ∈ (P ξ).source) :
      P ξ z ∈ K ↔ z.2 ≤ 0 := by
    have hz' : 0 < R ξ + z.2 := by
      rw [hsource] at hz
      exact hz
    rw [hforward ξ z hz']
    change e (D.horoballCylinderMap hΓ ξ _) ∈ e '' _ ↔ _
    rw [e.injective.mem_set_image, Topology.mem_cylindricalCore_image_iff
      (fun η => D.horoballCylinderMap hΓ η)
      (fun η => (D.horoballCylinderMap_isClosedEmbedding hΓ η).injective)
      (D.pairwise_disjoint_range_horoballCylinderMap hΓ)]
    change R ξ + z.2 ≤ R ξ ↔ z.2 ≤ 0
    exact add_le_iff_nonpos_right (R ξ)
  have htarget_mem (ξ : D.centers) {y : M} (hy : y ∈ (P ξ).target) :
      y ∈ e '' range (D.horoballCylinderMap hΓ ξ) := by
    have hs := (P ξ).map_target hy
    have hz : 0 < R ξ + ((P ξ).symm y).2 := by
      rw [hsource] at hs
      exact hs
    refine ⟨D.horoballCylinderMap hΓ ξ (F ξ ((P ξ).symm y).1, ⟨_, hz.le⟩),
      mem_range_self _, ?_⟩
    exact (hforward ξ ((P ξ).symm y) hz).symm.trans ((P ξ).right_inv hy)
  have hdisjoint : Pairwise (fun ξ η : D.centers => Disjoint (P ξ).target (P η).target) := by
    intro ξ η hξη
    rw [disjoint_left]
    intro y hyξ hyη
    obtain ⟨x, hx, hxy⟩ := htarget_mem ξ hyξ
    obtain ⟨z, hz, hzy⟩ := htarget_mem η hyη
    have hzx : z = x := e.injective (hzy.trans hxy.symm)
    exact disjoint_left.mp (D.pairwise_disjoint_range_horoballCylinderMap hΓ hξη)
      hx (hzx ▸ hz)
  have hfrontier : frontier K = ⋃ i, range (fun q : Topology.Torus => P (σ i) (q, 0)) := by
    change frontier (e '' _) = _
    rw [← e.image_frontier, D.frontier_cylindricalCore hΓ R (fun ξ => (hR ξ).le)]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨ξ, p, hp, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨i, rfl⟩ := σ.surjective ξ
      refine mem_iUnion.mpr ⟨i, (F (σ i)).symm p.1, ?_⟩
      change P (σ i) ((F (σ i)).symm p.1, 0) = e (D.horoballCylinderMap hΓ (σ i) p)
      rw [hzero_eq]
      apply congrArg e
      apply congrArg (D.horoballCylinderMap hΓ (σ i))
      exact Prod.ext ((F (σ i)).apply_symm_apply p.1) (Subtype.ext hp.symm)
    · rintro hy
      obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hy
      change P (σ i) (q, 0) ∈ e '' _
      rw [hzero_eq]
      exact ⟨_, mem_iUnion.mpr ⟨σ i, (F (σ i) q, ⟨R (σ i), (hR (σ i)).le⟩), rfl, rfl⟩, rfl⟩
  obtain ⟨A, hA, T, hT, hz, hc⟩ :=
    Topology.exists_boundaryTori_of_finite_disjoint_torus_collars O hK hregular
      (fun i => P (σ i)) (fun i => R (σ i)) (fun i => hR (σ i))
      (fun i => hsource (σ i)) (fun i => hside (σ i))
      (fun i j hij => hdisjoint (σ.injective.ne hij)) hfrontier
  refine ⟨hK, A, hA, T, hT, ?_, ?_⟩
  · intro i q
    exact (hz i q).trans (hzero_eq (σ i) q)
  · intro i q t
    have ht : (q, halfSpacePoint t.val t.property.1) ∈ halfCollarSource := t.property.2
    rw [hc i _ ht]
    have hp : 0 < R (σ i) + -(R (σ i) / 2) * t.val := by
      have hh := mul_lt_of_lt_one_right (half_pos (hR (σ i))) t.property.2
      linarith [hR (σ i)]
    change P (σ i) (q, -(R (σ i) / 2) * t.val) = _
    rw [hforward (σ i) _ hp]
    apply congrArg e
    apply congrArg (D.horoballCylinderMap hΓ (σ i))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change R (σ i) + -(R (σ i) / 2) * t.val = R (σ i) - (R (σ i) / 2) * t.val
      ring

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation
