module

public import DifferentialGeometry.Geometry.Comparison.Soul.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Topology
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

section

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞)

theorem disc_cores_and_normal_flow_coordinate [CompactSpace B] {m : ℕ}
    (hd : Module.finrank ℝ (EB × F) = m + 1) :
    Continuous (fun x : N => ‖(e.symm x).2‖) ∧
    IsProperMap (fun x : N => ‖(e.symm x).2‖) ∧
    ContMDiffOn IN 𝓘(ℝ, ℝ) ∞ (fun x : N => ‖(e.symm x).2‖) {x : N | (e.symm x).2 ≠ 0} ∧
    ContMDiff IN 𝓘(ℝ, ℝ) ∞ (fun x : N => ‖(e.symm x).2‖ ^ 2) ∧
    (∀ T : ℝ, IsCompact {x : N | ‖(e.symm x).2‖ ≤ T}) ∧
    (∀ (T : ℝ) (hT : 0 < T),
      letI := discCoreChartedSpace e hd T hT
      ContMDiff (morseModelWithCornersHalfSpace m) IN ∞
          (Subtype.val : {x : N // ‖(e.symm x).2‖ ≤ T} → N) ∧
        ∀ x : {x : N // ‖(e.symm x).2‖ ≤ T},
          (morseModelWithCornersHalfSpace m).IsBoundaryPoint x ↔ ‖(e.symm x.val).2‖ = T) ∧
    (∀ (T : ℝ) (hT : 0 < T),
      letI := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
      letI := discCoreChartedSpace e hd T hT
      ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m)
          {z : TotalSpace F V // ‖z.2‖ ≤ 1} {x : N // ‖(e.symm x).2‖ ≤ T} ∞,
        ∀ z, (Φ z).val = e ⟨z.val.proj, T • z.val.2⟩) ∧
    (∀ S T : ℝ, S < T →
      {x : N | ‖(e.symm x).2‖ ≤ S} ⊆ interior {x : N | ‖(e.symm x).2‖ ≤ T}) ∧
    (⋃ (T : ℝ) (_ : 0 < T), interior {x : N | ‖(e.symm x).2‖ ≤ T}) = univ ∧
    (∀ K : Set N, IsCompact K → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ T, T₀ ≤ T → K ⊆ interior {x : N | ‖(e.symm x).2‖ ≤ T}) ∧
    (∀ (ϕ : Flow ℝ N) (ℓ : ℝ), 0 ≤ ℓ →
      (∀ (q : B) (v : V q), ‖v‖ = 1 → ∀ t, ℓ < t →
        e ⟨q, t • v⟩ = ϕ (t - ℓ) (e ⟨q, ℓ • v⟩)) →
      ∀ W : (x : N) → TangentSpace IN x,
      (∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) IN (fun t => ϕ t x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (W x))) →
      (∀ x, ℓ < ‖(e.symm x).2‖ →
        mvfderiv (I := IN) (fun y : N => ‖(e.symm y).2‖) x (W x) = 1) ∧
      ∀ T, ℓ < T → ∀ x, ‖(e.symm x).2‖ = T →
        0 < mvfderiv (I := IN) (fun y : N => ‖(e.symm y).2‖) x (W x)) := by
  have hsq : (fun x : N => ‖(e.symm x).2‖ ^ 2) = fun x => fiberRadiusSquared (e.symm x) := by
    funext x
    rw [fiberRadiusSquared, real_inner_self_eq_norm_sq]
  refine ⟨continuous_discCoreRadius e,
    isProperMap_discCoreRadius e, contMDiffOn_discCoreRadius_off_zero e,
    hsq ▸ contMDiff_discCoreRadiusSquared e, isCompact_discCore e,
    fun T hT => ⟨discCore_inclusion_contMDiff e hd T hT, discCore_boundary_iff e hd T hT⟩,
    fun T hT => ⟨unitDiscCoreDiffeomorph e hd T hT, unitDiscCoreDiffeomorph_apply e hd T hT⟩,
    fun S T hST => discCore_strictly_nested e hST, iUnion_positive_discCore_interior e,
    fun K hK => exists_eventually_compact_subset_discCore_interior e hK, ?_⟩
  intro ϕ ℓ hℓ hray W hW
  have hone : ∀ x, ℓ < ‖(e.symm x).2‖ →
      mvfderiv (I := IN) (fun y : N => ‖(e.symm y).2‖) x (W x) = 1 :=
    fun x hx => mvfderiv_discCoreRadius_eq_one_of_ray e hℓ hray W hW hx
  refine ⟨hone, fun T hT x hx => ?_⟩
  rw [hone x (hx ▸ hT)]
  exact one_pos

end

theorem circleLine_disc_cores :
    let e := Diffeomorph.refl ((𝓡 1).prod 𝓘(ℝ, ℝ)) (TotalSpace ℝ (Bundle.Trivial Circle ℝ)) ∞
    (∀ T : ℝ, IsCompact {x | ‖(e.symm x).2‖ ≤ T}) ∧
      ∀ K : Set (TotalSpace ℝ (Bundle.Trivial Circle ℝ)), IsCompact K → ∃ T₀ : ℝ, 0 < T₀ ∧
        ∀ T, T₀ ≤ T → K ⊆ interior {x | ‖(e.symm x).2‖ ≤ T} := by
  intro e
  obtain ⟨-, -, -, -, hc, -, -, -, -, hex, -⟩ :=
    disc_cores_and_normal_flow_coordinate (IB := 𝓡 1) e (m := 1) (by simp)
  exact ⟨hc, hex⟩

end DifferentialGeometry.Geometry.Collapse
