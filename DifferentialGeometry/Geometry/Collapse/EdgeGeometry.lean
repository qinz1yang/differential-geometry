module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import DifferentialGeometry.Analysis.Calculus.WeightedBlendBounds
public import DifferentialGeometry.Topology.Maps.CompactRelativeRemoval
public import DifferentialGeometry.Analysis.LinearAlgebra.RankTwoSurjective
public import DifferentialGeometry.Topology.Maps.SaturatedFaces
public import DifferentialGeometry.Topology.Manifold.OneManifold.Embedding
public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.HeightQuotient
public import DifferentialGeometry.Analysis.Calculus.Derivative.QuotientDifference
public import DifferentialGeometry.Topology.Maps.ProperRestriction
public import Mathlib.RingTheory.Finiteness.Prod
public import DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph
public import DifferentialGeometry.Topology.Compactness.FiniteWitness
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Subtype
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.EdgeCapHeight
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.EdgeCapRadial
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Metric.Approximation.PlaneReferenceChart
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SquaredDistanceChart
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.RadialLength
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Surface.Recognition.CircleOpenMap
public import DifferentialGeometry.Topology.UniformSpace.Periodic

open DifferentialGeometry.Geometry.Collapse.Inhabitants
open DifferentialGeometry.Geometry.Collapse.EdgeDisk

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveEdgeDiskApplications

open Set

namespace DifferentialGeometry.Geometry.Collapse

theorem edgeHeight_value_of_adjustedScale {ρ s A P R c₃ κ Δ : ℝ} (hR : 0 < R)
    (hρR : 99 / 100 < ρ / R) (hs : |s - ρ| ≤ κ * ρ) (hA : |A - P| < c₃ * ρ) (ht0 : 0 ≤ P / ρ)
    (ht : P / ρ < 5 * Δ) (hΔ : 1 ≤ Δ) (hκ : 0 ≤ κ) (hϑ : κ * Δ < 1 / 1000000) :
    |A / s - P / ρ| < 2 * c₃ + 10 * (κ * Δ) := by
  have hρ : 0 < ρ := by
    have h := (lt_div_iff₀ hR).mp hρR
    first | linarith only [h, hR]
  have hS : |s / R - ρ / R| ≤ κ * (ρ / R) := by
    rw [← sub_div, abs_div, abs_of_pos hR, mul_div_assoc']
    exact div_le_div_of_nonneg_right hs hR.le
  have hB : |A / R - P / R| < c₃ * (ρ / R) := by
    rw [← sub_div, abs_div, abs_of_pos hR, mul_div_assoc']
    exact div_lt_div_of_pos_right hA hR
  have hq : P / R / (ρ / R) = P / ρ := by
    field_simp
  have hT : A / R / (s / R) = A / s := by
    rcases eq_or_ne s 0 with h0 | h0
    · simp only [h0, zero_div, div_zero]
    · field_simp
  have h := edgeHeight_quotient_value_lt (p := P / R) (B := A / R) hρR hS hB (by rwa [hq])
    (by rwa [hq]) hΔ hκ hϑ
  rwa [hq, hT] at h

theorem adjustedScale_slow_const {ε : ℝ} (hε : |ε| ≤ 1) (x : ℝ) :
    |(1 - 1 / 2) * 1 + 1 / 2 * (1 + ε) - 1| ≤ 1 * 1 * 1 ∧
      ‖fderiv ℝ (fun _ : ℝ => (1 - 1 / 2) * (1 : ℝ) + 1 / 2 * (1 + ε)) x‖ ≤ (1 + 0 + 1 * 0) * 1 := by
  have h := Analysis.Calculus.adjustedScale_slow (ρ := fun _ : ℝ => (1 : ℝ)) (z := fun _ => 1 + ε)
    (χ := fun _ => 1 / 2) (Λ := 1) (K₁ := 1) (K₂ := 0) (K₃ := 0)
    (by first | exact zero_le_one)
    (by first | (rw [mul_zero, add_zero]))
    (fun _ => differentiableAt_const _) (fun _ => one_pos)
    (fun _ => by first | (rw [fderiv_const_apply, norm_zero]; exact zero_le_one))
    (fun _ => by norm_num)
    (fun _ _ => ⟨differentiableAt_const _, differentiableAt_const _,
      by first | (rw [add_sub_cancel_left, mul_one, mul_one]; exact hε),
      by first | (rw [fderiv_const_apply, norm_zero, zero_mul]),
      by first | (rw [fderiv_const_apply, norm_zero, zero_div])⟩) x
  exact ⟨h.2.1, h.2.2⟩

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

theorem loop_cycle_decomposition :
    ∃ (C : Type) (n : C → ℕ), Finite C ∧ (∀ c, 0 < n c) ∧
      ∃ (vtx : (Σ c, Fin (n c)) ≃ Unit) (edg : (Σ c, Fin (n c)) ≃ Unit),
        ∀ c k, s((fun _ : Unit => ()) (edg ⟨c, k⟩), (fun _ : Unit => ()) (edg ⟨c, k⟩)) =
          s(vtx ⟨c, k⟩, vtx ⟨c, finRotate (n c) k⟩) :=
  DifferentialGeometry.Topology.Combinatorics.exists_cycle_decomposition_of_degree_two (fun _ : Unit => ()) (fun _ : Unit => ()) (by decide)

theorem parallel_pair_cycle_decomposition :
    ∃ (C : Type) (n : C → ℕ), Finite C ∧ (∀ c, 0 < n c) ∧
      ∃ (vtx : (Σ c, Fin (n c)) ≃ Bool) (edg : (Σ c, Fin (n c)) ≃ Bool),
        ∀ c k, s((fun _ : Bool => false) (edg ⟨c, k⟩), (fun _ : Bool => true) (edg ⟨c, k⟩)) =
          s(vtx ⟨c, k⟩, vtx ⟨c, finRotate (n c) k⟩) :=
  DifferentialGeometry.Topology.Combinatorics.exists_cycle_decomposition_of_degree_two (fun _ : Bool => false) (fun _ : Bool => true)
    (by decide)

end DifferentialGeometry.Geometry.Collapse

end MoveEdgeDiskApplications

section MoveEdgeDiskCollarApplications

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M} {hEnorm : IsMetricNorm g}
  {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ}

theorem EdgeDiskCollarModel.fibre_homeomorph_closedCell
    (P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F) (hΔ : 0 < Δ) :
    Nonempty ({y : M // y ∈ ball P.center (100 * Δ) ∧ P.coord y = 0 ∧
        edgeRowHeight Δ F ρ y ≤ 4 * Δ} ≃ₜ ClosedCell 2) ∧
      CompactSpace {y : M // y ∈ ball P.center (100 * Δ) ∧ P.coord y = 0 ∧
        edgeRowHeight Δ F ρ y ≤ 4 * Δ} ∧
      ConnectedSpace {y : M // y ∈ ball P.center (100 * Δ) ∧ P.coord y = 0 ∧
        edgeRowHeight Δ F ρ y ≤ 4 * Δ} := by
  let _ := chartedSpaceTransHomeomorph (M := P.slabOpen) Manifold.euclideanThreeProdHomeomorph
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ P.slabOpen := Manifold.edgeSource_isManifold
  let _ := regularSublevelChartedSpace finrank_real_prod_euclideanTwo P.contMDiff_coord_slab
    P.contMDiff_height_slab P.regular_fibre P.regular_boundary
  let T := subtypeFibreHomeomorph P.slabOpen (B := ball P.center (100 * Δ)) (f := P.coord)
    (H := edgeRowHeight Δ F ρ) (c := 4 * Δ)
    (fun y hy => _root_.Metric.ball_subset_ball (by linarith) (P.slabOpen_subset hy))
    (fun y hy hf hH => P.slab_subset y hy (by rw [hf, abs_zero]; positivity) hH)
  let φ := (Diffeomorph.toHomeomorph P.diskModel).trans T
  have hconn : ConnectedSpace (ClosedCell 2) := by
    have heq : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have hc : IsConnected {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} := by
      rw [heq]
      exact (Metric.isPathConnected_closedBall zero_le_one).isConnected
    exact isConnected_iff_connectedSpace.mp hc
  exact ⟨⟨φ.symm⟩, φ.compactSpace, φ.connectedSpace_iff.mp hconn⟩

theorem EdgeDiskCollarModel.tsupport_cutoff_subset_ball
    (P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F) (hΔ : 0 < Δ) :
    tsupport ((Subtype.val : ball P.center (100 * Δ) → M).extend
      (fun x => edgeCoordinateProfile (P.coord x.val / Δ) *
        edgeHeightProfile (F x.val / (Δ * ρ x.val))) 0) ⊆ ball P.center (13 * Δ) :=
  P.tsupport_cutoff_subset.trans (closedBall_subset_ball (by linarith))

end DifferentialGeometry.Geometry.Collapse

end MoveEdgeDiskCollarApplications

section MoveEdgeCapPlane

open Bundle Set Function Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Collapse.Inhabitants
open DifferentialGeometry.Geometry.Collapse.Inhabitants
open DifferentialGeometry.Geometry.Collapse.Inhabitants
open DifferentialGeometry.Geometry.Collapse.Inhabitants
open DifferentialGeometry.Geometry.Collapse.Inhabitants
open DifferentialGeometry.Geometry.Collapse.Inhabitants
open DifferentialGeometry.Geometry.Collapse.Inhabitants
open scoped Manifold ContDiff Topology InnerProductSpace
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] capExampleSigma capExampleMetricSpace capExampleEDist
  capExampleDist capExampleUniform capExampleEMetric capExamplePseudo capExampleBundle
  capExampleRiemannian capExampleComplete capExampleProper capExampleDimension
  capSurfaceSigma capSurfaceMetricSpace capSurfaceEDist capSurfaceDist
  capSurfaceUniform capSurfaceEMetric capSurfacePseudo

attribute [local instance] DifferentialGeometry.Geometry.Collapse.Inhabitants.instIsContinuousRiemannianBundleE3TangentSpaceRealEuclideanSpaceFinOfNatNatModelWithCornersSelf

open DifferentialGeometry.Geometry.Neck
namespace DifferentialGeometry.Geometry.Collapse

def physicalRadius (z : E2) : ℝ := capExampleEpsilon * ‖z‖

def physicalPlane (x : E3) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (capThreeCoord x, physicalRadius (capProductCoordinates.symm x).2)

theorem physicalRadius_distance_zero (z : E2) : dist z 0 = physicalRadius z := by
  change (riemannianEDistOf
    (scaledCapMetric capExampleEpsilon capExampleEpsilon_pos) z 0).toReal = _
  rw [riemannianEDistOf_comm, scaledCap_edist_zero,
    ENNReal.toReal_ofReal (mul_nonneg capExampleEpsilon_pos.le (norm_nonneg z))]
  rfl

theorem physicalRadius_lipschitz (z w : E2) : |physicalRadius z - physicalRadius w| ≤ dist z w := by
  have h := abs_dist_sub_le z w (0 : E2)
  rwa [physicalRadius_distance_zero, physicalRadius_distance_zero] at h

theorem physicalPlane_physical (a : ℝ × E2) :
    physicalPlane (capProductCoordinates a) = WithLp.toLp 2 (a.1, physicalRadius a.2) := by
  simp only [physicalPlane, capThreeCoord, Diffeomorph.symm_apply_apply]

theorem physical_distance_formula (a b : ℝ × E2) :
    dist (capProductCoordinates a) (capProductCoordinates b) =
      Real.sqrt ((a.1 - b.1) ^ 2 + dist a.2 b.2 ^ 2) := by
  rw [physical_L2_distance,
    WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two, Real.dist_eq, sq_abs]

theorem physicalPlane_nonexpanding (x y : E3) :
    dist (physicalPlane x) (physicalPlane y) ≤ dist x y := by
  obtain ⟨a, rfl⟩ := capProductCoordinates.surjective x
  obtain ⟨b, rfl⟩ := capProductCoordinates.surjective y
  change dist (physicalPlane (capProductCoordinates a))
    (physicalPlane (capProductCoordinates b)) ≤
      dist (capProductCoordinates a) (capProductCoordinates b)
  rw [physicalPlane_physical, physicalPlane_physical, physical_distance_formula]
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two, Real.dist_eq, sq_abs]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  have h := physicalRadius_lipschitz a.2 b.2
  have hs : (physicalRadius a.2 - physicalRadius b.2) ^ 2 ≤ dist a.2 b.2 ^ 2 := by
    nlinarith [abs_nonneg (physicalRadius a.2 - physicalRadius b.2),
      (dist_nonneg : (0 : ℝ) ≤ dist a.2 b.2),
      sq_abs (physicalRadius a.2 - physicalRadius b.2)]
  linarith

theorem physicalRadius_ray (θ : AddCircle (1 : ℝ)) (r : ℝ) (hr : 0 ≤ r) :
    physicalRadius (capRayPoint θ r) = r := by
  rw [physicalRadius, capRayPoint_norm θ r hr]
  field_simp [capExampleEpsilon_pos.ne']

def planeRay (θ : AddCircle (1 : ℝ)) (a : ℝ × ℝ) : E3 :=
  capProductCoordinates (a.1, capRayPoint θ a.2)

theorem physicalPlane_ray (θ : AddCircle (1 : ℝ)) (a : ℝ × ℝ) (ha : 0 ≤ a.2) :
    physicalPlane (planeRay θ a) = WithLp.toLp 2 a := by
  rw [planeRay, physicalPlane_physical, physicalRadius_ray θ a.2 ha]

theorem planeRay_distance (θ : AddCircle (1 : ℝ)) (a b : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) :
    dist (planeRay θ a) (planeRay θ b) = dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) := by
  rw [planeRay, planeRay, physical_distance_formula,
    capRayPoint_distance θ a.2 b.2 ha hb,
    WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two, Real.dist_eq, sq_abs]

theorem planeRay_fibre_distance (θ η : AddCircle (1 : ℝ)) (a : ℝ × ℝ)
    (hend : transitionEnd ≤ capExampleEpsilon⁻¹ * a.2) :
    dist (planeRay θ a) (planeRay η a) ≤ 1 / 10000 := by
  rw [planeRay, planeRay, physical_distance_formula]
  simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (dist_nonneg :
      (0 : ℝ) ≤ dist (capRayPoint θ a.2) (capRayPoint η a.2))]
  exact capRayPoint_fibre_distance a.2 hend θ η

theorem planeRay_distance_upper (θ η : AddCircle (1 : ℝ)) (a b : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2)
    (hend : transitionEnd ≤ capExampleEpsilon⁻¹ * b.2) :
    dist (planeRay θ a) (planeRay η b) ≤
      dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) + 1 / 10000 := by
  have h := dist_triangle (planeRay θ a) (planeRay θ b) (planeRay η b)
  rw [planeRay_distance θ a b ha hb] at h
  exact h.trans (add_le_add le_rfl (planeRay_fibre_distance θ η b hend))

theorem physical_positive_ray (x : E3)
    (hx : (capProductCoordinates.symm x).2 ≠ 0) :
    ∃ θ : AddCircle (1 : ℝ), ∃ a : ℝ × ℝ,
      0 < a.2 ∧ x = planeRay θ a ∧ physicalPlane x = WithLp.toLp 2 a := by
  obtain ⟨θ, r, hr, he, hp⟩ :=
    capRayPoint_positive_cover (capProductCoordinates.symm x).2 hx
  let a : ℝ × ℝ := ((capProductCoordinates.symm x).1, r)
  have hxa : x = planeRay θ a := by
    simp only [planeRay, a, hp, Prod.mk.eta, Diffeomorph.apply_symm_apply]
  exact ⟨θ, a, hr, hxa, hxa ▸ physicalPlane_ray θ a hr.le⟩

theorem physicalPlane_distortion_rays (θ η : AddCircle (1 : ℝ)) (a b : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2)
    (hend : transitionEnd ≤ capExampleEpsilon⁻¹ * b.2) :
    |dist (physicalPlane (planeRay θ a)) (physicalPlane (planeRay η b)) -
      dist (planeRay θ a) (planeRay η b)| ≤ 1 / 10000 := by
  have hl := physicalPlane_nonexpanding (planeRay θ a) (planeRay η b)
  have hu := planeRay_distance_upper θ η a b ha hb hend
  rw [physicalPlane_ray θ a ha, physicalPlane_ray η b hb] at hl ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem physicalPlane_ball_cover_ray (θ : AddCircle (1 : ℝ)) (a : ℝ × ℝ)
    (ha : 0 ≤ a.2) (R : ℝ) (y : WithLp 2 (ℝ × ℝ))
    (hy : 0 ≤ (WithLp.ofLp y).2)
    (hball : dist y (physicalPlane (planeRay θ a)) < R) :
    ∃ z : E3, z ∈ Metric.ball (planeRay θ a) R ∧ physicalPlane z = y := by
  refine ⟨planeRay θ (WithLp.ofLp y), ?_, ?_⟩
  · rw [Metric.mem_ball, planeRay_distance θ (WithLp.ofLp y) a hy ha]
    simpa only [WithLp.toLp_ofLp, physicalPlane_ray θ a ha] using hball
  · rw [physicalPlane_ray θ (WithLp.ofLp y) hy, WithLp.toLp_ofLp]

theorem physicalPlane_ball_cover (θ : AddCircle (1 : ℝ)) (a : ℝ × ℝ)
    (ha : 0 ≤ a.2) (R : ℝ) (hR : R ≤ a.2) (y : WithLp 2 (ℝ × ℝ))
    (hball : dist y (physicalPlane (planeRay θ a)) < R) :
    ∃ z : E3, z ∈ Metric.ball (planeRay θ a) R ∧ physicalPlane z = y := by
  have hc := WithLp.dist_snd_le y (WithLp.toLp 2 a)
  rw [physicalPlane_ray θ a ha] at hball
  have hy : 0 ≤ (WithLp.ofLp y).2 := by
    change |(WithLp.ofLp y).2 - a.2| ≤ dist y (WithLp.toLp 2 a) at hc
    have hm := neg_abs_le ((WithLp.ofLp y).2 - a.2)
    linarith
  exact physicalPlane_ball_cover_ray θ a ha R y hy
    (by simpa only [physicalPlane_ray θ a ha] using hball)

theorem physicalPlane_distortion (x y : E3)
    (hx : (capProductCoordinates.symm x).2 ≠ 0)
    (hy : (capProductCoordinates.symm y).2 ≠ 0)
    (hend : transitionEnd ≤ capExampleEpsilon⁻¹ *
      physicalRadius (capProductCoordinates.symm y).2) :
    |dist (physicalPlane x) (physicalPlane y) - dist x y| ≤ 1 / 10000 := by
  obtain ⟨θ, a, ha, hxa, hQa⟩ := physical_positive_ray x hx
  obtain ⟨η, b, hb, hyb, hQb⟩ := physical_positive_ray y hy
  have hr : physicalRadius (capProductCoordinates.symm y).2 = b.2 := by
    rw [hyb]
    simp only [planeRay, Diffeomorph.symm_apply_apply]
    exact physicalRadius_ray η b.2 hb.le
  rw [hr] at hend
  rw [hxa, hyb]
  exact physicalPlane_distortion_rays θ η a b ha.le hb.le hend

def axisRadius (x : E3) : ℝ := physicalRadius (capProductCoordinates.symm x).2

theorem axisRadius_lipschitz (x y : E3) : |axisRadius x - axisRadius y| ≤ dist x y := by
  have h := WithLp.dist_snd_le (physicalPlane x) (physicalPlane y)
  change |axisRadius x - axisRadius y| ≤ dist (physicalPlane x) (physicalPlane y) at h
  exact h.trans (physicalPlane_nonexpanding x y)

theorem axisRadius_ne_zero {x : E3} (hx : 0 < axisRadius x) :
    (capProductCoordinates.symm x).2 ≠ 0 := by
  intro hz
  simp only [axisRadius, physicalRadius, hz, norm_zero, mul_zero] at hx
  exact (lt_irrefl 0 hx)

theorem physicalPlane_ball_distortion (x : E3) (R : ℝ)
    (hx : R + capExampleEpsilon * transitionEnd < axisRadius x)
    (y z : E3) (hy : y ∈ Metric.ball x R) (hz : z ∈ Metric.ball x R) :
    |dist (physicalPlane y) (physicalPlane z) - dist y z| ≤ 1 / 10000 := by
  have bound (w : E3) (hw : w ∈ Metric.ball x R) :
      capExampleEpsilon * transitionEnd < axisRadius w := by
    have hl := axisRadius_lipschitz x w
    have hm := le_abs_self (axisRadius x - axisRadius w)
    change dist w x < R at hw
    rw [dist_comm w x] at hw
    linarith
  have hyb := bound y hy
  have hzb := bound z hz
  have hypos : 0 < axisRadius y := lt_of_le_of_lt
    (mul_nonneg capExampleEpsilon_pos.le transitionEnd_pos.le) hyb
  have hzpos : 0 < axisRadius z := lt_of_le_of_lt
    (mul_nonneg capExampleEpsilon_pos.le transitionEnd_pos.le) hzb
  apply physicalPlane_distortion y z (axisRadius_ne_zero hypos) (axisRadius_ne_zero hzpos)
  change transitionEnd ≤ capExampleEpsilon⁻¹ * axisRadius z
  apply (le_inv_mul_iff₀ capExampleEpsilon_pos).mpr
  exact hzb.le

def centredPlane (x y : E3) : WithLp 2 (ℝ × ℝ) := physicalPlane y - physicalPlane x

theorem centredPlane_ball_cover (x : E3) (R : ℝ) (hR : 0 < R)
    (hx : R ≤ axisRadius x) (v : WithLp 2 (ℝ × ℝ)) (hv : dist v 0 < R) :
    ∃ z : E3, z ∈ Metric.ball x R ∧ centredPlane x z = v := by
  have hpos : 0 < axisRadius x := lt_of_lt_of_le hR hx
  obtain ⟨θ, a, ha, hxa, hQa⟩ := physical_positive_ray x (axisRadius_ne_zero hpos)
  have hrad : axisRadius x = a.2 := by
    rw [hxa]
    simp only [axisRadius, planeRay, Diffeomorph.symm_apply_apply]
    exact physicalRadius_ray θ a.2 ha.le
  obtain ⟨z, hz, he⟩ := physicalPlane_ball_cover θ a ha.le R (hrad ▸ hx)
    (physicalPlane x + v) (by
      rw [← hxa]
      simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hv)
  refine ⟨z, hxa ▸ hz, ?_⟩
  rw [centredPlane, he, add_sub_cancel_left]

noncomputable def actualPlaneKleinerLott (x : E3)
    (hx : 100 + capExampleEpsilon * transitionEnd < axisRadius x) :
    DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox x (0 : WithLp 2 (ℝ × ℝ)) (1 / 100) := by
  refine ⟨by norm_num, by norm_num, centredPlane x, ?_, ?_, ?_⟩
  · exact sub_self _
  · intro y hy z hz
    have hy' : y ∈ Metric.ball x 100 := by norm_num at hy; exact hy
    have hz' : z ∈ Metric.ball x 100 := by norm_num at hz; exact hz
    have hd := physicalPlane_ball_distortion x 100 hx y z hy' hz'
    change |dist (physicalPlane y - physicalPlane x)
      (physicalPlane z - physicalPlane x) - dist y z| ≤ 1 / 100
    rw [dist_sub_right]
    linarith
  · intro v hv
    have hrad : 100 ≤ axisRadius x := by
      have hp := mul_pos capExampleEpsilon_pos transitionEnd_pos
      linarith
    have hv' : dist v 0 < 100 := by
      rw [dist_zero_right]
      norm_num at hv
      linarith
    obtain ⟨z, hz, he⟩ := centredPlane_ball_cover x 100 (by norm_num) hrad v hv'
    have hm : v ∈ (centredPlane x) '' Metric.ball x (1 / 100 : ℝ)⁻¹ := by
      refine ⟨z, ?_, he⟩
      norm_num
      exact hz
    rw [Metric.infDist_zero_of_mem hm]
    norm_num

theorem planeComparison_local (p x y : E3) (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (hx : x ∈ Metric.ball p (100 * Δ)) (hy : y ∈ Metric.ball x 100) :
    DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap physicalPlane p x Δ 1 y = centredPlane x y := by
  have hm : y ∈ Metric.ball p (200 * Δ) := by
    have ht := dist_triangle y x p
    change dist x p < 100 * Δ at hx
    change dist y x < 100 at hy
    change dist y p < 200 * Δ
    linarith
  rw [DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap_of_mem hm, inv_one, one_smul]
  rfl

noncomputable def actualPlaneComparisonKleinerLott (p x : E3) (Δ : ℝ) (hΔ : 1 ≤ Δ)
    (hxball : x ∈ Metric.ball p (100 * Δ))
    (hx : 100 + capExampleEpsilon * transitionEnd < axisRadius x) :
    DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox x (0 : WithLp 2 (ℝ × ℝ)) (1 / 100) := by
  let K := actualPlaneKleinerLott x hx
  refine ⟨by norm_num, by norm_num,
    DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap physicalPlane p x Δ 1, ?_, ?_, ?_⟩
  · rw [planeComparison_local p x x Δ hΔ hxball (by simp)]
    exact K.basepoint
  · intro y hy z hz
    have hy' : y ∈ Metric.ball x 100 := by norm_num at hy; exact hy
    have hz' : z ∈ Metric.ball x 100 := by norm_num at hz; exact hz
    rw [planeComparison_local p x y Δ hΔ hxball hy',
      planeComparison_local p x z Δ hΔ hxball hz']
    exact K.distortion y hy z hz
  · intro v hv
    have hrad : 100 ≤ axisRadius x := by
      have hp := mul_pos capExampleEpsilon_pos transitionEnd_pos
      linarith
    have hv' : dist v 0 < 100 := by
      rw [dist_zero_right]
      norm_num at hv
      linarith
    obtain ⟨z, hz, he⟩ := centredPlane_ball_cover x 100 (by norm_num) hrad v hv'
    have hm : v ∈ (DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap physicalPlane p x Δ 1) ''
        Metric.ball x (1 / 100 : ℝ)⁻¹ := by
      refine ⟨z, ?_, ?_⟩
      · norm_num
        exact hz
      · rw [planeComparison_local p x z Δ hΔ hxball hz]
        exact he
    rw [Metric.infDist_zero_of_mem hm]
    norm_num

theorem axisRadius_infDist (x : E3) : axisRadius x = Metric.infDist x capThreeAxis := by
  exact (capExample_axis_infDist x).symm

theorem capF_le_axisRadius (x : E3) : capExampleF x ≤ axisRadius x := by
  exact capCollarHeight_le_radius capExampleEpsilon capExampleEpsilon_pos.le
    (capProductCoordinates.symm x).2

theorem internal_collar_margin (x : E3) (hx : capExampleDelta / 10 ≤ capExampleF x) :
    100 + capExampleEpsilon * transitionEnd < axisRadius x := by
  have hl := capF_le_axisRadius x
  have hp := capExampleEpsilon_pos
  have he := transitionEnd_pos
  have hm := mul_pos hp he
  unfold capExampleDelta at hx
  nlinarith

noncomputable def capCollarPlaneKleinerLott (p x : E3)
    (hxball : x ∈ Metric.ball p (100 * capExampleDelta))
    (hx : capExampleDelta / 10 ≤ capExampleF x) :
    DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox x (0 : WithLp 2 (ℝ × ℝ)) (1 / 100) :=
  actualPlaneComparisonKleinerLott p x capExampleDelta
    (by linarith [capExampleDelta_large]) hxball (internal_collar_margin x hx)

noncomputable def capCollarPlaneKleinerLottNative (p x : E3)
    (hxball : x ∈ Metric.ball p (100 * capExampleDelta))
    (hx : capExampleDelta / 10 ≤ capExampleF x) :
    @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox E3 (WithLp 2 (ℝ × ℝ))
      (capExampleMetricSpace.rescale (1 : ℝ)⁻¹ (by norm_num)) inferInstance
      x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) (1 / 100) := by
  have hm : capExampleMetricSpace.rescale (1 : ℝ)⁻¹ (by norm_num) =
      capExampleMetricSpace := by
    simp
  rw [hm]
  exact capCollarPlaneKleinerLott p x hxball hx

theorem exists_capCollarPlaneKleinerLott_native (p x : E3)
    (hxball : x ∈ Metric.ball p (100 * capExampleDelta))
    (hx : capExampleDelta / 10 ≤ capExampleF x) :
    ∃ Φ : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox E3 (WithLp 2 (ℝ × ℝ))
      (capExampleMetricSpace.rescale (1 : ℝ)⁻¹ (by norm_num)) inferInstance
      x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) (1 / 100),
    ∀ y : E3, @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.toFun E3 (WithLp 2 (ℝ × ℝ))
      (capExampleMetricSpace.rescale (1 : ℝ)⁻¹ (by norm_num)) inferInstance
      x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) (1 / 100) Φ y =
      DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap physicalPlane p x capExampleDelta 1 y := by
  have hm : capExampleMetricSpace.rescale (1 : ℝ)⁻¹ (by norm_num) =
      capExampleMetricSpace := by
    simp
  rw [hm]
  exact ⟨capCollarPlaneKleinerLott p x hxball hx, fun _ => rfl⟩

theorem capF_ray (θ : AddCircle (1 : ℝ)) (a : ℝ × ℝ)
    (ha : 0 ≤ a.2) (hend : 9 * capExampleEpsilon ≤ a.2) :
    capExampleF (planeRay θ a) = a.2 := by
  have hn : 9 ≤ ‖capRayPoint θ a.2‖ := by
    rw [capRayPoint_norm θ a.2 ha]
    exact (le_div_iff₀ capExampleEpsilon_pos).mpr hend
  simp only [capExampleF, planeRay, Diffeomorph.symm_apply_apply,
    capCollarHeight, capRadialProfile_linear hn]
  exact physicalRadius_ray θ a.2 ha

def realCollarPoint : E3 := planeRay 0 (0, capExampleDelta / 5)

theorem realCollarPoint_height : capExampleF realCollarPoint = capExampleDelta / 5 := by
  have hd : 0 < capExampleDelta := by linarith [capExampleDelta_large]
  exact capF_ray 0 (0, capExampleDelta / 5) (by positivity)
    (by linarith [capExampleDelta_height_error])

theorem realCollarPoint_nativeKleinerLott :
    Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox E3 (WithLp 2 (ℝ × ℝ))
      (capExampleMetricSpace.rescale (1 : ℝ)⁻¹ (by norm_num)) inferInstance
      realCollarPoint (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) (1 / 100)) := by
  have hd : 0 < capExampleDelta := by linarith [capExampleDelta_large]
  exact ⟨capCollarPlaneKleinerLottNative realCollarPoint realCollarPoint
    (Metric.mem_ball_self (by positivity)) (by rw [realCollarPoint_height]; linarith)⟩

end DifferentialGeometry.Geometry.Collapse

end MoveEdgeCapPlane

section MoveEdgeCoreBinding

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

omit [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z] in
theorem one_half_lt_mvfderiv_of_gradient {r : ℕ∞}
    (k : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    {F : Z → ℝ} {y : Z} {v V : TangentSpace (𝓡 2) y} {ε : ℝ} (hε : ε ≤ 1)
    (hgrad : |mvfderiv (𝓡 2) F y V + k.inner y v V| ≤ ε / 25 * Real.sqrt (k.inner y V V))
    (hVR : k.inner y V V < 2 ^ 2) (hVv : k.inner y V v < -(3 / 4)) :
    1 / 2 < mvfderiv (𝓡 2) F y V := by
  have h3 : k.inner y v V = k.inner y V v := k.symm y v V
  have h4 : Real.sqrt (k.inner y V V) < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (k.inner_self_nonneg' y V) hVR
  have h5 := abs_le.1 hgrad
  rw [h3] at h5
  have h6 : ε / 25 * Real.sqrt (k.inner y V V) ≤ 1 / 25 * 2 := by
    have h7 : 0 ≤ Real.sqrt (k.inner y V V) := Real.sqrt_nonneg _
    have h8 : ε / 25 ≤ 1 / 25 := by linarith
    nlinarith
  linarith [h5.1]

end DifferentialGeometry.Geometry.Collapse

end MoveEdgeCoreBinding

end
