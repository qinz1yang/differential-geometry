module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponentVolume
public import DifferentialGeometry.Geometry.Curvature.SphericalCover

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
universe u
variable {Z : Type u} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem round_cover_with_fundamental_degree (h : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel Z) (z₀ : Z)
    (hcc : ∀ z (v w : TangentSpace Topology.Manifold.ThreeSpaceModel z),
      metricRm04At h z (fun i : Fin 4 => ![v,w,w,v] i) =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - (h.inner z v w)^2)) :
    Finite (FundamentalGroup Z z₀) ∧
    0 < Nat.card (FundamentalGroup Z z₀) ∧
    ∃ (p : Neck.RoundSphereThree → Z) (hp : IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ p),
      Function.Surjective p ∧ IsCoveringMap p ∧
      localPullMetric h p hp = Neck.roundSphereThreeMetric ∧
      ∀ z : Z, {x : Neck.RoundSphereThree | p x = z}.encard =
        (Nat.card (FundamentalGroup Z z₀) : ℕ∞) := by
  have hsec : ∀ z (v w : TangentSpace Topology.Manifold.ThreeSpaceModel z),
      metricRm04StandardAt (I := Topology.Manifold.ThreeSpaceModel) (M := Z) h z v w w v =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - h.inner z v w * h.inner z v w) := by
    intro z v w
    have hv : vec4 v w w v = (fun i : Fin 4 => ![v,w,w,v] i) := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [metricRm04StandardAt_apply,hv,hcc,sq]
  obtain ⟨p, hp, hsurj, hcover, hpull, hcard, hfinite, hpos, -⟩ :=
    exists_round_sphere_cover_and_volume_eq_of_constant_positive_sectional_curvature
      (n := 3) (M := Z) (by norm_num) h (by norm_num : (0 : ℝ) < 1/6) hsec z₀
  have heq : roundSphereMetric 3 (1/6) (by norm_num) = Neck.roundSphereThreeMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [roundSphereMetric, Neck.roundSphereThreeMetric, scaleMetric_inner, scaleMetric_inner]
    norm_num
  have hpull' : localPullMetric h p hp = Neck.roundSphereThreeMetric := by
    simpa only [heq] using hpull
  exact ⟨hfinite, hpos, p, hp, hsurj, hcover, hpull', hcard⟩

theorem round_volume_lower_div_fundamental_degree
    (h : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel Z) (z₀ : Z)
    (hcc : ∀ z (v w : TangentSpace Topology.Manifold.ThreeSpaceModel z),
      metricRm04At h z (fun i : Fin 4 => ![v,w,w,v] i) =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - (h.inner z v w)^2)) :
    Finite (FundamentalGroup Z z₀) ∧ 0 < Nat.card (FundamentalGroup Z z₀) ∧
    ENNReal.ofReal ((8 * Real.sqrt 6 * Real.pi) /
      (Nat.card (FundamentalGroup Z z₀) : ℝ)) ≤
      riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel Z h univ := by
  have hsec : ∀ z (v w : TangentSpace Topology.Manifold.ThreeSpaceModel z),
      metricRm04StandardAt (I := Topology.Manifold.ThreeSpaceModel) (M := Z) h z v w w v =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - h.inner z v w * h.inner z v w) := by
    intro z v w
    have hv : vec4 v w w v = (fun i : Fin 4 => ![v,w,w,v] i) := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [metricRm04StandardAt_apply,hv,hcc,sq]
  obtain ⟨p, hp, hsurj, hcover, hpull, hcard, hfinite, hpos, hvol⟩ :=
    exists_round_sphere_cover_and_volume_eq_of_constant_positive_sectional_curvature
      (n := 3) (M := Z) (by norm_num) h (by norm_num : (0 : ℝ) < 1/6) hsec z₀
  have heq : roundSphereMetric 3 (1/6) (by norm_num) = Neck.roundSphereThreeMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [roundSphereMetric, Neck.roundSphereThreeMetric, scaleMetric_inner, scaleMetric_inner]
    norm_num
  refine ⟨hfinite, hpos, ?_⟩
  have hk : (0 : ℝ) < Nat.card (FundamentalGroup Z z₀) := by exact_mod_cast hpos
  have hk0 : (Nat.card (FundamentalGroup Z z₀) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hktop : (Nat.card (FundamentalGroup Z z₀) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hvol' : riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel Z h Set.univ =
      riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel Neck.RoundSphereThree Neck.roundSphereThreeMetric Set.univ /
        Nat.card (FundamentalGroup Z z₀) := by
    simpa only [heq] using hvol
  have hbound := ofReal_eight_sqrt_six_mul_pi_le_riemannianVolumeMeasure_roundSphereThree_univ
  rw [hvol', ENNReal.ofReal_div_of_pos hk]
  have hcast : ENNReal.ofReal (Nat.card (FundamentalGroup Z z₀) : ℝ) =
      (Nat.card (FundamentalGroup Z z₀) : ℝ≥0∞) := by simp
  rw [hcast]
  rw [ENNReal.div_le_iff' hk0 hktop, ENNReal.mul_div_cancel hk0 hktop]
  exact hbound

end DifferentialGeometry.RicciFlow.Surgery
