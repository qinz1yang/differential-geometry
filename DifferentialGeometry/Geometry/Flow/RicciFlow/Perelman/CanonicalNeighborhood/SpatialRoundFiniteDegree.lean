module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponentVolume
public import DifferentialGeometry.Geometry.Curvature.SphericalCover

public section
public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
variable {Z : Type u} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem round_cover_with_fundamental_degree (h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z) (z₀ : Z)
    (hcc : ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04At h z (fun i : Fin 4 => ![v,w,w,v] i) =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - (h.inner z v w)^2)) :
    Finite (FundamentalGroup Z z₀) ∧
    0 < Nat.card (FundamentalGroup Z z₀) ∧
    ∃ (p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.RoundSphereThree → Z) (hp : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ p),
      Function.Surjective p ∧ IsCoveringMap p ∧
      localPullMetric h p hp = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.roundSphereThreeMetric ∧
      ∀ z : Z, {x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.RoundSphereThree | p x = z}.encard =
        (Nat.card (FundamentalGroup Z z₀) : ℕ∞) := by
  have hsec : ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Z) h z v w w v =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - h.inner z v w * h.inner z v w) := by
    intro z v w
    have hv : vec4 v w w v = (fun i : Fin 4 => ![v,w,w,v] i) := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [metricRm04StandardAt_apply,hv,hcc,sq]
  obtain ⟨p, hp, hsurj, hcover, hpull, hcard, hfinite, hpos, -⟩ :=
    exists_round_sphere_cover_and_volume_eq_of_constant_positive_sectional_curvature
      (n := 3) (M := Z) (by norm_num) h (by norm_num : (0 : ℝ) < 1/6) hsec z₀
  have heq : roundSphereMetric 3 (1/6) (by norm_num) = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.roundSphereThreeMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [roundSphereMetric, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.roundSphereThreeMetric, scaleMetric_inner, scaleMetric_inner]
    norm_num
  have hpull' : localPullMetric h p hp = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.roundSphereThreeMetric := by
    simpa only [heq] using hpull
  exact ⟨hfinite, hpos, p, hp, hsurj, hcover, hpull', hcard⟩

theorem round_volume_lower_div_fundamental_degree
    (h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z) (z₀ : Z)
    (hcc : ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04At h z (fun i : Fin 4 => ![v,w,w,v] i) =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - (h.inner z v w)^2)) :
    Finite (FundamentalGroup Z z₀) ∧ 0 < Nat.card (FundamentalGroup Z z₀) ∧
    ENNReal.ofReal ((8 * Real.sqrt 6 * Real.pi) /
      (Nat.card (FundamentalGroup Z z₀) : ℝ)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z h univ := by
  have hsec : ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Z) h z v w w v =
        (1/6 : ℝ) * (h.inner z v v * h.inner z w w - h.inner z v w * h.inner z v w) := by
    intro z v w
    have hv : vec4 v w w v = (fun i : Fin 4 => ![v,w,w,v] i) := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [metricRm04StandardAt_apply,hv,hcc,sq]
  obtain ⟨p, hp, hsurj, hcover, hpull, hcard, hfinite, hpos, hvol⟩ :=
    exists_round_sphere_cover_and_volume_eq_of_constant_positive_sectional_curvature
      (n := 3) (M := Z) (by norm_num) h (by norm_num : (0 : ℝ) < 1/6) hsec z₀
  have heq : roundSphereMetric 3 (1/6) (by norm_num) = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.roundSphereThreeMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [roundSphereMetric, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.roundSphereThreeMetric, scaleMetric_inner, scaleMetric_inner]
    norm_num
  refine ⟨hfinite, hpos, ?_⟩
  have hk : (0 : ℝ) < Nat.card (FundamentalGroup Z z₀) := by exact_mod_cast hpos
  have hk0 : (Nat.card (FundamentalGroup Z z₀) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hktop : (Nat.card (FundamentalGroup Z z₀) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hvol' : riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z h Set.univ =
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.RoundSphereThree DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.roundSphereThreeMetric Set.univ /
        Nat.card (FundamentalGroup Z z₀) := by
    simpa only [heq] using hvol
  have hbound := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ofReal_eight_sqrt_six_mul_pi_le_riemannianVolumeMeasure_roundSphereThree_univ
  rw [hvol', ENNReal.ofReal_div_of_pos hk]
  have hcast : ENNReal.ofReal (Nat.card (FundamentalGroup Z z₀) : ℝ) =
      (Nat.card (FundamentalGroup Z z₀) : ℝ≥0∞) := by simp
  rw [hcast]
  rw [ENNReal.div_le_iff' hk0 hktop, ENNReal.mul_div_cancel hk0 hktop]
  exact hbound

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem spatialRound_volume_lower_div_fundamental_degree
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M} {U : Set M}
    (D : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent g eps x U) (y₀ : U) :
    Finite (FundamentalGroup U y₀) ∧ 0 < Nat.card (FundamentalGroup U y₀) ∧
    ENNReal.ofReal ((4 * Real.sqrt 3 * Real.pi / (Nat.card (FundamentalGroup U y₀) : ℝ)) /
        (metricScalarAt g x * Real.sqrt (metricScalarAt g x))) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M g U := by
  let _ := D.topology
  let _ := D.charted
  let _ := D.smooth
  let _ := D.t2
  let _ := D.compact
  let _ := D.connected
  set Q := metricScalarAt g x
  have hQ : 0 < Q := D.Q_pos
  let e : D.Z ≃ₜ U :=
    ((Homeomorph.Set.univ D.Z).symm.trans (Homeomorph.setCongr D.source_eq.symm)).trans
      (D.map.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr D.target_eq))
  let eπ := DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv
    (e.symm y₀) y₀ (e.apply_symm_apply y₀)
  have hcard := Nat.card_congr eπ.toEquiv
  obtain ⟨_hfin,hpos,hvolZ⟩ :=
    round_volume_lower_div_fundamental_degree D.metric (e.symm y₀) D.constant_curvature
  have hfU : Finite (FundamentalGroup U y₀) := Finite.of_equiv _ eπ.toEquiv
  rw [hcard] at hpos hvolZ
  refine ⟨hfU,hpos,?_⟩
  have hsand := Neck.riemannianVolumeMeasure_image_sandwich D.metric g D.map isOpen_univ
    (by rw [D.source_eq]) isCompact_univ (subset_univ _)
    (by positivity : (0 : ℝ) < 2 * Q) (by positivity : (0 : ℝ) < 2 / Q)
    (fun y _ v => by
      have hb := (D.metric_bounds y v).1
      nlinarith)
    (fun y _ v => by
      have hb := (D.metric_bounds y v).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hQ]
      nlinarith)
  have himage : (D.map : D.Z → M) '' univ = U := by
    have h1 : (D.map : D.Z → M) '' univ = (D.map : D.Z → M) '' D.map.source := by
      rw [D.source_eq]
    exact h1.trans (D.map.toPartialEquiv.image_source_eq_target.trans D.target_eq)
  have hlower := hsand.1
  rw [himage] at hlower
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hlower
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsQ : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hsqrt : Real.sqrt ((2 * Q) ^ 3) = 2 * Real.sqrt 2 * (Q * Real.sqrt Q) := by
    have hnn : 0 ≤ 2 * Real.sqrt 2 * (Q * Real.sqrt Q) := by positivity
    rw [show (2 * Q) ^ 3 = (2 * Real.sqrt 2 * (Q * Real.sqrt Q)) ^ 2 by
      have hexp : (2 * Real.sqrt 2 * (Q * Real.sqrt Q)) ^ 2 =
          4 * Real.sqrt 2 ^ 2 * Q ^ 2 * Real.sqrt Q ^ 2 := by ring
      rw [hexp, hs2, hsQ]
      ring]
    exact Real.sqrt_sq hnn
  have hsix : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hQs : 0 < Q * Real.sqrt Q := mul_pos hQ (Real.sqrt_pos.mpr hQ)
  have hprod : ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) *
      ENNReal.ofReal ((4 * Real.sqrt 3 * Real.pi / (Nat.card (FundamentalGroup U y₀) : ℝ)) / (Q * Real.sqrt Q)) =
      ENNReal.ofReal ((8 * Real.sqrt 6 * Real.pi) / (Nat.card (FundamentalGroup U y₀) : ℝ)) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hsqrt, hsix]
    congr 1
    field_simp
    ring
  have hB0 : ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) ≠ 0 := by
    rw [hsqrt]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hchain : ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) *
      ENNReal.ofReal ((4 * Real.sqrt 3 * Real.pi / (Nat.card (FundamentalGroup U y₀) : ℝ)) / (Q * Real.sqrt Q)) ≤
      ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) * riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M g U := by
    rw [hprod]
    exact hvolZ.trans hlower
  exact (ENNReal.mul_le_mul_iff_right hB0 ENNReal.ofReal_ne_top).mp hchain

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
