module

public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Geometry.Metric.Collar.CollarMetricControl
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric

public section

set_option autoImplicit false

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal EuclideanSpace

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.Collar
open DifferentialGeometry.Geometry.Neck

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Geometry.Neck.CylinderReference.transverse_length_le (C : CylinderReference)
    (z : ℝ) {gamma : ℝ → Sphere 2} {a b : ℝ}
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) SphereModel 1 gamma (Icc a b)) :
    metricPathELength (C.metric 0) (fun s => (gamma s, z)) a b ≤
      ENNReal.ofReal (Real.sqrt 2) *
        metricPathELength (Geometry.roundMetric (E := ThreeSpace) (n := 2)) gamma a b := by
  apply Geometry.Comparison.metricPathELength_map_le
    (Geometry.roundMetric (E := ThreeSpace) (n := 2)) (C.metric 0)
    (fun y : Sphere 2 => (y, z)) (Real.sqrt_nonneg _) hgamma
    (fun _ _ => mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  intro s _hs v
  let w : TangentSpace CylinderModel (gamma s, z) := (v, (0 : ℝ))
  have hder : mfderiv SphereModel CylinderModel (fun y : Sphere 2 => (y, z)) (gamma s) v = w := by
    rw [mfderiv_prod_left]
    rfl
  have hinner : (C.metric 0).inner (gamma s, z) w w =
      2 * (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner (gamma s) v v := by
    rw [C.inner_eq 0 le_rfl, Geometry.roundMetric_inner]
    change 2 * (1 - 0) * inner ℝ (Geometry.dIncl (E := ThreeSpace) (n := 2) (gamma s) v)
      (Geometry.dIncl (E := ThreeSpace) (n := 2) (gamma s) v) + (0 : ℝ) * 0 =
      2 * inner ℝ (Geometry.dIncl (E := ThreeSpace) (n := 2) (gamma s) v)
        (Geometry.dIncl (E := ThreeSpace) (n := 2) (gamma s) v)
    ring
  rw [hder, hinner,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_roundSphere_path_length_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : Sphere 2,
      ∃ gamma : ℝ → Sphere 2, gamma 0 = x ∧ gamma 1 = y ∧
        ContMDiffOn 𝓘(ℝ, ℝ) SphereModel 1 gamma (Icc (0 : ℝ) 1) ∧
        metricPathELength (Geometry.roundMetric (E := ThreeSpace) (n := 2)) gamma 0 1 <
          ENNReal.ofReal B := by
  let h := Geometry.roundMetric (E := ThreeSpace) (n := 2)
  let : RiemannianBundle (fun x : Sphere 2 => TangentSpace SphereModel x) :=
    ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Sphere 2 => TangentSpace SphereModel x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  let p : Sphere 2 := Classical.arbitrary _
  have hfinite (x y : Sphere 2) : Manifold.riemannianEDist SphereModel x y ≠ ⊤ :=
    DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top (I := SphereModel) x y
  have hcont : Continuous (fun x : Sphere 2 => (Manifold.riemannianEDist SphereModel p x).toReal) := by
    have hc : Continuous (fun x : Sphere 2 => Manifold.riemannianEDist SphereModel p x) :=
      (DifferentialGeometry.Geometry.Exponential.continuous_riemannianEDist_to (I := SphereModel) p).congr
        (fun _ => Manifold.riemannianEDist_comm)
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ENNReal.continuousAt_toReal (hfinite p x)).comp hc.continuousAt
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 2))).bddAbove_image hcont.continuousOn
  have hradial (x : Sphere 2) : Manifold.riemannianEDist SphereModel p x ≤ ENNReal.ofReal (max B 0) := by
    rw [← ENNReal.ofReal_toReal (hfinite p x)]
    exact ENNReal.ofReal_le_ofReal ((hB ⟨x, mem_univ _, rfl⟩).trans (le_max_left B 0))
  refine ⟨2 * max B 0 + 1, by positivity, ?_⟩
  intro x y
  apply exists_lt_of_edistOf_lt h
  change Manifold.riemannianEDist SphereModel x y < _
  calc
    _ ≤ Manifold.riemannianEDist SphereModel x p + Manifold.riemannianEDist SphereModel p y :=
      Manifold.riemannianEDist_triangle
    _ = Manifold.riemannianEDist SphereModel p x + Manifold.riemannianEDist SphereModel p y := by
      rw [Manifold.riemannianEDist_comm (I := SphereModel) (x := x) (y := p)]
    _ ≤ ENNReal.ofReal (max B 0) + ENNReal.ofReal (max B 0) := add_le_add (hradial x) (hradial y)
    _ = ENNReal.ofReal (2 * max B 0) := by
      rw [two_mul, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

omit [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] in
theorem exists_transverse_shortcuts_uniform_in_manifold :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M], ∀ (C : CylinderReference) (h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
      (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
      (F : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞)
      (U : Set Cylinder) (times : Set ℝ) (order : ℕ) (eps z : ℝ),
      Neck.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 →
      0 ≤ eps → eps ≤ 1 → 0 ∈ times → U ⊆ F.source →
      (∀ y : Sphere 2, (y, z) ∈ U) → ∀ x y : Sphere 2,
      ∃ gamma : ℝ → M, gamma 0 = F (x, z) ∧ gamma 1 = F (y, z) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ F '' (univ ×ˢ ({z} : Set ℝ))) ∧
        metricPathELength (g 0) gamma 0 1 ≤ ENNReal.ofReal D := by
  obtain ⟨B, hB, hpaths⟩ := exists_roundSphere_path_length_bound
  refine ⟨2 * B, by positivity, ?_⟩
  intro M _ _ _ C h g F U times order eps z cmp hmetric heps heps1 hzero hsource hlevel x y
  obtain ⟨gamma, hstart, hend, hgamma, hlength⟩ := hpaths x y
  have hcyl : ContMDiffOn 𝓘(ℝ, ℝ) CylinderModel 1 (fun s => (gamma s, z)) (Icc (0 : ℝ) 1) :=
    hgamma.prodMk contMDiffOn_const
  have hinside : ∀ s ∈ Icc (0 : ℝ) 1, (gamma s, z) ∈ U := fun _ _ => hlevel _
  refine ⟨fun s => F (gamma s, z), by dsimp; rw [hstart], by dsimp; rw [hend], ?_, ?_, ?_⟩
  · exact (F.contMDiffOn_toFun.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by decide)).comp hcyl
      (fun s hs => hsource (hinside s hs))
  · intro s _hs
    exact ⟨(gamma s, z), ⟨mem_univ _, rfl⟩, rfl⟩
  · have hupper := (collar_pathELength_bounds C g F cmp hmetric heps hzero hsource hcyl hinside).2
    have htransverse := C.transverse_length_le z hgamma
    have hsqrt : ENNReal.ofReal (Real.sqrt (1 + eps)) ≤ ENNReal.ofReal (Real.sqrt 2) :=
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))
    calc
      _ ≤ _ := hupper
      _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          (ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal B) :=
        mul_le_mul' hsqrt (htransverse.trans (mul_le_mul' le_rfl hlength.le))
      _ = ENNReal.ofReal (2 * B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← pow_two,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by norm_num)]

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric.Collar

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

theorem exists_uniform_transverse_shortcuts :
    ∃ D : ℝ, 0 < D ∧ ∀ (C : CylinderReference) (h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
      (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
      (F : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞)
      (U : Set Cylinder) (times : Set ℝ) (order : ℕ) (eps z : ℝ),
      Neck.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 →
      0 ≤ eps → eps ≤ 1 → 0 ∈ times → U ⊆ F.source →
      (∀ y : Sphere 2, (y, z) ∈ U) → ∀ x y : Sphere 2,
      ∃ gamma : ℝ → M, gamma 0 = F (x, z) ∧ gamma 1 = F (y, z) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ F '' (univ ×ˢ ({z} : Set ℝ))) ∧
        metricPathELength (g 0) gamma 0 1 ≤ ENNReal.ofReal D := by
  obtain ⟨D, hD, hshortcuts⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_transverse_shortcuts_uniform_in_manifold
  exact ⟨D, hD, hshortcuts M⟩

end DifferentialGeometry.Geometry.Metric.Collar
