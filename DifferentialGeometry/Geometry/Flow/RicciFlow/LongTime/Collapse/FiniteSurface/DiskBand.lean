module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.DistanceLevelCircle
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceTopology
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.LipschitzHittingTimeBinding
public import DifferentialGeometry.Geometry.Curvature.Surface.FlatTorusTranslation
public import DifferentialGeometry.Topology.Surface.Recognition.JordanDomainDisk
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.HittingTime
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.ClosedBall.UnitDisk
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Surface.Recognition.CircleOpenMap
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface.SurfaceTypes

open DifferentialGeometry.Geometry.Comparison.FiniteSoul
open DifferentialGeometry.Geometry.Collapse

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Surface
open DifferentialGeometry.Geometry.Comparison.FiniteSoul

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section Kernels

variable {X : Type*} [TopologicalSpace X]

end Kernels

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

theorem finiteSurface_sphere_connected_and_closedBall_disk (o : ManifoldOrientation (𝓡 2) Z 2) {r : ℕ∞}
    (k : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : Z) (w : TangentSpace (𝓡 2) x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (k.inner x w w)))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w)
    {z₀ : Z} {q : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 24000000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 9) :
    IsConnected (sphere z₀ a) ∧ ∃ e : Disk 2 → Z, IsClosedEmbedding e ∧
      range e = closedBall z₀ a ∧ e '' diskSphere 2 = sphere z₀ a := by
  have : NeZero (Module.finrank ℝ E2) := ⟨by simp⟩
  have : ProperSpace Z := Manifold.properSpace_of_isRiemannianManifold (𝓡 2)
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have hdim : Module.finrank ℝ E2 = 2 := by simp
  obtain ⟨hfr, hpc, c, hc, hinj, hrange⟩ :=
    sphere_jordan_of_farPoint k hr2 hnorm hK hdim hδ hδ' hq0 hqnn hdist hdense ha
  refine ⟨hpc.isConnected, ?_⟩
  have hD : IsCompact (closedBall z₀ a) := isCompact_closedBall z₀ a
  have hint : (interior (closedBall z₀ a)).Nonempty :=
    ⟨z₀, ball_subset_interior_closedBall (mem_ball_self (by linarith [ha.1]))⟩
  have hfr' : frontier (closedBall z₀ a) = range c := by rw [hfr, hrange]
  rw [← hrange]
  rcases finiteSurface_types o k hr hnorm hK with ⟨-, hS | ⟨hT, -⟩⟩ | ⟨-, hP | hC⟩
  · obtain ⟨Φ⟩ := hS
    exact exists_disk_of_homeomorph_recognition Φ.toHomeomorph
      (fun D' hD' hint' c' hc' hinj' hfr'' =>
        exists_disk_of_jordan_frontier_sphereTwo hD' hint' hc' hinj' hfr'') hD hint hc hinj hfr'
  · exfalso
    obtain ⟨Φ⟩ := hT
    obtain ⟨u, -, hiso, hz⟩ := exists_farPoint_unit_speed_segment k hr2 hnorm (by linarith) hq0 hqnn hdist
      hdense
    exact Bundle.ContMDiffRiemannianMetric.false_of_nonneg_sectionalCurvature_torus_of_almost_isometry_on_ball hdim k
      (Analysis.two_le_coe_add_one_of_three_le hr) hnorm Φ.symm hK hq0 hqnn hdist (by linarith)
      (γ := fun t => k.expMap (⟨z₀, t • u⟩ : TangentBundle (𝓡 2) Z)) hz
      (fun t ht t' ht' => hiso t ⟨ht.1, by linarith [ht.2]⟩ t' ⟨ht'.1, by linarith [ht'.2]⟩)
  · obtain ⟨φ⟩ := hP
    exact exists_disk_of_homeomorph_recognition φ
      (fun D' hD' hint' c' hc' hinj' hfr'' =>
        exists_disk_of_jordan_frontier_plane_core hD' hint' hc' hinj' hfr'') hD hint hc hinj hfr'
  · obtain ⟨φ⟩ := hC
    exact exists_disk_of_homeomorph_recognition
      (φ.trans ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl ℝ)))
      (fun D' hD' hint' c' hc' hinj' hfr'' =>
        exists_disk_of_jordan_frontier_cylinder hD' hint' hc' hinj' hfr'') hD hint hc hinj hfr'

theorem finiteSurface_disk_band (o : ManifoldOrientation (𝓡 2) Z 2) {r : ℕ∞}
    (k : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : Z) (w : TangentSpace (𝓡 2) x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (k.inner x w w)))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w)
    {z₀ : Z} {q : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 24000000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) :
    (∀ x, 1 / 2 ≤ dist z₀ x → dist z₀ x ≤ 37 / 4 →
      ∀ v ∈ k.finiteMinimizingDirectionsTo ({z₀} : Set Z) x,
        ∀ v' ∈ k.finiteMinimizingDirectionsTo ({z₀} : Set Z) x,
          Real.sqrt (k.inner x ((v : E2) - v') ((v : E2) - v')) < 2 * Real.sqrt (600 * δ)) ∧
    (∃ V : (x : Z) → TangentSpace (𝓡 2) x,
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) Z)) ∧
      (∀ x, k.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ O : Set Z, IsOpen O ∧
        (fun x => infDist x ({z₀} : Set Z)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4) ⊆ O ∧
        (∀ x ∈ O, ∀ u ∈ k.finiteMinimizingDirectionsTo ({z₀} : Set Z) x,
          k.inner x (V x) u < -(3 / 4)) ∧
      ∃ Φ : ℝ → Z → Z,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × Z => Φ q.1 q.2) ∧
        (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
        (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => Φ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
        LocallyLipschitzOn
          (((fun x => infDist x ({z₀} : Set Z)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4)) ×ˢ
            Icc (1 / 2 : ℝ) (37 / 4))
          (fun p : Z × ℝ => Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set Z)) p.1 p.2) ∧
        ∀ a ∈ Icc (1 : ℝ) 9, ∀ b ∈ Icc (1 : ℝ) 9,
          ∃ h : {x : Z // infDist x ({z₀} : Set Z) = a} ≃ₜ {x : Z // infDist x ({z₀} : Set Z) = b},
            ∀ x, (h x : Z) = Φ (Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set Z)) x b) x) ∧
    ∀ a ∈ Icc (1 : ℝ) 9, IsConnected (sphere z₀ a) ∧ ∃ e : Disk 2 → Z, IsClosedEmbedding e ∧
      range e = closedBall z₀ a ∧ e '' diskSphere 2 = sphere z₀ a := by
  have : NeZero (Module.finrank ℝ E2) := ⟨by simp⟩
  have : ProperSpace Z := Manifold.properSpace_of_isRiemannianManifold (𝓡 2)
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have hδ1 : δ ≤ 1 / 9600 := hδ'.trans (by norm_num)
  refine ⟨fun x hx₁ hx₂ v hv v' hv' => sqrt_inner_sub_lt_of_farPoint_band k hr2 hnorm hK hδ
    (by linarith) hq0 hqnn hdist hdense hx₁ hx₂ hv hv', ?_,
    fun a ha => finiteSurface_sphere_connected_and_closedBall_disk o k hr hnorm hK hδ hδ' hq0 hqnn hdist hdense ha⟩
  obtain ⟨V, hV, hVR, O, hO, hAO, hOout, Φ, hΦ, hΦ0, hΦadd, hder, hrate, hcont, -⟩ :=
    exists_outward_field_of_farPoint k hr2 hnorm hK hδ hδ1 hq0 hqnn hdist hdense
  have hUo : IsOpen (O ∩ ({z₀} : Set Z)ᶜ) := hO.inter isClosed_singleton.isOpen_compl
  have hbandU : (fun x => infDist x ({z₀} : Set Z)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4) ⊆
      O ∩ ({z₀} : Set Z)ᶜ := fun x hx => ⟨hAO hx, fun hxz => by
    have h0 : infDist x ({z₀} : Set Z) = 0 := infDist_zero_of_mem hxz
    have : (1 / 2 : ℝ) ≤ infDist x ({z₀} : Set Z) := hx.1
    linarith⟩
  have hΦ1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) 1 (fun q : ℝ × Z => Φ q.1 q.2) :=
    hΦ.of_le (by exact_mod_cast le_top)
  refine ⟨V, hV, hVR, O, hO, hAO, hOout, Φ, hΦ, hΦ0, hΦadd, hder,
    locallyLipschitzOn_infDist_hittingTime k hr2 hnorm {z₀} hΦ1 hΦ0 hΦadd hUo (by norm_num) hbandU
      hrate, fun a ha b hb => ?_⟩
  exact exists_homeomorph_level_of_hittingTime hΦ.continuous hΦ0 hΦadd (continuous_infDist_pt _)
    hUo (by norm_num : (0 : ℝ) < 3 / 4) hbandU hrate hcont
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface
