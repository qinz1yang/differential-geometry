module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudPlaneCoherence
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageFirstPruning
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageFirstTest

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Packets

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem exists_approximating_plane_at_circle_centre
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (Φ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : ∀ x ∈ ball j.1 (200 * ρ j.1),
      ‖cgpCircleCoord P.toLocalChartFamily j.1 ((Set.Finite.mem_toFinset _).mp j.2) x‖ ≤ 8 →
      ‖(ρ j.1)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x -
          Φ (cgpCircleCoord P.toLocalChartFamily j.1 ((Set.Finite.mem_toFinset _).mp j.2) x)‖ <
        eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w -
            fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily j.1
              ((Set.Finite.mem_toFinset _).mp j.2) x)
              (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j.1
                ((Set.Finite.mem_toFinset _).mp j.2)) x w)‖ ≤
          eg * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner x w w))
    (hprune : ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      ρ (cgpMarkerCentre P.toLocalChartFamily a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (fderiv ℝ Φ u v) = 0)
    {p : X} (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hηp : ‖cgpCircleCoord P.toLocalChartFamily j.1 ((Set.Finite.mem_toFinset _).mp j.2) p‖ ≤
      7) {x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpGlobalMap P.toLocalChartFamily P.zero p = x) :
    ∃ W : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      Module.finrank ℝ W = 2 ∧
      hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
          circleCloudSet P.toLocalChartFamily P.zero 8 ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / Γ))
        ((AffineSubspace.mk' x W :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / Γ)) ≤
        ENNReal.ofReal (Γ * DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x) ∧
      (∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
      let Pq := W.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpGlobalMap P.toLocalChartFamily P.zero) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
          (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
        ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
          ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
          W ≤ LinearMap.ker ((blockMarkerCLM
            (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (cgpMarkerTag P.toLocalChartFamily P.zero a) :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  subst hpx
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hC : 0 < tcpGraphConst := lt_of_lt_of_le one_pos one_le_tcpGraphConst
  have hsm2 : ContDiff ℝ 2 Φ := hsm.of_le (by simp)
  have hpoint := firstCloud_point P hΛ hΛ200 hj j rfl Φ hsm2 hown (fun a => (hb a).2) hΓ hΓ1 hsg
    hsgΓ hC hsgC heg hegΓ (fun y hy hyη => (hTG y hy hyη).1) hp hηp
  have hrank := fun q (hq : cgpGlobalMap P.toLocalChartFamily P.zero q =
      cgpGlobalMap P.toLocalChartFamily P.zero p) =>
    firstCloud_rank_point P hβ hγβ hj j rfl Φ hsm2 hown (fun a => (hb a).1) heg1
      (fun y hy hyη => (hTG y hy hyη).2) hp hηp hq
  refine ⟨_, hpoint.1, hpoint.2, ⟨j, hrank⟩, fun q hq a ha => ?_⟩
  have hfm := firstCloud_full_marker P hj j rfl hp (le_trans hηp (by norm_num)) hq
  have hsc := scale_mem_of_dist_lt P.lipschitz_scale hΛ (hρ j.1) (mem_ball.mp hfm.1) hΛ200
  have hrj := hρ j.1
  have hsa : ρ (cgpMarkerCentre P.toLocalChartFamily a) ≤ ρ j.1 / 2 := by linarith [hsc.2]
  intro w hw
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
  rw [LinearMap.mem_ker]
  exact hprune a hsa _ u

theorem exists_approximating_plane_of_mem_circle_slab_image
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100)
    (hTCP : ∀ i (hi : i ∈ P.circle.centres),
      ∃ Φ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiff ℝ ∞ Φ ∧
        (∀ j : P.circle.finite_centres.toFinset, j.1 = i → ∀ a,
          Φ a (.inl j) = WithLp.toLp 2 (a, 1)) ∧
        (∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst) ∧
        (∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x‖ ≤ 8 →
          ‖(ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x -
              Φ (cgpCircleCoord P.toLocalChartFamily i hi x)‖ < eg ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w -
                fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi x)
                  (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
              eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
          ρ (cgpMarkerCentre P.toLocalChartFamily a) ≤ ρ i / 2 → ∀ u v,
          blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (fderiv ℝ Φ u v) = 0)
    {x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7) :
    ∃ W : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      Module.finrank ℝ W = 2 ∧
      hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
          circleCloudSet P.toLocalChartFamily P.zero 8 ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / Γ))
        ((AffineSubspace.mk' x W :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / Γ)) ≤
        ENNReal.ofReal (Γ * DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x) ∧
      (∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
      let Pq := W.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpGlobalMap P.toLocalChartFamily P.zero) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
          (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
        ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
          ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
          W ≤ LinearMap.ker ((blockMarkerCLM
            (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (cgpMarkerTag P.toLocalChartFamily P.zero a) :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  refine Exists.elim hx (fun p hp => ?_)
  refine Exists.elim hp.1 (fun j hj' => ?_)
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  refine Exists.elim (hTCP j.1 hj) (fun Φ hΦ => ?_)
  exact exists_approximating_plane_at_circle_centre P hΛ hΛ200 hβ hγβ hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ j Φ hΦ.1
    (hΦ.2.1 j rfl) hΦ.2.2.1 hΦ.2.2.2.1 hΦ.2.2.2.2 hj'.1 hj'.2 hp.2

theorem exists_approximating_plane_field_on_circle_slab_image
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100)
    (hTCP : ∀ i (hi : i ∈ P.circle.centres),
      ∃ Φ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiff ℝ ∞ Φ ∧
        (∀ j : P.circle.finite_centres.toFinset, j.1 = i → ∀ a,
          Φ a (.inl j) = WithLp.toLp 2 (a, 1)) ∧
        (∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst) ∧
        (∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x‖ ≤ 8 →
          ‖(ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x -
              Φ (cgpCircleCoord P.toLocalChartFamily i hi x)‖ < eg ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w -
                fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi x)
                  (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
              eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
          ρ (cgpMarkerCentre P.toLocalChartFamily a) ≤ ρ i / 2 → ∀ u v,
          blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (fderiv ℝ Φ u v) = 0) :
    ∃ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
        Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      (∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        Module.finrank ℝ (plane x) = 2) ∧
      (∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
            circleCloudSet P.toLocalChartFamily P.zero 8 ∩
            ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / Γ))
          ((AffineSubspace.mk' x (plane x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / Γ)) ≤
          ENNReal.ofReal (Γ * DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)) ∧
      (∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
        ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
        let Pq := (plane x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (cgpGlobalMap P.toLocalChartFamily P.zero) q)
        Function.Surjective Pq ∧
        (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
        (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
          1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
        ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
        ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
          ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
          plane x ≤ LinearMap.ker ((blockMarkerCLM
            (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (cgpMarkerTag P.toLocalChartFamily P.zero a) :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  have hpt := fun x (hx : x ∈ cgpGlobalMap P.toLocalChartFamily P.zero ''
      circleCloudSet P.toLocalChartFamily P.zero 7) =>
    exists_approximating_plane_of_mem_circle_slab_image P hΛ hΛ200 hβ hγβ hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ hTCP hx
  choose! plane hplane using hpt
  exact ⟨plane, fun x hx => (hplane x hx).1, fun x hx => (hplane x hx).2.1,
    fun x hx => (hplane x hx).2.2.1, fun x hx => (hplane x hx).2.2.2⟩

end Packets

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem exists_approximating_rank_two_plane_field_on_cloud {ν Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 200) (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg)
    (heg1 : eg < 1 / 100) (hegΓ : eg < Γ * sg / 100) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θ : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θ ∧
    θ < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
        e T V vs ζ Λz),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
      b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ →
      ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      1000 * tcpGraphConst * Δ * Λ < eg →
      ∃ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
          Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
          Module.finrank ℝ (plane x) = gafStageDim 0 ∧
            plane x ≤ gafStageQ P.toLocalChartFamily P.zero 0) ∧
        (∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
          (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
            cgpProjMap P.toLocalChartFamily P.zero
              (gafStageTags P.toLocalChartFamily P.zero 0) (sel x) = x) →
          ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
            hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩
                ball x (sg * ρ (sel x) / Γ))
              ((AffineSubspace.mk' x (plane x) :
                  Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) ∧
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
          ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
          ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
          let Pq := (plane x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (cgpGlobalMap P.toLocalChartFamily P.zero) q)
          Function.Surjective Pq ∧
          (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
              (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
          (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
            1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
          ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
        ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
            x →
          ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
            ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
            plane x ≤ LinearMap.ker ((blockMarkerCLM
              (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (cgpMarkerTag P.toLocalChartFamily P.zero a) :
                DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θ, hη₂, hγ₀, hηc, hθ, hθ1, hrow⟩ := exists_c1_model_graph_of_circle_centre heg heg1 hν hν1
  refine ⟨σ, hσ, hσ1, min η₂ (1 / 10000000), min γ₀ (1 / 20), ηc, θ, lt_min hη₂ (by norm_num),
    lt_min hγ₀ (by norm_num), hηc, hθ, hθ1, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, h⟩ := hrow Δ hΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    h26 h27 h28 h29 h30 h31
  have hTCP := h P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    (h16.trans (min_le_left _ _)) (h17.trans (min_le_left _ _)) h18
    (h19.trans (min_le_left _ _)) h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  have hnum := firstCloud_numbers hΔ h1 h4 (h17.trans (min_le_right _ _))
    (h16.trans (min_le_right _ _))
  have hΔ1 : 1 ≤ Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith
  have hTCP' := pruned P.toLocalChartAtlas hΔ1 h1 hsmall hnum.1 hTCP
  have hT := exists_approximating_plane_field_on_circle_slab_image P.toLocalChartAtlas h1 hnum.1 (h16.trans (min_le_right _ _))
    hnum.2 hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ hTCP'
  refine hT.elim fun plane hp => ?_
  have hconv := first_cloud_plane_field_of_rank_and_hausdorff P.toLocalChartFamily P.zero plane hsg.le hp.1 hp.2.1
  refine ⟨plane, hconv.1, hconv.2, fun x hx => ?_, fun x hx q hq a ha => ?_⟩
  · rw [gafCloud_zero] at hx
    exact hp.2.2.1 x hx
  · rw [gafCloud_zero] at hx
    have hq' : cgpGlobalMap P.toLocalChartFamily P.zero q = x := by
      rw [← cgpProjMap_univ P.toLocalChartFamily P.zero]
      exact hq
    exact hp.2.2.2 x hx q hq' a ha

section CloudPlaneCoherenceApplications

open _root_.Set _root_.Function _root_.Metric _root_.Bundle _root_.Manifold _root_.Filter
open scoped _root_.ContDiff _root_.Manifold _root_.Topology

private theorem smallness_of_ds {bb δc : ℝ} (hbb : 1 ≤ bb) (hδ : 0 < δc)
    (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1))))) :
    δc < min (1 / (4 * (5 / 3)))
      (min (1 / (2 * (128 * bb * (5 / 3) + 3))) (1 / (4 * (5 / 3 + 1)))) := by
  have h1 := hds.trans (min_le_left _ _)
  have h2 := (hds.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 := (hds.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpos : 0 < 128 * bb * (5 / 3) + 3 := by positivity
  refine lt_min (h1.trans_lt (by norm_num)) (lt_min (h2.trans_lt ?_) (h3.trans_lt (by norm_num)))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem first_cloud_normal_coherence
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {bb sg δc : ℝ} (hbb : 1 ≤ bb) (hsg : 0 < sg) (hbsg : 128 * bb * sg ≤ 1 / 5)
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hdim : ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero ''
        circleCloudSet P.toLocalChartFamily P.zero 7,
      Module.finrank ℝ (plane x) = 2)
    (hδ : 0 < δc) (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))))
    (hcloud : ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero ''
        circleCloudSet P.toLocalChartFamily P.zero 7,
      hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
          circleCloudSet P.toLocalChartFamily P.zero 8 ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc))
        ((AffineSubspace.mk' x (plane x) :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc)) ≤
        ENNReal.ofReal (δc * DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)) :
    ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
      ∀ y ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
      dist y x ≤ 128 * bb * max (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)
        (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg y) →
      ‖(plane x)ᗮ.starProjection (y - x)‖ ≤
          δc * DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x ∧
        ‖(plane x)ᗮ.starProjection - (plane y)ᗮ.starProjection‖ ≤ 16 * δc := by
  intro x hx y hy hd
  have h := first_cloud P.toLocalChartFamily P.zero (L' := 128 * bb) (by linarith) hsg
    hbsg plane hdim hδ (smallness_of_ds hbb hδ hds) hcloud x hx y hy hd
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

end CloudPlaneCoherenceApplications

end DifferentialGeometry.Geometry.Collapse
