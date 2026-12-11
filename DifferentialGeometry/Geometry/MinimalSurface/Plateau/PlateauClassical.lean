module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ComponentDifferential
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ComponentHarmonic
public import DifferentialGeometry.Geometry.Measure.Area.OpenTarget
public import DifferentialGeometry.Geometry.HarmonicMap.Closure
public import DifferentialGeometry.Geometry.HarmonicMap.DiskBoundaryRegularity
public import DifferentialGeometry.Geometry.Metric.UniformCharts
public import DifferentialGeometry.Topology.Connected.Component
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauClassical.Defs

public section

noncomputable section
open DifferentialGeometry.Geometry.Measure.LipschitzDisk

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [FiniteDimensional ℝ E] [CompleteSpace E]

private theorem closedCube_subset_closedBall_finrank (n : ℕ) (hn : 1 ≤ n) :
    PlateauClassical.closedCube n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (n : ℝ) := by
  intro y hy
  rw [EuclideanSpace.closedBall_zero_eq (n : ℝ) (by positivity)]
  change ∑ i : Fin n, y i ^ 2 ≤ (n : ℝ) ^ 2
  have h1 : ∑ i : Fin n, y i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have := abs_le.mp (hy i)
    nlinarith
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private theorem openCube_subset_closedCube (n : ℕ) : PlateauClassical.openCube n ⊆ PlateauClassical.closedCube n :=
  fun _ hy i => (hy i).le

omit [CompleteSpace E] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem compact_homogeneous_regularity
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    (g : SmoothRiemannianMetric I Q) (n : ℕ) (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = n) :
    ∃ d : MetricSpace Q,
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Q) ∧
      (∀ p q : Q, @edist Q d.toEDist p q = riemannianEDistOf g p q) ∧
      @CompleteSpace Q d.toUniformSpace ∧
      Nonempty (PlateauClassical.HomogeneousCoordinates g n) := by
  have hT3 : T3Space Q := inferInstance
  let : T3Space Q := hT3
  let : RiemannianBundle (TangentSpace I : Q → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : Q → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace Q := EMetricSpace.ofRiemannianMetric I Q
  have hfin : ∀ p q : Q, edist p q ≠ ⊤ := fun p q =>
    DifferentialGeometry.Topology.Connected.edist_ne_top_of_preconnected p q
  have hcomplete : @CompleteSpace Q (EMetricSpace.toMetricSpace hfin).toUniformSpace :=
    (DifferentialGeometry.RiemannianMetricComplete.of_compact (I := I) g).complete
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let : Nonempty c.Q := ⟨c.equiv (Classical.arbitrary Q)⟩
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm
  let V := EuclideanSpace ℝ (Fin n)
  let e : V ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin]; exact hdim.symm)
  obtain ⟨m, A, hm, hmA, ψ, hψ, hC⟩ :=
    DifferentialGeometry.Geometry.exists_uniform_metric_charts g' e (n : ℝ)
      (fun i : Fin n => EuclideanSpace.single i 1)
  have hcube : PlateauClassical.closedCube n ⊆ Metric.closedBall (0 : V) (n : ℝ) :=
    closedCube_subset_closedBall_finrank n hn
  let chart : Q → OpenPartialHomeomorph V Q := fun p =>
    (ψ (Φ p)).trans (Φ.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hchart (p : Q) : (chart p : V → Q) = Φ.symm ∘ (ψ (Φ p)) :=
    OpenPartialHomeomorph.coe_trans _ _
  have hpt (p : Q) (y : V) : (chart p) y = Φ.symm ((ψ (Φ p)) y) := by
    rw [hchart p]
    rfl
  have hsrc (p : Q) : PlateauClassical.closedCube n ⊆ (chart p).source := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(hψ (Φ p)).1 (hcube hy), by simp⟩
  have hsmooth (p : Q) :
      ContMDiffOn 𝓘(ℝ, V) I ∞ (chart p) (chart p).source := by
    have h1 : ContMDiffOn 𝓘(ℝ, V) I ∞ (Φ.symm ∘ (ψ (Φ p))) (ψ (Φ p)).source :=
      (Diffeomorph.contMDiff Φ.symm).comp_contMDiffOn (hψ (Φ p)).2.2.1
    rw [hchart p, OpenPartialHomeomorph.trans_source]
    simp only [Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    exact h1
  have hdiff (p : Q) (z : V) (hz : z ∈ (ψ (Φ p)).source) :
      MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) z :=
    (((hψ (Φ p)).2.2.1 z hz).contMDiffAt ((ψ (Φ p)).open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hdΦ (z : c.Q) : MDifferentiableAt 𝓘(ℝ, E) I (Φ.symm : c.Q → Q) z :=
    (Diffeomorph.mdifferentiable Φ.symm (by simp)) z
  have hchain (p : Q) {y : V} (hy : y ∈ (ψ (Φ p)).source) :
      mfderiv 𝓘(ℝ, V) I (chart p) y =
        (mfderiv 𝓘(ℝ, E) I (Φ.symm : c.Q → Q) ((ψ (Φ p)) y)).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y) := by
    rw [hchart p]
    exact mfderiv_comp y (hdΦ ((ψ (Φ p)) y)) (hdiff p y hy)
  have hmfv (p : Q) {y : V} (hy : y ∈ (ψ (Φ p)).source) (v : V) :
      mfderiv 𝓘(ℝ, V) I (chart p) y v =
        mfderiv 𝓘(ℝ, E) I (Φ.symm : c.Q → Q) ((ψ (Φ p)) y)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y v) := by
    erw [hchain p hy]
    rfl
  have hsymm (p : Q) :
      ContMDiffOn I 𝓘(ℝ, V) ∞ (chart p).symm (chart p).target := by
    have h1 : ContMDiffOn I 𝓘(ℝ, V) ∞ ((ψ (Φ p)).symm ∘ (Φ : Q → c.Q))
        (Φ ⁻¹' (ψ (Φ p)).target) :=
      ContMDiffOn.comp (I' := 𝓘(ℝ, E)) (hψ (Φ p)).2.2.2.1
        ((Diffeomorph.contMDiff Φ).contMDiffOn) (fun _ hy => hy)
    have h2 : ((chart p).symm : Q → V) = (ψ (Φ p)).symm ∘ (Φ : Q → c.Q) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
      ext y
      simp [Homeomorph.toOpenPartialHomeomorph_apply]
    have h3 : (Φ.symm.toHomeomorph.toOpenPartialHomeomorph).symm ⁻¹' (ψ (Φ p)).target
        = Φ ⁻¹' (ψ (Φ p)).target := by
      congr 1
    rw [h2, OpenPartialHomeomorph.trans_target]
    rw [h3]
    simp only [Homeomorph.toOpenPartialHomeomorph_target, univ_inter]
    exact h1
  let atPoint : Q → PlateauClassical.CubeChart (I := I) (Q := Q) n := fun p => {
    chart := chart p
    closedCube_subset_source := hsrc p
    smooth := hsmooth p
    smooth_inverse := hsymm p }
  have hident (p : Q) {y : V} (hy : y ∈ (chart p).source) (v w : V) :
      (atPoint p).pullMetric g y v w
        = g'.inner ((ψ (Φ p)) y)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y v)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y w) := by
    have hys : y ∈ (ψ (Φ p)).source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.1
    have hpb := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (g := g) (Φ := Φ.symm)
      ((ψ (Φ p)) y)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y w)
    unfold PlateauClassical.CubeChart.pullMetric
    erw [hmfv p hys v, hmfv p hys w, hpt p y]
    exact hpb.symm
  refine ⟨EMetricSpace.toMetricSpace hfin, rfl, ?_, hcomplete, ?_⟩
  · intro p q
    rfl
  · refine ⟨{
      atPoint := atPoint
      centered := ?_
      lowerBound := m
      upperBound := A
      lower_pos := hm
      lower_le_upper := hmA
      ellipticity := ?_
      derivative_bounds := ?_ }⟩
    · intro p
      rw [OpenPartialHomeomorph.trans_apply, (hψ (Φ p)).2.1]
      simp [Diffeomorph.symm_apply_apply]
    · intro p y hy v
      have hys : y ∈ (chart p).source := hsrc p (openCube_subset_closedCube n hy)
      rw [hident p hys v v]
      exact (hψ (Φ p)).2.2.2.2 y (hcube (openCube_subset_closedCube n hy)) v
    · intro k
      obtain ⟨C, hC0, hCb⟩ := hC k
      refine ⟨C, hC0, fun p y hy i j => ?_⟩
      have hys : y ∈ (chart p).source := hsrc p hy
      have hfun : (fun z => (atPoint p).pullMetric g z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))
          =ᶠ[𝓝 y] (fun z => g'.inner (ψ (Φ p) z)
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) z (EuclideanSpace.single i 1))
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) z (EuclideanSpace.single j 1))) := by
        filter_upwards [((chart p).open_source.mem_nhds hys)] with z hz
        exact hident p hz _ _
      have hiter := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hfun k).eq_of_nhds
      rw [hiter]
      exact hCb (Φ p) i j y (hcube hy)

omit [CompleteSpace E] in
theorem finite_lipschitz_spanning_disk [I.Boundaryless] [T2Space Q] [CompactSpace Q]
    (g : SmoothRiemannianMetric I Q) (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hctr : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop gamma.toContinuousLoop) :
    ∃ v : DifferentialGeometry.Geometry.Measure.LipschitzDisk g,
      (∀ theta, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = gamma theta) ∧
      IntegrableOn (DifferentialGeometry.Geometry.Measure.diskJacobian g v.map) (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨v⟩ := DifferentialGeometry.Geometry.Measure.rfs_disk_competitor_exists g gamma.toContinuousLoop hctr
    (DifferentialGeometry.Topology.LoopSpace.RegularLoop.isLipschitz (I := I) g gamma)
  exact ⟨v.1, v.2, v.1.integrable_jacobian g⟩

theorem classical_plateau_boundary_regularity
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I Q) (hdim : Module.finrank ℝ E = 3)
    (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift gamma.toContinuousLoop))
    (hemb : Topology.IsEmbedding (gamma : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q))
    (himm : ∀ t, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := I) gamma.toContinuousLoop t ≠ 0)
    (u : PlateauClassical.InteriorSmoothDisk (I := I) (Q := Q))
    (hconf : u.IsConformal g) (hharm : u.IsHarmonic g)
    (htrace : Plateau.IsSignedWeaklyMonotoneTrace u.map gamma.toContinuousLoop) :
    ∃ w : Plateau.SmoothDisk (I := I) (Q := Q),
      w.map = u.map ∧ w.IsConformal g ∧ w.IsHarmonic g := by
  let U := DifferentialGeometry.Geometry.Measure.diskExtension u.map
  let G : Q → E →L[ℝ] E →L[ℝ] ℝ := fun q => g.inner q
  let conformalPair : Q → (ℂ →L[ℝ] E) → Prop := fun p D =>
    G p (D 1) (D Complex.I) = 0 ∧
      G p (D 1) (D 1) = G p (D Complex.I) (D Complex.I)
  have hUc : ContinuousOn U (Metric.closedBall (0 : ℂ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact u.map.continuous.congr (fun z => (DifferentialGeometry.Geometry.Measure.diskExtension_coe u.map z).symm)
  have hgerm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
      (F : DiskLocalExtension (I := I) u.map ⟨z, Metric.ball_subset_closedBall hz⟩) :
      F.map =ᶠ[𝓝 z] U := by
    filter_upwards [F.isOpen_domain.mem_nhds F.mem_domain, Metric.isOpen_ball.mem_nhds hz] with w hw hb
    exact F.agrees ⟨hw, Metric.ball_subset_closedBall hb⟩
  have hUi : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    obtain ⟨F⟩ := u.smooth ⟨z, Metric.ball_subset_closedBall hz⟩ hz
    exact ((F.smooth.contMDiffAt (F.isOpen_domain.mem_nhds F.mem_domain)).congr_of_eventuallyEq
      (hgerm hz F).symm).contMDiffWithinAt
  have hH : ∀ z ∈ Metric.ball (0 : ℂ) 1, Geometry.planarTension g U z = 0 := by
    intro z hz
    obtain ⟨F⟩ := u.smooth ⟨z, Metric.ball_subset_closedBall hz⟩ hz
    have he := diskLocalTension_congr_germ g F.map U z (hgerm hz F)
    exact he.symm.trans (hharm _ hz F)
  have hd (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      (mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) z : ℂ →L[ℝ] E) =
        mfderiv 𝓘(ℝ, ℂ) I U z :=
    mfderivWithin_of_mem_nhds (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall)
  have hconf' (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      conformalPair (U z) (mfderiv 𝓘(ℝ, ℂ) I U z) := by
    have h := hconf ⟨z, Metric.ball_subset_closedBall hz⟩ hz
    have he : U z = u.map ⟨z, Metric.ball_subset_closedBall hz⟩ :=
      DifferentialGeometry.Geometry.Measure.diskExtension_coe u.map ⟨z, Metric.ball_subset_closedBall hz⟩
    change conformalPair (u.map ⟨z, Metric.ball_subset_closedBall hz⟩)
      (mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) z) at h
    rw [hd z hz, ← he] at h
    exact h
  have htr (z : ℂ) (hz : ‖z‖ = 1) : U z ∈ range (gamma : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q) := by
    let c : Circle := ⟨z, by
      change z ∈ Metric.sphere (0 : ℂ) 1
      exact mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨φ, _, _, hφ⟩ := htrace
    have hb : (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) : ℂ) = z := by
      change (AddCircle.toCircle (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) : ℂ) = z
      rw [ht, ← AddCircle.homeomorphCircle_apply one_ne_zero, hθ]
    refine ⟨(φ t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle), ?_⟩
    rw [← hb]
    change gamma (φ t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = DifferentialGeometry.Geometry.Measure.diskExtension u.map (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    rw [DifferentialGeometry.Geometry.Measure.diskExtension_coe]
    exact (hφ t).symm
  let : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hdim]; norm_num)
  have hreg := Geometry.contMDiffOn_closedDisk_of_embedded_loop g (by norm_num : (0 : ℝ) < 1)
    hemb hsmooth himm hUc hUi htr (fun z hz => (hconf' z hz).1)
    (fun z hz => (hconf' z hz).2) hH
  obtain ⟨V, hVc, hVU₀, N, hN, hKN, hV⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffOn_extension_closedDisk hreg
  have hVU : EqOn V U (Metric.closedBall (0 : ℂ) 1) := hVU₀
  let w : SmoothDisk (I := I) (Q := Q) := {
    map := u.map
    smooth := fun z => ⟨{
      map := V
      domain := N
      isOpen_domain := hN
      mem_domain := hKN z.property
      smooth := hV
      agrees := fun q hq => hVU hq.2 }⟩ }
  have hgV {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : V =ᶠ[𝓝 q] U :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hq) (fun r hr => hVU (Metric.ball_subset_closedBall hr))
  have hCV (q : ℂ) (hq : q ∈ Metric.ball (0 : ℂ) 1) :
      conformalPair (V q) (mfderiv 𝓘(ℝ, ℂ) I V q) := by
    rw [(hgV hq).mfderiv_eq, (hgV hq).eq_of_nhds]
    exact hconf' q hq
  have hVC (q : ℂ) (hq : q ∈ Metric.closedBall (0 : ℂ) 1) :
      conformalPair (V q) (mfderiv 𝓘(ℝ, ℂ) I V q) :=
    Geometry.conformal_mfderiv_of_mem_closure g
      (s := Metric.ball (0 : ℂ) 1) (by simpa only [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using hq)
      ((hV.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).contMDiffAt (hN.mem_nhds (hKN hq)))
      (fun r hr => (hCV r hr).1) (fun r hr => (hCV r hr).2)
  have hwd (q : Disk) :
      (mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) q : ℂ →L[ℝ] E) =
        mfderiv 𝓘(ℝ, ℂ) I V q := by
    have hcongr : EqOn U V (Metric.closedBall (0 : ℂ) 1) := hVU.symm
    have h1 := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℂ)) (I' := I) hcongr q.property
    have hmd := (hV.contMDiffAt (hN.mem_nhds (hKN q.property))).mdifferentiableAt (by simp)
    have h2 := mfderivWithin_eq_mfderiv (disk_uniqueDiffWithinAt q).uniqueMDiffWithinAt hmd
    exact h1.trans h2
  refine ⟨w, rfl, ?_, ?_⟩
  · intro q
    have hp : V q = u.map q := (hVU q.property).trans (DifferentialGeometry.Geometry.Measure.diskExtension_coe _ q)
    change conformalPair (u.map q)
      (mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) q)
    rw [hwd, ← hp]
    exact hVC q q.property
  · intro q F
    have hqcl : (q : ℂ) ∈ closure (F.domain ∩ Metric.ball (0 : ℂ) 1) :=
      F.isOpen_domain.inter_closure ⟨F.mem_domain, by
        simpa only [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using q.property⟩
    apply Geometry.planarTension_eq_zero_of_mem_closure g hqcl
      ((F.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffAt
        (F.isOpen_domain.mem_nhds F.mem_domain))
    intro r hr
    let Fr : DiskLocalExtension (I := I) u.map ⟨r, Metric.ball_subset_closedBall hr.2⟩ := {
      map := F.map
      domain := F.domain
      isOpen_domain := F.isOpen_domain
      mem_domain := hr.1
      smooth := F.smooth
      agrees := F.agrees }
    exact hharm _ hr.2 Fr

omit [IsManifold I ∞ Q] [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem plateau_component_topology
    [I.Boundaryless] [CompactSpace Q]
    (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hctr : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop gamma.toContinuousLoop) :
    ∃ U : TopologicalSpace.Opens Q,
      (U : Set Q) = connectedComponent (gamma (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ∧
      IsClosed (U : Set Q) ∧ IsCompact (U : Set Q) ∧ IsConnected (U : Set Q) ∧
      (∀ u : C(DifferentialGeometry.Geometry.Measure.Disk, Q),
        ((∀ theta, u (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = gamma theta) ∨
          Plateau.IsSignedWeaklyMonotoneTrace u gamma.toContinuousLoop) →
        ∀ z, u z ∈ U) ∧
      ∃ gamma0 : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, U),
        (∀ theta, (gamma0 theta : Q) = gamma theta) ∧
        DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop gamma0 := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace Q := ChartedSpace.locallyConnectedSpace H Q
  obtain ⟨U, hU, hclosed, hcompact, hconn, hgamma, hdisk, gamma0, hgamma0, hctr0⟩ :=
    DifferentialGeometry.Topology.exists_component_of_contractibleLoop
      gamma.toContinuousLoop hctr
  have hbd (theta : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :
      DifferentialGeometry.Geometry.Measure.diskBoundary theta =
        DifferentialGeometry.Topology.diskBoundary
          (theta : DifferentialGeometry.Topology.loopCircle) :=
    Subtype.ext rfl
  refine ⟨U, hU, hclosed, hcompact, hconn, ?_, ⟨gamma0, hgamma0, hctr0⟩⟩
  intro u hu
  apply hdisk u
  intro theta
  rcases hu with hexact | hsigned
  · rw [← hbd theta, hexact theta]
    exact hgamma theta
  · obtain ⟨phi, _hcont, _hmono, htrace⟩ := hsigned
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective theta
    rw [← hbd t, htrace t]
    exact hgamma (phi t)

theorem plateau_component_disk_geometry
    [I.Boundaryless] [T2Space Q]
    (g : SmoothRiemannianMetric I Q) (U : TopologicalSpace.Opens Q) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    (∀ v : C(DifferentialGeometry.Geometry.Measure.Disk, U),
      ((∃ u : Plateau.SmoothDisk (I := I) (Q := U), u.map = v) ↔
        ∃ u : Plateau.SmoothDisk (I := I) (Q := Q), ∀ z, u.map z = (v z : Q))) ∧
    (∀ v : C(DifferentialGeometry.Geometry.Measure.Disk, U), DifferentialGeometry.Geometry.Measure.diskArea (g.restrictOpen U) v =
      DifferentialGeometry.Geometry.Measure.diskArea g (fun z => (v z : Q))) ∧
    ∀ (v : Plateau.SmoothDisk (I := I) (Q := U))
      (u : Plateau.SmoothDisk (I := I) (Q := Q)),
      (∀ z, u.map z = (v.map z : Q)) →
      (∀ z X, (v.differential z X : E) = (u.differential z X : E)) ∧
      (v.IsConformal (g.restrictOpen U) ↔ u.IsConformal g) ∧
      (v.IsHarmonic (g.restrictOpen U) ↔ u.IsHarmonic g) := by
  let _ := (inferInstance : CompleteSpace E)
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact Plateau.smoothDisk_subtypeVal_iff U v
  · intro v
    exact DifferentialGeometry.Geometry.diskArea_subtypeVal g U v
  · intro v u hmap
    exact ⟨Plateau.differential_subtypeVal U v u hmap,
      Plateau.conformal_subtypeVal g U v u hmap, Plateau.harmonic_subtypeVal g U v u hmap⟩

end DifferentialGeometry.Geometry.MinimalSurface.Plateau
