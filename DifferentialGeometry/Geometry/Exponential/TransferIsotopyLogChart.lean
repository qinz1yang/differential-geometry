module

public import DifferentialGeometry.Geometry.Exponential.ChartAtlas
public import DifferentialGeometry.Analysis.Calculus.ContDiff.TransferIsotopyJets
public import DifferentialGeometry.Geometry.Exponential.TransferIsotopyLog

@[expose] public section

open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Function Bundle Filter Metric

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def logPair (c : M) (z : E × E) : M × M :=
  ((extChartAt I c).symm z.1, (extChartAt I c).symm (z.1 + z.2))

def logChartDom (c : M) (N : Set (M × M)) : Set (E × E) :=
  {z | z.1 ∈ (extChartAt I c).target ∧ z.1 + z.2 ∈ (extChartAt I c).target} ∩
    logPair (I := I) c ⁻¹' N

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem logPair_smooth (c : M) :
    ContMDiffOn 𝓘(ℝ, E × E) (I.prod I) ∞ (logPair (I := I) c)
      {z | z.1 ∈ (extChartAt I c).target ∧ z.1 + z.2 ∈ (extChartAt I c).target} := by
  have hfst : ContMDiffOn 𝓘(ℝ, E × E) I ∞ (fun z : E × E => (extChartAt I c).symm z.1)
      {z | z.1 ∈ (extChartAt I c).target ∧ z.1 + z.2 ∈ (extChartAt I c).target} :=
    (contMDiffOn_extChartAt_symm c).comp
      (contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn) (fun _ hz => hz.1)
  have hadd : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun z : E × E => z.1 + z.2) :=
    contMDiff_iff_contDiff.mpr (contDiff_fst.add contDiff_snd)
  exact hfst.prodMk ((contMDiffOn_extChartAt_symm c).comp hadd.contMDiffOn (fun _ hz => hz.2))

omit [FiniteDimensional ℝ E] in
theorem logChartDom_open (c : M) {N : Set (M × M)} (hN : IsOpen N) :
    IsOpen (logChartDom (I := I) c N) := by
  apply (logPair_smooth c).continuousOn.isOpen_inter_preimage
  · exact ((isOpen_extChartAt_target c).preimage continuous_fst).inter
      ((isOpen_extChartAt_target c).preimage (continuous_fst.add continuous_snd))
  · exact hN

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem logChartDom_zero (c : M) {N : Set (M × M)} (hN : ∀ p : M, (p, p) ∈ N)
    {x : E} (hx : x ∈ (extChartAt I c).target) :
    (x, (0 : E)) ∈ logChartDom (I := I) c N := by
  exact ⟨⟨hx, by simpa using hx⟩, by simpa [logPair] using hN ((extChartAt I c).symm x)⟩

variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

def cutoffLogBundle (c : M) (χ : M → ℝ) (z : E × E) : TangentBundle I M :=
  ⟨(extChartAt I c).symm z.1,
    χ ((extChartAt I c).symm z.1) • (transferLog g hEnorm (logPair (I := I) c z)).snd⟩

def cutoffLogCoord (c : M) (χ : M → ℝ) (z : E × E) : E :=
  ((trivializationAt E (TangentSpace I) c) (cutoffLogBundle g hEnorm c χ z)).2

theorem cutoffLogBundle_smooth (c : M) {N : Set (M × M)} (hN : IsOpen N)
    (hlog : ContMDiffOn (I.prod I) I.tangent ∞ (transferLog g hEnorm) N)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ (cutoffLogBundle g hEnorm c χ)
      (logChartDom (I := I) c N) := by
  have hpair : ContMDiffOn 𝓘(ℝ, E × E) (I.prod I) ∞ (logPair (I := I) c)
      (logChartDom (I := I) c N) :=
    (logPair_smooth c).mono inter_subset_left
  have hL : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞
      (fun z => transferLog g hEnorm (logPair (I := I) c z))
      (logChartDom (I := I) c N) := hlog.comp hpair (fun _ hz => hz.2)
  have hscalar : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, ℝ) ∞
      (fun z : E × E => χ ((extChartAt I c).symm z.1)) (logChartDom (I := I) c N) :=
    hχ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm c).comp
      (contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn) (fun _ hz => hz.1.1))
  intro z hz
  exact (contMDiffAt_smul_tangent
    (fun z => transferLog g hEnorm (logPair (I := I) c z))
    (fun z : E × E => χ ((extChartAt I c).symm z.1))
    (hL.contMDiffAt ((logChartDom_open c hN).mem_nhds hz))
    (hscalar.contMDiffAt ((logChartDom_open c hN).mem_nhds hz))).contMDiffWithinAt

theorem cutoffLogCoord_smooth (c : M) {N : Set (M × M)} (hN : IsOpen N)
    (hlog : ContMDiffOn (I.prod I) I.tangent ∞ (transferLog g hEnorm) N)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    ContDiffOn ℝ ∞ (cutoffLogCoord g hEnorm c χ) (logChartDom (I := I) c N) := by
  have hb := cutoffLogBundle_smooth g hEnorm c hN hlog χ hχ
  have he : ContMDiffOn I.tangent (I.prod 𝓘(ℝ, E)) ∞ (trivializationAt E (TangentSpace I) c)
      (trivializationAt E (TangentSpace I) c).source :=
    (trivializationAt E (TangentSpace I) c).contMDiffOn
  have hm : MapsTo (cutoffLogBundle g hEnorm c χ) (logChartDom (I := I) c N)
      (trivializationAt E (TangentSpace I) c).source := by
    intro z hz
    apply (trivializationAt E (TangentSpace I) c).mem_source.mpr
    rw [baseSet_eq_source]
    exact (extChartAt I c).map_target hz.1.1
  exact contMDiffOn_iff_contDiffOn.mp (contMDiff_snd.comp_contMDiffOn (he.comp hb hm))

theorem cutoffLogBundle_zero (c : M) (χ : M → ℝ) (x : E) :
    cutoffLogBundle g hEnorm c χ (x, 0) =
      (⟨(extChartAt I c).symm x,
        (0 : TangentSpace I ((extChartAt I c).symm x))⟩ : TangentBundle I M) := by
  unfold cutoffLogBundle
  have heq : logPair (I := I) c (x, 0) =
      ((extChartAt I c).symm x, (extChartAt I c).symm x) := by simp [logPair]
  rw [heq]
  change (⟨(extChartAt I c).symm x,
    χ ((extChartAt I c).symm x) •
      (minimizingLog g hEnorm ((extChartAt I c).symm x, (extChartAt I c).symm x)).snd⟩ :
        TangentBundle I M) =
    (⟨(extChartAt I c).symm x,
      (0 : TangentSpace I ((extChartAt I c).symm x))⟩ : TangentBundle I M)
  rw [minimizingLog_self]
  simp only [smul_zero]

theorem cutoffLogCoord_zero (c : M) (χ : M → ℝ) {x : E}
    (hx : x ∈ (extChartAt I c).target) : cutoffLogCoord g hEnorm c χ (x, 0) = 0 := by
  have hp : (extChartAt I c).symm x ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    rw [baseSet_eq_source]; exact (extChartAt I c).map_target hx
  unfold cutoffLogCoord
  rw [cutoffLogBundle_zero]
  change ((trivializationAt E (TangentSpace I) c)
    (zeroSection E (TangentSpace I) ((extChartAt I c).symm x))).2 = 0
  rw [(trivializationAt E (TangentSpace I) c).zeroSection (R := ℝ) hp]

theorem exists_cutoffLog_length_bound (c : M) {N : Set (M × M)} (hN : IsOpen N)
    (hdiag : ∀ p : M, (p, p) ∈ N)
    (hlog : ContMDiffOn (I.prod I) I.tangent ∞ (transferLog g hEnorm) N)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ w : E, ‖w‖ ≤ δ →
      (x, w) ∈ logChartDom (I := I) c N ∧
        tanLen g (cutoffLogBundle g hEnorm c χ (x, w)) < ε := by
  let U := logChartDom (I := I) c N
  have hcont : ContinuousOn (fun z => tanLen g (cutoffLogBundle g hEnorm c χ z)) U :=
    (continuous_tanLen g).comp_continuousOn
      (cutoffLogBundle_smooth g hEnorm c hN hlog χ hχ).continuousOn
  have hopen : IsOpen (U ∩ {z | tanLen g (cutoffLogBundle g hEnorm c χ z) < ε}) :=
    hcont.isOpen_inter_preimage (logChartDom_open c hN) isOpen_Iio
  obtain ⟨δ, hδ, hsub⟩ := exists_graph_tube hK hopen (fun x hx =>
    ⟨logChartDom_zero c hdiag (hKT hx), by
      change tanLen g (cutoffLogBundle g hEnorm c χ (x, 0)) < ε
      rw [cutoffLogBundle_zero]
      change Real.sqrt (g.inner ((extChartAt I c).symm x)
        (0 : TangentSpace I ((extChartAt I c).symm x))
        (0 : TangentSpace I ((extChartAt I c).symm x))) < ε
      rw [map_zero, Real.sqrt_zero]
      exact hε⟩)
  exact ⟨δ, hδ, fun x hx w hw => hsub ⟨hx, by simpa only [mem_closedBall, dist_zero_right] using hw⟩⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
