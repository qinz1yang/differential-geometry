module

public import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityCongruence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity
public import DifferentialGeometry.Geometry.Metric.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.LGeometry.Jacobian

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong (covDerivAlong)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem isLRegularizedJacobi_mfderiv_of_contMDiffOn (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) {β : P × ℝ → M} {V : Set P} {K : Set ℝ} (hV : IsOpen V) (hK : IsOpen K)
    (hβ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I ∞ β (V ×ˢ K))
    (hgeo : ∀ Z ∈ V, Perelman.IsLRegularizedGeodesicOn S D T (fun r => β (Z, r)) K) {Z₀ : P}
    (hZ₀ : Z₀ ∈ V) (B : P) :
    Perelman.IsLRegularizedJacobi S T (fun r => β (Z₀, r))
      (fun r => mfderiv 𝓘(ℝ, P) I (fun Z => β (Z, r)) Z₀ B) K := by
  intro s hs
  let f : ℝ → ℝ → M := fun u r => β (Z₀ + u • B, r)
  have hparam : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 3
      (fun q : ℝ × ℝ => (Z₀ + q.1 • B, q.2)) (0, s) :=
    ((contMDiff_const.add (contMDiff_fst.smul contMDiff_const)).prodMk contMDiff_snd).contMDiffAt
  have hβat : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I 3 β (Z₀ + (0 : ℝ) • B, s) := by
    rw [zero_smul, add_zero]
    exact ((hβ (Z₀, s) ⟨hZ₀, hs⟩).contMDiffAt
      ((hV.prod hK).mem_nhds ⟨hZ₀, hs⟩)).of_le (by
        change (↑(3 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
        exact WithTop.coe_le_coe.mpr le_top)
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 3 (fun q : ℝ × ℝ => f q.1 q.2) (0, s) :=
    hβat.comp (0, s) hparam
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), Z₀ + u • B ∈ V := by
    have hc : Continuous fun u : ℝ => Z₀ + u • B := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hZ₀)
  have hgeoNear : ∀ᶠ u in 𝓝 (0 : ℝ),
      covDerivAlong (I := I) (S.metric (T - s ^ 2)) (f u)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f u) r) s =
        Perelman.lRegularizedAccel S T s (f u s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f u) s) := by
    filter_upwards [hnear] with u hu
    exact (hgeo (Z₀ + u • B) hu s hs).2.2.2
  have hraw : Perelman.HasLRegularizedJacobiAt S T (f 0)
      (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u => f u r) 0) s :=
    Perelman.lRegularizedVar_jacobiAt (I := I) S T f s hf hgeoNear
  refine Perelman.HasLRegularizedJacobiAt.congr_of_eqOn S T _ _ s K hK hs (fun r _ => ?_)
    (fun r hr => ?_) hraw
  · simp only [f, zero_smul, add_zero]
  · exact DifferentialGeometry.Geometry.Metric.Defs.lVelocity_affine_eq_mfderiv hV hK hβ hZ₀ B hr

end DifferentialGeometry.RicciFlow.Surgery.LGeometry.Jacobian

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Integration.Measure.Parametric (paramGramMatrix paramDensity paramGramMatrix_apply)
open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis)
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong (chartRepAt)

universe u

variable {H : ObservedHistory.{u}}

section Defs

variable {first last : Fin (H.eventCount + 1)} (hle : first ≤ last) (T v : ℝ)
  (p : (H.stage last).Carrier)

variable (H) in
open Classical in
def historyLCurveMap (Z₀ : H.historyLExpDomain hle T v p) (j : H.StageInterval first last)
    (s : ℝ) (Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : (H.stage j.val).Carrier :=
  if hZ : (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T v p then
    H.historyLCurve hle T v p ⟨Z, hZ⟩ j s
  else H.historyLCurve hle T v p Z₀ j s

variable (H) in
def historyLJacobiField (Z₀ : H.historyLExpDomain hle T v p) (j : H.StageInterval first last)
    (i : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) (s : ℝ) :
    TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.historyLCurveMap hle T v p Z₀ j s Z₀.1) :=
  mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.historyLCurveMap hle T v p Z₀ j s) Z₀.1
    (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)

variable (H) in
def historyLGram (Z₀ : H.historyLExpDomain hle T v p) (j : H.StageInterval first last) (s : ℝ) :
    Matrix (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ℝ :=
  paramGramMatrix (H.stageMetric j.val (T - s ^ 2)) (H.historyLCurveMap hle T v p Z₀ j s) Z₀.1

variable (H) in
def historyLJacobianDensity (Z₀ : H.historyLExpDomain hle T v p)
    (j : H.StageInterval first last) (s : ℝ) : ℝ :=
  paramDensity (H.stageMetric j.val (T - s ^ 2)) (H.historyLCurveMap hle T v p Z₀ j s) Z₀.1

variable (H) in
def historyLSourceDensity : ℝ :=
  Real.sqrt (Matrix.of fun i k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =>
    (H.stageMetric last T).inner p (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)
      (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace k)).det

variable (H) in
def historyReducedJacobian (Z₀ : H.historyLExpDomain hle T v p) : ℝ :=
  H.historyLJacobianDensity hle T v p Z₀ ⟨first, le_rfl, hle⟩ v / H.historyLSourceDensity T p *
    Real.exp (-H.historyLAction hle T v p Z₀ / (2 * v) - (3 / 2 : ℝ) * Real.log (v ^ 2) -
      (3 / 2 : ℝ) * Real.log (4 * Real.pi))

end Defs

section Basic

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {T v : ℝ}
  {p : (H.stage last).Carrier} {Z₀ : H.historyLExpDomain hle T v p}

theorem historyLCurveMap_of_mem (j : H.StageInterval first last) (s : ℝ) {Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hZ : (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T v p) :
    H.historyLCurveMap hle T v p Z₀ j s Z = H.historyLCurve hle T v p ⟨Z, hZ⟩ j s :=
  dite_eq_left hZ

theorem historyLCurveMap_self (j : H.StageInterval first last) (s : ℝ) :
    H.historyLCurveMap hle T v p Z₀ j s Z₀.1 = H.historyLCurve hle T v p Z₀ j s :=
  historyLCurveMap_of_mem j s Z₀.2

theorem historyLGram_apply (j : H.StageInterval first last) (s : ℝ)
    (i k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    H.historyLGram hle T v p Z₀ j s i k =
      (H.stageMetric j.val (T - s ^ 2)).inner (H.historyLCurveMap hle T v p Z₀ j s Z₀.1)
        (H.historyLJacobiField hle T v p Z₀ j i s) (H.historyLJacobiField hle T v p Z₀ j k s) :=
  rfl

theorem historyLJacobianDensity_eq_sqrt_det (j : H.StageInterval first last) (s : ℝ) :
    H.historyLJacobianDensity hle T v p Z₀ j s = Real.sqrt (H.historyLGram hle T v p Z₀ j s).det :=
  rfl

theorem historyLJacobianDensity_nonneg (j : H.StageInterval first last) (s : ℝ) :
    0 ≤ H.historyLJacobianDensity hle T v p Z₀ j s :=
  Real.sqrt_nonneg _

theorem historyLSourceDensity_pos : 0 < H.historyLSourceDensity T p :=
  Real.sqrt_pos.2 (DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.curveGram_det_pos
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.stageMetric last T) (fun _ => p) (fun i _ => chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)
    0 (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).linearIndependent)

theorem historyLJacobianDensity_pos (j : H.StageInterval first last) (s : ℝ)
    (hli : LinearIndependent ℝ fun i => H.historyLJacobiField hle T v p Z₀ j i s) :
    0 < H.historyLJacobianDensity hle T v p Z₀ j s :=
  Real.sqrt_pos.2 (DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.curveGram_det_pos
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.stageMetric j.val (T - s ^ 2))
    (fun r => H.historyLCurveMap hle T v p Z₀ j r Z₀.1)
    (fun i r => H.historyLJacobiField hle T v p Z₀ j i r) s hli)

private theorem paramDensity_congr {X : Type*} [TopologicalSpace X]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    {w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} {f f' : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → X} (h : f =ᶠ[𝓝 w] f') :
    paramDensity g f w = paramDensity g f' w := by
  exact DifferentialGeometry.Analysis.Integration.Measure.paramDensity_eq_of_eventuallyEq g h

private theorem paramGramMatrix_apply_of_eventuallyEq_comp {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X] [TopologicalSpace Y]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Y]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Y)
    (gX : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {F : X → Y}
    (hF : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ F) (hg : gX = localPullMetric g F hF)
    {w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} {Φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Y} {Ψ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → X} (h : Φ =ᶠ[𝓝 w] F ∘ Ψ)
    (hΨ : MDifferentiableAt 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel Ψ w)
    (a b : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    paramGramMatrix g Φ w a b = gX.inner (Ψ w)
      (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel Ψ w (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace a))
      (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel Ψ w (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace b)) := by
  have hFd := (hF (Ψ w)).mdifferentiableAt (by simp)
  have hc (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ∘ Ψ) w e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F (Ψ w) (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel Ψ w e) :=
    mfderiv_comp_apply w hFd hΨ e
  have hΦ : paramGramMatrix g Φ w = paramGramMatrix g (F ∘ Ψ) w :=
    DifferentialGeometry.Analysis.Integration.Measure.paramGramMatrix_eq_of_eventuallyEq g h
  rw [hΦ]
  subst hg
  exact (congrArg₂ (fun x y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => g.inner (F (Ψ w)) x y) (hc _) (hc _)).trans
    (localPullMetric_inner g F hF (Ψ w) _ _).symm

theorem paramDensity_eq_historyLJacobianDensity_of_eventuallyEq (j : H.StageInterval first last)
    (s : ℝ) {f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → (H.stage j.val).Carrier}
    (hf : f =ᶠ[𝓝 Z₀.1] H.historyLCurveMap hle T v p Z₀ j s) :
    paramDensity (H.stageMetric j.val (T - s ^ 2)) f Z₀.1 =
      H.historyLJacobianDensity hle T v p Z₀ j s :=
  paramDensity_congr _ hf

theorem paramDensity_historyLExp_eq_historyLJacobianDensity (hv : 0 < v)
    (hZ₀ : Z₀.1 ∈ H.historyLExpOpenDomain hle T v p) {f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → (H.stage first).Carrier}
    (hf : ∀ Z (hZ : (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T v p),
      f Z = H.historyLExp hle T v p ⟨Z, hZ⟩) :
    paramDensity (H.stageMetric first (T - v ^ 2)) f Z₀.1 =
      H.historyLJacobianDensity hle T v p Z₀ ⟨first, le_rfl, hle⟩ v := by
  refine paramDensity_eq_historyLJacobianDensity_of_eventuallyEq (Z₀ := Z₀)
    ⟨first, le_rfl, hle⟩ v ?_
  filter_upwards [(isOpen_historyLExpOpenDomain hv).mem_nhds hZ₀] with Z hZ
  have hd := historyLExpOpenDomain_subset_historyLExpDomain hZ
  rw [hf Z hd, historyLCurveMap_of_mem _ _ hd]
  rfl

variable {B : ℝ} (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
  -B ≤ metricScalarAt (H.stageMetric j t) x)

include hfloor in
theorem ofReal_historyReducedJacobian_eq (hv : 0 < v)
    (hZ : Z₀.1 ∈ H.historyMinDomain hle T B v p) :
    ENNReal.ofReal (H.historyReducedJacobian hle T v p Z₀) =
      ENNReal.ofReal (H.historyLJacobianDensity hle T v p Z₀ ⟨first, le_rfl, hle⟩ v /
        H.historyLSourceDensity T p) *
        H.regularizedDensity first last hle T B v p (H.historyLExp hle T v p Z₀) := by
  have hden : 0 ≤ H.historyLJacobianDensity hle T v p Z₀ ⟨first, le_rfl, hle⟩ v /
      H.historyLSourceDensity T p :=
    div_nonneg (historyLJacobianDensity_nonneg _ _) (Real.sqrt_nonneg _)
  rw [regularizedDensity_historyLExp_eq hfloor hv Z₀ hZ, historyReducedJacobian,
    ENNReal.ofReal_mul hden]

end Basic

section Window

variable {first last lo hi : Fin (H.eventCount + 1)} {hle : first ≤ last} {T v : ℝ}
  {p : (H.stage last).Carrier} {Z₀ : H.historyLExpDomain hle T v p}
  {hlo : first ≤ lo} {hhi : hi ≤ last} {W : H.LWindow lo hi T} {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} {K : Set ℝ}
  {β : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace × ℝ → W.X}
  (hV : IsOpen V) (hZ₀V : Z₀.1 ∈ V)
  (hVdom : ∀ Z ∈ V, (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T v p)
  (hK : IsOpen K) (hKW : K ⊆ Ioo W.a W.b)
  (hβ : ContMDiffOn (𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β (V ×ˢ K))
  (hgeo : ∀ Z ∈ V, IsLRegularizedGeodesicOn W.S W.D T (fun r => β (Z, r)) K)
  (hrep : ∀ Z (hZ : Z ∈ V) (j : H.StageInterval lo hi),
    ∀ r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val),
      H.historyLCurve hle T v p ⟨Z, hVdom Z hZ⟩
        ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r = W.f j (β (Z, r)))

include hV hZ₀V hrep in
private theorem eventuallyEq_historyLCurveMap (j : H.StageInterval lo hi) {r : ℝ}
    (hr : r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    H.historyLCurveMap hle T v p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r
      =ᶠ[nhds (X := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) Z₀.1] (W.f j ∘ fun Z => β (Z, r)) := by
  filter_upwards [hV.mem_nhds hZ₀V] with Z hZ
  rw [historyLCurveMap_of_mem _ _ (hVdom Z hZ)]
  exact hrep Z hZ j r hr

include hV hK hβ in
private theorem mdifferentiableAt_family {z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hz : z ∈ V) {r : ℝ} (hr : r ∈ K) :
    MDifferentiableAt 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, r)) z :=
  (((hβ (z, r) ⟨hz, hr⟩).contMDiffAt ((hV.prod hK).mem_nhds ⟨hz, hr⟩)).comp z
    (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)

include hV hZ₀V hK hβ hrep in
theorem historyLJacobiField_eq_mfderiv (j : H.StageInterval lo hi)
    (i : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) {r : ℝ}
    (hr : r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    (H.historyLJacobiField hle T v p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩
        i r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W.f j) (β (Z₀.1, r))
        (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, r)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) := by
  have hev := eventuallyEq_historyLCurveMap (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hrep j hr
  unfold historyLJacobiField
  rw [hev.mfderiv_eq]
  exact mfderiv_comp_apply _ ((W.localDiffeomorph j _).mdifferentiableAt (by simp))
    (mdifferentiableAt_family hV hK hβ hZ₀V hr.1) _

include hV hZ₀V hK hβ hgeo hrep in
theorem isLRegularizedJacobi_historyLJacobiField (j : H.StageInterval lo hi)
    (S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j.val).Carrier)) {K' : Set ℝ}
    (hK' : IsOpen K')
    (hK'sub : K' ⊆
      K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val))
    (hS' : ∀ s ∈ K', S'.metric (T - s ^ 2) = H.stageMetric j.val (T - s ^ 2))
    (i : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    IsLRegularizedJacobi S' T (fun r => H.historyLCurveMap hle T v p Z₀
        ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r Z₀.1)
      (fun r => H.historyLJacobiField hle T v p Z₀
        ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ i r) K' := by
  have hJ := W.isLRegularizedJacobi_comp j S' hK' (hK'sub.trans inter_subset_right) hS'
    (fun s hs => Surgery.LGeometry.Jacobian.isLRegularizedJacobi_mfderiv_of_contMDiffOn W.S T hV hK hβ hgeo hZ₀V
      (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i) s (hK'sub hs).1)
  intro s hs
  refine HasLRegularizedJacobiAt.congr_of_eqOn S' T _ _ s K' hK' hs (fun r hr => ?_)
    (fun r hr => (historyLJacobiField_eq_mfderiv (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hK hβ
      hrep j i (hK'sub hr)).symm) (hJ s hs)
  exact (eventuallyEq_historyLCurveMap (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hrep j
    (hK'sub hr)).eq_of_nhds.symm

include hV hZ₀V hK hKW hβ hrep in
theorem historyLGram_eq_lGram (j : H.StageInterval lo hi) {τ : ℝ}
    (hτ : Real.sqrt τ ∈
      K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    H.historyLGram hle T v p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩
        (Real.sqrt τ) =
      lGram W.S T (fun q => β (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ := by
  have hs0 : 0 < Real.sqrt τ := W.nonneg.trans_lt (hKW hτ.1).1
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt (Real.sqrt_pos.1 hs0).le
  have hm := W.metric j (Real.sqrt τ) hτ.2
  rw [hsq] at hm
  have hev := eventuallyEq_historyLCurveMap (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hrep j hτ
  ext a b
  simp only [historyLGram, lGram, Matrix.of_apply]
  rw [hsq]
  exact paramGramMatrix_apply_of_eventuallyEq_comp _ _ (W.localDiffeomorph j) hm hev
    (mdifferentiableAt_family hV hK hβ hZ₀V hτ.1) a b

include hV hZ₀V hK hKW hβ hrep in
theorem historyLJacobianDensity_eq_lJacobianDensity (j : H.StageInterval lo hi) {τ : ℝ}
    (hτ : Real.sqrt τ ∈
      K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    H.historyLJacobianDensity hle T v p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩
        (Real.sqrt τ) =
      lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ := by
  rw [historyLJacobianDensity_eq_sqrt_det, historyLGram_eq_lGram (hlo := hlo) (hhi := hhi) hV hZ₀V
    hVdom hK hKW hβ hrep j hτ]
  rfl

include hV hZ₀V hK hKW hβ hrep in
theorem historyLJacobianDensity_eq_lJacobianDensity_sq (j : H.StageInterval lo hi) {r : ℝ}
    (hr : r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    H.historyLJacobianDensity hle T v p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩
        r =
      lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) (r ^ 2) := by
  have hr0 : 0 ≤ r := W.nonneg.trans (hKW hr.1).1.le
  have h := historyLJacobianDensity_eq_lJacobianDensity (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hK
    hKW hβ hrep j (τ := r ^ 2) (by rw [Real.sqrt_sq hr0]; exact hr)
  rwa [Real.sqrt_sq hr0] at h

include hV hK hKW hβ hgeo in
private theorem lGram_hypotheses {z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hz : z ∈ V) {τ : ℝ} (hτ : Real.sqrt τ ∈ K) :
    T - τ ∈ W.D.regular ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun q => β (z, Real.sqrt q)) τ ∧
      ∀ i : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), DifferentiableAt ℝ
        (chartRepAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun q => β (z, Real.sqrt q))
          (fun q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) z
            (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ) τ := by
  have hs0 : 0 < Real.sqrt τ := W.nonneg.trans_lt (hKW hτ).1
  have hτ0 : 0 < τ := Real.sqrt_pos.1 hs0
  have hsqrt := Real.hasDerivAt_sqrt hτ0.ne'
  refine ⟨?_, ?_, fun i => ?_⟩
  · have h := W.regular (Real.sqrt τ) ⟨(hKW hτ).1.le, (hKW hτ).2.le⟩
    rwa [Real.sq_sqrt hτ0.le] at h
  · exact ((hgeo z hz (Real.sqrt τ) hτ).2.1).comp τ
      (mdifferentiableAt_iff_differentiableAt.2 hsqrt.differentiableAt)
  · have hj := Surgery.LGeometry.Jacobian.isLRegularizedJacobi_mfderiv_of_contMDiffOn W.S T hV hK hβ hgeo hz
      (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i) (Real.sqrt τ) hτ
    exact hj.2.1.comp τ hsqrt.differentiableAt

include hV hZ₀V hK hKW hβ hgeo hrep in
theorem hasDerivAt_historyLJacobianDensity (j : H.StageInterval lo hi) {τ : ℝ}
    (hτ : Real.sqrt τ ∈
      K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val))
    (hpos : 0 < (lGram W.S T (fun q => β (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ).det) :
    HasDerivAt (fun τ' => H.historyLJacobianDensity hle T v p Z₀
        ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ (Real.sqrt τ'))
      ((1 / 2) * trace ((lGram W.S T (fun q => β (Z₀.1, Real.sqrt q))
          (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
            (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ)⁻¹ *
        lGramDeriv W.S T (fun q => β (Z₀.1, Real.sqrt q))
          (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
            (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ) *
        lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
          (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
            (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ) τ := by
  obtain ⟨ht, hg, hY⟩ := lGram_hypotheses hV hK hKW hβ hgeo hZ₀V hτ.1
  have hmem : Real.sqrt ⁻¹' (K ∩ Ioo (H.regularizedStageStart T W.a j.val)
      (H.regularizedStageEnd T W.b j.val)) ∈ 𝓝 τ :=
    Real.continuous_sqrt.continuousAt.preimage_mem_nhds ((hK.inter isOpen_Ioo).mem_nhds hτ)
  refine (lJacobianDen_hasDeriv W.S W.solution T _ _ τ ht hg hY hpos).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with τ' h'
  exact historyLJacobianDensity_eq_lJacobianDensity (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hK
    hKW hβ hrep j h'

include hV hZ₀V hK hKW hβ hgeo in
theorem continuousAt_lJacobianDensity_sq {s : ℝ} (hs : s ∈ K) :
    ContinuousAt (fun r => lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
      (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
        (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) (r ^ 2)) s := by
  have hs0 : 0 ≤ s := W.nonneg.trans (hKW hs).1.le
  obtain ⟨ht, hg, hY⟩ := lGram_hypotheses hV hK hKW hβ hgeo hZ₀V (τ := s ^ 2)
    (by rw [Real.sqrt_sq hs0]; exact hs)
  have hG : ContinuousAt (fun τ => lGram W.S T (fun q => β (Z₀.1, Real.sqrt q))
      (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
        (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) τ) (s ^ 2) :=
    continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
      (lGram_hasDeriv W.S W.solution T _ _ (s ^ 2) ht hg hY a b).continuousAt
  have hD := Real.continuous_sqrt.continuousAt.comp
    ((continuous_id.matrix_det).continuousAt.comp hG)
  exact hD.comp (f := fun r : ℝ => r ^ 2) (continuous_pow 2).continuousAt

include hV hZ₀V hK hKW hβ hgeo hrep in
theorem tendsto_historyLJacobianDensity (j : H.StageInterval lo hi) {s₀ : ℝ} (hs₀ : s₀ ∈ K)
    {l : Filter ℝ} (hl : l ≤ 𝓝 s₀)
    (hpiece : ∀ᶠ r in l,
      r ∈ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    Tendsto (H.historyLJacobianDensity hle T v p Z₀
        ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩) l
      (𝓝 (lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) (s₀ ^ 2))) := by
  refine ((continuousAt_lJacobianDensity_sq hV hZ₀V hK hKW hβ hgeo hs₀).tendsto.mono_left
    hl).congr' ?_
  filter_upwards [hl (hK.mem_nhds hs₀), hpiece] with r hrK hrp
  exact (historyLJacobianDensity_eq_lJacobianDensity_sq (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom
    hK hKW hβ hrep j ⟨hrK, hrp⟩).symm

end Window

section Seam

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {T v : ℝ}
  {p : (H.stage last).Carrier} {Z₀ : H.historyLExpDomain hle T v p} {i : Fin H.eventCount}
  {hlo : first ≤ i.castSucc} {hhi : i.succ ≤ last} {W : H.LWindow i.castSucc i.succ T}
  {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} {K : Set ℝ} {β : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace × ℝ → W.X}
  (hV : IsOpen V) (hZ₀V : Z₀.1 ∈ V)
  (hVdom : ∀ Z ∈ V, (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T v p)
  (hK : IsOpen K) (hKW : K ⊆ Ioo W.a W.b)
  (hβ : ContMDiffOn (𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β (V ×ˢ K))
  (hgeo : ∀ Z ∈ V, IsLRegularizedGeodesicOn W.S W.D T (fun r => β (Z, r)) K)
  (hrep : ∀ Z (hZ : Z ∈ V) (j : H.StageInterval i.castSucc i.succ),
    ∀ r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val),
      H.historyLCurve hle T v p ⟨Z, hVdom Z hZ⟩
        ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r = W.f j (β (Z, r)))

include hV hZ₀V hK hKW hβ hgeo hrep in
theorem tendsto_historyLJacobianDensity_seam (hw : Real.sqrt (T - H.time i.succ) ∈ K) :
    Tendsto (H.historyLJacobianDensity hle T v p Z₀
        ⟨i.succ, hlo.trans i.castSucc_lt_succ.le, hhi⟩)
        (𝓝[<] Real.sqrt (T - H.time i.succ))
        (𝓝 (lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
          (fun k q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
            (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace k)) (Real.sqrt (T - H.time i.succ) ^ 2))) ∧
      Tendsto (H.historyLJacobianDensity hle T v p Z₀
        ⟨i.castSucc, hlo, i.castSucc_lt_succ.le.trans hhi⟩)
        (𝓝[>] Real.sqrt (T - H.time i.succ))
        (𝓝 (lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
          (fun k q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
            (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace k)) (Real.sqrt (T - H.time i.succ) ^ 2))) := by
  have haw := (hKW hw).1
  have hwb := (hKW hw).2
  constructor
  · refine tendsto_historyLJacobianDensity (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hK hKW hβ hgeo
      hrep ⟨i.succ, i.castSucc_lt_succ.le, le_rfl⟩ hw nhdsWithin_le_nhds ?_
    change ∀ᶠ r in _, r ∈ Ioo (H.regularizedStageStart T W.a i.succ)
      (H.regularizedStageEnd T W.b i.succ)
    rw [W.regularizedStageStart_succ_eq, W.regularizedStageEnd_succ_eq]
    exact Ioo_mem_nhdsLT haw
  · refine tendsto_historyLJacobianDensity (hlo := hlo) (hhi := hhi) hV hZ₀V hVdom hK hKW hβ hgeo
      hrep ⟨i.castSucc, le_rfl, i.castSucc_lt_succ.le⟩ hw nhdsWithin_le_nhds ?_
    change ∀ᶠ r in _, r ∈ Ioo (H.regularizedStageStart T W.a i.castSucc)
      (H.regularizedStageEnd T W.b i.castSucc)
    rw [W.regularizedStageStart_castSucc_eq, W.regularizedStageEnd_castSucc_eq]
    exact Ioo_mem_nhdsGT hwb

end Seam

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
