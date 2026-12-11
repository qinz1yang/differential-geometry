module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceSmoothModels
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalPresentation
public import DifferentialGeometry.Topology.ProjectiveSpace.AntipodalSurfaceOrientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedScalarConvergence
public import DifferentialGeometry.Geometry.Curvature.PointedSectionalCurvature
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.RiemannianLineLimit
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.LineRigidity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalFromJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackLocalGeometry
public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.LocalVolume
public import DifferentialGeometry.Geometry.Comparison.Volume.CheegerGromovTaylorInjectivityRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackPointSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.NoncollapseInjectivity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.RealSqrt
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Basic.FunLike.Basic
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section AncientSurfaceClassification

open scoped EuclideanSpace

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance surfaceClassificationTopology : TopologicalSpace F.M := F.topology
local instance surfaceClassificationCharted : ChartedSpace H F.M := F.charted
local instance surfaceClassificationSmooth : IsManifold I ∞ F.M := F.smooth

theorem ancientKappaSurface_two_dimensional_classification
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ pi : SphereTwo → F.M,
      IsLocalDiffeomorph (𝓡 2) I ∞ pi ∧ IsCoveringMap pi ∧ Function.Surjective pi ∧
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (v w : TangentSpace (𝓡 2) x),
        (F.S.metric t).inner (pi x)
            (mfderiv (𝓡 2) I pi x v) (mfderiv (𝓡 2) I pi x w) =
          (2 * (T - t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w) ∧
      ((∃ d : SphereTwo ≃ₘ⟮𝓡 2, I⟯ F.M, ∀ x : SphereTwo, d x = pi x) ∨
        ∃ d : DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient ≃ₘ⟮𝓡 2, I⟯ F.M,
          ∀ x : SphereTwo, d (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj x) = pi x) ∧
      (∀ d : SphereTwo ≃ₜ SphereTwo, pi ∘ d = pi →
        d = Homeomorph.refl SphereTwo ∨ ∀ x : SphereTwo, d x = -x) ∧
      (Nonempty (DifferentialGeometry.Topology.Manifold.Orientation.SurfaceOrientation I F.M) →
        ∃ d : SphereTwo ≃ₘ⟮𝓡 2, I⟯ F.M, ∀ x : SphereTwo, d x = pi x) := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  obtain ⟨hT, pi, hlocal, hcover, hsurj, hmetric, hcases, hdeck⟩ :=
    ancientKappaSurface_fixed_round_cover F hF hdim
  refine ⟨_, hT, pi, hlocal, hcover, hsurj, hmetric, ?_, hdeck, ?_⟩
  · rcases hcases with hsphere | hfibres
    · exact Or.inl hsphere
    · exact Or.inr (DifferentialGeometry.Topology.exists_antipodal_quotient_diffeomorph pi hlocal hsurj hfibres)
  · rintro ⟨o⟩
    rcases hcases with hsphere | hfibres
    · exact hsphere
    · exact (o.not_antipodal_localDiffeomorph pi hlocal (fun x =>
        ((hfibres x (-x)).mpr (Or.inr rfl)).symm)).elim

end AncientSurfaceClassification

section HarnackLineContradiction

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section ExactSequenceTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}

local instance harnackLineTransportTopology : TopologicalSpace L.M := L.topology
local instance harnackLineTransportCharted : ChartedSpace H L.M := L.charted
local instance harnackLineTransportSmooth : IsManifold I ∞ L.M := L.smooth

private theorem harnackLine_of_exact_rescaled_sequence
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (hX : X = Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x lam hlam)
    (hescape : Tendsto (fun i => (riemannianEDistOf (I := I) g p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => lam i *
      (riemannianEDistOf (I := I) g p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) X L psi)
    (C : Convergence.MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) (hconnected : ConnectedSpace L.M) :
    ∃ gamma : ℝ → L.M, gamma 0 = L.basepoint ∧
      ∀ s t : ℝ, riemannianEDistOf (I := I) L.metric (gamma s) (gamma t) =
        ENNReal.ofReal |s - t| := by
  subst X
  obtain ⟨gamma, -, hbase, hline⟩ :=
    exists_riemannian_line_of_rescaled_pointed_convergence
      g hg hsec p x lam hlam hescape hscaled hpsi Phi C hreference hcomplete hconnected
  exact ⟨gamma, hbase, hline⟩

end ExactSequenceTransport

variable {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

local instance harnackLineFlowTopology : TopologicalSpace F.M := F.topology
local instance harnackLineFlowCharted : ChartedSpace H F.M := F.charted
local instance harnackLineFlowSmooth : IsManifold I ∞ F.M := F.smooth
local instance harnackLineFlowT2 : T2Space F.M := F.t2
local instance harnackLineFlowSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact

theorem false_of_harnack_terminal_normalized_metric_compactness
    {kappa : ℝ} (hK : KLim kappa F) (hdim : Module.finrank ℝ E = 2)
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto
      (fun i => (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal) atTop atTop)
    (P : Convergence.MetricCompactLimit (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k)
    (hreference : ∀ k : ℕ,
      let C := P.convergence.metrics.domain k
      let _ : TopologicalSpace (Convergence.MetricSourceDomain (I := I) P.maps k) := C.topology
      let _ : ChartedSpace H (Convergence.MetricSourceDomain (I := I) P.maps k) := C.charted
      let _ : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) P.maps k) := C.smooth
      C.referenceMetric = C.limitMetric)
    (hconnected : @ConnectedSpace P.limit.M P.limit.topology) : False := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace F.M := hK.connected
  let L := P.limit
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : ConnectedSpace L.M := hconnected
  have hzero : (0 : ℝ) ∈ D.carrier := by
    simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  have hcompleteSource : RiemannianMetricComplete (I := I) (F.S.metric 0) :=
    ⟨hK.complete 0 hzero⟩
  have hsecSource : ∀ y : F.M, metricRm04At (I := I) (F.S.metric 0) y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := F.M) := by
    intro y
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      (I := I) (F.S.metric 0) y).mpr
    intro v w
    have h := hK.nonnegativeCurvatureOperator 0 hzero y 1
      (fun _ => 1) (fun _ => v) (fun _ => w)
    simpa only [Fin.sum_univ_one, one_mul, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply, metricRm04StandardAt_apply, vec4] using h
  have hsecSeq : ∀ i : ℕ, ∀ y : F.M,
      let g : SmoothRiemannianMetric I F.M :=
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
      metricRm04At (I := I) g y ∈
        tensor04SectionalNonnegativeCone (I := I) (M := F.M) := by
    intro i y
    let g : SmoothRiemannianMetric I F.M :=
      scaleMetric (F.S.scalar 0 (x i)) (hQ i)
        (F.S.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
    change metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := F.M)
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (I := I) g y).mpr
    intro v w
    dsimp only [g]
    rw [parabolicTime_zero, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale]
    exact mul_nonneg (hQ i).le
      (((metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
        (I := I) (F.S.metric 0) y).mp (hsecSource y)) v w)
  have hD : P.convergence.metrics.domain =
      CanonicalMetricCompactness.canonicalSourceData P.maps := funext hcanonical
  have hconv : ∀ K : Set L.M, IsCompact K →
      Convergence.metricSourceConvergesOn (I := I) P.maps
        (CanonicalMetricCompactness.canonicalSourceData P.maps) K 2 := by
    intro K hKc
    have h := P.convergence.metrics.converges K hKc 2
    rw [hD] at h
    exact h
  have hRic : ∀ y : L.M, ∀ v : TangentSpace I y,
      0 ≤ ricciTensor (I := I) L.metric y v v := by
    apply ricci_nonnegative_of_pointed_canonical_convergence hconv
    exact Filter.Eventually.of_forall
      (fun k y _hy => hsecSeq (P.subseq k) (P.maps.map k y))
  have hscalar : metricScalarAt (I := I) L.metric L.basepoint = 1 :=
    terminalCurvatureNormalizedFlowSeq_limit_scalar_base_one
      F hK x hQ P.maps P.convergence.metrics hcanonical
  obtain ⟨gamma, -, hline⟩ := harnackLine_of_exact_rescaled_sequence
    (F.S.metric 0) hcompleteSource hsecSource p x
    (fun i => Real.sqrt (F.S.scalar 0 (x i))) (fun i => Real.sqrt_pos.mpr (hQ i))
    (terminalCurvatureNormalizedFlowSeq_atZero_eq F hK x hQ)
    hescape hscaled P.strictMono P.maps P.convergence.metrics hreference
    P.limit_complete hconnected
  have hcompleteLimit : RiemannianMetricComplete (I := I) L.metric :=
    ⟨MetricComplete.complete L P.limit_complete⟩
  have hpos : 0 < metricScalarAt (I := I) L.metric L.basepoint := by
    rw [hscalar]
    exact zero_lt_one
  exact not_intrinsic_line_of_surface_scalar_pos L.metric hcompleteLimit hdim hRic
    L.basepoint hpos ⟨gamma, hline⟩

end HarnackLineContradiction

section HarnackTerminalJets

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

local instance harnackTerminalJetsTopology : TopologicalSpace F.M := F.topology
local instance harnackTerminalJetsCharted : ChartedSpace H F.M := F.charted
local instance harnackTerminalJetsSmooth : IsManifold I ∞ F.M := F.smooth
local instance harnackTerminalJetsSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact
local instance harnackTerminalJetsT2 : T2Space F.M := F.t2
local instance harnackTerminalJetsTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ}

theorem terminalCurvatureNormalizedFlowSeq_curvDerivNorm_bound_on_past_slice
    (hK : KLim kappa F) (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    {A : ℝ} (hA : 0 ≤ A)
    (hmargin : A + 1 / 2 < r * Real.sqrt (F.S.scalar 0 (x i)))
    {s : ℝ} (hs : s ≤ 0) (m : ℕ) (y : F.M)
    (hy : riemannianEDistOf (I := I)
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric 0)
      (x i) y ≤ ENNReal.ofReal A) :
    CurvatureOperator.Derivatives.curvDerivNorm (I := I) m
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric s) y ≤
        4 * shiLocalUniformBound 2 m 4 1 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let G := (terminalCurvatureNormalizedFlowSeq F hK x hQ).term i
  have ha : s - 1 ≤ 0 := by linarith
  have hspan : s - (s - 1) = 1 := by ring
  have houter : (1 : ℝ) / Real.sqrt 4 = 1 / 2 := by norm_num
  have hball : IsCompact {z : F.M |
      riemannianEDistOf (I := I) (G.S.metric (s - 1)) y z ≤
        ENNReal.ofReal ((1 : ℝ) / Real.sqrt 4)} := by
    rw [houter]
    exact terminalCurvatureNormalizedFlowSeq_closedBall_isCompact
      F hK x hQ i ha y (1 / 2)
  have hcurv : ∀ q ∈ Set.Icc (s - 1) s, ∀ z : F.M,
      riemannianEDistOf (I := I) (G.S.metric (s - 1)) y z ≤
        ENNReal.ofReal ((1 : ℝ) / Real.sqrt 4) →
          CurvatureOperator.Derivatives.curvDerivNormSq (I := I) 0 (G.S.metric q) z ≤ (4 : ℝ) ^ 2 := by
    intro q hq z hz
    rw [houter] at hz
    have hb := terminalCurvatureNormalizedFlowSeq_buffered_rmNormSq_bound
      F hK hdim x hQ i r hlocal (a := s - 1) (s := q) ha (hq.2.trans hs)
      hA (by norm_num) hmargin y z hy hz
    change G.rmNormSq (I := I) q z ≤ 16 at hb
    change G.rmNormSq (I := I) q z ≤ (4 : ℝ) ^ 2
    have hfour : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [hfour]
    exact hb
  have hcarrier : Set.Icc (s - 1) s ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    intro q hq
    exact hq.2.trans hs
  have hregular : Set.Ico (s - 1) s ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
    intro q hq
    exact hq.2.trans_le hs
  have hcenter : riemannianEDistOf (I := I) (G.S.metric (s - 1)) y y ≤
      ENNReal.ofReal ((1 : ℝ) / (2 * Real.sqrt 4)) := by
    let g : SmoothRiemannianMetric I F.M := G.S.metric (s - 1)
    change riemannianEDistOf (I := I) g y y ≤ _
    exact (riemannianEDistOf_self (I := I) g y).le.trans bot_le
  have hb := Estimates.Shi.Derivatives.shi_local_curvDerivNorm_terminal_of_solution_jets G.S G.isSolution
    (by omega) (a := s - 1) (b := s) (K := 4) (R := 1)
    (by linarith) (by norm_num) (by norm_num) hcarrier hregular y hball hcurv
    m s ⟨by linarith, le_rfl⟩ y hcenter
  change CurvatureOperator.Derivatives.curvDerivNorm (I := I) m (G.S.metric s) y ≤
    4 * shiLocalUniformBound 2 m 4 1
  simpa only [hdim, hspan, mul_one, one_mul, Real.sqrt_one, one_pow,
    div_one, mul_comm] using hb

theorem terminalCurvatureNormalizedFlowSeq_curvDerivNorm_bound
    (hK : KLim kappa F) (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    {A : ℝ} (hA : 0 ≤ A)
    (hmargin : A + 1 / 2 < r * Real.sqrt (F.S.scalar 0 (x i)))
    (m : ℕ) (y : F.M)
    (hy : riemannianEDistOf (I := I)
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric 0)
      (x i) y ≤ ENNReal.ofReal A) :
    CurvatureOperator.Derivatives.curvDerivNorm (I := I) m
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric 0) y ≤
        4 * shiLocalUniformBound 2 m 4 1 :=
  terminalCurvatureNormalizedFlowSeq_curvDerivNorm_bound_on_past_slice
    F hK hdim x hQ i r hlocal hA hmargin le_rfl m y hy

theorem eventually_terminalCurvatureNormalizedFlowSeq_curvDerivNorm_bound
    (hK : KLim kappa F) (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (r : ℕ → ℝ)
    (hlocal : ∀ i : ℕ, ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop)
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ i in atTop, ∀ s ≤ (0 : ℝ), ∀ m : ℕ, ∀ y : F.M,
      riemannianEDistOf (I := I)
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric 0)
        (x i) y ≤ ENNReal.ofReal A →
      CurvatureOperator.Derivatives.curvDerivNorm (I := I) m
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric s) y ≤
          4 * shiLocalUniformBound 2 m 4 1 := by
  filter_upwards [hexpand.eventually_gt_atTop (A + 1 / 2)] with i hi
  intro s hs m y hy
  exact terminalCurvatureNormalizedFlowSeq_curvDerivNorm_bound_on_past_slice
    F hK hdim x hQ i (r i) (hlocal i) hA hi hs m y hy

end HarnackTerminalJets

section HarnackSelectedInjectivity

open _root_.Bundle Filter _root_.Manifold _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [NeZero (Module.finrank ℝ E)]

variable [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

local instance selectedInjTopology : TopologicalSpace F.M := F.topology
local instance selectedInjCharted : ChartedSpace H F.M := F.charted
local instance selectedInjSmooth : IsManifold I ∞ F.M := F.smooth
local instance selectedInjSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact
local instance selectedInjT2 : T2Space F.M := F.t2
local instance selectedInjTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem selectedInj_edist_comm (g : SmoothRiemannianMetric I F.M) (y z : F.M) :
    riemannianEDistOf (I := I) g y z = riemannianEDistOf (I := I) g z y := by
  let _ : RiemannianBundle (fun q : F.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I y z = Manifold.riemannianEDist I z y
  exact Manifold.riemannianEDist_comm (I := I) (x := y) (y := z)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem terminalCurvatureNormalizedFlowSeq_smallBall_volume (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hlarge : 1 / 2 < r * Real.sqrt (F.S.scalar 0 (x i)))
    {s : ℝ} (hs : 0 < s) (hsHalf : s ≤ 1 / 2) :
    ENNReal.ofReal kappa * ENNReal.ofReal s ^ Module.finrank ℝ E ≤
      @riemannianVolumeMeasure E _ _ _ H _ I F.M F.topology F.charted F.smooth
        F.t2 F.sigmaCompact
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric 0)
        {z : F.M | @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
          (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.metric 0)
          (x i) z < ENNReal.ofReal s} := by
  let g : SmoothRiemannianMetric I F.M :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
  let B := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.baseFlowBall (I := I)
    ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i)
    (by change (0 : ℝ) ≤ 0; exact le_rfl) s hs
  have hcontrol : B.IsSpatiallyRmControlled := by
    intro z hz
    change F.M at z
    have hz0 := hz
    have hzreal : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
        z (x i)).toReal < r * Real.sqrt (F.S.scalar 0 (x i)) := by
      change (riemannianEDistOf (I := I) g z (x i)).toReal <
        r * Real.sqrt (F.S.scalar 0 (x i))
      change riemannianEDistOf (I := I) g (x i) z < ENNReal.ofReal s at hz0
      exact (congrArg ENNReal.toReal (selectedInj_edist_comm F g z (x i))).trans_lt
        (((ENNReal.toReal_lt_of_lt_ofReal hz0).trans_le hsHalf).trans hlarge)
    have hRm := terminalCurvatureNormalizedFlowSeq_rmNormSq_bound
      F hK hdim x hQ i r hlocal (s := 0) le_rfl z hzreal
    have hpow : s ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hs.le hsHalf 4
    have hmul := mul_le_mul_of_nonneg_left hRm (pow_nonneg hs.le 4)
    change s ^ 4 *
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) 0 z ≤ 1
    nlinarith
  have hnc := terminalCurvatureNormalizedFlowSeq_noncollapsed F hK x hQ i
    (⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩) B hcontrol
  exact hnc.2

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
def terminalCurvatureNormalizedFlowSeq_baseInjBound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hlarge : ∀ i, 1 / 2 < r i * Real.sqrt (F.S.scalar 0 (x i))) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowScaleInjectivityBound (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ) := by
  classical
  let hscale := Geometry.Comparison.Jacobi.exists_uniform_intrinsicFrame_gronwall_scale
    (Module.finrank ℝ E) (R := (1 / 2 : ℝ)) (K := 4) (by norm_num) (by norm_num)
  let rJ : ℝ := hscale.choose
  have hrJ : 0 < rJ := hscale.choose_spec.1
  have hrJHalf : rJ ≤ 1 / 2 := hscale.choose_spec.2.1
  have herror := hscale.choose_spec.2.2
  let R : ℝ := min rJ (Real.pi / Real.sqrt 4)
  have hR : 0 < R := lt_min hrJ (div_pos Real.pi_pos (by positivity))
  have hRj : R ≤ rJ := min_le_left _ _
  have hRHalf : R ≤ 1 / 2 := hRj.trans hrJHalf
  have hRpi : R ≤ Real.pi / Real.sqrt 4 := min_le_right _ _
  have hs : 0 < R / 8 := by positivity
  have hsHalf : R / 8 ≤ 1 / 2 := by linarith
  have hη : 0 < selectedCGTInjRadius E kappa R :=
    selectedCGTInjRadius_pos (E := E) hK.kappa_pos hR
  let Y := (terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)
  refine { ρ := selectedCGTInjRadius E kappa R, pos := hη, bound := ?_ }
  intro i
  refine ⟨hη, ?_⟩
  intro hcomplete
  let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
  let _ : ChartedSpace H (Y.obj i).M := (Y.obj i).charted
  let _ : IsManifold I ∞ (Y.obj i).M := (Y.obj i).smooth
  let _ : IsManifold I 1 (Y.obj i).M :=
    IsManifold.of_le (I := I) (M := (Y.obj i).M) (n := ∞) (by decide)
  let _ : T2Space (Y.obj i).M := (Y.obj i).t2
  let _ : SigmaCompactSpace (Y.obj i).M := (Y.obj i).sigmaCompact
  let _ : T2Space (TangentBundle I (Y.obj i).M) := (Y.obj i).t2TangentBundle
  let _ : RiemannianBundle (fun y : (Y.obj i).M => TangentSpace I y) :=
    (Y.obj i).riemBundle (I := I)
  let _ : (y : (Y.obj i).M) → InnerProductSpace ℝ (TangentSpace I y) :=
    (Y.obj i).riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E (fun y : (Y.obj i).M => TangentSpace I y) :=
    (Y.obj i).riemBundle_cont (I := I)
  let _ : EMetricSpace (Y.obj i).M := (Y.obj i).emetricSpace (I := I)
  have : IsRiemannianManifold I (Y.obj i).M := ⟨fun _ _ => rfl⟩
  let _ : CompleteSpace (Y.obj i).M := MetricComplete.complete (I := I) (Y.obj i) hcomplete
  let _ : ConnectedSpace (Y.obj i).M := hK.connected
  let hEnorm : IsMetricNorm (I := I) (Y.obj i).metric := by
    intro y v
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (Y.obj i).metric y v
  let g : SmoothRiemannianMetric I F.M :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
  have hRm : ∀ y : (Y.obj i).M,
      riemannianEDist I (Y.obj i).basepoint y < ENNReal.ofReal (1 / 2) →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (Y.obj i).metric y 4
        (metricRm04At (I := I) (Y.obj i).metric y)) ≤ 4 := by
    intro y hy
    have hyOf : @riemannianEDistOf E _ _ H _ I (Y.obj i).M
        (Y.obj i).topology (Y.obj i).charted (Y.obj i).smooth
        (Y.obj i).metric (Y.obj i).basepoint y <
        ENNReal.ofReal (1 / 2) := by
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm]
      exact hy
    change F.M at y
    change riemannianEDistOf (I := I) g (x i) y < ENNReal.ofReal (1 / 2) at hyOf
    have hyreal : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
        y (x i)).toReal <
        r i * Real.sqrt (F.S.scalar 0 (x i)) := by
      change (riemannianEDistOf (I := I) g y (x i)).toReal <
        r i * Real.sqrt (F.S.scalar 0 (x i))
      exact (congrArg ENNReal.toReal (selectedInj_edist_comm F g y (x i))).trans_lt
        ((ENNReal.toReal_lt_of_lt_ofReal hyOf).trans (hlarge i))
    have hsq := terminalCurvatureNormalizedFlowSeq_rmNormSq_bound
      F hK hdim x hQ i (r i) (hlocal i) (s := 0) le_rfl y hyreal
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
      (metricRm04 (I := I) g y) ≤ 16 at hsq
    rw [metricRm04_apply] at hsq
    change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
      (metricRm04At (I := I) g y)) ≤ 4
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hfour : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [hfour]
    exact hsq
  have hnonneg := terminalCurvatureNormalizedFlowSeq_nonnegativeCurvatureOperator
    F hK x hQ i (s := 0) le_rfl
  have hRic : RicciBoundedBelow (I := I) (Y.obj i).metric
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) := by
    intro y v
    change F.M at y
    change TangentSpace I y at v
    have hcone : metricAlgebraicCurvatureTensorAt (I := I) g y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) g y).mpr
      intro m c a b
      have hraw := hnonneg y m c a b
      change 0 ≤ ∑ j, ∑ k, c j * c k *
        (metricRm04 (I := I) g y) (vec4 (a j) (b j) (b k) (a k)) at hraw
      simpa only [metricRm04StandardAt_apply, metricRm04_apply] using hraw
    have h := metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) g y hcone v
    change (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) *
      g.inner y v v ≤ ricciTensor (I := I) g y v v
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, neg_zero, zero_mul,
      metricRicciAt_apply_eq_ricciTensor] using h
  have hvolOf := terminalCurvatureNormalizedFlowSeq_smallBall_volume
    F hK hdim x hQ i (r i) (hlocal i) (hlarge i) hs hsHalf
  have hvol : ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDist I (Y.obj i).basepoint y <
          ENNReal.ofReal (R / 8)} := by
    change ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDistOf (I := I) (Y.obj i).metric
          (Y.obj i).basepoint y < ENNReal.ofReal (R / 8)} at hvolOf
    simpa only [riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm]
      using hvolOf
  have hcgt := DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.intrInj_ge_vol_of_ball (I := I) (Y.obj i).metric hEnorm
    (Y.obj i).basepoint (K := 4) (ρ := (1 / 2 : ℝ)) (R := R)
    (by norm_num) hR hRHalf hRpi hRm
    (fun a ha haR => herror a ha (haR.trans hRj))
    (r₀ := R / 8) (s := R / 8) hs hs (by linarith) (by linarith)
    (q := 0) (by norm_num) hRic hvol
  have hhalf : R / 8 / 2 = R / 16 := by ring
  have hadd : R / 8 + R / 8 = R / 4 := by ring
  rw [hhalf, hadd] at hcgt
  have hinj := (selectedCGTInjRadius_le_quotient (E := E) hK.kappa_pos.le hR).trans hcgt
  simpa only [Y, PointedRiemannianManifold.intrinsicInjRadius] using hinj

theorem exists_terminalCurvatureNormalizedFlowSeq_baseInjBound_tail (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop) :
    ∃ N : ℕ, Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowScaleInjectivityBound (I := I)
      (terminalCurvatureNormalizedFlowSeq F hK (fun i => x (N + i))
        (fun i => hQ (N + i)))) := by
  have hevent : ∀ᶠ i in atTop, 1 / 2 < r i * Real.sqrt (F.S.scalar 0 (x i)) :=
    hexpand (eventually_gt_atTop (1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, ⟨terminalCurvatureNormalizedFlowSeq_baseInjBound F hK hdim
    (fun i => x (N + i)) (fun i => r (N + i)) (fun i => hQ (N + i))
    (fun i => hlocal (N + i)) ?_⟩⟩
  intro i
  exact hN (N + i) (Nat.le_add_right N i)

theorem exists_harnack_terminal_blowup_with_baseInjBound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (hunbounded : ¬ BddAbove (Set.range (F.S.scalar 0))) (p : F.M) :
    ∃ (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)),
      (∀ i, 0 < r i ∧ r i ≤ 1 / 2) ∧
      Tendsto (fun i => F.S.scalar 0 (x i)) atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop ∧
      Tendsto (fun i => (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal)
        atTop atTop ∧
      Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
        (riemannianEDistOf (I := I) (F.S.metric 0) p (x i)).toReal) atTop atTop ∧
      (∀ i z, (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i)) ∧
      Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowScaleInjectivityBound (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ)) ∧
      (∀ i, PointedFlowScalarAtBase (I := I)
        ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i) 1) := by
  obtain ⟨x, r, hQ, hr, hQescape, _hQr, hexpand, hdist, hscaledDist,
    _hratio, hlocal, _hbackward, _hclosed⟩ :=
    exists_harnack_terminal_blowup_sequence F hK hunbounded p
  obtain ⟨N, hInj⟩ := exists_terminalCurvatureNormalizedFlowSeq_baseInjBound_tail
    F hK hdim x r hQ hlocal hexpand
  have hshift : Tendsto (fun i : ℕ => N + i) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  refine ⟨(fun i => x (N + i)), (fun i => r (N + i)), (fun i => hQ (N + i)),
    (fun i => hr (N + i)), ?_, ?_, ?_, ?_, (fun i => hlocal (N + i)), hInj, ?_⟩
  · simpa only [Function.comp_def] using hQescape.comp hshift
  · simpa only [Function.comp_def] using hexpand.comp hshift
  · simpa only [Function.comp_def] using hdist.comp hshift
  · simpa only [Function.comp_def] using hscaledDist.comp hshift
  · intro i
    exact terminalCurvatureNormalizedFlowSeq_scalar_base F hK
      (fun j => x (N + j)) (fun j => hQ (N + j)) i

end HarnackSelectedInjectivity

section HarnackSurfaceBounded

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

local instance surfaceBoundedTopology : TopologicalSpace F.M := F.topology
local instance surfaceBoundedCharted : ChartedSpace H F.M := F.charted
local instance surfaceBoundedSmooth : IsManifold I ∞ F.M := F.smooth
local instance surfaceBoundedSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance surfaceBoundedT2 : T2Space F.M := F.t2
local instance surfaceBoundedTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ} [NeZero (Module.finrank ℝ E)]

private theorem surfaceBounded_selected_metric_compactness
    (hK : KLim kappa F) (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop)
    (hinj : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowScaleInjectivityBound (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ)) :
    ∃ P : Convergence.MetricCompactLimit (I := I)
        ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)),
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let C := P.convergence.metrics.domain k
        let _ : TopologicalSpace (Convergence.MetricSourceDomain (I := I) P.maps k) := C.topology
        let _ : ChartedSpace H (Convergence.MetricSourceDomain (I := I) P.maps k) := C.charted
        let _ : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) P.maps k) := C.smooth
        C.referenceMetric = C.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  let X := terminalCurvatureNormalizedFlowSeq F hK x hQ
  have hcomplete : SeqMetricComplete (I := I) (X.atZero (I := I)) :=
    (terminalCurvatureNormalizedFlowSeq_complete F hK x hQ).at_time
      (by change (0 : ℝ) ≤ 0; exact le_rfl)
  apply exists_local_pointed_metric_compactness (X.atZero (I := I)) hcomplete
    (terminalCurvatureNormalizedFlowSeq_connected F hK x hQ) hinj
  intro A hA m
  refine ⟨4 * shiLocalUniformBound 2 m 4 1,
    mul_nonneg (by norm_num) (shiLocalUniformBound_nonneg _ _ _ _), ?_⟩
  filter_upwards [eventually_terminalCurvatureNormalizedFlowSeq_curvDerivNorm_bound
    F hK hdim x hQ r hlocal hexpand hA.le] with i hi
  dsimp only
  intro y hy
  change F.M at y
  exact hi 0 le_rfl m y hy

namespace KLim

variable {F}

omit [NeZero (Module.finrank ℝ E)] in
theorem surface_terminal_bddAbove (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2) : BddAbove (Set.range (F.S.scalar 0)) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  by_contra hunbounded
  obtain ⟨x, r, hQ, _hr, _hQescape, hexpand, hdist, hscaled, hlocal,
    ⟨hinj⟩, _hbase⟩ :=
    exists_harnack_terminal_blowup_with_baseInjBound F hK hdim hunbounded F.basepoint
  obtain ⟨P, hcanonical, hreference, hconnected⟩ :=
    surfaceBounded_selected_metric_compactness F hK hdim x r hQ hlocal hexpand hinj
  exact false_of_harnack_terminal_normalized_metric_compactness F hK hdim
    F.basepoint x hQ hdist hscaled P hcanonical hreference hconnected

omit [NeZero (Module.finrank ℝ E)] in
theorem surface_exists_global_scalar_bound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ C : ℝ, 0 < C ∧ PointedFlowScalarBounded (I := I) F C := by
  obtain ⟨C, hC⟩ := hK.surface_terminal_bddAbove hdim
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  apply hK.scalarBounded_of_terminal_bound
  intro x
  exact (hC (Set.mem_range_self x)).trans (le_max_right _ _)

omit [NeZero (Module.finrank ℝ E)] in
theorem surface_exists_global_curvature_bound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ C : ℝ, 0 < C ∧ PointedFlowScalarBounded (I := I) F C ∧
      PointedFlowRmNormSqBounded (I := I) F (C ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := hK.surface_exists_global_scalar_bound hdim
  refine ⟨C, hCpos, hC, ?_⟩
  intro t ht x
  have hid : F.rmNormSq (I := I) t x = F.S.scalar t x ^ 2 := by
    simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using
      metricRm_normSq_eq_scalar_sq_of_finrank_two (I := I)
        (F.S.metric t) hdim x
  rw [hid]
  exact pow_le_pow_left₀ (hC t ht x).1 (hC t ht x).2 2

omit [NeZero (Module.finrank ℝ E)] in
theorem surface_toIsAncientKappaSolution (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2) : IsAncientKappaSolution kappa F := by
  obtain ⟨C, hC⟩ := hK.surface_terminal_bddAbove hdim
  exact hK.toIsAncientKappaSolution (fun x => hC (Set.mem_range_self x))

end KLim

end HarnackSurfaceBounded

section HarnackSurfaceClassification

open scoped EuclideanSpace

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance surfaceUpgradeTopology : TopologicalSpace F.M := F.topology
local instance surfaceUpgradeCharted : ChartedSpace H F.M := F.charted
local instance surfaceUpgradeSmooth : IsManifold I ∞ F.M := F.smooth

theorem KLim.surface_bounded_and_classified
    {kappa : ℝ} (hK : KLim kappa F) (hdim : Module.finrank ℝ E = 2) :
    (∃ C : ℝ, 0 < C ∧ PointedFlowScalarBounded (I := I) F C ∧
      PointedFlowRmNormSqBounded (I := I) F (C ^ 2)) ∧
    IsAncientKappaSolution kappa F ∧
    ∃ T : ℝ, 0 < T ∧ ∃ pi : SphereTwo → F.M,
      IsLocalDiffeomorph (𝓡 2) I ∞ pi ∧ IsCoveringMap pi ∧ Function.Surjective pi ∧
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (v w : TangentSpace (𝓡 2) x),
        (F.S.metric t).inner (pi x)
            (mfderiv (𝓡 2) I pi x v) (mfderiv (𝓡 2) I pi x w) =
          (2 * (T - t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w) ∧
      ((∃ d : SphereTwo ≃ₘ⟮𝓡 2, I⟯ F.M, ∀ x : SphereTwo, d x = pi x) ∨
        ∃ d : DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient ≃ₘ⟮𝓡 2, I⟯ F.M,
          ∀ x : SphereTwo, d (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj x) = pi x) ∧
      (∀ d : SphereTwo ≃ₜ SphereTwo, pi ∘ d = pi →
        d = Homeomorph.refl SphereTwo ∨ ∀ x : SphereTwo, d x = -x) ∧
      (Nonempty (DifferentialGeometry.Topology.Manifold.Orientation.SurfaceOrientation I F.M) →
        ∃ d : SphereTwo ≃ₘ⟮𝓡 2, I⟯ F.M, ∀ x : SphereTwo, d x = pi x) := by
  have hA : IsAncientKappaSolution kappa F := hK.surface_toIsAncientKappaSolution hdim
  exact ⟨hK.surface_exists_global_curvature_bound hdim, hA,
    ancientKappaSurface_two_dimensional_classification F hA hdim⟩

end HarnackSurfaceClassification

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
