module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Order.ProjIcc
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Viscosity
public import DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.Differentiability
public import DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.QuadraticHamiltonian
public import DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.Stability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardFlowSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniformTimeJetConvergence
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Spacetime
public import DifferentialGeometry.Topology.UniformConvergence.LocallyUniformConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLengthHamiltonJacobiPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLengthHeatTest
public import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology NNReal
universe u uE uH

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem hamilton_jacobi_test_in_chart
    (g : SmoothRiemannianMetric I M) (p : M) {t : ℝ} {x : M}
    (hx : x ∈ (chartAt H p).source)
    (hxint : extChartAt I p x ∈ interior (extChartAt I p).target)
    (phi : ℝ × E → ℝ) (hphi : DifferentiableAt ℝ phi (t, extChartAt I p x)) :
    deriv (fun s => phi (s, extChartAt I p x)) t +
      (1 / 2 : ℝ) * normGradSqFun g (fun y => phi (t, extChartAt I p y)) x =
    fderiv ℝ phi (t, extChartAt I p x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g p k i (extChartAt I p x) *
          fderiv ℝ phi (t, extChartAt I p x) (0, chartModelBasis E i) *
          fderiv ℝ phi (t, extChartAt I p x) (0, chartModelBasis E k) := by
  have ht := hphi.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (extChartAt I p x)))
  have hs := hphi.hasFDerivAt.comp (extChartAt I p x)
    ((hasFDerivAt_const t (extChartAt I p x)).prodMk (hasFDerivAt_id (extChartAt I p x)))
  have hg := normGradSqFun_comp_extChartAt g p (f := phi ∘ Prod.mk t) hx hxint
  have hdt : deriv (fun s => phi (s, extChartAt I p x)) t =
      fderiv ℝ phi (t, extChartAt I p x) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using ht.deriv
  rw [hs.fderiv] at hg
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, Function.comp_def] at hg
  rw [hdt, hg]

end Coordinates

section Pullback

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

private theorem redLength_upper_test_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : DifferentiableAt ℝ phi (theta, extChartAt J a x))
    (htest : IsLocalMax (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    fderiv ℝ phi (theta, extChartAt J a x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E'), ∑ i : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a k i (extChartAt J a x) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' i) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) ≤ 0 := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E')
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨mdifferentiableAt_fst,
      (mdifferentiableAt_extChartAt (I := J) hxa).comp (theta, x) (f := Prod.snd) mdifferentiableAt_snd⟩
  have hphiM : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.mdifferentiableAt.comp (theta, x) hchart
  have htestM : IsLocalMax (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have h := ancient_redLength_hamilton_jacobi_upper_test_of_local_pullback_metric
    F hF p Φ U hU hx hc htheta g hg (fun t y => phi (t, extChartAt J a y)) hphiM htestM
  have hxint : extChartAt J a x ∈ interior (extChartAt J a).target := by
    rw [(isOpen_extChartAt_target (I := J) a).interior_eq]
    exact (extChartAt J a).map_source hxs
  rwa [hamilton_jacobi_test_in_chart g a hxa hxint phi hphi] at h

private theorem redLength_lower_test_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : DifferentiableAt ℝ phi (theta, extChartAt J a x))
    (htest : IsLocalMin (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    0 ≤ fderiv ℝ phi (theta, extChartAt J a x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E'), ∑ i : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a k i (extChartAt J a x) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' i) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E')
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨mdifferentiableAt_fst,
      (mdifferentiableAt_extChartAt (I := J) hxa).comp (theta, x) (f := Prod.snd) mdifferentiableAt_snd⟩
  have hphiM : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.mdifferentiableAt.comp (theta, x) hchart
  have htestM : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have h := ancient_redLength_hamilton_jacobi_lower_test_of_local_pullback_metric
    F hF p Φ U hU hx hc htheta g hg (fun t y => phi (t, extChartAt J a y)) hphiM htestM
  have hxint : extChartAt J a x ∈ interior (extChartAt J a).target := by
    rw [(isOpen_extChartAt_target (I := J) a).interior_eq]
    exact (extChartAt J a).map_source hxs
  rwa [hamilton_jacobi_test_in_chart g a hxa hxint phi hphi] at h

private theorem redLength_hamilton_jacobi_chart_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (Phi : ℕ → PartialDiffeomorph J I M F.M ∞) (a : M)
    {V : Set (ℝ × E')} (hV : IsOpen V)
    (hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt J a).target)
    (G : ℕ → ℝ → SmoothRiemannianMetric J M) (g : ℝ → SmoothRiemannianMetric J M)
    (hG : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens M,
      (extChartAt J a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace J x,
        (G n theta).inner x v w = (c n)⁻¹ * (F.S.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv J I (Phi n) x v) (mfderiv J I (Phi n) x w))
    (hA : ∀ k j : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => chartInvGramOnE (I := J) (G n z.1) a k j z.2)
      (fun z => chartInvGramOnE (I := J) (g z.1) a k j z.2) atTop V)
    (hR : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => metricScalarAt (G n z.1) ((extChartAt J a).symm z.2))
      (fun z => metricScalarAt (g z.1) ((extChartAt J a).symm z.2)) atTop V)
    (ha : ∀ k j : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => chartInvGramOnE (I := J) (g z.1) a k j z.2) V)
    (hr : ContinuousOn (fun z : ℝ × E' => metricScalarAt (g z.1) ((extChartAt J a).symm z.2)) V)
    (ell : ℝ × E' → ℝ)
    (hell : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1))
      ell atTop V) :
    let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
        (P : (ℝ × E') →L[ℝ] ℝ) =>
      P (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) (g z.1) a k j z.2 * P (0, chartModelBasis E' j) * P (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt (g z.1) ((extChartAt J a).symm z.2) + r / (2 * z.1)
    ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 1 phi z →
      (IsLocalMax (fun y => ell y - phi y) z → H g z (ell z) (fderiv ℝ phi z) ≤ 0) ∧
      (IsLocalMin (fun y => ell y - phi y) z → 0 ≤ H g z (ell z) (fderiv ℝ phi z)) := by
  let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
      (P : (ℝ × E') →L[ℝ] ℝ) =>
    P (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
      chartInvGramOnE (I := J) (g z.1) a k j z.2 * P (0, chartModelBasis E' j) * P (0, chartModelBasis E' k) -
    (1 / 2 : ℝ) * metricScalarAt (g z.1) ((extChartAt J a).symm z.2) + r / (2 * z.1)
  let f (n : ℕ) (z : ℝ × E') := redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1)
  have hH := DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.continuousOn_quadratic_hamiltonian
    (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') ha hr
  have hHconv :=
    DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.tendstoLocallyUniformlyOn_quadratic_hamiltonian
      (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') hA hR ha hr
  have hcont : ∀ᶠ n in atTop, ContinuousOn (f n) V := by
    apply hG.mono
    intro n hn
    obtain ⟨U, himage, hsource, _⟩ := hn
    intro z hz
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hsp : ContinuousAt (fun y : E' => Phi n ((extChartAt J a).symm y)) z.2 :=
      ((Phi n).mdifferentiableAt (by simp) (hsource hxU)).continuousAt.comp
        (continuousAt_extChartAt_symm'' (hVdomain hz).2)
    have hmap : ContinuousAt (fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) z :=
      (continuous_const.mul continuous_fst).continuousAt.prodMk
        (hsp.comp continuous_snd.continuousAt)
    have hp : (c n * z.1, Phi n ((extChartAt J a).symm z.2)) ∈ Ioi 0 ×ˢ univ :=
      ⟨mul_pos (hc n) (hVdomain hz).1, mem_univ _⟩
    exact (((continuousOn_redLength_space_time_of_ancient F hF p).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).comp
        (f := fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) hmap).continuousWithinAt
  have htests : ∀ᶠ n in atTop, ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 1 phi z →
      (IsLocalMax (fun y => f n y - phi y) z → H (G n) z (f n z) (fderiv ℝ phi z) ≤ 0) ∧
      (IsLocalMin (fun y => f n y - phi y) z → 0 ≤ H (G n) z (f n z) (fderiv ℝ phi z)) := by
    apply hG.mono
    intro n hn
    obtain ⟨U, himage, hsource, hinner⟩ := hn
    intro z hz phi hphi
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hxs : (extChartAt J a).symm z.2 ∈ (chartAt H' a).source := by
      simpa only [extChartAt_source] using (extChartAt J a).map_target (hVdomain hz).2
    have hright : extChartAt J a ((extChartAt J a).symm z.2) = z.2 :=
      (extChartAt J a).right_inv (hVdomain hz).2
    have hpd : DifferentiableAt ℝ phi z := hphi.differentiableAt (by norm_num)
    have hupper := redLength_upper_test_in_chart F hF p (Phi n) U hsource hxU
      (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi
    have hlower := redLength_lower_test_in_chart F hF p (Phi n) U hsource hxU
      (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi
    simp only [hright, Prod.eta] at hupper hlower
    exact ⟨hupper hpd, hlower hpd⟩
  dsimp only
  intro z hz phi hphi
  constructor
  · intro hmax
    exact DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.upper_test_le_of_tendstoLocallyUniformlyOn
      (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv
      (htests.mono fun n hn z hz phi hp => (hn z hz phi hp).1) hz phi hphi hmax
  · intro hmin
    exact DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.lower_test_ge_of_tendstoLocallyUniformlyOn
      (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv
      (htests.mono fun n hn z hz phi hp => (hn z hz phi hp).2) hz phi hphi hmin

end Pullback

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private theorem metricScalar_locally_uniform_of_metric_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (g n t) (S.metric t) R < epsilon)
    (p : M) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E) => metricScalarAt (g n z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (S.metric z.1) ((extChartAt I p).symm z.2)) atTop
      (Ioo c b ×ˢ (extChartAt I p).target) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p))).mpr
  intro Q hQt hQ
  have hK : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hKt : Prod.snd '' Q ⊆ (extChartAt I p).target := by
    rintro y ⟨z, hz, rfl⟩
    exact (hQt hz).2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ := uniform_metricScalar_jets_of_metric_convergence_on_closed_interval
    S hS hac hcb hslab hreg g R isCompact_Icc Subset.rfl hconv p hK hKt 0
      (epsilon / 2) (half_pos hepsilon)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have hh := hN n hn z.1 ⟨(hQt hz).1.1.le, (hQt hz).1.2.le⟩ z.2 ⟨z, hz, rfl⟩
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hepsilon)

end Metric

section BackwardFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

omit [NeZero (Module.finrank ℝ E)] in
private theorem backward_solution_chart_coefficients_continuous
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (a : L.M) :
    (∀ k j : Fin (Module.finrank ℝ E), ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (L.S.metric (1 - w.1)) a k j w.2)
      (Ioi 1 ×ˢ (extChartAt I a).target)) ∧
    ContinuousOn (fun w : ℝ × E => metricScalarAt (L.S.metric (1 - w.1)) ((extChartAt I a).symm w.2))
      (Ioi 1 ×ˢ (extChartAt I a).target) := by
  constructor
  · intro k j
    have hh := DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartInvGramOnE_continuousOn L.isSolution.smoothMetric
      (J := Iio 0) Subset.rfl a k j
    apply hh.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    intro w hw
    refine ⟨?_, ?_⟩
    · change 1 - w.1 < 0
      exact sub_neg.mpr hw.1
    · rw [(isOpen_extChartAt_target (I := I) a).interior_eq]
      exact hw.2
  · have hxcont : ContinuousOn (fun w : ℝ × E => (extChartAt I a).symm w.2)
        (Ioi 1 ×ˢ (extChartAt I a).target) :=
      (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hw => hw.2)
    have hh : ContinuousOn (fun w : ℝ × L.M => metricScalarAt (L.S.metric w.1) w.2)
        (Iic 0 ×ˢ univ) := L.isSolution.scalarCont
    have hmap : ContinuousOn (fun w : ℝ × E => (1 - w.1, (extChartAt I a).symm w.2))
        (Ioi 1 ×ˢ (extChartAt I a).target) :=
      (continuous_const.sub continuous_fst).continuousOn.prodMk hxcont
    have hmaps : MapsTo (fun w : ℝ × E => (1 - w.1, (extChartAt I a).symm w.2))
        (Ioi 1 ×ˢ (extChartAt I a).target) (Iic 0 ×ˢ univ) := by
      intro w hw
      refine ⟨?_, mem_univ _⟩
      change 1 - w.1 ≤ 0
      exact sub_nonpos.mpr hw.1.le
    have hresult := hh.comp hmap hmaps
    exact hresult

theorem hamilton_jacobi_tests_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 1 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    let H := fderiv ℝ phi z (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a k j z.2 *
          fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k) -
      (1 / 2 : ℝ) * metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
      f z / (2 * z.1)
    (IsLocalMax (fun w => f w - phi w) z → H ≤ 0) ∧
      (IsLocalMin (fun w => f w - phi w) z → 0 ≤ H) := by
  obtain ⟨K, ⟨hKn, hK⟩, hKt⟩ := (compact_basis_nhds z.2).mem_iff.mp
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz.2)
  let V := Ioo (1 : ℝ) T ×ˢ interior K
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_interior
  have hzV : z ∈ V := ⟨hz.1, mem_interior_iff_mem_nhds.mpr hKn⟩
  have hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨zero_lt_one.trans hw.1.1, hKt (interior_subset hw.2)⟩
  let G' := fun n theta => G n (1 - theta)
  let g := fun theta => L.S.metric (1 - theta)
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  have hcompact : IsCompact ((extChartAt I a).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)
  have hlocal : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens L.M,
      (extChartAt I a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set L.M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G' n theta).inner x v w = (c n)⁻¹ * (F.S.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w) := by
    filter_upwards [hG _ hcompact] with n hn
    obtain ⟨U, hU, hKU, hUsrc, hinner⟩ := hn
    refine ⟨⟨U, hU⟩, ?_, hUsrc, ?_⟩
    · rintro x ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact hKU ⟨w.2, interior_subset hw.2, rfl⟩
    · intro theta x hx v w
      have htime : c n * ((1 - theta) - 1) = -(c n * theta) := by ring
      simpa only [G', htime] using hinner (1 - theta) x hx v w
  have hinterval : Icc (1 - T) 0 ⊆ Iic (0 : ℝ) := fun _ ht => ht.2
  have hslab : Icc (-T) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := fun _ ht => ht.2
  have hreg : Ioo (-T) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := fun _ ht => ht.2
  have hleft : -T < 1 - T := by linarith
  have hright : 1 - T < 0 := by linarith
  let P : ℝ × E → ℝ × E := fun w => (1 - w.1, w.2)
  have hP : Continuous P := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hPV : MapsTo P V (Ioo (1 - T) 0 ×ˢ (extChartAt I a).target) := by
    intro w hw
    exact ⟨⟨by dsimp only [P]; linarith only [hw.1.2],
      by dsimp only [P]; linarith only [hw.1.1]⟩, hKt (interior_subset hw.2)⟩
  have hA (k j : Fin (Module.finrank ℝ E)) : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => chartInvGramOnE (I := I) (G' n w.1) a k j w.2)
      (fun w => chartInvGramOnE (I := I) (g w.1) a k j w.2) atTop V :=
    (chartInvGram_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a k j).comp P hPV hP.continuousOn
  have hR : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => metricScalarAt (G' n w.1) ((extChartAt I a).symm w.2))
      (fun w => metricScalarAt (g w.1) ((extChartAt I a).symm w.2)) atTop V :=
    (metricScalar_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a).comp P hPV hP.continuousOn
  have hVcont : V ⊆ Ioi 1 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨hw.1.1, (hVdomain hw).2⟩
  obtain ⟨hga, hgr⟩ := backward_solution_chart_coefficients_continuous L a
  have ha (k j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (g w.1) a k j w.2) V := (hga k j).mono hVcont
  have hxcont : ContinuousOn (fun w : ℝ × E => (extChartAt I a).symm w.2) V :=
    (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hw => (hVdomain hw).2)
  have hr : ContinuousOn (fun w : ℝ × E => metricScalarAt (g w.1) ((extChartAt I a).symm w.2)) V :=
    hgr.mono hVcont
  have hf : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => redLength F.S 0 p (Phi n ((extChartAt I a).symm w.2)) (c n * w.1)) f atTop V := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mpr
    intro Q hQV hQ
    let B : ℝ × E → L.M × Icc (1 : ℝ) T :=
      fun w => ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    have hB : ContinuousOn B V := hxcont.prodMk (continuous_projIcc.comp continuous_fst).continuousOn
    have himage := hQ.image_of_continuousOn (hB.mono hQV)
    have hcQ := Metric.tendstoUniformlyOn_iff.mp (hell (B '' Q) himage)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [hcQ epsilon hepsilon] with n hn
    intro w hw
    have ht : w.1 ∈ Icc (1 : ℝ) T := ⟨(hQV hw).1.1.le, (hQV hw).1.2.le⟩
    have hh := hn (B w) ⟨w, hw, rfl⟩
    simpa only [B, f, projIcc_of_mem hT.le ht] using hh
  exact redLength_hamilton_jacobi_chart_limit F hF p c hc Phi a hV hVdomain
    G' g hlocal hA hR ha hr f hf z hzV phi hphi

theorem backward_flow_reducedLength_limit_hamilton_jacobi_tests_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 1 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    let H := fderiv ℝ phi z (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a k j z.2 *
          fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k) -
      (1 / 2 : ℝ) * metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
      f z / (2 * z.1)
    (IsLocalMax (fun w => f w - phi w) z → H ≤ 0) ∧
      (IsLocalMin (fun w => f w - phi w) z → 0 ≤ H) := by
  apply hamilton_jacobi_tests_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh

theorem backward_flow_reducedLength_limit_hamilton_jacobi_ae_in_chart
    [MeasurableSpace E] [BorelSpace E]
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.metric 0) x y).toReal + |(s : ℝ) - t|))
    (a : L.M) (μ : MeasureTheory.Measure (ℝ × E)) [μ.IsAddHaarMeasure] :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    ∀ᵐ z ∂μ.restrict (Ioo 1 T ×ˢ (extChartAt I a).target),
      fderiv ℝ f z (1, 0) + (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a k j z.2 *
            fderiv ℝ f z (0, chartModelBasis E j) * fderiv ℝ f z (0, chartModelBasis E k) -
        (1 / 2 : ℝ) * metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
        f z / (2 * z.1) = 0 := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace H L.M
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  let Ω := Ioo (1 : ℝ) T ×ˢ (extChartAt I a).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) a)
  have hf : LocallyLipschitzOn Ω f :=
    (DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_comp_extChartAt_symm_of_spacetime_bounds
      (L.S.metric 0) L.basepoint hT.le ell hLip a).mono
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  let HJ : (ℝ × E) → ℝ → ((ℝ × E) →L[ℝ] ℝ) → ℝ := fun z r p =>
    p (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a k j z.2 *
        p (0, chartModelBasis E j) * p (0, chartModelBasis E k) -
      (1 / 2 : ℝ) * metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
      r / (2 * z.1)
  apply DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.ae_eq_zero_of_tests_of_locallyLipschitzOn
    (H := HJ) hΩ hf
  · intro z hz φ hφ
    exact (backward_flow_reducedLength_limit_hamilton_jacobi_tests_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell a hz φ
        (hφ.of_le (by simp)).contDiffAt).1
  · intro z hz φ hφ
    exact (backward_flow_reducedLength_limit_hamilton_jacobi_tests_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell a hz φ
        (hφ.of_le (by simp)).contDiffAt).2
  · obtain ⟨hA, hR⟩ := backward_solution_chart_coefficients_continuous L a
    intro z hz
    have hz' : z.1 ∈ Ioi 1 ×ˢ (extChartAt I a).target := ⟨hz.1.1.1, hz.1.2⟩
    have hdom := (isOpen_Ioi.prod (isOpen_extChartAt_target (I := I) a)).mem_nhds hz'
    have hAc (k j : Fin (Module.finrank ℝ E)) : ContinuousAt
        (fun w : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) =>
          chartInvGramOnE (I := I) (L.S.metric (1 - w.1.1)) a k j w.1.2) z :=
      ((hA k j z.1 hz').continuousAt hdom).comp continuousAt_fst
    have hRc : ContinuousAt
        (fun w : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) =>
          metricScalarAt (L.S.metric (1 - w.1.1)) ((extChartAt I a).symm w.1.2)) z :=
      ((hR z.1 hz').continuousAt hdom).comp continuousAt_fst
    have htime : 2 * z.1.1 ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (zero_lt_one.trans hz.1.1.1))
    apply ContinuousAt.continuousWithinAt
    dsimp only [HJ]
    fun_prop (disch := exact htime)

end BackwardFlow
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology
universe u uE uH

section HeatTestPullback

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [T2Space M] [BoundarylessManifold J M]

omit [BoundarylessManifold J M] in
theorem ancient_redLength_time_deriv_add_laplacian_lower_test_pullback
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2 phi (theta, x))
    (hmin : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z) (theta, x)) :
    deriv (fun t => phi (t, x)) theta + laplacian (leviCivitaConnection g) g (fun y => phi (theta, y)) x ≤
      ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by
  let psi : ℝ × F.M → ℝ := fun z => phi (z.1 / c, Φ.symm z.2)
  have hleft : Φ.symm (Φ x) = x := Φ.left_inv' hx
  have hcancel : c * theta / c = theta := mul_div_cancel_left₀ theta hc.ne'
  have hinv : ContMDiffAt I J 2 Φ.symm (Φ x) :=
    (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source' hx))).of_le (by decide)
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) 2
      (fun z : ℝ × F.M => (z.1 / c, Φ.symm z.2)) (c * theta, Φ x) := by
    have hdiv : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun z : ℝ × F.M => z.1 / c) (c * theta, Φ x) := by
      simp only [div_eq_mul_inv]
      exact contMDiffAt_fst.mul contMDiffAt_const
    exact hdiv.prodMk (hinv.comp (c * theta, Φ x) contMDiffAt_snd)
  have hpsi : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 psi (c * theta, Φ x) := by
    apply ContMDiffAt.comp (c * theta, Φ x) _ hmap
    simpa only [hcancel, hleft] using hphi
  have htend : Tendsto (fun z : ℝ × F.M => (z.1 / c, Φ.symm z.2))
      (𝓝 (c * theta, Φ x)) (𝓝 (theta, x)) := by
    simpa only [hcancel, hleft] using hmap.continuousAt.tendsto
  have hcontact : IsLocalMin (fun z : ℝ × F.M => redLength F.S 0 p z.2 z.1 - psi z)
      (c * theta, Φ x) := by
    have htarget : ∀ᶠ z : ℝ × F.M in 𝓝 (c * theta, Φ x), z.2 ∈ Φ.target :=
      continuous_snd.continuousAt.tendsto.eventually (Φ.open_target.mem_nhds (Φ.map_source' hx))
    filter_upwards [htend.eventually hmin, htarget] with z hz hzt
    have hright : Φ (Φ.symm z.2) = z.2 := Φ.right_inv' hzt
    change redLength F.S 0 p (Φ x) (c * theta) - phi (theta, x) ≤
      redLength F.S 0 p (Φ (Φ.symm z.2)) (c * (z.1 / c)) - phi (z.1 / c, Φ.symm z.2) at hz
    change redLength F.S 0 p (Φ x) (c * theta) - psi (c * theta, Φ x) ≤
      redLength F.S 0 p z.2 z.1 - psi z
    simpa only [psi, hcancel, hleft, hright, mul_div_cancel₀ _ hc.ne'] using hz
  have ht : DifferentiableAt ℝ (fun t => phi (t, x)) theta :=
    (hphi.comp theta (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by norm_num) |>.differentiableAt
  have hdt : deriv (fun t => psi (t, Φ x)) (c * theta) = deriv (fun t => phi (t, x)) theta / c := by
    have hout : HasDerivAt (fun t => phi (t, x)) (deriv (fun t => phi (t, x)) theta) (c * theta / c) :=
      hcancel.symm ▸ ht.hasDerivAt
    simpa only [psi, hleft, Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using
      (hout.comp (c * theta) ((hasDerivAt_id (c * theta)).div_const c)).deriv
  have hs : ContMDiffAt J 𝓘(ℝ, ℝ) 2 (fun y => phi (theta, y)) x :=
    hphi.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hg' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w) := by
    filter_upwards [hg] with y hy
    intro v w
    rw [scaleMetric_inner]
    exact hy v w
  have hlap := laplacian_comp_symm_eq_of_partialDiffeomorph_inner g
    (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))) Φ (x := x) hx hg' hs
  have hspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ((fun y => phi (theta, y)) ∘ Φ.symm) (Φ x) := by
    apply ContMDiffAt.comp (Φ x) _ hinv
    simpa only [hleft] using hs
  have hgrad := (gradientFun_contMDiffAt_one (F.S.metric (-(c * theta))) hspace).mdifferentiableAt (by norm_num)
  change laplacian (leviCivitaConnection (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))))
    (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))) _ _ = _ at hlap
  rw [lcConn_scaleMetric, laplacian_scaleMetric _ _ _ _ hgrad, inv_inv] at hlap
  have hn : Module.finrank ℝ E' = Module.finrank ℝ E :=
    ((Φ.isLocalDiffeomorphAt J I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have hh := ancient_redLength_time_deriv_add_laplacian_lower_test F hF (mul_pos hc htheta) p (Φ x) psi hpsi hcontact
  have hm := mul_le_mul_of_nonneg_left hh hc.le
  rw [hdt] at hm
  simp only [psi, hcancel] at hm
  have hscale : c * (((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / (c * theta)) =
      ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by field_simp
  rw [mul_add, mul_div_cancel₀ _ hc.ne', hscale] at hm
  rw [hn]
  exact hlap ▸ hm

omit [BoundarylessManifold J M] in
theorem ancient_redLength_conjugate_heat_lower_test_pullback
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2 phi (theta, x))
    (hmin : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z) (theta, x)) :
    0 ≤ deriv (fun t => phi (t, x)) theta - laplacian (leviCivitaConnection g) g (fun y => phi (theta, y)) x +
      normGradSqFun g (fun y => phi (theta, y)) x - c * F.S.scalar (-(c * theta)) (Φ x) +
      (Module.finrank ℝ E' : ℝ) / (2 * theta) := by
  have hheat := ancient_redLength_time_deriv_add_laplacian_lower_test_pullback F hF p Φ hx hc htheta g hg phi hphi hmin
  have hHJ := ancient_redLength_hamilton_jacobi_lower_test_pullback F hF p Φ hx hc htheta g hg.self_of_nhds
    (fun t y => phi (t, y)) (hphi.mdifferentiableAt (by norm_num)) hmin
  have halgebra : ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta +
      2 * (redLength F.S 0 p (Φ x) (c * theta) / (2 * theta)) =
      (Module.finrank ℝ E' : ℝ) / (2 * theta) := by ring
  nlinarith

end HeatTestPullback

section BackwardFlowHeatTest

private theorem linear_heat_operator_convergence
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {l : Filter ι} {U : Set (ℝ × E)} (hU : ∀ z ∈ U, z.1 ≠ 0) (b : κ → E) (d : ℝ)
    {A : ι → (ℝ × E) → κ → κ → ℝ} {a : (ℝ × E) → κ → κ → ℝ}
    {B : ι → (ℝ × E) → κ → κ → κ → ℝ} {beta : (ℝ × E) → κ → κ → κ → ℝ}
    (hA : ∀ i j, TendstoLocallyUniformlyOn (fun n x => A n x i j) (fun x => a x i j) l U)
    (hB : ∀ i j k, TendstoLocallyUniformlyOn (fun n x => B n x i j k) (fun x => beta x i j k) l U)
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb : ∀ i j k, ContinuousOn (fun x => beta x i j k) U) :
    ContinuousOn
      (fun z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) =>
        (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
          ∑ i, ∑ j, a z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
            ∑ k, beta z.1 i j k * z.2.2.1 (0, b k))) (U ×ˢ univ) ∧
    TendstoLocallyUniformlyOn
      (fun n (z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) =>
        (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
          ∑ i, ∑ j, A n z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
            ∑ k, B n z.1 i j k * z.2.2.1 (0, b k)))
      (fun z => (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
        ∑ i, ∑ j, a z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
          ∑ k, beta z.1 i j k * z.2.2.1 (0, b k))) l (U ×ˢ univ) := by
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
  have hAA : TendstoLocallyUniformlyOn A a l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun i => tendstoLocallyUniformlyOn_pi.mpr (hA i)
  have hBB : TendstoLocallyUniformlyOn B beta l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun i => tendstoLocallyUniformlyOn_pi.mpr fun j => tendstoLocallyUniformlyOn_pi.mpr (hB i j)
  have haa : ContinuousOn a U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr (ha i)
  have hbb : ContinuousOn beta U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuousOn_pi.mpr (hb i j)
  have hAZ : TendstoLocallyUniformlyOn (fun n (z : Z) => A n z.1) (fun z => a z.1)
      l (U ×ˢ univ) := hAA.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hBZ : TendstoLocallyUniformlyOn (fun n (z : Z) => B n z.1) (fun z => beta z.1)
      l (U ×ˢ univ) := hBB.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hId : TendstoLocallyUniformlyOn (fun _ : ι => (id : Z → Z)) id l (U ×ˢ univ) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro V hV
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV
  let H : ((κ → κ → ℝ) × (κ → κ → κ → ℝ)) × Z → ℝ := fun w =>
    (d / 2 - w.2.2.1) / w.2.1.1 - w.2.2.2.1 (1, 0) -
      ∑ i, ∑ j, w.1.1 i j * (w.2.2.2.2 (0, b i) (0, b j) -
        ∑ k, w.1.2 i j k * w.2.2.2.1 (0, b k))
  have hcoeff : ContinuousOn (fun z : Z => ((a z.1, beta z.1), z)) (U ×ˢ univ) :=
    ((haa.comp continuous_fst.continuousOn Set.mapsTo_fst_prod).prodMk
      (hbb.comp continuous_fst.continuousOn Set.mapsTo_fst_prod)).prodMk continuousOn_id
  have hH (z : Z) (hz : z ∈ U ×ˢ univ) : ContinuousAt H ((a z.1, beta z.1), z) := by
    have ht := hU z.1 hz.1
    dsimp only [H, Z]
    fun_prop (disch := exact ht)
  exact ⟨fun z hz => (hH z hz).comp_continuousWithinAt
      (f := fun y : Z => ((a y.1, beta y.1), y)) (hcoeff z hz),
    ((hAZ.prodMk hBZ).prodMk hId).comp_of_continuousAt hcoeff hH⟩

section Pullback

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

private theorem redLength_heat_lower_test_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : ContDiffAt ℝ 2 phi (theta, extChartAt J a x))
    (htest : IsLocalMin (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    fderiv ℝ phi (theta, extChartAt J a x) (1, 0) +
      ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a i j (extChartAt J a x) *
          (fderiv ℝ (fderiv ℝ phi) (theta, extChartAt J a x) (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
            ∑ k : Fin (Module.finrank ℝ E'), DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) g a i j k (extChartAt J a x) *
              fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k)) ≤
      ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E') 2
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,
      (contMDiffAt_extChartAt' hxa).comp (theta, x) (f := Prod.snd) contMDiffAt_snd⟩
  have hphiM : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.contMDiffAt.comp (theta, x) hchart
  have htestM : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w) := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact hg y hy
  have hh := ancient_redLength_time_deriv_add_laplacian_lower_test_pullback
    F hF p Φ (hU hx) hc htheta g hlocal (fun z => phi (z.1, extChartAt J a z.2)) hphiM htestM
  have ht := (hphi.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt theta
    ((hasDerivAt_id theta).prodMk (hasDerivAt_const theta (extChartAt J a x)))
  have hdt : deriv (fun t => phi (t, extChartAt J a x)) theta =
      fderiv ℝ phi (theta, extChartAt J a x) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using ht.deriv
  rwa [hdt, laplacian_time_slice_comp_extChartAt g a hxa phi hphi] at hh

private theorem redLength_heat_chart_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (Phi : ℕ → PartialDiffeomorph J I M F.M ∞) (a : M)
    {V : Set (ℝ × E')} (hV : IsOpen V)
    (hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt J a).target)
    (G : ℕ → ℝ → SmoothRiemannianMetric J M) (g : ℝ → SmoothRiemannianMetric J M)
    (hG : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens M,
      (extChartAt J a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace J x,
        (G n theta).inner x v w = (c n)⁻¹ * (F.S.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv J I (Phi n) x v) (mfderiv J I (Phi n) x w))
    (hA : ∀ i j : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => chartInvGramOnE (I := J) (G n z.1) a i j z.2)
      (fun z => chartInvGramOnE (I := J) (g z.1) a i j z.2) atTop V)
    (hB : ∀ i j k : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (G n z.1) a i j k z.2)
      (fun z => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2) atTop V)
    (ha : ∀ i j : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => chartInvGramOnE (I := J) (g z.1) a i j z.2) V)
    (hb : ∀ i j k : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2) V)
    (ell : ℝ × E' → ℝ)
    (hell : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1))
      ell atTop V) :
    ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMin (fun y => ell y - phi y) z →
        fderiv ℝ phi z (1, 0) +
          ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
            chartInvGramOnE (I := J) (g z.1) a i j z.2 *
              (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
                ∑ k : Fin (Module.finrank ℝ E'), DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E' k)) ≤
          ((Module.finrank ℝ E' : ℝ) / 2 - ell z) / z.1 := by
  let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
      (P : (ℝ × E') →L[ℝ] ℝ) (A : (ℝ × E') →L[ℝ] (ℝ × E') →L[ℝ] ℝ) =>
    ((Module.finrank ℝ E' : ℝ) / 2 - r) / z.1 - P (1, 0) -
      ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) (g z.1) a i j z.2 *
          (A (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
            ∑ k : Fin (Module.finrank ℝ E'), DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2 * P (0, chartModelBasis E' k))
  let f (n : ℕ) (z : ℝ × E') := redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1)
  obtain ⟨hH, hHconv⟩ := linear_heat_operator_convergence
    (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') (Module.finrank ℝ E') hA hB ha hb
  have hcont : ∀ᶠ n in atTop, ContinuousOn (f n) V := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, _⟩ := hn
    intro z hz
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hsp : ContinuousAt (fun y : E' => Phi n ((extChartAt J a).symm y)) z.2 :=
      ((Phi n).mdifferentiableAt (by simp) (hsource hxU)).continuousAt.comp
        (continuousAt_extChartAt_symm'' (hVdomain hz).2)
    have hmap : ContinuousAt (fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) z :=
      (continuous_const.mul continuous_fst).continuousAt.prodMk
        (hsp.comp continuous_snd.continuousAt)
    have hp : (c n * z.1, Phi n ((extChartAt J a).symm z.2)) ∈ Ioi 0 ×ˢ univ :=
      ⟨mul_pos (hc n) (hVdomain hz).1, mem_univ _⟩
    exact (((continuousOn_redLength_space_time_of_ancient F hF p).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).comp
        (f := fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) hmap).continuousWithinAt
  have htests : ∀ᶠ n in atTop, ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMin (fun y => f n y - phi y) z →
        0 ≤ H (G n) z (f n z) (fderiv ℝ phi z) (fderiv ℝ (fderiv ℝ phi) z) := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, hinner⟩ := hn
    intro z hz phi hphi hmin
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hxs : (extChartAt J a).symm z.2 ∈ (chartAt H' a).source := by
      simpa only [extChartAt_source] using (extChartAt J a).map_target (hVdomain hz).2
    have hright : extChartAt J a ((extChartAt J a).symm z.2) = z.2 :=
      (extChartAt J a).right_inv (hVdomain hz).2
    have hpd : ContDiffAt ℝ 2 phi (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by
      simpa only [hright, Prod.eta] using hphi
    have hm : IsLocalMin (fun y : ℝ × E' => f n y - phi y)
        (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by simpa only [hright, Prod.eta] using hmin
    have hh := redLength_heat_lower_test_in_chart F hF p (Phi n) U hsource hxU
      (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi hpd hm
    simp only [hright, Prod.eta] at hh
    exact sub_nonneg.mpr ((le_sub_iff_add_le').mpr hh)
  intro z hz phi hphi hmin
  have hh := DifferentialGeometry.Analysis.Viscosity.lower_test_ge_of_tendstoLocallyUniformlyOn
    (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv htests hz phi hphi hmin
  exact (le_sub_iff_add_le').mp (sub_nonneg.mp hh)

end Pullback
section BackwardFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private theorem backward_solution_heat_coefficients_continuous
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (a : L.M) :
    (∀ i j : Fin (Module.finrank ℝ E), ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (L.S.metric (1 - w.1)) a i j w.2)
      (Ioi 1 ×ˢ (extChartAt I a).target)) ∧
    (∀ i j k : Fin (Module.finrank ℝ E), ContinuousOn
      (fun w : ℝ × E => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - w.1)) a i j k w.2)
      (Ioi 1 ×ˢ (extChartAt I a).target)) := by
  have hmap : Continuous (fun w : ℝ × E => (1 - w.1, w.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo (fun w : ℝ × E => (1 - w.1, w.2))
      (Ioi 1 ×ˢ (extChartAt I a).target) (Iio 0 ×ˢ interior (extChartAt I a).target) := by
    intro w hw
    change 1 - w.1 < 0 ∧ w.2 ∈ interior (extChartAt I a).target
    exact ⟨sub_neg.mpr hw.1, by simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hw.2⟩
  constructor
  · intro i j
    have hh := (DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartInvGramOnE_continuousOn L.isSolution.smoothMetric
      (J := Iio 0) Subset.rfl a i j).comp hmap.continuousOn hmaps
    exact hh
  · intro i j k
    have hh := (DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_continuousOn L.isSolution.smoothMetric
      (J := Iio 0) Subset.rfl (uniqueDiffOn_Iio 0) a i j k).comp hmap.continuousOn hmaps
    exact hh

theorem heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      fderiv ℝ phi z (1, 0) +
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k)) ≤
        ((Module.finrank ℝ E : ℝ) / 2 - f z) / z.1 := by
  obtain ⟨K, ⟨hKn, hK⟩, hKt⟩ := (compact_basis_nhds z.2).mem_iff.mp
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz.2)
  let V := Ioo (1 : ℝ) T ×ˢ interior K
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_interior
  have hzV : z ∈ V := ⟨hz.1, mem_interior_iff_mem_nhds.mpr hKn⟩
  have hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨zero_lt_one.trans hw.1.1, hKt (interior_subset hw.2)⟩
  let G' := fun n theta => G n (1 - theta)
  let g := fun theta => L.S.metric (1 - theta)
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  have hcompact : IsCompact ((extChartAt I a).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)
  have hlocal : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens L.M,
      (extChartAt I a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set L.M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G' n theta).inner x v w = (c n)⁻¹ * (F.S.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w) := by
    as_aux_lemma =>
      filter_upwards [hG _ hcompact] with n hn
      obtain ⟨U, hU, hKU, hUsrc, hinner⟩ := hn
      refine ⟨⟨U, hU⟩, ?_, hUsrc, ?_⟩
      · rintro x ⟨y, ⟨w, hw, rfl⟩, rfl⟩
        exact hKU ⟨w.2, interior_subset hw.2, rfl⟩
      · intro theta x hx v w
        have htime : c n * ((1 - theta) - 1) = -(c n * theta) := by ring
        simpa only [G', htime] using hinner (1 - theta) x hx v w
  have hinterval : Icc (1 - T) 0 ⊆ Iic (0 : ℝ) := fun _ ht => ht.2
  have hslab : Icc (-T) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := fun _ ht => ht.2
  have hreg : Ioo (-T) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := fun _ ht => ht.2
  have hleft : -T < 1 - T := by linarith
  have hright : 1 - T < 0 := by linarith
  let P : ℝ × E → ℝ × E := fun w => (1 - w.1, w.2)
  have hP : Continuous P := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hPV : MapsTo P V (Ioo (1 - T) 0 ×ˢ (extChartAt I a).target) := by
    intro w hw
    exact ⟨⟨by dsimp only [P]; linarith only [hw.1.2],
      by dsimp only [P]; linarith only [hw.1.1]⟩, hKt (interior_subset hw.2)⟩
  have hA (k j : Fin (Module.finrank ℝ E)) : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => chartInvGramOnE (I := I) (G' n w.1) a k j w.2)
      (fun w => chartInvGramOnE (I := I) (g w.1) a k j w.2) atTop V :=
    (chartInvGram_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a k j).comp P hPV hP.continuousOn
  have hB (i j k : Fin (Module.finrank ℝ E)) : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (G' n w.1) a i j k w.2)
      (fun w => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g w.1) a i j k w.2) atTop V :=
    (chartChristoffel_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a i j k).comp P hPV hP.continuousOn
  have hVcont : V ⊆ Ioi 1 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨hw.1.1, (hVdomain hw).2⟩
  obtain ⟨hga, hgb⟩ := backward_solution_heat_coefficients_continuous L a
  have ha (k j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (g w.1) a k j w.2) V := (hga k j).mono hVcont
  have hxcont : ContinuousOn (fun w : ℝ × E => (extChartAt I a).symm w.2) V :=
    (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hw => (hVdomain hw).2)
  have hb (i j k : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × E => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g w.1) a i j k w.2) V := (hgb i j k).mono hVcont
  have hf : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => redLength F.S 0 p (Phi n ((extChartAt I a).symm w.2)) (c n * w.1)) f atTop V := by
    as_aux_lemma =>
      apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mpr
      intro Q hQV hQ
      let B : ℝ × E → L.M × Icc (1 : ℝ) T :=
        fun w => ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
      have hB : ContinuousOn B V := hxcont.prodMk (continuous_projIcc.comp continuous_fst).continuousOn
      have himage := hQ.image_of_continuousOn (hB.mono hQV)
      have hcQ := Metric.tendstoUniformlyOn_iff.mp (hell (B '' Q) himage)
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro epsilon hepsilon
      filter_upwards [hcQ epsilon hepsilon] with n hn
      intro w hw
      have ht : w.1 ∈ Icc (1 : ℝ) T := ⟨(hQV hw).1.1.le, (hQV hw).1.2.le⟩
      have hh := hn (B w) ⟨w, hw, rfl⟩
      simpa only [B, f, projIcc_of_mem hT.le ht] using hh
  exact redLength_heat_chart_limit (I := I) (J := I) (M := L.M) F hF p c hc Phi a hV hVdomain
    G' g hlocal hA hB ha hb f hf z hzV phi hphi

theorem backward_flow_reducedLength_limit_heat_lower_test_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      fderiv ℝ phi z (1, 0) +
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k)) ≤
        ((Module.finrank ℝ E : ℝ) / 2 - f z) / z.1 := by
  apply heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh

variable [NeZero (Module.finrank ℝ E)]

theorem conjugate_heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      0 ≤ fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        (∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a k j z.2 *
            fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k)) -
        metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
        (Module.finrank ℝ E : ℝ) / (2 * z.1) := by
  dsimp only
  intro hmin
  have hheat := heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    F hF p c hc L Phi R G hG hmetric hT ell hell a hz phi hphi hmin
  have hHJ := (hamilton_jacobi_tests_of_rescaled_reducedLength_limit_in_chart
    F hF p c hc L Phi R G hG hmetric hT ell hell a hz phi (hphi.of_le (by norm_num))).2 hmin
  dsimp only at hheat hHJ
  have halgebra : ((Module.finrank ℝ E : ℝ) / 2 - ell ((extChartAt I a).symm z.2, projIcc 1 T hT.le z.1)) / z.1 +
      2 * (ell ((extChartAt I a).symm z.2, projIcc 1 T hT.le z.1) / (2 * z.1)) =
      (Module.finrank ℝ E : ℝ) / (2 * z.1) := by ring
  nlinarith

theorem backward_flow_reducedLength_limit_conjugate_heat_lower_test_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      0 ≤ fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        (∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a k j z.2 *
            fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k)) -
        metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
        (Module.finrank ℝ E : ℝ) / (2 * z.1) := by
  apply conjugate_heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh

theorem perelmanDensity_upper_test_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => ell (x, projIcc 1 T hT.le w.1)) ((extChartAt I a).symm w.2)
    IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) * u z ≤ 0 := by
  let n := Module.finrank ℝ E
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  let A := fun i j => chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a i j z.2
  let B := fun i j k => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - z.1)) a i j k z.2
  let d : E := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A i j * B i j k) • chartModelBasis E k
  have htime : 0 < z.1 := zero_lt_one.trans hz.1.1
  have hD (P : (ℝ × E) →L[ℝ] ℝ) : P (1, d) = P (1, 0) +
      ∑ i : Fin n, ∑ j : Fin n, A i j * ∑ k : Fin n, B i j k * P (0, chartModelBasis E k) := by
    have heq : ((1 : ℝ), d) = (1, (0 : E)) + (0, d) := by ext <;> simp
    rw [heq, map_add]
    change P (1, 0) + P ((ContinuousLinearMap.inr ℝ ℝ E) d) = _
    simp only [d, map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.inr_apply, Finset.mul_sum, mul_assoc]
  have hop (P : (ℝ × E) →L[ℝ] ℝ) (C : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) :
      P (1, d) - (∑ i : Fin n, ∑ j : Fin n, A i j * C (0, chartModelBasis E i) (0, chartModelBasis E j)) =
        P (1, 0) - ∑ i : Fin n, ∑ j : Fin n, A i j *
          (C (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin n, B i j k * P (0, chartModelBasis E k)) := by
    rw [hD]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hquad (P : (ℝ × E) →L[ℝ] ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, A i j * P (0, chartModelBasis E i) * P (0, chartModelBasis E j)) =
        ∑ i : Fin n, ∑ j : Fin n, A i j * P (0, chartModelBasis E j) * P (0, chartModelBasis E i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  dsimp only
  intro hmax
  have hh := perelmanDensity_upper_test_of_conjugate_heat_lower_test n f htime d
    (chartModelBasis E) A (metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2))
    (fun psi hpsi hmin => ?_) phi hphi hmax
  · rw [hop] at hh
    exact hh
  · have h := conjugate_heat_lower_test_of_rescaled_reducedLength_limit_in_chart
      F hF p c hc L Phi R G hG hmetric hT ell hell a hz psi hpsi hmin
    rw [hop, hquad]
    exact h

theorem backward_flow_limit_perelmanDensity_upper_test_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => ell (x, projIcc 1 T hT.le w.1)) ((extChartAt I a).symm w.2)
    IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (L.S.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        metricScalarAt (L.S.metric (1 - z.1)) ((extChartAt I a).symm z.2) * u z ≤ 0 := by
  apply perelmanDensity_upper_test_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh

end BackwardFlow

end BackwardFlowHeatTest

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
