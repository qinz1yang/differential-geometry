import DifferentialGeometry.Geometry.Comparison.Busemann.Support.HessianEnergyDecay
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Analysis.Calculus.MonotoneEnergyDecay
import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm.Trace

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set MeasureTheory
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem nonpos_of_monotone_of_energy_decay
    (B N : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (s R : ℝ) (hsR : s < R)
    (hB : ContinuousAt (B R) s) (hG : ContinuousAt G s)
    (hmono : ∀ t S, t < R → R ≤ S → B R t ≤ B S t)
    (hbound : ∀ t S, t < S → 0 ≤ N S t ∧ |B S t| ≤ Real.sqrt (N S t) * G t)
    (hN : ∀ S, ContinuousOn (N S) (Iio S))
    (henergy : ∀ a b, a ≤ b → Tendsto (fun S => ∫ t in a..b, N S t) atTop (𝓝 0)) :
    B R s ≤ 0 :=
  DifferentialGeometry.Analysis.nonpos_of_monotone_of_energy_decay
    B N G s R hsR hB hG hmono hbound hN henergy

private theorem bilin_eq_zero_of_nonpos_of_trace_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, B v v ≤ 0)
    (ht : ∑ i, B (b i) (b i) = 0) : B = 0 :=
  _root_.bilin_eq_zero_of_nonpos_of_trace_zero b B hs hn ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
private theorem levi_hessian_apply (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (v w : TangentSpace I x) :
    leviHessSec (I := I) g f hf x (vec2 (I := I) v w) = hessFun (I := I) g f x v w := by
  rw [hessFun_eq_cov_grad (I := I) g hf x v w]
  exact hessSec_inner_cov (I := I) (leviCivitaConnectionOfMetric (I := I) g)
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally (I := I) g)
    g (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g) f hf x v w

omit [NeZero (Module.finrank ℝ E)] in
private theorem hessian_diagonal_continuous_at_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) {x : M} (hx : x ∈ U) :
    ContinuousAt (fun y => hessFun (I := I) g f y (X y) (X y)) x := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have hc := (tensor0SField_eval_smooth_slots_contMDiffAt (I := I)
    (leviHessSec (I := I) g F hF) (fun _ : Fin 2 => X) x).continuousAt
  apply hc.congr
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  have hvec : (fun _ : Fin 2 => X y) = vec2 (I := I) (X y) (X y) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, levi_hessian_apply g hF, hessFun_congr (I := I) g hy]

omit [NeZero (Module.finrank ℝ E)] in
private theorem hessian_diagonal_bound_on (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    |hessFun (I := I) g f x v v| ≤
      Real.sqrt (chartHessFrobeniusSq (I := I) g f x) * g.inner x v v := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have hb := abs_apply_le_norm0S (I := I) g x 2 (leviHessSec (I := I) g F hF x)
    (vec2 (I := I) v v)
  rw [levi_hessian_apply g hF, hessSec_normSq (I := I) g hF x,
    hessFun_congr (I := I) g hFf] at hb
  have hnorm : chartHessFrobeniusSq (I := I) g F x = chartHessFrobeniusSq (I := I) g f x := by
    have heq := hessFun_congr (I := I) g hFf
    have hcomp (i j : Fin (Module.finrank ℝ E)) :
        chartHessianTensor (I := I) g x F i j x = chartHessianTensor (I := I) g x f i j x := by
      rw [← hessFun_basis_apply (I := I) g F x i j,
        ← hessFun_basis_apply (I := I) g f x i j, heq]
    simp only [chartHessFrobeniusSq_def, hcomp]
  rw [hnorm] at hb
  have hv : 0 ≤ g.inner x v v := by
    by_cases hzero : v = 0
    · simp [hzero]
    · exact (g.pos x v hzero).le
  simpa only [Fin.prod_univ_two, vec2, Fin.isValue, ite_true, zero_ne_one,
    one_ne_zero, ite_false, ← sq, Real.sq_sqrt hv] using hb

end Local

section Line

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem lineDistanceSupport_hessian_nonpos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (s R : ℝ) (hsR : s < R)
    (v : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u s)) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    hessFun (I := I) g (lineDistanceSupport eta R) (eta s) v v ≤ 0 := by
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) (eta s) v
  let B := fun S t => hessFun (I := I) g (lineDistanceSupport eta S) (eta t) (X (eta t)) (X (eta t))
  let N := fun S t => chartHessFrobeniusSq (I := I) g (lineDistanceSupport eta S) (eta t)
  let G := fun t => g.inner (eta t) (X (eta t)) (X (eta t))
  have hdiag : B R s ≤ 0 := by
    apply nonpos_of_monotone_of_energy_decay B N G s R hsR
    · obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
        g hEnorm p u hu hiso s R hsR
      exact (hessian_diagonal_continuous_at_on g hU hf X hx).comp hiso.continuous.continuousAt
    · exact (TangentBundle.continuous_g_inner_of_smooth_sections (I := I) g X X).continuousAt.comp
        hiso.continuous.continuousAt
    · intro t S ht hS
      exact lineDistanceSupport_hessian_mono (I := I) g hEnorm p u hu hiso t R S ht hS (X (eta t))
    · intro t S ht
      refine ⟨lineDistanceSupport_hessianNorm_nonneg (I := I) g hEnorm p u hu hiso t S ht, ?_⟩
      obtain ⟨U, hU, hx, hf⟩ := exists_open_smooth_lineDistanceSupport (I := I)
        g hEnorm p u hu hiso t S ht
      exact hessian_diagonal_bound_on g hU hf hx (X (eta t))
    · exact continuousOn_lineDistanceSupport_hessianNorm (I := I) g hEnorm p u hu hiso
    · exact fun a b hab => tendsto_lineDistanceSupport_hessian_energy_zero (I := I)
        g hEnorm hRic p u hu hiso a b hab
  dsimp only [B] at hdiag
  rw [hX] at hdiag
  exact hdiag

theorem tendsto_lineDistanceSupport_hessian_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u)) (s : ℝ)
    (v w : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u s)) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    Tendsto (fun R => hessFun (I := I) g (lineDistanceSupport eta R) (eta s) v w)
      atTop (𝓝 0) ∧
    Tendsto (fun R => hessFun (I := I) g (lineDistanceSupport (fun t => eta (-t)) R)
      (eta s) v w) atTop (𝓝 0) := by
  classical
  let eta := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨L, hsym, hp, hm, htrace⟩ :=
    exists_lineDistanceSupport_opposite_hessian_limits (I := I) g hEnorm hRic p u hu hiso s
  have hb : ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (eta s)),
      ∀ i j, g.inner (eta s) (b i) (b j) = if i = j then 1 else 0 :=
    exists_orthonormal_basis (I := I) g (eta s)
  obtain ⟨b, hON⟩ := hb
  have hnonpos (z : TangentSpace I (eta s)) : L z z ≤ 0 := by
    apply le_of_tendsto (hp z z)
    filter_upwards [eventually_gt_atTop s] with R hR
    exact lineDistanceSupport_hessian_nonpos (I := I) g hEnorm hRic p u hu hiso s R hR z
  have hzero : L = 0 := bilin_eq_zero_of_nonpos_of_trace_zero b L hsym hnonpos (htrace b hON)
  constructor
  · simpa only [hzero, LinearMap.zero_apply] using hp v w
  · simpa only [hzero, LinearMap.zero_apply, neg_zero] using hm v w

theorem tendstoUniformlyOn_lineDistanceSupport_hessian_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hiso : Isometry (intrinsicGeodesic (I := I) g hEnorm p u))
    (b : (s : ℝ) → Module.Basis (Fin (Module.finrank ℝ E)) ℝ
      (TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u s)))
    (hON : ∀ s i j, g.inner (intrinsicGeodesic (I := I) g hEnorm p u s)
      (b s i) (b s j) = if i = j then 1 else 0) (A : ℝ) (i j : Fin (Module.finrank ℝ E)) :
    let eta := intrinsicGeodesic (I := I) g hEnorm p u
    TendstoUniformlyOn (fun R s => hessFun (I := I) g (lineDistanceSupport eta R)
      (eta s) (b s i) (b s j)) (fun _ => 0) atTop (Icc (-A) A) ∧
    TendstoUniformlyOn (fun R s => hessFun (I := I) g (lineDistanceSupport (fun t => eta (-t)) R)
      (eta s) (b s i) (b s j)) (fun _ => 0) atTop (Icc (-A) A) := by
  obtain ⟨L, _, _, hL⟩ :=
    exists_lineDistanceSupport_hessian_limits_locally_uniform (I := I) g hEnorm hRic p u hu hiso
  obtain ⟨hp, hm⟩ := hL b hON A i j
  have heq : ∀ s ∈ Icc (-A) A, L s (b s i) (b s j) = 0 := by
    intro s hs
    exact tendsto_nhds_unique (hp.tendsto_at hs)
      (tendsto_lineDistanceSupport_hessian_zero (I := I) g hEnorm hRic p u hu hiso s
        (b s i) (b s j)).1
  refine ⟨hp.congr_right (fun s hs => heq s hs), hm.congr_right ?_⟩
  intro s hs
  simp only [heq s hs, neg_zero]

end Line

end DifferentialGeometry.Geometry.Topology

end
