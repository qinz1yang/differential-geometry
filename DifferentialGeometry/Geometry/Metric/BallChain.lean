import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.MetricSpace.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Metric

theorem exists_ball_chain_of_radial_geodesics_of_step
    {X : Type*} [PseudoEMetricSpace X] (p : X) {S δ : ℝ}
    (hS : 0 ≤ S) (N : ℕ) (hN : 0 < N)
    (hstep : S / (N : ℝ) ≤ δ)
    (hseg : ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ γ : ℝ → X, γ 0 = p ∧ γ (edist p x).toReal = x ∧
        ∀ s ∈ Icc 0 (edist p x).toReal, ∀ t ∈ Icc 0 (edist p x).toReal,
          edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ c : ℕ → X, c 0 = p ∧ c N = x ∧
        (∀ k ≤ N, edist p (c k) ≤ ENNReal.ofReal S) ∧
        ∀ k < N, edist (c k) (c (k + 1)) ≤ ENNReal.ofReal δ := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  intro x hx
  obtain ⟨γ, h0, hL, hdist⟩ := hseg x hx
  let L := (edist p x).toReal
  change γ L = x at hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLS : L ≤ S := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    simpa only [L, ENNReal.toReal_ofReal hS] using hle
  have hparam (k : ℕ) (hk : k ≤ N) : (k : ℝ) * L / (N : ℝ) ∈ Icc 0 L := by
    refine ⟨by positivity, ?_⟩
    apply (div_le_iff₀ hNr).mpr
    have hkn : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    nlinarith
  let c : ℕ → X := fun k => γ ((k : ℝ) * L / (N : ℝ))
  have htimeN : (N : ℝ) * L / (N : ℝ) = L := by field_simp
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · simpa only [c, Nat.cast_zero, zero_mul, zero_div] using h0
  · simpa only [c, htimeN] using hL
  · intro k hk
    change edist p (γ ((k : ℝ) * L / (N : ℝ))) ≤ ENNReal.ofReal S
    have hkL := hparam k hk
    have hkL' : (k : ℝ) * L / (N : ℝ) ∈ Icc 0 (edist p x).toReal := by
      simpa only [L] using hkL
    have hd := hdist 0 ⟨le_rfl, ENNReal.toReal_nonneg⟩ ((k : ℝ) * L / (N : ℝ)) hkL'
    rw [← h0, hd, zero_sub, abs_neg, abs_of_nonneg hkL.1]
    exact ENNReal.ofReal_le_ofReal (hkL.2.trans hLS)
  · intro k hk
    change edist (γ ((k : ℝ) * L / (N : ℝ)))
      (γ (((k + 1 : ℕ) : ℝ) * L / (N : ℝ))) ≤ ENNReal.ofReal δ
    have hkL := hparam k hk.le
    have hk1L := hparam (k + 1) hk
    have hkL' : (k : ℝ) * L / (N : ℝ) ∈ Icc 0 (edist p x).toReal := by
      simpa only [L] using hkL
    have hk1L' : ((k + 1 : ℕ) : ℝ) * L / (N : ℝ) ∈ Icc 0 (edist p x).toReal := by
      simpa only [L] using hk1L
    have hd := hdist ((k : ℝ) * L / (N : ℝ)) hkL'
      (((k + 1 : ℕ) : ℝ) * L / (N : ℝ)) hk1L'
    rw [hd]
    have hdiff : (k : ℝ) * L / (N : ℝ) - ((k + 1 : ℕ) : ℝ) * L / (N : ℝ) =
        -(L / (N : ℝ)) := by push_cast; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hL0 hNr.le)]
    exact ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_right hLS hNr.le).trans hstep)

theorem exists_uniform_ball_chain_of_radial_geodesics
    {X : Type*} [PseudoEMetricSpace X] (p : X) {S δ : ℝ}
    (hS : 0 ≤ S) (hδ : 0 < δ)
    (hseg : ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ γ : ℝ → X, γ 0 = p ∧ γ (edist p x).toReal = x ∧
        ∀ s ∈ Icc 0 (edist p x).toReal, ∀ t ∈ Icc 0 (edist p x).toReal,
          edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ N : ℕ, 0 < N ∧ ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ c : ℕ → X, c 0 = p ∧ c N = x ∧
        (∀ k ≤ N, edist p (c k) ≤ ENNReal.ofReal S) ∧
        ∀ k < N, edist (c k) (c (k + 1)) ≤ ENNReal.ofReal δ := by
  let N := Nat.ceil (S / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep : S / (N : ℝ) ≤ δ := by
    have hceil := Nat.le_ceil (S / δ)
    have hbound : S / δ ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    have hmul := (div_le_iff₀ hδ).mp hbound
    exact (div_le_iff₀ hNr).mpr (by nlinarith)
  exact ⟨N, hN,
    exists_ball_chain_of_radial_geodesics_of_step p hS N hN hstep hseg⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianBallOf_subset_of_inner_le_mul
    (g h : SmoothRiemannianMetric I M) (p : M) {r Q : ℝ} (hQ : 0 < Q)
    (hlocal : ∀ q ∈ riemannianBallOf g p r, ∀ v : TangentSpace I q,
      h.inner q v v ≤ Q * g.inner q v v) :
    riemannianBallOf g p r ⊆ riemannianBallOf h p (Real.sqrt Q * r) := by
  intro z hz
  have hlen : ∀ (k : SmoothRiemannianMetric I M) (γ : ℝ → M) (a b : ℝ),
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨k.toRiemannianMetric⟩;
        pathELength I γ a b) =
        ∫⁻ s in Ioo a b, ENNReal.ofReal (Real.sqrt (k.inner (γ s)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1))) := by
    intro k γ a b
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨k.toRiemannianMetric⟩
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    apply lintegral_congr
    intro s
    exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm k (γ s) _
  obtain ⟨γ, h0, h1, hγ, hγlen⟩ : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = z ∧
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc 0 1) ∧
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        pathELength I γ 0 1) < ENNReal.ofReal r := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    change riemannianEDist I p z < ENNReal.ofReal r at hz
    exact exists_lt_of_riemannianEDist_lt hz
  have hstay : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ riemannianBallOf g p r := by
    intro s hs
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    change riemannianEDist I p (γ s) < ENNReal.ofReal r
    calc
      riemannianEDist I p (γ s) ≤ pathELength I γ 0 s :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hs.2.le)) h0 rfl
          hs.1.le
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl hs.2.le
      _ < ENNReal.ofReal r := hγlen
  have hcomp :
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩;
        pathELength I γ 0 1) ≤ ENNReal.ofReal (Real.sqrt Q) *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        pathELength I γ 0 1) := by
    rw [hlen h, hlen g, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    have hroot := Real.sqrt_le_sqrt
      (hlocal (γ s) (hstay s hs) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1))
    rw [Real.sqrt_mul hQ.le] at hroot
    simpa only [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] using ENNReal.ofReal_le_ofReal hroot
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
  change riemannianEDist I p z < ENNReal.ofReal (Real.sqrt Q * r)
  calc
    riemannianEDist I p z ≤ pathELength I γ 0 1 :=
      riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
    _ ≤ ENNReal.ofReal (Real.sqrt Q) *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
          pathELength I γ 0 1) := hcomp
    _ < ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal r :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
        ENNReal.ofReal_ne_top hγlen
    _ = ENNReal.ofReal (Real.sqrt Q * r) := (ENNReal.ofReal_mul (Real.sqrt_nonneg Q)).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianEDistOf_lt_of_ball_center
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    {p : M} {δ : ℝ}
    (hdom : ∀ q, q ∈ riemannianBallOf g p δ →
      ∀ v : TangentSpace I q, h.inner q v v ≤ c * g.inner q v v)
    (w : M) (hw : w ∈ riemannianBallOf g p δ) :
    riemannianEDistOf h p w < ENNReal.ofReal (Real.sqrt c * δ) := by
  exact riemannianBallOf_subset_of_inner_le_mul g h p (r := δ) hc hdom hw

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_lt_sqrt_mul_sum_of_ball_chain
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    {N : ℕ} {p : ℕ → M} {δ : ℕ → ℝ} (hδ : ∀ k ≤ N, 0 < δ k)
    (hchain : ∀ k < N, p (k + 1) ∈ riemannianBallOf g (p k) (δ k))
    (hdom : ∀ x : M, (∃ k ≤ N, x ∈ riemannianBallOf g (p k) (δ k)) →
      ∀ v : TangentSpace I x, h.inner x v v ≤ c * g.inner x v v) :
    ∀ k ≤ N, ∀ w : M, w ∈ riemannianBallOf g (p k) (δ k) →
      riemannianEDistOf h (p 0) w <
        ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1), δ i) := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    have h0 := riemannianEDistOf_lt_of_ball_center g h hc
      (fun q hq v => hdom q ⟨0, Nat.zero_le _, hq⟩ v) w hw
    rwa [zero_add, Finset.sum_range_one]
  | succ k ih =>
    intro hk w hw
    have hkN : k < N := hk
    have hmem := hchain k hkN
    have h1 := ih hkN.le (p (k + 1)) hmem
    have h2 := riemannianEDistOf_lt_of_ball_center g h hc
      (fun q hq v => hdom q ⟨k + 1, hk, hq⟩ v) w hw
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), δ i :=
      Finset.sum_nonneg fun i hi => (hδ i (by
        have := Finset.mem_range.mp hi
        omega)).le
    have hsq := Real.sqrt_nonneg c
    calc riemannianEDistOf h (p 0) w ≤
          riemannianEDistOf h (p 0) (p (k + 1)) + riemannianEDistOf h (p (k + 1)) w :=
          riemannianEDistOf_triangle h (p 0) (p (k + 1)) w
      _ < ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1), δ i) +
          ENNReal.ofReal (Real.sqrt c * δ (k + 1)) := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1 + 1), δ i) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hsq hs0) (mul_nonneg hsq (hδ (k + 1) hk).le),
            Finset.sum_range_succ _ (k + 1), mul_add]

end DifferentialGeometry.Geometry.Metric
