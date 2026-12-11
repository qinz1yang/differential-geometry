module

public import DifferentialGeometry.Geometry.Bundle.TotalSpaceOpenDisk
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalOpenDiskBundle
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceSmul
public import DifferentialGeometry.Analysis.InnerProductSpace.Convexity
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.BandProduct
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalFlowGradient
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.OutwardFieldTwoTargets
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulBaseUnitNormal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem inner_add_smul_le_tube {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (x : M)
    (a b : TangentSpace I x) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    g.inner x (α • a + β • b) (α • a + β • b) ≤ α * g.inner x a a + β * g.inner x b b := by
  let K : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hK : ContinuousAt (fun v : TangentSpace I x => K.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hKb : Bornology.IsVonNBounded ℝ
      {v : TangentSpace I x | RCLike.re (K.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let : NormedAddCommGroup (TangentSpace I x) :=
    K.toNormedAddCommGroupOfTopology hK hKb
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology K hK hKb
  have hinner (u v : TangentSpace I x) : inner ℝ u v = g.inner x u v := rfl
  simpa only [hinner] using
    DifferentialGeometry.Analysis.InnerProductSpace.inner_add_smul_self_le a b hα hβ hαβ

theorem normalFlowProfile_spec {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun τ : ℝ => Real.smoothTransition ((τ - ε / 8) / (ε / 4))) ∧
      (∀ τ, τ ≤ ε / 8 → Real.smoothTransition ((τ - ε / 8) / (ε / 4)) = 0) ∧
      (∀ τ, 3 * ε / 8 ≤ τ → Real.smoothTransition ((τ - ε / 8) / (ε / 4)) = 1) ∧
      (∀ τ, ε / 8 < τ → 0 < Real.smoothTransition ((τ - ε / 8) / (ε / 4))) ∧
      (∀ τ, 0 ≤ Real.smoothTransition ((τ - ε / 8) / (ε / 4)) ∧
        Real.smoothTransition ((τ - ε / 8) / (ε / 4)) ≤ 1) := by
  have hε4 : 0 < ε / 4 := by positivity
  refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun τ hτ => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hε4.le), fun τ hτ => Real.smoothTransition.one_of_one_le ?_,
    fun τ hτ => Real.smoothTransition.pos_of_pos (div_pos (by linarith) hε4),
    fun τ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  rw [le_div_iff₀ hε4]
  linarith

theorem normalFlowCutoff_spec {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun τ : ℝ => Real.smoothTransition ((3 * ε / 4 - τ) / (ε / 8))) ∧
      (∀ τ, τ ≤ 5 * ε / 8 → Real.smoothTransition ((3 * ε / 4 - τ) / (ε / 8)) = 1) ∧
      (∀ τ, 3 * ε / 4 ≤ τ → Real.smoothTransition ((3 * ε / 4 - τ) / (ε / 8)) = 0) ∧
      (∀ τ, 0 ≤ Real.smoothTransition ((3 * ε / 4 - τ) / (ε / 8)) ∧
        Real.smoothTransition ((3 * ε / 4 - τ) / (ε / 8)) ≤ 1) := by
  have hε8 : 0 < ε / 8 := by positivity
  refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _),
    fun τ hτ => Real.smoothTransition.one_of_one_le ?_,
    fun τ hτ => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hε8.le),
    fun τ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  rw [le_div_iff₀ hε8]
  linarith

theorem exists_normalFlowField [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty)
    (hout : ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0)
    {ε : ℝ} (hε : 0 < ε) {ψ : M → TangentBundle I M}
    (hψs : ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ {x | infDist x S < ε})
    (hψ : ∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
      Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S)
    (hψexp : ∀ v ∈ normalSetFinite g S, Real.sqrt (g.inner v.proj v.snd v.snd) < ε →
      ψ (g.expMap v) = v ∧ infDist (g.expMap v) S = Real.sqrt (g.inner v.proj v.snd v.snd))
    (hdS : ContMDiffOn I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => infDist x S)
      {x | 0 < infDist x S ∧ infDist x S < ε})
    (p : M) :
    ∃ (X : (x : M) → TangentSpace I x) (A₂ : ℝ) (prof : ℝ → ℝ), 0 < A₂ ∧
      ContMDiff I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (X x) (X x) ≤ 4) ∧
      (∀ q, A₂ ≤ dist p q → ∀ u ∈ g.finiteMinimizingDirectionsTo {p} q,
        g.inner q (X q) u ≤ -(1 / 4)) ∧
      (∀ q, ε / 6 ≤ infDist q S → ∀ u ∈ g.finiteMinimizingDirectionsTo S q,
        g.inner q (X q) u < 0) ∧
      (∀ q, 0 < infDist q S → infDist q S ≤ 5 * ε / 8 →
        X q = prof (infDist q S) • tubeGradField g S ψ q) ∧
      (∀ q, infDist q S ≤ ε / 8 → X q = 0) ∧
      ContDiff ℝ ∞ prof ∧ (∀ τ, τ ≤ ε / 8 → prof τ = 0) ∧ (∀ τ, 3 * ε / 8 ≤ τ → prof τ = 1) ∧
      (∀ τ, ε / 8 < τ → 0 < prof τ) ∧ (∀ τ, 0 ≤ prof τ ∧ prof τ ≤ 1) := by
  classical
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have : SigmaCompactSpace M := inferInstance
  set m : ℕ∞ω := ((r - 1 : ℕ∞) : ℕ∞ω) with hm
  have hm_top : m ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  set prof : ℝ → ℝ := fun τ => Real.smoothTransition ((τ - ε / 8) / (ε / 4)) with hprofdef
  set θ : ℝ → ℝ := fun τ => Real.smoothTransition ((3 * ε / 4 - τ) / (ε / 8)) with hθdef
  have hPS := normalFlowProfile_spec hε
  have hCS := normalFlowCutoff_spec hε
  have hprofC : ContDiff ℝ ∞ prof := hPS.1
  have hprof0 : ∀ τ, τ ≤ ε / 8 → prof τ = 0 := hPS.2.1
  have hprof1 : ∀ τ, 3 * ε / 8 ≤ τ → prof τ = 1 := hPS.2.2.1
  have hprofpos : ∀ τ, ε / 8 < τ → 0 < prof τ := hPS.2.2.2.1
  have hprofI : ∀ τ, 0 ≤ prof τ ∧ prof τ ≤ 1 := hPS.2.2.2.2
  have hθC : ContDiff ℝ ∞ θ := hCS.1
  have hθ1 : ∀ τ, τ ≤ 5 * ε / 8 → θ τ = 1 := hCS.2.1
  have hθ0 : ∀ τ, 3 * ε / 4 ≤ τ → θ τ = 0 := hCS.2.2.1
  have hθI : ∀ τ, 0 ≤ θ τ ∧ θ τ ≤ 1 := hCS.2.2.2
  clear hPS hCS
  have hdc : Continuous (fun x => infDist x S) := continuous_infDist_pt S
  set A : Set M := {x | 5 * ε / 8 ≤ infDist x S} with hAdef
  have hAc : IsClosed A := isClosed_le continuous_const hdc
  have hAS : ∀ x ∈ A, x ∉ S := fun x hx hxS => by
    have h0 : infDist x S = 0 := infDist_zero_of_mem hxS
    have : 5 * ε / 8 ≤ infDist x S := hx
    linarith
  set v : (x : M) → TangentSpace I x := fun x =>
    if h : x ∈ S then (0 : TangentSpace I x) else (hout x h).choose with hvdef
  have hvspec : ∀ x ∉ S, g.inner x (v x) (v x) = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (v x) u < 0 := fun x hx => by
    have hvx : v x = (hout x hx).choose := dite_eq_right hx
    rw [hvx]
    exact (hout x hx).choose_spec
  obtain ⟨Y, hYs, hY4, O, -, hAO, hYout⟩ :=
    exists_contMDiff_outward_field_minimizingDirections g hr hnorm hSc.isClosed hAc (R := 2)
      (c := 0) two_pos v (fun x hx => by rw [(hvspec x (hAS x hx)).1]; norm_num)
      (fun x hx u hu => by rw [neg_zero]; exact (hvspec x (hAS x hx)).2 u hu)
  obtain ⟨A₀, A₁, hA₀, hA₀₁, hSball, Xf, hXfs, hXf4, -, hXfout⟩ :=
    exists_outward_field_two_targets_finite g hr hnorm hsec p hSc
  have hfarc : IsClosed {q : M | A₁ + 1 ≤ dist p q} :=
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  have hdisj : Disjoint (closedBall p A₁) {q : M | A₁ + 1 ≤ dist p q} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_closedBall, dist_comm] at hx
    change A₁ + 1 ≤ dist p x at hx'
    linarith
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
    isClosed_closedBall hfarc hdisj
  set Yo : (x : M) → TangentSpace I x := fun x => (1 - χ x) • Y x + χ x • Xf x with hYodef
  have hYos : ContMDiff I I.tangent ∞ (fun x => (⟨x, Yo x⟩ : TangentBundle I M)) :=
    ((contMDiff_const.sub χ.contMDiff).smul_section hYs).add_section
      (χ.contMDiff.smul_section hXfs)
  have hYo4 : ∀ x, g.inner x (Yo x) (Yo x) < 4 := by
    intro x
    obtain ⟨h0, h1⟩ := hχI x
    have hle : g.inner x (Yo x) (Yo x) ≤
        (1 - χ x) * g.inner x (Y x) (Y x) + χ x * g.inner x (Xf x) (Xf x) :=
      inner_add_smul_le_tube g x (Y x) (Xf x) (sub_nonneg.mpr h1) h0 (by linarith)
    have hY := hY4 x
    have hX := hXf4 x
    norm_num at hY
    nlinarith [mul_le_mul_of_nonneg_left hY.le (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hX.le h0]
  have hYoout : ∀ x ∈ A, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (Yo x) u < 0 := by
    intro x hx u hu
    have hY : g.inner x (Y x) u < 0 := by
      have := hYout x (hAO hx) u hu
      rwa [neg_zero] at this
    have hlin : g.inner x (Yo x) u = (1 - χ x) * g.inner x (Y x) u + χ x * g.inner x (Xf x) u := by
      simp only [hYodef, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hlin]
    obtain ⟨h0, h1⟩ := hχI x
    rcases eq_or_lt_of_le h0 with hz | hpos
    · rw [← hz]
      simpa using hY
    · have hfar : A₁ ≤ dist p x := by
        by_contra hlt
        have : χ x = 0 := hχ0 (by rw [mem_closedBall, dist_comm]; exact (not_le.mp hlt).le)
        linarith
      have hX : g.inner x (Xf x) u ≤ -(1 / 4) := hXfout x hfar u (Or.inr hu)
      exact convex_combination_lt (sub_nonneg.mpr h1) h0 (by ring) hY (by linarith)
  set G : (x : M) → TangentSpace I x := tubeGradField g S ψ with hGdef
  set X : (x : M) → TangentSpace I x := fun x =>
    (θ (infDist x S) * prof (infDist x S)) • G x + (1 - θ (infDist x S)) • Yo x with hXdef
  have hXin : ∀ q, infDist q S ≤ 5 * ε / 8 → X q = prof (infDist q S) • G q := by
    intro q hq
    simp only [hXdef, hθ1 _ hq, one_mul, sub_self, zero_smul, add_zero]
  have hXzero : ∀ q, infDist q S ≤ ε / 8 → X q = 0 := by
    intro q hq
    rw [hXin q (by linarith), hprof0 _ hq, zero_smul]
  have hXout : ∀ q, 3 * ε / 4 ≤ infDist q S → X q = Yo q := by
    intro q hq
    simp only [hXdef, hθ0 _ hq, zero_mul, zero_smul, zero_add, sub_zero, one_smul]
  have hopen : IsOpen {x : M | 0 < infDist x S ∧ infDist x S < ε} :=
    (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
  have hGs := contMDiffOn_tubeGradField g hr hnorm hψs hψ hdS
  refine ⟨X, max (A₁ + 1) (A₀ + ε), prof, lt_max_of_lt_left (by linarith), ?_, ?_, ?_, ?_,
    fun q hq0 hq => hXin q hq, hXzero, hprofC, hprof0, hprof1, hprofpos, hprofI⟩
  · intro x
    by_cases hx1 : infDist x S < ε / 8
    · have hz : ContMDiff I I.tangent m
          (fun y => (⟨y, (0 : TangentSpace I y)⟩ : TangentBundle I M)) :=
        Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
      apply (hz x).congr_of_eventuallyEq
      filter_upwards [hdc.continuousAt (Iio_mem_nhds hx1)] with y hy
      rw [hXzero y (le_of_lt hy)]
    by_cases hx3 : 3 * ε / 4 < infDist x S
    · apply ((hYos.of_le hm_top) x).congr_of_eventuallyEq
      filter_upwards [hdc.continuousAt (Ioi_mem_nhds hx3)] with y hy
      rw [hXout y (le_of_lt hy)]
    · have hx0 : 0 < infDist x S := by linarith [hε]
      have hxε : infDist x S < ε := by linarith
      have hxU : x ∈ {x : M | 0 < infDist x S ∧ infDist x S < ε} := ⟨hx0, hxε⟩
      have hdx : ContMDiffAt I 𝓘(ℝ, ℝ) m (fun y => infDist y S) x :=
        (hdS x hxU).contMDiffAt (hopen.mem_nhds hxU)
      have hθx : ContMDiffAt I 𝓘(ℝ, ℝ) m (fun y => θ (infDist y S)) x :=
        (hθC.of_le hm_top).comp_contMDiffAt hdx
      have hprofx : ContMDiffAt I 𝓘(ℝ, ℝ) m (fun y => prof (infDist y S)) x :=
        (hprofC.of_le hm_top).comp_contMDiffAt hdx
      have hGx : ContMDiffAt I I.tangent m (fun y => (⟨y, G y⟩ : TangentBundle I M)) x :=
        (hGs x hxU).contMDiffAt (hopen.mem_nhds hxU)
      exact ((hθx.mul hprofx).smul_section hGx).add_section
        ((contMDiffAt_const.sub hθx).smul_section ((hYos.of_le hm_top) x))
  · intro x
    obtain ⟨hθ0', hθ1'⟩ := hθI (infDist x S)
    obtain ⟨hp0, hp1⟩ := hprofI (infDist x S)
    have hα : 0 ≤ θ (infDist x S) * prof (infDist x S) := mul_nonneg hθ0' hp0
    have hαβ : θ (infDist x S) * prof (infDist x S) + (1 - θ (infDist x S)) ≤ 1 := by
      nlinarith [mul_nonneg hθ0' (sub_nonneg.mpr hp1)]
    have hle : g.inner x (X x) (X x) ≤
        θ (infDist x S) * prof (infDist x S) * g.inner x (G x) (G x) +
          (1 - θ (infDist x S)) * g.inner x (Yo x) (Yo x) :=
      inner_add_smul_le_tube g x (G x) (Yo x) hα (sub_nonneg.mpr hθ1') hαβ
    have hGG : θ (infDist x S) * prof (infDist x S) * g.inner x (G x) (G x) ≤
        θ (infDist x S) * prof (infDist x S) := by
      rcases eq_or_lt_of_le hα with h | h
      · rw [← h]; simp
      · have hx0 : 0 < infDist x S := by
          by_contra hle0
          have : prof (infDist x S) = 0 := hprof0 _ (by linarith [not_lt.mp hle0])
          rw [this, mul_zero] at h
          exact lt_irrefl _ h
        have hxε : infDist x S < ε := by
          by_contra hge
          have : θ (infDist x S) = 0 := hθ0 _ (by linarith [not_lt.mp hge])
          rw [this, zero_mul] at h
          exact lt_irrefl _ h
        rw [inner_tubeGradField_self g hr hnorm hψ hx0 hxε, mul_one]
    have hY := hYo4 x
    nlinarith [mul_le_mul_of_nonneg_left hY.le (sub_nonneg.mpr hθ1'), mul_nonneg hθ0' hp0]
  · intro q hq u hu
    have hq1 : A₁ + 1 ≤ dist p q := le_trans (le_max_left _ _) hq
    have hq2 : A₀ + ε ≤ dist p q := le_trans (le_max_right _ _) hq
    have hdq : ε ≤ infDist q S := by
      rw [le_infDist hSne]
      intro y hy
      have hy' : dist y p < A₀ := hSball hy
      have htri := dist_triangle p y q
      rw [dist_comm p y, dist_comm y q] at htri
      linarith
    rw [hXout q (by linarith)]
    have hχq : χ q = 1 := hχ1 hq1
    have hYoq : Yo q = Xf q := by
      simp only [hYodef, hχq, sub_self, zero_smul, zero_add, one_smul]
    rw [hYoq]
    exact hXfout q (by linarith) u (Or.inl hu)
  · intro q hq u hu
    by_cases hq3 : 3 * ε / 4 ≤ infDist q S
    · rw [hXout q hq3]
      exact hYoout q (by change 5 * ε / 8 ≤ infDist q S; linarith) u hu
    · have hq0 : 0 < infDist q S := by linarith [hε]
      have hqε : infDist q S < ε := by linarith [not_le.mp hq3]
      have hG := inner_tubeGradField_le_neg_one g hr hnorm hψ hψexp hdS hq0 hqε hu
      by_cases hq5 : infDist q S ≤ 5 * ε / 8
      · rw [hXin q hq5]
        have hpos := hprofpos _ (by linarith : ε / 8 < infDist q S)
        rw [map_smul, smul_apply, smul_eq_mul]
        nlinarith
      · have hq5' : 5 * ε / 8 < infDist q S := not_le.mp hq5
        have hp1 : prof (infDist q S) = 1 := hprof1 _ (by linarith)
        have hlin : g.inner q (X q) u = θ (infDist q S) * g.inner q (G q) u +
            (1 - θ (infDist q S)) * g.inner q (Yo q) u := by
          simp only [hXdef, hp1, mul_one, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        rw [hlin]
        obtain ⟨h0, h1⟩ := hθI (infDist q S)
        exact convex_combination_lt h0 (sub_nonneg.mpr h1) (by ring) (by linarith)
          (hYoout q (by change 5 * ε / 8 ≤ infDist q S; linarith) u hu)

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {EM EN : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HM HN : Type*} [TopologicalSpace HM] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ EM HM} {J : ModelWithCorners ℝ EN HN}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]

theorem exists_radial_gluing_diffeomorph_ofOrder {n : ℕ∞ω}
    (L : N → ℝ) (hLc : Continuous L)
    (hLs : ∀ z, 0 < L z → ContMDiffAt J 𝓘(ℝ, ℝ) n L z)
    (scale : ℝ → N → N)
    (hscale : ContMDiff (𝓘(ℝ, ℝ).prod J) J n (fun z : ℝ × N => scale z.1 z.2))
    (hone : ∀ z, scale 1 z = z)
    (hmul : ∀ a b z, scale a (scale b z) = scale (a * b) z)
    (hlength : ∀ a, 0 ≤ a → ∀ z, L (scale a z) = a * L z)
    (d : M → ℝ) (hdc : Continuous d)
    {ε ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (hδℓ : δ < ℓ) (hε : ℓ + δ < ε)
    (Φ : PartialDiffeomorph J I N M n)
    (hsource : Φ.source = {z | L z < ε}) (htarget : Φ.target = {q | d q < ε})
    (hradius : ∀ z ∈ Φ.source, L z = d (Φ z))
    (ϕ : ℝ → M → M)
    (hϕ : ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun z : ℝ × M => ϕ z.1 z.2))
    (hϕ0 : ∀ x, ϕ 0 x = x) (hϕadd : ∀ s t x, ϕ (s + t) x = ϕ s (ϕ t x))
    (hinc : ∀ q, ℓ ≤ d q → ∀ t : ℝ, 0 < t → d q < d (ϕ t q))
    (hcross : ∀ q, ℓ ≤ d q → ∃! t : ℝ, d (ϕ t q) = ℓ)
    (hrad : ∀ z, ℓ - δ < L z → L z < ℓ + δ →
      ϕ (L z - ℓ) (Φ (scale (ℓ / L z) z)) = Φ z) :
    ∃ e : N ≃ₘ^n⟮J, I⟯ M,
      (∀ z, e z = if L z ≤ ℓ then Φ z else ϕ (L z - ℓ) (Φ (scale (ℓ / L z) z))) ∧
      (∀ q, d q ≤ ℓ → e.symm q = Φ.symm q) ∧
      (∀ q, ℓ ≤ d q → ∀ t, d (ϕ t q) = ℓ →
        t ≤ 0 ∧ e.symm q = scale ((ℓ - t) / ℓ) (Φ.symm (ϕ t q))) ∧
      ∀ τ' : M → ℝ, (∀ q, ℓ ≤ d q → d (ϕ (τ' q) q) = ℓ) →
        ContMDiffOn I 𝓘(ℝ, ℝ) n τ' {q | ℓ < d q} := by
  classical
  have hℓε : ℓ < ε := (lt_add_of_pos_right ℓ hδ).trans hε
  have hΦleft (z : N) (hz : z ∈ Φ.source) : Φ.symm (Φ z) = z :=
    Φ.toPartialEquiv.left_inv hz
  have hΦright (q : M) (hq : q ∈ Φ.target) : Φ (Φ.symm q) = q :=
    Φ.toPartialEquiv.right_inv hq
  let nrm : N → N := fun z => scale (ℓ / L z) z
  have hnL (z : N) (hz : 0 < L z) : L (nrm z) = ℓ := by
    change L (scale (ℓ / L z) z) = ℓ
    rw [hlength _ (div_nonneg hℓ.le hz.le), div_mul_cancel₀ _ hz.ne']
  have hnS (z : N) (hz : 0 < L z) : nrm z ∈ Φ.source := by
    rw [hsource]
    change L (nrm z) < ε
    rw [hnL z hz]
    exact hℓε
  have hdn (z : N) (hz : 0 < L z) : d (Φ (nrm z)) = ℓ :=
    (hradius _ (hnS z hz)).symm.trans (hnL z hz)
  have hscale_n (z : N) (hz : 0 < L z) : scale (L z / ℓ) (nrm z) = z := by
    dsimp only [nrm]
    rw [hmul]
    have hc : L z / ℓ * (ℓ / L z) = 1 := by
      rw [div_mul_div_cancel₀ hℓ.ne', div_self hz.ne']
    rw [hc, hone]
  have hn_scale (z : N) (hz : L z = ℓ) (r : ℝ) (hr : 0 < r) :
      nrm (scale (r / ℓ) z) = z := by
    have hlen : L (scale (r / ℓ) z) = r := by
      rw [hlength _ (div_nonneg hr.le hℓ.le), hz, div_mul_cancel₀ _ hℓ.ne']
    dsimp only [nrm]
    rw [hlen, hmul]
    have hc : ℓ / r * (r / ℓ) = 1 := by
      rw [div_mul_div_cancel₀ hr.ne', div_self hℓ.ne']
    rw [hc, hone]
  have hLinv (q : M) (hq : d q < ε) : L (Φ.symm q) = d q := by
    have hqT : q ∈ Φ.target := by rwa [htarget]
    exact (hradius (Φ.symm q) (Φ.map_target hqT)).trans (congrArg d (hΦright q hqT))
  let τ : M → ℝ := fun q => if hq : ℓ ≤ d q then (hcross q hq).choose else 0
  have hτ (q : M) (hq : ℓ ≤ d q) : d (ϕ (τ q) q) = ℓ := by
    simpa only [τ, dite_eq_left hq] using (hcross q hq).choose_spec.1
  have hτunique (q : M) (hq : ℓ ≤ d q) (t : ℝ) (ht : d (ϕ t q) = ℓ) : t = τ q := by
    simpa only [τ, dite_eq_left hq] using (hcross q hq).choose_spec.2 t ht
  have hτnonpos (q : M) (hq : ℓ ≤ d q) : τ q ≤ 0 := by
    by_contra h
    have hh := hinc q hq (τ q) (lt_of_not_ge h)
    rw [hτ q hq] at hh
    exact (not_lt_of_ge hq) hh
  have hτneg (q : M) (hq : ℓ < d q) : τ q < 0 := by
    have hn := hτnonpos q hq.le
    have hne : τ q ≠ 0 := by
      intro h
      have hh := hτ q hq.le
      rw [h, hϕ0] at hh
      exact (ne_of_gt hq) hh
    exact lt_of_le_of_ne hn hne
  let F : N → M := fun z => if L z ≤ ℓ then Φ z else ϕ (L z - ℓ) (Φ (nrm z))
  let G : M → N := fun q => if d q ≤ ℓ then Φ.symm q else
    scale ((ℓ - τ q) / ℓ) (Φ.symm (ϕ (τ q) q))
  have hFinner (z : N) (hz : L z < ℓ + δ) : F z = Φ z := by
    dsimp only [F]
    split_ifs with h
    · rfl
    · exact hrad z (by linarith only [lt_of_not_ge h, hδ]) hz
  have hFouter (z : N) (hz : ℓ < L z) : F z = ϕ (L z - ℓ) (Φ (nrm z)) :=
    ite_eq_right (not_le_of_gt hz)
  have hFdist (z : N) (hz : ℓ < L z) : ℓ < d (F z) := by
    rw [hFouter z hz]
    have hh := hinc (Φ (nrm z))
      (by simpa only [hdn z (hℓ.trans hz)] using (le_rfl : ℓ ≤ ℓ))
      (L z - ℓ) (sub_pos.mpr hz)
    rwa [hdn z (hℓ.trans hz)] at hh
  have hGF : LeftInverse G F := by
    intro z
    by_cases hz : L z ≤ ℓ
    · have hzS : z ∈ Φ.source := by rw [hsource]; exact hz.trans_lt hℓε
      have hd : d (Φ z) ≤ ℓ := by rw [← hradius z hzS]; exact hz
      change G (F z) = z
      rw [show F z = Φ z from ite_eq_left hz]
      change (if d (Φ z) ≤ ℓ then Φ.symm (Φ z) else _) = z
      rw [ite_eq_left hd, hΦleft z hzS]
    · have hz' := lt_of_not_ge hz
      have hdz := hFdist z hz'
      have ht : -(L z - ℓ) = τ (F z) := hτunique (F z) hdz.le _ (by
        rw [hFouter z hz', ← hϕadd, neg_add_cancel, hϕ0]
        exact hdn z (hℓ.trans hz'))
      change (if d (F z) ≤ ℓ then _ else _) = z
      rw [ite_eq_right (not_le_of_gt hdz), ← ht, hFouter z hz', ← hϕadd,
        neg_add_cancel, hϕ0, hΦleft _ (hnS z (hℓ.trans hz'))]
      have hc : (ℓ - -(L z - ℓ)) / ℓ = L z / ℓ := by ring
      rw [hc]
      exact hscale_n z (hℓ.trans hz')
  have hFG : RightInverse G F := by
    intro q
    by_cases hq : d q ≤ ℓ
    · have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.trans_lt hℓε
      have hz : L (Φ.symm q) ≤ ℓ := by rw [hLinv q (hq.trans_lt hℓε)]; exact hq
      change F (if d q ≤ ℓ then _ else _) = q
      rw [ite_eq_left hq]
      change (if L (Φ.symm q) ≤ ℓ then _ else _) = q
      rw [ite_eq_left hz, hΦright q hqT]
    · have hq' := lt_of_not_ge hq
      let z := Φ.symm (ϕ (τ q) q)
      have hyT : ϕ (τ q) q ∈ Φ.target := by
        rw [htarget]
        change d (ϕ (τ q) q) < ε
        rw [hτ q hq'.le]
        exact hℓε
      have hzL : L z = ℓ := (hLinv _ (by rw [hτ q hq'.le]; exact hℓε)).trans (hτ q hq'.le)
      have hr : ℓ < ℓ - τ q := by linarith only [hτneg q hq']
      have hGq : G q = scale ((ℓ - τ q) / ℓ) z := ite_eq_right hq
      have hLG : L (G q) = ℓ - τ q := by
        rw [hGq, hlength _ (div_nonneg (hℓ.trans hr).le hℓ.le), hzL,
          div_mul_cancel₀ _ hℓ.ne']
      rw [hFouter (G q) (by rw [hLG]; exact hr), hLG, hGq,
        hn_scale z hzL _ (hℓ.trans hr)]
      have htime : ℓ - τ q - ℓ = -τ q := by ring
      rw [htime, show Φ z = ϕ (τ q) q from hΦright _ hyT, ← hϕadd, neg_add_cancel, hϕ0]
  have hGinner (q : M) (hq : d q < ℓ + δ) : G q = Φ.symm q := by
    have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.trans hε
    have hz : L (Φ.symm q) < ℓ + δ := (hLinv q (hq.trans hε)).trans_lt hq
    have hh := hGF (Φ.symm q)
    rwa [hFinner _ hz, hΦright q hqT] at hh
  have hnSmooth (z : N) (hz : 0 < L z) : ContMDiffAt J J n nrm z :=
    hscale.contMDiffAt.comp z
      (((contDiffAt_const.div contDiffAt_id hz.ne').comp_contMDiffAt (hLs z hz)).prodMk
        contMDiffAt_id)
  have hFsmooth : ContMDiff J I n F := by
    intro z
    by_cases hz : L z < ℓ + δ
    · have hzS : z ∈ Φ.source := by rw [hsource]; exact hz.trans hε
      apply (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hzS)).congr_of_eventuallyEq
      filter_upwards [hLc.continuousAt (Iio_mem_nhds hz)] with w hw
      exact hFinner w hw
    · have hz' : ℓ < L z := by linarith only [le_of_not_gt hz, hδ]
      have hn := hnSmooth z (hℓ.trans hz')
      have hΦn := (Φ.contMDiffOn_toFun.contMDiffAt
        (Φ.open_source.mem_nhds (hnS z (hℓ.trans hz')))).comp z hn
      have hs : ContMDiffAt J I n (fun w => ϕ (L w - ℓ) (Φ (nrm w))) z :=
        hϕ.contMDiffAt.comp z (((hLs z (hℓ.trans hz')).sub contMDiffAt_const).prodMk hΦn)
      apply hs.congr_of_eventuallyEq
      filter_upwards [hLc.continuousAt (Ioi_mem_nhds hz')] with w hw
      exact hFouter w hw
  have hlevel (y : M) (hy1 : ℓ - δ < d y) (hy2 : d y < ℓ + δ) : d (ϕ (ℓ - d y) y) = ℓ := by
    have hyT : y ∈ Φ.target := by rw [htarget]; exact hy2.trans hε
    set w := Φ.symm y with hw
    have hwL : L w = d y := hLinv y (hy2.trans hε)
    have hwpos : 0 < L w := by rw [hwL]; linarith
    have hh := hrad w (by rw [hwL]; exact hy1) (by rw [hwL]; exact hy2)
    rw [hΦright y hyT] at hh
    have key : ϕ (ℓ - L w) (ϕ (L w - ℓ) (Φ (nrm w))) = Φ (nrm w) := by
      rw [← hϕadd, show ℓ - L w + (L w - ℓ) = 0 by ring, hϕ0]
    have hflow : ϕ (ℓ - d y) y = Φ (nrm w) := by
      rw [← key, hwL]
      congr 1
      rw [← hwL]
      exact hh.symm
    rw [hflow]
    exact hdn w hwpos
  let U : Set M := {q | 0 < d q ∧ d q < ε}
  have hU : IsOpen U := (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
  have hds : ContMDiffOn I 𝓘(ℝ, ℝ) n d U := by
    intro q hq
    have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.2
    have hpos : 0 < L (Φ.symm q) := by rw [hLinv q hq.2]; exact hq.1
    have hh := (hLs (Φ.symm q) hpos).comp q
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hqT))
    apply (hh.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [Φ.open_target.mem_nhds hqT] with x hx
    exact (hLinv x (by rwa [htarget] at hx)).symm
  have hτs (q : M) (hq' : ℓ < d q) : ContMDiffAt I 𝓘(ℝ, ℝ) n τ q := by
    have hy : d (ϕ (τ q) q) = ℓ := hτ q hq'.le
    have hflowq : ContMDiffAt I I n (fun x => ϕ (τ q) x) q :=
      hϕ.contMDiffAt.comp q (contMDiffAt_const.prodMk contMDiffAt_id)
    have hyU : ϕ (τ q) q ∈ U := ⟨by rw [hy]; exact hℓ, by rw [hy]; exact hℓε⟩
    have hdy : ContMDiffAt I 𝓘(ℝ, ℝ) n (fun x => d (ϕ (τ q) x)) q :=
      ((hds _ hyU).contMDiffAt (hU.mem_nhds hyU)).comp q hflowq
    have hcont : ContinuousAt (fun x => d (ϕ (τ q) x)) q := hdy.continuousAt
    have hev1 : ∀ᶠ x in 𝓝 q, d (ϕ (τ q) x) ∈ Ioo (ℓ - δ) (ℓ + δ) :=
      hcont.eventually (Ioo_mem_nhds (by change ℓ - δ < d (ϕ (τ q) q); rw [hy]; linarith)
        (by change d (ϕ (τ q) q) < ℓ + δ; rw [hy]; linarith))
    have hev2 : ∀ᶠ x in 𝓝 q, ℓ < d x := hdc.continuousAt.eventually (Ioi_mem_nhds hq')
    apply ((contMDiffAt_const (c := τ q + ℓ)).sub hdy).congr_of_eventuallyEq
    filter_upwards [hev1, hev2] with x hx1 hx2
    refine (hτunique x hx2.le _ ?_).symm
    have := hlevel (ϕ (τ q) x) hx1.1 hx1.2
    rwa [← hϕadd, show ℓ - d (ϕ (τ q) x) + τ q = τ q + ℓ - d (ϕ (τ q) x) by ring] at this
  have hGsmooth : ContMDiff I J n G := by
    intro q
    by_cases hq : d q < ℓ + δ
    · have hqT : q ∈ Φ.target := by rw [htarget]; exact hq.trans hε
      apply (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hqT)).congr_of_eventuallyEq
      filter_upwards [hdc.continuousAt (Iio_mem_nhds hq)] with x hx
      exact hGinner x hx
    · have hq' : ℓ < d q := by linarith only [le_of_not_gt hq, hδ]
      have hys : ContMDiffAt I I n (fun x => ϕ (τ x) x) q :=
        hϕ.contMDiffAt.comp q ((hτs q hq').prodMk contMDiffAt_id)
      have hyT : ϕ (τ q) q ∈ Φ.target := by
        rw [htarget]
        change d (ϕ (τ q) q) < ε
        rw [hτ q hq'.le]
        exact hℓε
      have hzs : ContMDiffAt I J n (fun x => Φ.symm (ϕ (τ x) x)) q :=
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyT)).comp
          (f := fun x => ϕ (τ x) x) q hys
      have hs : ContMDiffAt I J n
          (fun x => scale ((ℓ - τ x) / ℓ) (Φ.symm (ϕ (τ x) x))) q :=
        hscale.contMDiffAt.comp q
          ((((contDiff_const.sub contDiff_id).div_const ℓ).contDiffAt.comp_contMDiffAt
            (hτs q hq')).prodMk hzs)
      apply hs.congr_of_eventuallyEq
      filter_upwards [hdc.continuousAt (Ioi_mem_nhds hq')] with x hx
      exact ite_eq_right (not_le_of_gt hx)
  let e : N ≃ₘ^n⟮J, I⟯ M :=
    { toEquiv :=
        { toFun := F
          invFun := G
          left_inv := hGF
          right_inv := hFG }
      contMDiff_toFun := hFsmooth
      contMDiff_invFun := hGsmooth }
  refine ⟨e, fun _ => rfl, fun q hq => ?_, fun q hq t ht => ?_, fun τ' hτ' q hq => ?_⟩
  · change G q = Φ.symm q
    exact ite_eq_left hq
  · have htq : t = τ q := hτunique q hq t ht
    subst htq
    refine ⟨hτnonpos q hq, ?_⟩
    change G q = _
    rcases eq_or_lt_of_le hq with h | h
    · have hτ0 : τ q = 0 := (hτunique q hq 0 (by rw [hϕ0]; exact h.symm)).symm
      rw [hτ0, hϕ0, sub_zero, div_self hℓ.ne', hone]
      exact ite_eq_left h.symm.le
    · exact ite_eq_right (not_le_of_gt h)
  · have hq' : ℓ < d q := hq
    apply ContMDiffAt.contMDiffWithinAt
    apply (hτs q hq').congr_of_eventuallyEq
    filter_upwards [hdc.continuousAt (Ioi_mem_nhds hq')] with x hx
    exact hτunique x hx.le _ (hτ' x hx.le)

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

section Gram

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
  [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]

def trivGramTube (e : Trivialization F (TotalSpace.proj : TotalSpace F V → B))
    {k : ℕ} (fb : OrthonormalBasis (Fin k) ℝ F) (s : B) : F →L[ℝ] F :=
  ∑ i, ∑ j, ⟪e.symm s (fb i), e.symm s (fb j)⟫_ℝ • (innerSL ℝ (fb j)).smulRight (fb i)

omit [FiniteDimensional ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem symm_eq_sum_tube (e : Trivialization F (TotalSpace.proj : TotalSpace F V → B))
    [e.IsLinear ℝ] {k : ℕ} (fb : OrthonormalBasis (Fin k) ℝ F) {s : B} (hs : s ∈ e.baseSet)
    (a : F) : e.symm s a = ∑ j, ⟪fb j, a⟫_ℝ • e.symm s (fb j) := by
  have hlin : ∀ y, e.symm s y = e.symmₗ ℝ s y := fun y => (e.symmₗ_apply (R := ℝ) hs y).symm
  conv_lhs => rw [← fb.sum_repr' a]
  rw [hlin, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hlin]

omit [FiniteDimensional ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem trivGram_apply_tube (e : Trivialization F (TotalSpace.proj : TotalSpace F V → B))
    [e.IsLinear ℝ] {k : ℕ} (fb : OrthonormalBasis (Fin k) ℝ F) {s : B} (hs : s ∈ e.baseSet)
    (a : F) : trivGramTube e fb s a = ∑ i, ⟪e.symm s (fb i), e.symm s a⟫_ℝ • fb i := by
  unfold trivGramTube
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_apply, symm_eq_sum_tube e fb hs a, inner_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_right, smul_smul, mul_comm]

omit [FiberBundle F V] [VectorBundle ℝ F V] in
theorem isInvertible_trivGram_tube (e : Trivialization F (TotalSpace.proj : TotalSpace F V → B))
    [e.IsLinear ℝ] {k : ℕ} (fb : OrthonormalBasis (Fin k) ℝ F) {s : B} (hs : s ∈ e.baseSet) :
    (trivGramTube e fb s).IsInvertible := by
  have hinj : Injective (trivGramTube e fb s : F →ₗ[ℝ] F) := by
    intro a a' haa'
    have h0 : trivGramTube e fb s (a - a') = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr haa'
    set c := a - a' with hc
    have hq1 : ⟪trivGramTube e fb s c, c⟫_ℝ =
        ∑ i, ⟪e.symm s (fb i), e.symm s c⟫_ℝ * ⟪fb i, c⟫_ℝ := by
      rw [trivGram_apply_tube e fb hs, sum_inner]
      simp only [real_inner_smul_left]
    have hq2 : ⟪e.symm s c, e.symm s c⟫_ℝ =
        ∑ i, ⟪fb i, c⟫_ℝ * ⟪e.symm s (fb i), e.symm s c⟫_ℝ := by
      nth_rewrite 1 [symm_eq_sum_tube e fb hs c]
      rw [sum_inner]
      simp only [real_inner_smul_left]
    have hcomm : ∑ i, ⟪fb i, c⟫_ℝ * ⟪e.symm s (fb i), e.symm s c⟫_ℝ =
        ∑ i, ⟪e.symm s (fb i), e.symm s c⟫_ℝ * ⟪fb i, c⟫_ℝ :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hq : ⟪e.symm s c, e.symm s c⟫_ℝ = 0 := by
      rw [hq2, hcomm, ← hq1, h0, inner_zero_left]
    have hz : e.symm s c = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hq
    have h0' : e.symm s 0 = 0 := by
      rw [← e.symmₗ_apply (R := ℝ) hs, map_zero]
    have h1 := e.apply_mk_symm hs c
    rw [hz, ← h0', e.apply_mk_symm hs] at h1
    have h2 := congrArg Prod.snd h1
    exact sub_eq_zero.mp h2.symm
  let L : F ≃ₗ[ℝ] F := LinearEquiv.ofInjectiveEndo (trivGramTube e fb s : F →ₗ[ℝ] F) hinj
  refine ⟨L.toContinuousLinearEquiv, ?_⟩
  ext a
  rfl

end Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
  [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [FiniteDimensional ℝ EB] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [FiniteDimensional ℝ F] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]
  [TopologicalSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] in
theorem inner_iota_eq_tube {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (ι : TotalSpace F V → TangentBundle I M) (b : B → M) (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (hιnorm : ∀ z : TotalSpace F V, g.inner (ι z).proj (ι z).snd (ι z).snd = ‖z.2‖ ^ 2)
    (s : B) (w w' : V s) :
    g.inner (b s) (ι ⟨s, w⟩).snd (ι ⟨s, w'⟩).snd = ⟪w, w'⟫_ℝ := by
  obtain ⟨A, hA⟩ := hιlin s
  have hq : ∀ v : V s, g.inner (b s) (A v) (A v) = ‖v‖ ^ 2 := by
    intro v
    have h := (inner_congr_base_tube g (hιb ⟨s, v⟩) _ _).symm.trans (hιnorm ⟨s, v⟩)
    rw [hA v] at h
    exact h
  rw [hA w, hA w']
  set u : TangentSpace I (b s) := A w with hu
  set u' : TangentSpace I (b s) := A w' with hu'
  have hsum : g.inner (b s) (u + u') (u + u') = ‖w + w'‖ ^ 2 := by
    have h := hq (w + w')
    rwa [show (A (w + w') : TangentSpace I (b s)) = u + u' from map_add A w w'] at h
  have hexp : g.inner (b s) (u + u') (u + u') =
      g.inner (b s) u u + 2 * g.inner (b s) u u' + g.inner (b s) u' u' := by
    have hsym : g.inner (b s) u' u = g.inner (b s) u u' := g.symm _ _ _
    simp only [map_add, add_apply]
    rw [hsym]
    ring
  rw [hexp, hu, hu', hq w, hq w', norm_add_sq_real] at hsum
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [FiniteDimensional ℝ EB] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [FiniteDimensional ℝ F] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]
  [TopologicalSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] in
theorem injective_iota_tube {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (ι : TotalSpace F V → TangentBundle I M) {b : B → M} (hbinj : Injective b)
    (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (hιnorm : ∀ z : TotalSpace F V, g.inner (ι z).proj (ι z).snd (ι z).snd = ‖z.2‖ ^ 2) :
    Injective ι := by
  rintro ⟨s, w⟩ ⟨s', w'⟩ h
  have hs : s = s' := hbinj (by
    have h1 := hιb ⟨s, w⟩
    have h2 := hιb ⟨s', w'⟩
    rw [← h1, ← h2, h])
  subst hs
  have h1 := inner_iota_eq_tube g ι b hιb hιlin hιnorm s w w
  have h2 := inner_iota_eq_tube g ι b hιb hιlin hιnorm s w w'
  have h3 := inner_iota_eq_tube g ι b hιb hιlin hιnorm s w' w'
  rw [h] at h1 h2
  have hz : ⟪w - w', w - w'⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm w w']
    linarith
  rw [sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [FiniteDimensional ℝ EB]
  [IsManifold 𝓘(ℝ, EB) ∞ B] in
theorem contMDiffAt_of_iota_eq_tube {n m : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hmn : m ≤ n)
    (hm : m ≤ ((⊤ : ℕ∞) : ℕ∞ω))
    (ι : TotalSpace F V → TangentBundle I M)
    (hι : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I.tangent m ι) (b : B → M)
    (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (hιnorm : ∀ z : TotalSpace F V, g.inner (ι z).proj (ι z).snd (ι z).snd = ‖z.2‖ ^ 2)
    {κ : M → TotalSpace F V} {σ : M → B} {β : M → TangentBundle I M} {x₀ : M}
    (hσ : ContMDiffAt I 𝓘(ℝ, EB) m σ x₀) (hβ : ContMDiffAt I I.tangent m β x₀)
    (hκ : ∀ᶠ x in 𝓝 x₀, ι (κ x) = β x ∧ (κ x).proj = σ x) :
    ContMDiffAt I (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) m κ x₀ := by
  obtain ⟨-, h0proj⟩ := hκ.self_of_nhds
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨hσ.congr_of_eventuallyEq (hκ.mono fun x hx => hx.2), ?_⟩
  rw [h0proj]
  set e := trivializationAt F V (σ x₀) with he
  have hbase : ∀ᶠ x in 𝓝 x₀, σ x ∈ e.baseSet := hσ.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (σ x₀)))
  set fb := stdOrthonormalBasis ℝ F with hfb
  have hs₀ : σ x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V (σ x₀)
  have hsecB : ∀ v : F, ContMDiffAt 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) ∞
      (fun s => (⟨s, e.symm s v⟩ : TotalSpace F V)) (σ x₀) := by
    intro v
    have hs : ContMDiffOn 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) ∞
        (fun s => TotalSpace.mk' F s (e.symm s v)) e.baseSet := by
      rw [e.contMDiffOn_section_baseSet_iff]
      exact (contMDiffOn_const (c := v)).congr fun s hs => by rw [e.apply_mk_symm hs v]
    exact hs.contMDiffAt (e.open_baseSet.mem_nhds hs₀)
  have hsec : ∀ v : F, ContMDiffAt I (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) m
      (fun x => (⟨σ x, e.symm (σ x) v⟩ : TotalSpace F V)) x₀ := fun v =>
    ((hsecB v).of_le hm).comp x₀ hσ
  have hKB : ∀ i j, ContMDiffAt 𝓘(ℝ, EB) 𝓘(ℝ, ℝ) ∞
      (fun s => ⟪e.symm s (fb i), e.symm s (fb j)⟫_ℝ) (σ x₀) := fun i j =>
    (hsecB (fb i)).inner_bundle (hsecB (fb j))
  have hTB : ContMDiffAt 𝓘(ℝ, EB) 𝓘(ℝ, F →L[ℝ] F) ∞ (trivGramTube e fb) (σ x₀) := by
    unfold trivGramTube
    refine contMDiffAt_finsetSum fun i _ => contMDiffAt_finsetSum fun j _ => ?_
    exact (hKB i j).smul contMDiffAt_const
  have hT : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) m (fun x => trivGramTube e fb (σ x)) x₀ :=
    (hTB.of_le hm).comp x₀ hσ
  have hTinv : (trivGramTube e fb (σ x₀)).IsInvertible := isInvertible_trivGram_tube e fb hs₀
  have hinv : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) m
      (fun x => (trivGramTube e fb (σ x)).inverse) x₀ :=
    ContDiffAt.comp_contMDiffAt (f := fun x => trivGramTube e fb (σ x))
      hTinv.contDiffAt_map_inverse hT
  have hβb : ∀ᶠ x in 𝓝 x₀, (β x).proj = b (σ x) := hκ.mono fun x hx => by
    rw [← hx.1, hιb, hx.2]
  have hc : ContMDiffAt I 𝓘(ℝ, F) m (fun x => ∑ i, g.inner (β x).proj (β x).snd
      (ι ⟨σ x, e.symm (σ x) (fb i)⟩).snd • fb i) x₀ := by
    refine contMDiffAt_finsetSum fun i _ => ?_
    have hw : ContMDiffAt I I.tangent m (fun x => (⟨(β x).proj,
        (ι ⟨σ x, e.symm (σ x) (fb i)⟩).snd⟩ : TangentBundle I M)) x₀ := by
      apply (hι.contMDiffAt.comp x₀ (hsec (fb i))).congr_of_eventuallyEq
      filter_upwards [hβb] with x hx
      exact (mk_snd_eq_of_proj_eq_tube _ (by rw [hιb, hx])).symm
    exact (contMDiffAt_inner_field_tube g hmn (b := fun x => (β x).proj) (v := fun x => (β x).snd)
      (w := fun x => (ι ⟨σ x, e.symm (σ x) (fb i)⟩).snd) hβ hw).smul
        (contMDiffAt_const (c := fb i))
  apply (hinv.clm_apply hc).congr_of_eventuallyEq
  filter_upwards [hκ, hbase] with x hx hxb
  obtain ⟨hιx, hpx⟩ := hx
  have hrep : ∀ z : TotalSpace F V, z.proj ∈ e.baseSet →
      (⟨z.proj, e.symm z.proj (e z).2⟩ : TotalSpace F V) = z := by
    rintro ⟨s, w⟩ hz
    change (⟨s, e.symm s (e ⟨s, w⟩).2⟩ : TotalSpace F V) = ⟨s, w⟩
    rw [e.symm_apply_apply_mk hz w]
  have hκx : κ x = (⟨σ x, e.symm (σ x) (e (κ x)).2⟩ : TotalSpace F V) := by
    rw [← hpx]
    exact (hrep (κ x) (hpx ▸ hxb)).symm
  generalize (e (κ x)).2 = a at hκx ⊢
  have hTa : trivGramTube e fb (σ x) a = ∑ i, g.inner (β x).proj (β x).snd
      (ι ⟨σ x, e.symm (σ x) (fb i)⟩).snd • fb i := by
    rw [trivGram_apply_tube e fb hxb]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hιx, hκx]
    have h := inner_iota_eq_tube g ι b hιb hιlin hιnorm (σ x) (e.symm (σ x) a)
      (e.symm (σ x) (fb i))
    rw [real_inner_comm]
    exact ((inner_congr_base_tube g (hιb _) _ _).trans h).symm
  rw [← hTa, (isInvertible_trivGram_tube e fb hxb).inverse_apply_self]

omit [FiniteDimensional ℝ EB] [IsManifold 𝓘(ℝ, EB) ∞ B] in
theorem exists_normalTube_partialDiffeomorph
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSne : S.Nonempty) {ε : ℝ} {ψ : M → TangentBundle I M}
    (hψs : ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ {x | infDist x S < ε})
    (hψ : ∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
      Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S)
    (hψexp : ∀ v ∈ normalSetFinite g S, Real.sqrt (g.inner v.proj v.snd v.snd) < ε →
      ψ (g.expMap v) = v ∧ infDist (g.expMap v) S = Real.sqrt (g.inner v.proj v.snd v.snd))
    (b : B → M) (hbinj : Injective b) (hbS : range b = S)
    (hbinv : ∃ R : M → B, (∀ s, R (b s) = s) ∧
      ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) R x)
    (ι : TotalSpace F V → TangentBundle I M)
    (hι : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ι)
    (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (hιnorm : ∀ z : TotalSpace F V, g.inner (ι z).proj (ι z).snd (ι z).snd = ‖z.2‖ ^ 2)
    (hιν : ∀ z, ι z ∈ normalSetFinite g S)
    (hιonto : ∀ v ∈ normalSetFinite g S, ∃ z, ι z = v) :
    ∃ Φ : PartialDiffeomorph (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I (TotalSpace F V) M ((r - 1 : ℕ∞) : ℕ∞ω),
      Φ.source = {z | ‖z.2‖ < ε} ∧ Φ.target = {x | infDist x S < ε} ∧
      (∀ z, Φ z = g.expMap (ι z)) ∧ (∀ x, infDist x S < ε → ι (Φ.symm x) = ψ x) ∧
      ∀ z ∈ Φ.source, ‖z.2‖ = infDist (Φ z) S := by
  classical
  have hr1 : 1 ≤ r := one_le_two.trans hr
  obtain ⟨R, hRb, hRs⟩ := hbinv
  have hinj : Injective ι := injective_iota_tube g ι hbinj hιb hιlin hιnorm
  obtain ⟨s₀, hs₀⟩ := hSne
  have hneT : Nonempty (TotalSpace F V) :=
    ⟨(hιonto _ (zero_mem_normalSetFinite g (S := S) hs₀)).choose⟩
  set ιinv : TangentBundle I M → TotalSpace F V := Function.invFun ι with hιinvdef
  have hleft : ∀ z, ιinv (ι z) = z := Function.leftInverse_invFun hinj
  have hright : ∀ v ∈ normalSetFinite g S, ι (ιinv v) = v := fun v hv =>
    Function.invFun_eq (hιonto v hv)
  have hlen : ∀ z : TotalSpace F V, Real.sqrt (g.inner (ι z).proj (ι z).snd (ι z).snd) = ‖z.2‖ :=
    fun z => by rw [hιnorm z, Real.sqrt_sq (norm_nonneg _)]
  have hdc : Continuous (fun x => infDist x S) := continuous_infDist_pt S
  have hnormc : Continuous (fun z : TotalSpace F V => ‖z.2‖) := by
    have h : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
        (fun z : TotalSpace F V => ⟪z.2, z.2⟫_ℝ) := contMDiff_id.inner_bundle contMDiff_id
    have heq : (fun z : TotalSpace F V => ‖z.2‖) = fun z => Real.sqrt ⟪z.2, z.2⟫_ℝ := by
      funext z
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact h.continuous.sqrt
  have hexpS : ContMDiff I.tangent I (r : ℕ∞ω) g.expMap := by
    have h := g.contMDiffOn_expMap hr1
    have hdom : g.expDomain = univ := by
      unfold Bundle.ContMDiffRiemannianMetric.expDomain
      rw [g.geodesicFlowDomain_eq_univ hr hnorm, preimage_univ]
    rw [hdom, contMDiffOn_univ] at h
    exact h
  have hle : ((r - 1 : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast tsub_le_self
  have hopenT : IsOpen {x : M | infDist x S < ε} := isOpen_lt hdc continuous_const
  let Φ : PartialDiffeomorph (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I (TotalSpace F V) M
      ((r - 1 : ℕ∞) : ℕ∞ω) :=
    { toFun := fun z => g.expMap (ι z)
      invFun := fun x => ιinv (ψ x)
      source := {z | ‖z.2‖ < ε}
      target := {x | infDist x S < ε}
      map_source' := fun z hz => by
        change infDist (g.expMap (ι z)) S < ε
        rw [(hψexp (ι z) (hιν z) (by rw [hlen]; exact hz)).2, hlen]
        exact hz
      map_target' := fun x hx => by
        change ‖(ιinv (ψ x)).2‖ < ε
        rw [← hlen, hright _ (hψ x hx).1, (hψ x hx).2.2]
        exact hx
      left_inv' := fun z hz => by
        change ιinv (ψ (g.expMap (ι z))) = z
        rw [(hψexp (ι z) (hιν z) (by rw [hlen]; exact hz)).1, hleft]
      right_inv' := fun x hx => by
        rw [hright _ (hψ x hx).1, (hψ x hx).2.1]
      open_source := isOpen_lt hnormc continuous_const
      open_target := hopenT
      contMDiffOn_toFun := ((hexpS.of_le hle).comp hι).contMDiffOn
      contMDiffOn_invFun := by
        intro x hx
        apply ContMDiffAt.contMDiffWithinAt
        have hψx : ContMDiffAt I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ x :=
          (hψs x hx).contMDiffAt (hopenT.mem_nhds hx)
        have hfootS : (ψ x).proj ∈ S := (hψ x hx).1.1
        have hσ : ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) (fun y => R (ψ y).proj) x :=
          (hRs _ hfootS).comp x ((Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.comp x hψx)
        refine contMDiffAt_of_iota_eq_tube g Exponential.coe_sub_one_le_add_one_tube
          (WithTop.coe_le_coe.mpr le_top) ι hι b hιb hιlin hιnorm hσ hψx ?_
        filter_upwards [hopenT.mem_nhds hx] with y hy
        have hn := (hψ y hy).1
        refine ⟨hright _ hn, ?_⟩
        obtain ⟨s', hs'⟩ : (ψ y).proj ∈ range b := by rw [hbS]; exact hn.1
        apply hbinj
        rw [← hιb, hright _ hn, ← hs', hRb] }
  refine ⟨Φ, rfl, rfl, fun z => rfl, fun x hx => hright _ (hψ x hx).1, fun z hz => ?_⟩
  change ‖z.2‖ = infDist (g.expMap (ι z)) S
  rw [(hψexp (ι z) (hιν z) (by rw [hlen]; exact hz)).2, hlen]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

theorem strictMono_of_local_two_sided {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ}
    (hloc : ∀ t, a ≤ f t → ∃ η > 0, (∀ s ∈ Ioo t (t + η), f t < f s) ∧
      ∀ s ∈ Ioo (t - η) t, f s < f t)
    {t₀ t : ℝ} (ht₀ : a ≤ f t₀) (ht : t₀ < t) : f t₀ < f t := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨η, hη, hηr, -⟩ := hloc t₀ ht₀
  set A : Set ℝ := {s | t₀ + η / 2 ≤ s ∧ f s ≤ f t₀} with hAdef
  have hAsub : ∀ s, t₀ < s → f s ≤ f t₀ → s ∈ A := by
    intro s hs hfs
    refine ⟨?_, hfs⟩
    by_contra hlt
    rw [not_le] at hlt
    have := hηr s ⟨hs, by linarith⟩
    linarith
  have htA : t ∈ A := hAsub t ht hcon
  have hAc : IsClosed A :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hf continuous_const)
  have hAbdd : BddBelow A := ⟨t₀ + η / 2, fun s hs => hs.1⟩
  set T := sInf A with hT
  have hTA : T ∈ A := hAc.csInf_mem ⟨t, htA⟩ hAbdd
  have hT₀ : t₀ < T := by linarith [hTA.1]
  have hbefore : ∀ s, t₀ < s → s < T → f t₀ < f s := by
    intro s hs hsT
    by_contra hle
    rw [not_lt] at hle
    have := csInf_le hAbdd (hAsub s hs hle)
    linarith
  have hge : f t₀ ≤ f T := by
    have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hT₀] with s hs
    exact (hbefore s hs.1 hs.2).le
  have hTeq : f T = f t₀ := le_antisymm hTA.2 hge
  obtain ⟨η', hη', -, hηl⟩ := hloc T (by rw [hTeq]; exact ht₀)
  set s := max (T - η' / 2) ((t₀ + T) / 2) with hs
  have hs1 : t₀ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs2 : s < T := max_lt (by linarith) (by linarith)
  have h1 := hηl s ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hs2⟩
  have h2 := hbefore s hs1 hs2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_rate_of_isCompact_outward
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) (X : (x : M) → TangentSpace I x)
    (hXc : Continuous (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφc : Continuous (fun p : ℝ × M => φ p.1 p.2)) (hφ0 : ∀ x, φ 0 x = x)
    (hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x))))
    {K : Set M} (hK : IsCompact K) (hKS : ∀ x ∈ K, x ∉ S)
    (hout : ∀ x ∈ K, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (X x) u < 0) :
    ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ ∃ κ > 0, ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, φ s x ∈ U) →
      infDist x S + κ * t ≤ infDist (φ t x) S := by
  have hDbdd : ∀ x, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x u u ≤ 1 :=
    fun _ _ hu => hu.1.le
  have hDclosed : ∀ (p : ℕ → TangentBundle I M) (pInf : TangentBundle I M),
      (∀ k, (p k).snd ∈ g.finiteMinimizingDirectionsTo S (p k).proj) →
        Tendsto p atTop (𝓝 pInf) → pInf.snd ∈ g.finiteMinimizingDirectionsTo S pInf.proj :=
    fun _ _ hp hlim => g.mem_finiteMinimizingDirectionsTo_of_tendsto hr hnorm hSc.isClosed hp hlim
  obtain ⟨κ, hκ, hκK⟩ := exists_margin_of_isCompact g (fun x => g.finiteMinimizingDirectionsTo S x)
    hDbdd hDclosed X hXc hK (c := 0) (fun x hx u hu => by rw [neg_zero]; exact hout x hx u hu)
  set U : Set M := interior {y | ∀ u ∈ g.finiteMinimizingDirectionsTo S y,
    g.inner y (X y) u < -(κ / 2)} ∩ Sᶜ with hUdef
  refine ⟨U, isOpen_interior.inter hSc.isClosed.isOpen_compl, fun x hx => ⟨?_, hKS x hx⟩, κ / 2,
    half_pos hκ, infDist_add_mul_le_flow g hr hnorm hSc.isClosed hSne hφc hφ0 X hder
      (fun x hx => by exact hx.2) (fun x hx u hu => (interior_subset hx.1 u hu).le)⟩
  rw [mem_interior_iff_mem_nhds]
  exact eventually_forall_inner_lt g (fun x => g.finiteMinimizingDirectionsTo S x) hDbdd
    hDclosed X isOpen_univ hXc.continuousOn (mem_univ x) (fun u hu => by
      have := hκK x hx u hu
      linarith)

theorem infDist_flow_lt_of_le
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) (X : (x : M) → TangentSpace I x)
    (hXc : Continuous (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφc : Continuous (fun p : ℝ × M => φ p.1 p.2)) (hφ0 : ∀ x, φ 0 x = x)
    (hφadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x))))
    {a : ℝ} (ha : 0 < a)
    (hout : ∀ q, a ≤ infDist q S → ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q (X q) u < 0)
    (x : M) {t₀ t : ℝ} (ht₀ : a ≤ infDist (φ t₀ x) S) (ht : t₀ < t) :
    infDist (φ t₀ x) S < infDist (φ t x) S := by
  have hcurve : Continuous (fun s : ℝ => φ s x) := hφc.comp (continuous_id.prodMk continuous_const)
  refine strictMono_of_local_two_sided (f := fun s => infDist (φ s x) S)
    ((continuous_infDist_pt S).comp hcurve) (a := a) (fun τ hτ => ?_) ht₀ ht
  set y := φ τ x with hy
  have hyS : y ∉ S := fun hyS => by
    have : infDist y S = 0 := infDist_zero_of_mem hyS
    change a ≤ infDist y S at hτ
    linarith
  obtain ⟨U, hU, hyU, κ, hκ, hrate⟩ := exists_rate_of_isCompact_outward g hr hnorm hSc hSne X hXc
    hφc hφ0 hder (K := {y}) isCompact_singleton (fun z hz => by rw [mem_singleton_iff.mp hz]; exact hyS)
    (fun z hz => (mem_singleton_iff.mp hz) ▸ hout y hτ)
  have hev : ∀ᶠ s in 𝓝 τ, φ s x ∈ U :=
    hcurve.continuousAt.preimage_mem_nhds (hU.mem_nhds (hyU (mem_singleton y)))
  obtain ⟨η, hη, hηU⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η, hη, fun s hs => ?_, fun s hs => ?_⟩
  · have h := hrate y (s - τ) (by linarith [hs.1]) (fun σ hσ => by
      rw [hy, ← hφadd]
      apply hηU
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hσ.1, hσ.2, hs.2])
    rw [hy, ← hφadd, sub_add_cancel] at h
    change infDist (φ τ x) S < infDist (φ s x) S
    nlinarith [hs.1]
  · have h := hrate (φ s x) (τ - s) (by linarith [hs.2]) (fun σ hσ => by
      rw [← hφadd]
      apply hηU
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hσ.1, hσ.2, hs.1, hs.2])
    rw [← hφadd, sub_add_cancel] at h
    change infDist (φ s x) S < infDist (φ τ x) S
    nlinarith [hs.2]

theorem exists_flow_infDist_eq_of_le
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) (X : (x : M) → TangentSpace I x)
    (hXc : Continuous (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφc : Continuous (fun p : ℝ × M => φ p.1 p.2)) (hφ0 : ∀ x, φ 0 x = x)
    (hφadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x))))
    {a : ℝ} (ha : 0 < a)
    (hout : ∀ q, a ≤ infDist q S → ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q (X q) u < 0)
    {q : M} {c : ℝ} (hac : a ≤ c) (hcq : c ≤ infDist q S) :
    ∃ t ≤ 0, infDist (φ t q) S = c := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have hcurve : Continuous (fun s : ℝ => φ s q) := hφc.comp (continuous_id.prodMk continuous_const)
  have hfc : Continuous (fun s : ℝ => infDist (φ s q) S) := (continuous_infDist_pt S).comp hcurve
  by_cases hex : ∃ t ≤ 0, infDist (φ t q) S ≤ c
  · obtain ⟨t, ht, htc⟩ := hex
    obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc ht hfc.continuousOn
      (show c ∈ Icc (infDist (φ t q) S) (infDist (φ 0 q) S) by rw [hφ0]; exact ⟨htc, hcq⟩)
    exact ⟨s, hs.2, hsc⟩
  · simp only [not_exists, not_and, not_le] at hex
    exfalso
    set K : Set M := (fun x => infDist x S) ⁻¹' Icc c (infDist q S) with hKdef
    have hK : IsCompact K := isCompact_infDist_band hSc hSne c (infDist q S)
    have hKS : ∀ x ∈ K, x ∉ S := fun x hx hxS => by
      have h0 : infDist x S = 0 := infDist_zero_of_mem hxS
      have : c ≤ infDist x S := hx.1
      linarith
    obtain ⟨U, -, hKU, κ, hκ, hrate⟩ := exists_rate_of_isCompact_outward g hr hnorm hSc hSne X
      hXc hφc hφ0 hder hK hKS (fun x hx u hu => hout x (hac.trans hx.1) u hu)
    have hmem : ∀ t ≤ 0, φ t q ∈ K := by
      intro t ht
      refine ⟨(hex t ht).le, ?_⟩
      rcases eq_or_lt_of_le ht with h | h
      · rw [h, hφ0]
      · have := infDist_flow_lt_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha hout q
          (t₀ := t) (t := 0) (hac.trans (hex t ht).le) h
        rw [hφ0] at this
        exact this.le
    set T : ℝ := (infDist q S - c) / κ + 1 with hT
    have hTpos : 0 < T := by
      have : 0 ≤ (infDist q S - c) / κ := div_nonneg (by linarith) hκ.le
      linarith
    have h := hrate (φ (-T) q) T hTpos.le (fun s hs => by
      rw [← hφadd]
      exact hKU (hmem _ (by linarith [hs.2])))
    rw [← hφadd, add_neg_cancel, hφ0] at h
    have hc := hex (-T) (by linarith)
    have hκT : κ * T = infDist q S - c + κ := by
      rw [hT, mul_add, mul_div_cancel₀ _ hκ.ne', mul_one]
    linarith

theorem existsUnique_flow_infDist_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) (X : (x : M) → TangentSpace I x)
    (hXc : Continuous (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφc : Continuous (fun p : ℝ × M => φ p.1 p.2)) (hφ0 : ∀ x, φ 0 x = x)
    (hφadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x))))
    {a : ℝ} (ha : 0 < a)
    (hout : ∀ q, a ≤ infDist q S → ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q (X q) u < 0)
    {q : M} {c : ℝ} (hac : a ≤ c) (hcq : c ≤ infDist q S) :
    ∃! t : ℝ, infDist (φ t q) S = c := by
  obtain ⟨t, -, ht⟩ := exists_flow_infDist_eq_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha
    hout hac hcq
  refine ⟨t, ht, fun t' ht' => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := infDist_flow_lt_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha hout q
      (by rw [ht']; exact hac) hlt
    rw [ht, ht'] at this
    exact lt_irrefl _ this
  · have := infDist_flow_lt_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha hout q
      (by rw [ht]; exact hac) hlt
    rw [ht, ht'] at this
    exact lt_irrefl _ this

theorem hittingTime_eq_of_infDist_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) (X : (x : M) → TangentSpace I x)
    (hXc : Continuous (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφc : Continuous (fun p : ℝ × M => φ p.1 p.2)) (hφ0 : ∀ x, φ 0 x = x)
    (hφadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x))))
    {a : ℝ} (ha : 0 < a)
    (hout : ∀ q, a ≤ infDist q S → ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q (X q) u < 0)
    {q : M} {c : ℝ} (hac : a ≤ c) (hcq : c ≤ infDist q S) {t : ℝ}
    (ht : infDist (φ t q) S = c) :
    Topology.Flow.FlowBand.hittingTime φ (fun x => infDist x S) q c = t := by
  obtain ⟨t₀, ht₀, hc₀⟩ := exists_flow_infDist_eq_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd
    hder ha hout hac hcq
  have huniq := existsUnique_flow_infDist_eq g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha hout
    hac hcq
  have hspec : ∃ t : ℝ, infDist (φ t q) S = c ∧
      ∀ u ∈ uIcc 0 t, infDist (φ u q) S ∈ uIcc (infDist q S) c := by
    refine ⟨t₀, hc₀, fun u hu => ?_⟩
    rw [uIcc_of_ge ht₀] at hu
    rw [uIcc_of_ge hcq]
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h, hc₀]
      · have := infDist_flow_lt_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha hout q
          (by rw [hc₀]; exact hac) h
        rw [hc₀] at this
        exact this.le
    · rcases eq_or_lt_of_le hu.2 with h | h
      · rw [h, hφ0]
      · have hu1 : c ≤ infDist (φ u q) S := by
          rcases eq_or_lt_of_le hu.1 with h' | h'
          · rw [← h', hc₀]
          · have := infDist_flow_lt_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha hout q
              (by rw [hc₀]; exact hac) h'
            rw [hc₀] at this
            exact this.le
        have := infDist_flow_lt_of_le g hr hnorm hSc hSne X hXc hφc hφ0 hφadd hder ha hout q
          (hac.trans hu1) h
        rw [hφ0] at this
        exact this.le
  unfold Topology.Flow.FlowBand.hittingTime
  rw [dite_eq_left hspec]
  exact huniq.unique hspec.choose_spec.1 ht

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
  [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  [TopologicalSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem iota_smul_tube (ι : TotalSpace F V → TangentBundle I M) {b : B → M}
    (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (s : B) (a : ℝ) (w : V s) :
    ι ⟨s, a • w⟩ = (⟨b s, a • (ι ⟨s, w⟩).snd⟩ : TangentBundle I M) := by
  obtain ⟨A, hA⟩ := hιlin s
  rw [← mk_snd_eq_of_proj_eq_tube (ι ⟨s, a • w⟩) (hιb _)]
  congr 1
  change (ι ⟨s, a • w⟩).snd = a • (ι ⟨s, w⟩).snd
  rw [hA, hA, map_smul]
  rfl

omit [FiniteDimensional ℝ EB] [IsManifold 𝓘(ℝ, EB) ∞ B] in
theorem exists_finite_normalFlowMap_tube [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty)
    (hout : ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0)
    {ε : ℝ} (hε : 0 < ε) (ψ : M → TangentBundle I M)
    (hψs : ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ {x | infDist x S < ε})
    (hψ : ∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
      Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S)
    (hψexp : ∀ v ∈ normalSetFinite g S, Real.sqrt (g.inner v.proj v.snd v.snd) < ε →
      ψ (g.expMap v) = v ∧ infDist (g.expMap v) S = Real.sqrt (g.inner v.proj v.snd v.snd))
    (hdS : ContMDiffOn I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => infDist x S)
      {x | 0 < infDist x S ∧ infDist x S < ε})
    (b : B → M) (hbinj : Injective b) (hbS : range b = S)
    (hbinv : ∃ R : M → B, (∀ s, R (b s) = s) ∧
      ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) R x)
    (ι : TotalSpace F V → TangentBundle I M)
    (hι : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ι)
    (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (hιnorm : ∀ z : TotalSpace F V, g.inner (ι z).proj (ι z).snd (ι z).snd = ‖z.2‖ ^ 2)
    (hιν : ∀ z, ι z ∈ normalSetFinite g S)
    (hιonto : ∀ v ∈ normalSetFinite g S, ∃ z, ι z = v) (p : M) :
    ∃ (X : (x : M) → TangentSpace I x) (φ : ℝ → M → M) (ℓ A₂ δ : ℝ) (prof : ℝ → ℝ),
      0 < ℓ ∧ 0 < A₂ ∧ 0 < δ ∧ δ < ℓ / 3 ∧ ℓ + δ < ε ∧
      ContMDiff I I.tangent ((r - 2 : ℕ∞) : ℕ∞ω) (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (X x) (X x) ≤ 4) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ((r - 2 : ℕ∞) : ℕ∞ω) (fun q : ℝ × M => φ q.1 q.2) ∧
      (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
      (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => φ s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x)))) ∧
      (∀ q, A₂ ≤ dist p q → ∀ u ∈ g.finiteMinimizingDirectionsTo {p} q,
        g.inner q (X q) u ≤ -(1 / 4)) ∧
      (∀ q, ℓ / 3 ≤ infDist q S → ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q (X q) u < 0) ∧
      (∀ q, ℓ - δ < infDist q S → infDist q S < ℓ + δ →
        HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => infDist y S) q (g.inner q (X q))) ∧
      ContDiff ℝ ∞ prof ∧ (∀ τ ≤ δ, prof τ = 0) ∧ (∀ τ, ℓ - δ ≤ τ → prof τ = 1) ∧
      (∀ τ, ℓ / 3 ≤ τ → 0 < prof τ) ∧
      (∀ x ∈ S, X x = 0) ∧
      ∃ e : TotalSpace F V ≃ₘ^((r - 2 : ℕ∞) : ℕ∞ω)⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), I⟯ M,
        (∀ s : B, e ⟨s, 0⟩ = b s) ∧
        (∀ z : TotalSpace F V, ‖z.2‖ ≤ ℓ → e z = g.expMap (ι z)) ∧
        (∀ (s : B) (w : V s), ‖w‖ = 1 → ∀ t : ℝ, ℓ < t → e ⟨s, t • w⟩ = φ (t - ℓ) (e ⟨s, ℓ • w⟩)) ∧
        (∀ (s : B) (w : V s), ‖w‖ = 1 → ∀ τ : ℝ, 0 < τ → ∃ Y : TangentSpace I (e ⟨s, τ • w⟩),
          HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => e ⟨s, t • w⟩) τ ((1 : ℝ →L[ℝ] ℝ).smulRight Y) ∧
            X (e ⟨s, τ • w⟩) = prof τ • Y) ∧
        (∀ x, infDist x S ≤ ℓ → ι (e.symm x) = ψ x) ∧
        (∀ x, ℓ ≤ infDist x S →
          Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ ≤ 0 ∧
          infDist (φ (Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ) x) S = ℓ ∧
          e.symm x = (⟨(e.symm (φ (Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ) x)).proj,
            ((ℓ - Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ) / ℓ) •
              (e.symm (φ (Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ) x)).2⟩ : TotalSpace F V)) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ((r - 2 : ℕ∞) : ℕ∞ω)
          (fun x => Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ) {x | ℓ < infDist x S} := by
  classical
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  set n1 : ℕ∞ω := ((r - 1 : ℕ∞) : ℕ∞ω) with hn1
  set n2 : ℕ∞ω := ((r - 2 : ℕ∞) : ℕ∞ω) with hn2
  have h21 : n2 ≤ n1 := by
    rw [hn1, hn2]
    exact_mod_cast tsub_le_tsub_left (by norm_num : (1 : ℕ∞) ≤ 2) r
  have h1r2 : (1 : ℕ∞) ≤ r - 2 := by
    induction r using ENat.recTopCoe with
    | top => simp
    | coe k =>
      have : (3 : ℕ) ≤ k := by exact_mod_cast hr
      have h3 : ((k - 2 : ℕ) : ℕ∞) = (k : ℕ∞) - 2 := by simp
      rw [← h3]
      exact_mod_cast (by omega : 1 ≤ k - 2)
  have h1n2 : (1 : ℕ∞ω) ≤ n2 := by rw [hn2]; exact_mod_cast h1r2
  have hdc : Continuous (fun x => infDist x S) := continuous_infDist_pt S
  obtain ⟨X, A₂, prof, hA₂, hXs, hX4, hXp, hXout, hXin, hX0, hprofC, hprof0, hprof1, hprofpos,
    -⟩ := exists_normalFlowField g hr2 hnorm hsec hSc hSne hout hε hψs hψ hψexp hdS p
  have hXs2 : ContMDiff I I.tangent n2 (fun x => (⟨x, X x⟩ : TangentBundle I M)) := hXs.of_le h21
  have hXc : Continuous (fun x => (⟨x, X x⟩ : TangentBundle I M)) := hXs.continuous
  obtain ⟨φ, hφs, hφ0, hφadd, hφder, -, -⟩ := exists_complete_flow_of_bounded_ENat g hnorm
    (n := r - 2) h1r2 X hXs2 (B := 2) (fun x => by norm_num; exact hX4 x)
  have hφc : Continuous (fun q : ℝ × M => φ q.1 q.2) := hφs.continuous
  set G : (x : M) → TangentSpace I x := tubeGradField g S ψ with hGdef
  have hseam : ∀ q, 3 * ε / 8 ≤ infDist q S → infDist q S ≤ 5 * ε / 8 → X q = G q := by
    intro q h1 h2
    rw [hXin q (by linarith only [hε, h1]) h2, hprof1 _ h1, one_smul]
  have hout6 : ∀ q, ε / 6 ≤ infDist q S → ∀ u ∈ g.finiteMinimizingDirectionsTo S q,
      g.inner q (X q) u < 0 := hXout
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨Φ₁, hΦsrc, hΦtgt, hΦfun, hΦinv, hΦrad⟩ := exists_normalTube_partialDiffeomorph g hr2
    hnorm hSne hψs hψ hψexp b hbinj hbS hbinv ι hι hιb hιlin hιnorm hιν hιonto
  let Φ : PartialDiffeomorph (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I (TotalSpace F V) M n2 :=
    { toPartialEquiv := Φ₁.toPartialEquiv
      open_source := Φ₁.open_source
      open_target := Φ₁.open_target
      contMDiffOn_toFun := Φ₁.contMDiffOn_toFun.of_le h21
      contMDiffOn_invFun := Φ₁.contMDiffOn_invFun.of_le h21 }
  set L : TotalSpace F V → ℝ := fun z => ‖z.2‖ with hLdef
  have hQ : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace F V => ⟪z.2, z.2⟫_ℝ) := contMDiff_id.inner_bundle contMDiff_id
  have hLsq : L = fun z => Real.sqrt ⟪z.2, z.2⟫_ℝ := by
    funext z
    simp only [hLdef]
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hLc : Continuous L := by rw [hLsq]; exact hQ.continuous.sqrt
  have hLs : ∀ z, 0 < L z → ContMDiffAt (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) n2 L z := by
    intro z hz
    have hpos : ⟪z.2, z.2⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact (pow_pos hz 2).ne'
    rw [hLsq]
    exact ContDiffAt.comp_contMDiffAt (f := fun z : TotalSpace F V => ⟪z.2, z.2⟫_ℝ)
      (Real.contDiffAt_sqrt hpos) ((hQ z).of_le (WithTop.coe_le_coe.mpr le_top))
  set scale : ℝ → TotalSpace F V → TotalSpace F V := fun a z => ⟨z.proj, a • z.2⟩ with hscaledef
  have hscale : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EB).prod 𝓘(ℝ, F))) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) n2
      (fun z : ℝ × TotalSpace F V => scale z.1 z.2) :=
    DifferentialGeometry.Geometry.Bundle.VectorBundle.contMDiff_totalSpace_smul.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hone : ∀ z, scale 1 z = z := fun z => by simp only [hscaledef, one_smul]
  have hmul : ∀ a c z, scale a (scale c z) = scale (a * c) z := fun a c z => by
    simp only [hscaledef, smul_smul]
  have hlength : ∀ a, 0 ≤ a → ∀ z, L (scale a z) = a * L z := fun a ha z => by
    simp only [hLdef, hscaledef, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have hΦray : ∀ (s : B) (w : V s) (a : ℝ), Φ ⟨s, a • w⟩ =
      g.expMap (⟨b s, a • (ι ⟨s, w⟩).snd⟩ : TangentBundle I M) := fun s w a => by
    change Φ₁ ⟨s, a • w⟩ = _
    rw [hΦfun, iota_smul_tube ι hιb hιlin]
  have hunit : ∀ (s : B) (w : V s), ‖w‖ = 1 →
      (⟨b s, (ι ⟨s, w⟩).snd⟩ : TangentBundle I M) ∈ normalSetFinite g S ∧
        g.inner (b s) (ι ⟨s, w⟩).snd (ι ⟨s, w⟩).snd = 1 := fun s w hw => by
    refine ⟨?_, ?_⟩
    · rw [mk_snd_eq_of_proj_eq_tube (ι ⟨s, w⟩) (hιb _)]
      exact hιν _
    · exact (inner_congr_base_tube g (hιb ⟨s, w⟩) _ _).symm.trans ((hιnorm ⟨s, w⟩).trans
        (by change ‖w‖ ^ 2 = 1; rw [hw, one_pow]))
  have hX1 : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M)) :=
    hXs2.of_le h1n2
  have hseamflow : ∀ (s₀ : M) (u : TangentSpace I s₀),
      (⟨s₀, u⟩ : TangentBundle I M) ∈ normalSetFinite g S → g.inner s₀ u u = 1 →
      ∀ t ∈ Ioo (3 * ε / 8) (5 * ε / 8),
        g.expMap (⟨s₀, t • u⟩ : TangentBundle I M) =
          φ (t - ε / 2) (g.expMap (⟨s₀, (ε / 2) • u⟩ : TangentBundle I M)) := by
    intro s₀ u hu hu1 t ht
    set c : ℝ → M := fun τ => g.expMap (⟨s₀, τ • u⟩ : TangentBundle I M) with hc
    have hcurve : IsMIntegralCurveOn c X (Ioo (3 * ε / 8) (5 * ε / 8)) := by
      intro τ hτ
      have hτ0 : 0 < τ := by linarith only [hε, hτ.1]
      have hτε : τ < ε := by linarith only [hε, hτ.2]
      obtain ⟨hd, -, -, hder⟩ := tubeGradField_radial g hr2 hnorm hψexp hu hu1 hτ0 hτε
      have hXc' : X (c τ) = G (c τ) := hseam _ (by rw [hd]; exact hτ.1.le) (by rw [hd]; exact hτ.2.le)
      have h' : HasMFDerivAt 𝓘(ℝ, ℝ) I c τ ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c τ))) := by
        rw [hXc']
        exact hder
      exact h'.hasMFDerivWithinAt
    set y₀ := φ (-(ε / 2)) (c (ε / 2)) with hy₀
    have hflow : IsMIntegralCurveOn (fun τ => φ τ y₀) X (Ioo (3 * ε / 8) (5 * ε / 8)) :=
      fun τ _ => (hφder τ y₀).hasMFDerivWithinAt
    have hℓmem : ε / 2 ∈ Ioo (3 * ε / 8) (5 * ε / 8) :=
      ⟨by linarith only [hε], by linarith only [hε]⟩
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hℓmem hX1 hcurve hflow
      (by
        change c (ε / 2) = φ (ε / 2) (φ (-(ε / 2)) (c (ε / 2)))
        rw [← hφadd, add_neg_cancel, hφ0])
    have h := heq ht
    change c t = φ t (φ (-(ε / 2)) (c (ε / 2))) at h
    change c t = φ (t - ε / 2) (c (ε / 2))
    rw [h, ← hφadd, sub_eq_add_neg]
  have hrad : ∀ z, ε / 2 - ε / 8 < L z → L z < ε / 2 + ε / 8 →
      φ (L z - ε / 2) (Φ (scale (ε / 2 / L z) z)) = Φ z := by
    rintro ⟨s, w⟩ h1 h2
    change ε / 2 - ε / 8 < ‖w‖ at h1
    change ‖w‖ < ε / 2 + ε / 8 at h2
    change φ (‖w‖ - ε / 2) (Φ ⟨s, (ε / 2 / ‖w‖) • w⟩) = Φ ⟨s, w⟩
    have hw0 : 0 < ‖w‖ := by linarith only [hε, h1]
    set w₁ : V s := ‖w‖⁻¹ • w with hw₁
    have hw₁n : ‖w₁‖ = 1 := by
      rw [hw₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
    have hwrep : w = ‖w‖ • w₁ := by rw [hw₁, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
    have hw2 : (ε / 2 / ‖w‖) • w = (ε / 2) • w₁ := by
      rw [hw₁, smul_smul, div_eq_mul_inv]
    rw [hw2]
    conv_rhs => rw [hwrep]
    rw [hΦray, hΦray]
    obtain ⟨hn, hu1⟩ := hunit s w₁ hw₁n
    exact (hseamflow (b s) _ hn hu1 ‖w‖
      ⟨by linarith only [h1], by linarith only [h2]⟩).symm
  have hinc : ∀ q, ε / 2 ≤ infDist q S → ∀ t : ℝ, 0 < t →
      infDist q S < infDist (φ t q) S := by
    intro q hq t ht
    have h := infDist_flow_lt_of_le g hr2 hnorm hSc hSne X hXc hφc hφ0 hφadd hφder hε6 hout6 q
      (t₀ := 0) (t := t) (by rw [hφ0]; linarith only [hε, hq]) ht
    rwa [hφ0] at h
  have hcross : ∀ q, ε / 2 ≤ infDist q S → ∃! t : ℝ, infDist (φ t q) S = ε / 2 :=
    fun q hq => existsUnique_flow_infDist_eq g hr2 hnorm hSc hSne X hXc hφc hφ0 hφadd hφder hε6
      hout6 (by linarith only [hε]) hq
  obtain ⟨e, he, heinner, heouter, hτreg⟩ := exists_radial_gluing_diffeomorph_ofOrder L hLc hLs
    scale hscale hone hmul hlength (fun x => infDist x S) hdc (ε := ε) (ℓ := ε / 2) (δ := ε / 8)
    (by positivity) (by positivity) (by linarith only [hε]) (by linarith only [hε]) Φ hΦsrc hΦtgt
    (fun z hz => hΦrad z hz) φ hφs hφ0 hφadd hinc hcross hrad
  have hcrossτ : ∀ x, ε / 2 ≤ infDist x S →
      infDist (φ (Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x (ε / 2)) x) S = ε / 2 := by
    intro x hx
    obtain ⟨t, ht, -⟩ := hcross x hx
    rw [hittingTime_eq_of_infDist_eq g hr2 hnorm hSc hSne X hXc hφc hφ0 hφadd hφder hε6 hout6
      (by linarith only [hε]) hx ht]
    exact ht
  have heΦ : ∀ z, L z < ε / 2 + ε / 8 → e z = Φ z := by
    intro z hz
    rw [he z]
    split_ifs with h
    · rfl
    · exact hrad z (by linarith only [hε, lt_of_not_ge h]) hz
  refine ⟨X, φ, ε / 2, A₂, ε / 8, prof, by positivity, hA₂, by positivity, by linarith only [hε],
    by linarith only [hε], hXs2, hX4, hφs, hφ0, hφadd, hφder, hXp,
    fun q hq u hu => hXout q (by linarith only [hq]) u hu,
    fun q h1 h2 => ?_, hprofC, fun τ hτ => hprof0 τ hτ,
    fun τ hτ => hprof1 τ (by linarith only [hτ]),
    fun τ hτ => hprofpos τ (by linarith only [hε, hτ]),
    fun x hx => hX0 x (by rw [infDist_zero_of_mem hx]; positivity),
    e, fun s => ?_, fun z hz => ?_, fun s w hw t ht => ?_, fun s w hw τ hτ => ?_, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · have hq0 : 0 < infDist q S := by linarith only [hε, h1]
    have hqε : infDist q S < ε := by linarith only [hε, h2]
    rw [hseam q (by linarith only [h1]) (by linarith only [h2])]
    exact hasMFDerivAt_infDist_tubeGradField g hr2 hnorm hψ hψexp hdS hq0 hqε
  · rw [heΦ _ (by change ‖(0 : V s)‖ < _; rw [norm_zero]; positivity)]
    have h0 : (⟨s, (0 : V s)⟩ : TotalSpace F V) = ⟨s, (0 : ℝ) • (0 : V s)⟩ := by rw [zero_smul]
    rw [h0, hΦray, zero_smul]
    exact g.expMap_zero hr1 (b s)
  · rw [he z, ite_eq_left hz]
    exact hΦfun z
  · have htw : L ⟨s, t • w⟩ = t := by
      change ‖t • w‖ = t
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith only [hε, ht])]
    have hℓw : L ⟨s, (ε / 2) • w⟩ = ε / 2 := by
      change ‖(ε / 2) • w‖ = ε / 2
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [he, ite_eq_right (by rw [htw]; exact not_le.mpr ht), htw, he, ite_eq_left (by rw [hℓw])]
    congr 2
    change (⟨s, (ε / 2 / t) • t • w⟩ : TotalSpace F V) = ⟨s, (ε / 2) • w⟩
    rw [smul_smul, div_mul_cancel₀ _ (by linarith only [hε, ht] : t ≠ 0)]
  · obtain ⟨hn, hu1⟩ := hunit s w hw
    have hnorm_tw : ∀ t, 0 < t → L ⟨s, t • w⟩ = t := fun t ht => by
      change ‖t • w‖ = t
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    by_cases hτ5 : τ < ε / 2 + ε / 8
    · have hτε : τ < ε := by linarith only [hε, hτ5]
      obtain ⟨hd₀, -, -, hder⟩ := tubeGradField_radial g hr2 hnorm hψexp hn hu1 hτ hτε
      have hd : infDist (g.expMap (⟨b s, τ • (ι ⟨s, w⟩).snd⟩ : TangentBundle I M)) S = τ := hd₀
      have hev : (fun t : ℝ => e ⟨s, t • w⟩) =ᶠ[𝓝 τ]
          fun t => g.expMap (⟨b s, t • (ι ⟨s, w⟩).snd⟩ : TangentBundle I M) := by
        filter_upwards [Ioo_mem_nhds hτ hτ5] with t ht
        rw [heΦ _ (by rw [hnorm_tw t ht.1]; exact ht.2), hΦray]
      have hpt : e ⟨s, τ • w⟩ = g.expMap (⟨b s, τ • (ι ⟨s, w⟩).snd⟩ : TangentBundle I M) :=
        hev.self_of_nhds
      refine ⟨G (g.expMap (⟨b s, τ • (ι ⟨s, w⟩).snd⟩ : TangentBundle I M)), ?_, ?_⟩
      · have h := hder.congr_of_eventuallyEq hev
        rw [hpt]
        exact h
      · rw [hpt, hXin _ (by rw [hd]; exact hτ) (by rw [hd]; linarith only [hτ5]), hd]
    · have hτℓ : ε / 2 < τ := by linarith only [hε, le_of_not_gt hτ5]
      have hev : (fun t : ℝ => e ⟨s, t • w⟩) =ᶠ[𝓝 τ]
          fun t => φ t (φ (-(ε / 2)) (e ⟨s, (ε / 2) • w⟩)) := by
        filter_upwards [Ioi_mem_nhds hτℓ] with t ht
        have ht' : ε / 2 < t := ht
        have htpos : 0 < t := lt_trans (by positivity) ht'
        have htw : L ⟨s, t • w⟩ = t := hnorm_tw t htpos
        have hℓw : L ⟨s, (ε / 2) • w⟩ = ε / 2 := hnorm_tw _ (by positivity)
        rw [← hφadd, he, ite_eq_right (by rw [htw]; exact not_le.mpr ht'), htw, he,
          ite_eq_left (by rw [hℓw])]
        have hsc : scale (ε / 2 / t) ⟨s, t • w⟩ = ⟨s, (ε / 2) • w⟩ := by
          change (⟨s, (ε / 2 / t) • t • w⟩ : TotalSpace F V) = ⟨s, (ε / 2) • w⟩
          rw [smul_smul, div_mul_cancel₀ _ htpos.ne']
        rw [hsc, show t + -(ε / 2) = t - ε / 2 by ring]
      have hpt : e ⟨s, τ • w⟩ = φ τ (φ (-(ε / 2)) (e ⟨s, (ε / 2) • w⟩)) := hev.self_of_nhds
      refine ⟨X (e ⟨s, τ • w⟩), ?_, ?_⟩
      · have h := (hφder τ (φ (-(ε / 2)) (e ⟨s, (ε / 2) • w⟩))).congr_of_eventuallyEq hev
        rw [hpt]
        exact h
      · rw [hprof1 τ (by linarith only [hε, le_of_not_gt hτ5]), one_smul]
  · rw [heinner x hx]
    exact hΦinv x (by linarith only [hε, hx])
  · have hl := hcrossτ x hx
    obtain ⟨hτ0, hsymm⟩ := heouter x hx _ hl
    refine ⟨hτ0, hl, ?_⟩
    rw [hsymm, heinner _ hl.le]
  · exact hτreg _ hcrossτ

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
