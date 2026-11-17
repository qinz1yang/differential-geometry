module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianBallOf_subset_of_inner_le_mul_on
    (g h : SmoothRiemannianMetric I M) (p : M) {r Q : ℝ} (hQ : 0 < Q) (hr : 0 < r) (Ω : Set M)
    (hΩ : riemannianBallOf h p (Real.sqrt Q * r) ⊆ Ω)
    (hlocal : ∀ q ∈ Ω, ∀ v : TangentSpace I q, h.inner q v v ≤ Q * g.inner q v v) :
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
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have key : ∀ c ∈ Icc (0 : ℝ) 1, (∀ u ∈ Ioo (0 : ℝ) c, γ u ∈ Ω) →
      γ c ∈ riemannianBallOf h p (Real.sqrt Q * r) := by
    intro c hc hin
    have hcomp :
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩;
          pathELength I γ 0 c) ≤ ENNReal.ofReal (Real.sqrt Q) *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
          pathELength I γ 0 c) := by
      rw [hlen h, hlen g, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      have hroot := Real.sqrt_le_sqrt
        (hlocal (γ s) (hin s hs) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1))
      rw [Real.sqrt_mul hQ.le] at hroot
      simpa only [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] using ENNReal.ofReal_le_ofReal hroot
    have hgle : (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        pathELength I γ 0 c) ≤
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
          pathELength I γ 0 1) := by
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      exact pathELength_mono le_rfl hc.2
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
    change riemannianEDist I p (γ c) < ENNReal.ofReal (Real.sqrt Q * r)
    calc
      riemannianEDist I p (γ c) ≤ pathELength I γ 0 c :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hc.2)) h0 rfl hc.1
      _ ≤ ENNReal.ofReal (Real.sqrt Q) *
          (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
            pathELength I γ 0 c) := hcomp
      _ ≤ ENNReal.ofReal (Real.sqrt Q) *
          (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
            pathELength I γ 0 1) := by gcongr
      _ < ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal r :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsQ).ne' ENNReal.ofReal_ne_top hγlen
      _ = ENNReal.ofReal (Real.sqrt Q * r) := (ENNReal.ofReal_mul (Real.sqrt_nonneg Q)).symm
  let B := riemannianBallOf h p (Real.sqrt Q * r)
  let A : Set ℝ := {c | c ∈ Icc (0 : ℝ) 1 ∧ ∀ u ∈ Icc (0 : ℝ) c, γ u ∈ B}
  have hpB : p ∈ B := by
    change riemannianEDistOf h p p < ENNReal.ofReal (Real.sqrt Q * r)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos hsQ hr)
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, fun u hu => by
    obtain rfl : u = 0 := le_antisymm hu.2 hu.1
    rw [h0]
    exact hpB⟩
  have hAne : A.Nonempty := ⟨0, hA0⟩
  have hAbdd : BddAbove A := ⟨1, fun c hc => hc.1.2⟩
  have hc0 : 0 ≤ sSup A := le_csSup hAbdd hA0
  have hc1 : sSup A ≤ 1 := csSup_le hAne fun x hx => hx.1.2
  have hbelow : ∀ u ∈ Ico (0 : ℝ) (sSup A), γ u ∈ B := by
    intro u hu
    obtain ⟨a, ha, hua⟩ := exists_lt_of_lt_csSup hAne hu.2
    exact ha.2 u ⟨hu.1, hua.le⟩
  have hcB : γ (sSup A) ∈ B :=
    key _ ⟨hc0, hc1⟩ fun u hu => hΩ (hbelow u ⟨hu.1.le, hu.2⟩)
  have hcA : ∀ u ∈ Icc (0 : ℝ) (sSup A), γ u ∈ B := fun u hu =>
    (eq_or_lt_of_le hu.2).elim (fun h' => h' ▸ hcB) fun h' => hbelow u ⟨hu.1, h'⟩
  have hc_eq : sSup A = 1 := by
    by_contra hne
    have hlt : sSup A < 1 := lt_of_le_of_ne hc1 hne
    have hcont : ContinuousWithinAt γ (Icc 0 1) (sSup A) := hγ.continuousOn _ ⟨hc0, hc1⟩
    have hBopen : IsOpen B := Geometry.Metric.isOpen_riemannianBallOf h p _
    have hev : γ ⁻¹' B ∈ 𝓝[Icc 0 1] (sSup A) := hcont (hBopen.mem_nhds hcB)
    obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hc'A : min 1 (sSup A + δ / 2) ∈ A := by
      refine ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, fun u hu => ?_⟩
      rcases le_or_gt u (sSup A) with huc | huc
      · exact hcA u ⟨hu.1, huc⟩
      · refine hδB ⟨?_, hu.1, hu.2.trans (min_le_left _ _)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor
        · linarith
        · linarith [hu.2.trans (min_le_right _ _)]
    have h1' : min 1 (sSup A + δ / 2) ≤ sSup A := le_csSup hAbdd hc'A
    have h2' : sSup A < min 1 (sSup A + δ / 2) := lt_min hlt (by linarith)
    linarith
  rw [← h1, ← hc_eq]
  exact hcB

end DifferentialGeometry
