module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

open Set Filter
open DifferentialGeometry.Topology
open scoped Topology NNReal ENNReal

section

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

theorem LocallyLipschitzOn.prodMk {f : X → Y} {g : X → Z} {s : Set X}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x => (f x, g x)) :=
  locallyLipschitzOn_iff_restrict.mpr (hf.restrict.prodMk hg.restrict)

end

theorem locallyLipschitz_of_lipschitzOn_closedBall
    {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y} (p : X)
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ K, LipschitzOnWith K f (Metric.closedBall p R)) :
    LocallyLipschitz f := by
  intro x
  obtain ⟨K, hK⟩ := hf (dist x p + 1) (by positivity)
  exact ⟨K, Metric.closedBall p (dist x p + 1),
    Metric.closedBall_mem_nhds_of_mem (by linarith : dist x p < dist x p + 1), hK⟩

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Zero Y]

open scoped NNReal in
open Metric in
theorem LocallyLipschitzOn.exists_lipschitzWith_of_hasCompactSupport
    {f : X → Y} {Ω : Set X} (hf : LocallyLipschitzOn Ω f)
    (hΩ : IsOpen Ω) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ω) :
    ∃ C : ℝ≥0, LipschitzWith C f := by
  classical
  have hlocal (x : tsupport f) : ∃ C : ℝ≥0, ∃ U : Set X,
      IsOpen U ∧ x.1 ∈ U ∧ LipschitzOnWith C f U := by
    obtain ⟨C, U, hU, hC⟩ := hf (hfs x.2)
    rw [hΩ.nhdsWithin_eq (hfs x.2)] at hU
    obtain ⟨W, hWU, hW, hxW⟩ := _root_.mem_nhds_iff.mp hU
    exact ⟨C, W, hW, hxW, hC.mono hWU⟩
  choose C U hU hxU hC using hlocal
  obtain ⟨s, hs⟩ := hfc.isCompact.elim_finite_subcover U hU
    (fun x hx => mem_iUnion_of_mem ⟨x, hx⟩ (hxU ⟨x, hx⟩))
  have hcover : tsupport f ⊆ ⋃ i : s, U i.1 := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion_of_mem ⟨i, hi⟩ hxi
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric hfc.isCompact
    (fun i : s => hU i.1) hcover
  obtain ⟨B, hB⟩ := hfc.isCompact.bddAbove_image
    (continuous_dist.comp_continuousOn
      ((hf.continuousOn.mono hfs).prodMk continuousOn_const))
  let B' : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  let D : ℝ≥0 := ⟨2 * (B' : ℝ) / δ, div_nonneg (by positivity) hδ.le⟩
  let K := s.sup C
  have hbound (x : X) : dist (f x) 0 ≤ (B' : ℝ) := by
    by_cases hx : x ∈ tsupport f
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, dist_self]
      exact B'.coe_nonneg
  have hone (x y : X) (hx : x ∈ tsupport f) :
      dist (f x) (f y) ≤ ((K + D : ℝ≥0) : ℝ) * dist x y := by
    by_cases hdist : dist x y < δ
    · obtain ⟨i, hi⟩ := hδU x hx
      have hnear := (hC i.1).dist_le_mul x (hi (Metric.mem_ball_self hδ))
        y (hi (by simpa only [mem_ball, dist_comm] using hdist))
      have hle : C i.1 ≤ K + D := (Finset.le_sup i.2).trans (le_add_of_nonneg_right (show 0 ≤ D from zero_le))
      exact hnear.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) dist_nonneg)
    · have hdist' : δ ≤ dist x y := le_of_not_gt hdist
      calc
        dist (f x) (f y) ≤ dist (f x) 0 + dist (f y) 0 := dist_triangle_right _ _ _
        _ ≤ 2 * (B' : ℝ) := by linarith [hbound x, hbound y]
        _ = (D : ℝ) * δ := by dsimp [D]; exact (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ (D : ℝ) * dist x y := mul_le_mul_of_nonneg_left hdist' D.coe_nonneg
        _ ≤ ((K + D : ℝ≥0) : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right (by simp) dist_nonneg
  refine ⟨K + D, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hone x y hx
  · by_cases hy : y ∈ tsupport f
    · simpa only [dist_comm] using hone y x hy
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, dist_self]
      positivity

open scoped ENNReal NNReal in
theorem lipschitzWith_truncateToReal_edist {X : Type*} [PseudoEMetricSpace X]
    (K : ℝ≥0) (R : ℝ≥0∞) (hR : R ≠ ⊤) (o : X) :
    LipschitzWith K (fun x => ENNReal.truncateToReal R ((K : ℝ≥0∞) * edist o x)) := by
  by_cases hK : K = 0
  · subst K
    simpa only [ENNReal.coe_zero, zero_mul] using
      (LipschitzWith.const (ENNReal.truncateToReal R 0) :
        LipschitzWith 0 (fun _ : X => ENNReal.truncateToReal R 0))
  intro x y
  by_cases hxy : edist x y = ⊤
  · rw [hxy, ENNReal.mul_top (by exact_mod_cast hK)]
    exact le_top
  have hfin (z : X) : min R ((K : ℝ≥0∞) * edist o z) ≠ ⊤ :=
    ne_top_of_le_ne_top hR (min_le_left _ _)
  have hstep (z w : X) (hzw : edist z w ≠ ⊤) :
      ENNReal.truncateToReal R ((K : ℝ≥0∞) * edist o z) ≤
        ENNReal.truncateToReal R ((K : ℝ≥0∞) * edist o w) + (K : ℝ) * (edist z w).toReal := by
    have hm : min R ((K : ℝ≥0∞) * edist o z) ≤
        min R ((K : ℝ≥0∞) * edist o w) + (K : ℝ≥0∞) * edist z w := by
      rcases le_total R ((K : ℝ≥0∞) * edist o w) with hw | hw
      · rw [min_eq_left hw]
        exact (min_le_left _ _).trans le_self_add
      · rw [min_eq_right hw]
        calc
          _ ≤ (K : ℝ≥0∞) * edist o z := min_le_right _ _
          _ ≤ (K : ℝ≥0∞) * (edist o w + edist w z) :=
            mul_le_mul_right (edist_triangle o w z) _
          _ = _ := by rw [mul_add, edist_comm w z]
    have hf : (K : ℝ≥0∞) * edist z w ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hzw
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin w, hf⟩) hm
    rwa [ENNReal.toReal_add (hfin w) hf, ENNReal.toReal_mul, ENNReal.coe_toReal] at ht
  have hreal : dist (ENNReal.truncateToReal R ((K : ℝ≥0∞) * edist o x))
      (ENNReal.truncateToReal R ((K : ℝ≥0∞) * edist o y)) ≤ (K : ℝ) * (edist x y).toReal := by
    rw [Real.dist_eq, abs_sub_le_iff]
    have h₁ := hstep x y hxy
    have h₂ := hstep y x (by rwa [edist_comm])
    rw [edist_comm y x] at h₂
    constructor <;> linarith
  rw [edist_dist]
  have hr := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_toReal hxy] at hr

theorem LipschitzOnWith.of_tendsto
    {X β ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace β] {g : ι → X → β} {g₀ : X → β} {K : ℝ≥0}
    {S : Set X} {l : Filter ι} [l.NeBot]
    (hlip : ∀ᶠ i in l, LipschitzOnWith K (g i) S)
    (hconv : ∀ z ∈ S, Tendsto (fun i => g i z) l (𝓝 (g₀ z))) :
    LipschitzOnWith K g₀ S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hdist_tendsto : Tendsto (fun i => dist (g i x) (g i y)) l
      (𝓝 (dist (g₀ x) (g₀ y))) :=
    (continuous_dist.tendsto (g₀ x, g₀ y)).comp ((hconv x hx).prodMk_nhds (hconv y hy))
  refine le_of_tendsto hdist_tendsto ?_
  filter_upwards [hlip] with i hi
  exact hi.dist_le_mul x hx y hy

theorem LipschitzOnWith.mul_of_bounded
    {X : Type*} [PseudoMetricSpace X] {s : Set X} {ρ u : X → ℝ} {Kρ Ku B : ℝ≥0}
    (hρ : LipschitzOnWith Kρ ρ s) (hu : LipschitzOnWith Ku u s)
    (hρ1 : ∀ x ∈ s, |ρ x| ≤ 1) (huB : ∀ x ∈ s, |u x| ≤ B) :
    LipschitzOnWith (Ku + Kρ * B) (fun x => ρ x * u x) s := by
  refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
  calc
    dist (ρ x * u x) (ρ y * u y)
        ≤ dist (ρ x * u x) (ρ x * u y) +
            dist (ρ x * u y) (ρ y * u y) :=
      dist_triangle _ _ _
    _ ≤ dist (ρ x) 0 * dist (u x) (u y) +
          dist (ρ x) (ρ y) * dist (u y) 0 := by
      exact add_le_add
        (by simpa only [smul_eq_mul] using
          (dist_smul_pair (ρ x) (u x) (u y)))
        (by simpa only [smul_eq_mul] using
          (dist_pair_smul (ρ x) (ρ y) (u y)))
    _ ≤ 1 * ((Ku : ℝ) * dist x y) +
          ((Kρ : ℝ) * dist x y) * (B : ℝ) := by
      apply add_le_add
      · rw [Real.dist_eq, sub_zero]
        exact mul_le_mul (hρ1 x hx) (hu.dist_le_mul x hx y hy)
          dist_nonneg zero_le_one
      · rw [show dist (u y) 0 = |u y| by rw [Real.dist_eq, sub_zero]]
        exact mul_le_mul (hρ.dist_le_mul x hx y hy) (huB y hy)
          (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg Kρ) dist_nonneg)
    _ = ((Ku + Kρ * B : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_add, NNReal.coe_mul, one_mul]
      ring

theorem DifferentialGeometry.lipschitzWith_one_of_image_ball
    {X : Type*} [PseudoMetricSpace X] {B : Type*} [PseudoEMetricSpace B] (p : X → B)
    (h : ∀ x r, 0 < r → p '' Metric.ball x r = Metric.eball (p x) (ENNReal.ofReal r)) :
    LipschitzWith 1 p := by
  intro x y
  simp only [ENNReal.coe_one, one_mul]
  by_contra hle
  obtain ⟨r, _, hxy, hrp⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hle)
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hxy)
  have hym : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_comm]
    exact edist_lt_ofReal.mp hxy
  have hpym : p y ∈ Metric.eball (p x) (ENNReal.ofReal r) := by
    rw [← h x r hr]
    exact ⟨y, hym, rfl⟩
  have hlt : edist (p x) (p y) < ENNReal.ofReal r := by
    simpa only [Metric.mem_eball, edist_comm] using hpym
  exact (lt_irrefl _) (hlt.trans hrp)

theorem DifferentialGeometry.exists_lipschitzWith_of_locallyLipschitz_of_hasCompactSupport
    {X : Type} [PseudoMetricSpace X] [ProperSpace X] {f : X → ℝ}
    (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0, LipschitzWith C f := by
  let K : Set X := tsupport f
  let U : Set X := Metric.cthickening 1 K
  have hK : IsCompact K := hc
  have hU : IsCompact U := hK.cthickening
  obtain ⟨C, hC⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (s := U) hU
  have hcont : Continuous f := hf.continuous
  have himg : Bornology.IsBounded (f '' K) := (hK.image_of_continuousOn hcont.continuousOn).isBounded
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp himg
  have hBabs : ∀ x ∈ K, |f x| ≤ B := by
    intro x hx
    have hx' := hB (mem_image_of_mem f hx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
    exact hx'
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hboundK : ∀ x ∈ K, |f x| ≤ M := by
    intro x hx
    exact (hBabs x hx).trans (le_max_left _ _)
  let D : ℝ≥0 := ⟨max (2 * M) 0, le_max_right _ _⟩
  have hK_sub : K ⊆ U := Metric.self_subset_cthickening K
  have hD : (2 * M) ≤ (D : ℝ) := by
    dsimp [D]
    exact le_max_left _ _
  have hDnn : (0 : ℝ) ≤ D := D.coe_nonneg
  have hmaxnn : (0 : ℝ) ≤ max C D := (max C D).coe_nonneg
  have hDle : (D : ℝ) ≤ (max C D : ℝ) := by
    exact_mod_cast le_max_right C D
  have hCle : (C : ℝ) ≤ (max C D : ℝ) := by
    exact_mod_cast le_max_left C D
  refine ⟨max C D, fun x y => ?_⟩
  have hdist : dist (f x) (f y) ≤ ((max C D : ℝ≥0) : ℝ) * dist x y := by
    by_cases hxK : x ∈ K
    · by_cases hyK : y ∈ K
      · exact (hC.dist_le_mul x (hK_sub hxK) y (hK_sub hyK)).trans
          (mul_le_mul_of_nonneg_right hCle dist_nonneg)
      · by_cases hyU : y ∈ U
        · exact (hC.dist_le_mul x (hK_sub hxK) y hyU).trans
            (mul_le_mul_of_nonneg_right hCle dist_nonneg)
        · have hxy : (1 : ℝ) ≤ dist x y := by
            have hInf : (1 : ℝ≥0∞) ≤ Metric.infEDist y K := by
              have hlt : (1 : ℝ≥0∞) < Metric.infEDist y K := by
                simpa only [U, Metric.mem_cthickening_iff, ENNReal.ofReal_one, not_le] using hyU
              exact hlt.le
            have hInf' : (1 : ℝ≥0∞) ≤ edist x y :=
              hInf.trans (by simpa only [edist_comm] using Metric.infEDist_le_edist_of_mem hxK)
            rw [edist_dist] at hInf'
            exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
              (by simpa only [ENNReal.ofReal_one] using hInf')
          have hzero : f y = 0 := image_eq_zero_of_notMem_tsupport (fun hyK => hyU (hK_sub hyK))
          rw [hzero, Real.dist_eq, sub_zero]
          have hMle : M ≤ (max C D : ℝ) * dist x y := by
            have h1 : M ≤ (D : ℝ) := by linarith [hM, hD]
            nlinarith [h1, hDle, hDnn, hmaxnn, hxy]
          exact (hboundK x hxK).trans hMle
    · by_cases hxU : x ∈ U
      · by_cases hyU : y ∈ U
        · exact (hC.dist_le_mul x hxU y hyU).trans
            (mul_le_mul_of_nonneg_right hCle dist_nonneg)
        · have hyK : y ∉ K := fun hyK => hyU (hK_sub hyK)
          rw [image_eq_zero_of_notMem_tsupport hxK, image_eq_zero_of_notMem_tsupport hyK,
            dist_self]
          positivity
      · by_cases hyK : y ∈ K
        · have hxy : (1 : ℝ) ≤ dist x y := by
            have hInf : (1 : ℝ≥0∞) ≤ Metric.infEDist x K := by
              have hlt : (1 : ℝ≥0∞) < Metric.infEDist x K := by
                simpa only [U, Metric.mem_cthickening_iff, ENNReal.ofReal_one, not_le] using hxU
              exact hlt.le
            have hInf' : (1 : ℝ≥0∞) ≤ edist x y :=
              hInf.trans (Metric.infEDist_le_edist_of_mem hyK)
            rw [edist_dist] at hInf'
            exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
              (by simpa only [ENNReal.ofReal_one] using hInf')
          have hzero : f x = 0 := image_eq_zero_of_notMem_tsupport hxK
          rw [hzero, Real.dist_eq, zero_sub, abs_neg]
          have hMle : M ≤ (max C D : ℝ) * dist x y := by
            have h1 : M ≤ (D : ℝ) := by linarith [hM, hD]
            nlinarith [h1, hDle, hDnn, hmaxnn, hxy]
          exact (hboundK y hyK).trans hMle
        · rw [image_eq_zero_of_notMem_tsupport hxK, image_eq_zero_of_notMem_tsupport hyK,
            dist_self]
          positivity
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg (max C D))]
  exact ENNReal.ofReal_le_ofReal hdist


private noncomputable def diskSegment (x y : closedDisk) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : closedDisk :=
  ⟨(x : ℂ) + t • ((y : ℂ) - x), by
    have h := (convex_closedBall (0 : ℂ) 1) x.2 y.2 (sub_nonneg.mpr ht.2) ht.1
      (by ring : (1 - t) + t = 1)
    have heq : (1 - t) • (x : ℂ) + t • (y : ℂ) = (x : ℂ) + t • ((y : ℂ) - x) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rwa [heq] at h⟩

private theorem dist_diskSegment (x y : closedDisk) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (diskSegment x y s hs) (diskSegment x y t ht) = |s - t| * dist x y := by
  change dist ((x : ℂ) + s • ((y : ℂ) - x)) ((x : ℂ) + t • ((y : ℂ) - x)) = _
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
    dist_comm]
  rfl

theorem lipschitzOn_closedDisk_of_locallyLipschitzOn
    {Y : Type*} [PseudoEMetricSpace Y] {f : closedDisk → Y}
    (hloc : ∀ z : closedDisk, ∃ U ∈ 𝓝 z, ∃ K : ℝ≥0, ∀ x ∈ U, ∀ y ∈ U,
      edist (f x) (f y) ≤ K * edist x y) :
    ∃ K : ℝ≥0, ∀ x y : closedDisk, edist (f x) (f y) ≤ K * edist x y := by
  classical
  choose U hU K hK using hloc
  have hε : ∀ z : closedDisk, ∃ ε > 0, Metric.ball z ε ⊆ U z := fun z =>
    Metric.mem_nhds_iff.mp (hU z)
  choose ε hεpos hεU using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : closedDisk => Metric.ball z (ε z))
    (fun z => Metric.isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hεpos z)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : t => Metric.ball (i : closedDisk) (ε i))
    isCompact_univ (fun i => Metric.isOpen_ball) (by
      intro x _
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
  let Km : ℝ≥0 := t.sup K
  have hunif : ∀ x y : closedDisk, dist x y < δ →
      edist (f x) (f y) ≤ Km * edist x y := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hleb x (mem_univ x)
    have hx : x ∈ U i := hεU i (hi (Metric.mem_ball_self hδ))
    have hy : y ∈ U i := hεU i (hi (by rw [Metric.mem_ball, dist_comm]; exact hxy))
    refine (hK i x hx y hy).trans ?_
    gcongr
    exact Finset.le_sup (f := K) i.2
  refine ⟨Km, fun x y => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / δ)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg dist_nonneg hδ.le) hn
  have hstep : dist x y / n < δ := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hmem : ∀ k : ℕ, k ≤ n → (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg (Nat.cast_nonneg k) hnpos.le,
      (div_le_one hnpos).mpr (by exact_mod_cast hk)⟩
  have hind : ∀ k : ℕ, ∀ hk : k ≤ n,
      edist (f x) (f (diskSegment x y ((k : ℝ) / n) (hmem k hk))) ≤
        Km * ENNReal.ofReal (k * (dist x y / n)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : diskSegment x y ((0 : ℕ) / n) (hmem 0 hk) = x := by
        apply Subtype.ext
        simp [diskSegment]
      rw [h0, edist_self]
      exact zero_le
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hd : dist (diskSegment x y ((k : ℝ) / n) (hmem k hk'))
          (diskSegment x y (((k + 1 : ℕ) : ℝ) / n) (hmem (k + 1) hk)) =
          dist x y / n := by
        rw [dist_diskSegment]
        have : |(k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n| = 1 / n := by
          rw [Nat.cast_succ, ← sub_div, abs_div, abs_of_pos hnpos]
          norm_num
        rw [this]
        ring
      calc edist (f x) (f (diskSegment x y (((k + 1 : ℕ) : ℝ) / n) (hmem (k + 1) hk)))
          ≤ edist (f x) (f (diskSegment x y ((k : ℝ) / n) (hmem k hk'))) +
            edist (f (diskSegment x y ((k : ℝ) / n) (hmem k hk')))
              (f (diskSegment x y (((k + 1 : ℕ) : ℝ) / n) (hmem (k + 1) hk))) :=
            edist_triangle _ _ _
        _ ≤ Km * ENNReal.ofReal (k * (dist x y / n)) +
            Km * ENNReal.ofReal (dist x y / n) := by
            gcongr
            · exact ih hk'
            · refine (hunif _ _ (by rw [hd]; exact hstep)).trans ?_
              rw [edist_dist, hd]
        _ = Km * ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (dist x y / n)) := by
            rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            push_cast
            ring
  have hfin := hind n le_rfl
  have hn1 : diskSegment x y ((n : ℝ) / n) (hmem n le_rfl) = y := by
    apply Subtype.ext
    change (x : ℂ) + ((n : ℝ) / n) • ((y : ℂ) - x) = y
    rw [div_self hnpos.ne', one_smul]
    abel
  rw [hn1] at hfin
  have hval : (n : ℝ) * (dist x y / n) = dist x y := by
    field_simp
  rw [hval, ← edist_dist] at hfin
  exact hfin

theorem lipschitzOn_piecewise_of_continuous_level
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoEMetricSpace Y]
    {s : Set X} (hs : Convex ℝ s) {w f₁ f₂ : s → Y} {ψ : s → ℝ}
    (hψ : Continuous ψ) {c : ℝ}
    (hw₁ : ∀ x : s, ψ x ≤ c → w x = f₁ x)
    (hw₂ : ∀ x : s, c ≤ ψ x → w x = f₂ x) {K : ℝ≥0}
    (h₁ : ∀ x : s, ∀ y : s, ψ x ≤ c → ψ y ≤ c →
      edist (f₁ x) (f₁ y) ≤ K * edist x y)
    (h₂ : ∀ x : s, ∀ y : s, c ≤ ψ x → c ≤ ψ y →
      edist (f₂ x) (f₂ y) ≤ K * edist x y) :
    ∀ x y : s, edist (w x) (w y) ≤ K * edist x y := by
  intro x y
  have hcross : ∀ x y : s, ψ x ≤ c → c ≤ ψ y → edist (w x) (w y) ≤ K * edist x y := by
    intro x y hxc hyc
    let γ : Icc (0 : ℝ) 1 → s := fun t =>
      ⟨(1 - (t : ℝ)) • (x : X) + (t : ℝ) • (y : X),
        hs x.2 y.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩
    have hγc : Continuous γ := by
      apply Continuous.subtype_mk
      fun_prop
    have hcont : Continuous (ψ ∘ γ) := hψ.comp hγc
    have hivt := intermediate_value_univ (⟨0, by simp⟩ : Icc (0 : ℝ) 1)
      ⟨1, by simp⟩ hcont
    have hc0 : (ψ ∘ γ) ⟨0, by simp⟩ ≤ c := by
      simpa [γ] using hxc
    have hc1 : c ≤ (ψ ∘ γ) ⟨1, by simp⟩ := by
      simpa [γ] using hyc
    obtain ⟨t, ht⟩ := hivt ⟨hc0, hc1⟩
    let m : s := γ t
    have hmc : ψ m = c := ht
    have hdxm : dist (x : X) (m : X) = (t : ℝ) * dist (x : X) (y : X) := by
      have hsub : (x : X) - (m : X) = (t : ℝ) • ((x : X) - (y : X)) := by
        dsimp [m, γ]
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm, dist_comm]
    have hdmy : dist (m : X) (y : X) = (1 - (t : ℝ)) * dist (x : X) (y : X) := by
      have hsub : (m : X) - (y : X) = (1 - (t : ℝ)) • ((x : X) - (y : X)) := by
        dsimp [m, γ]
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
        ← dist_eq_norm, dist_comm]
    have hsum : edist x m + edist m y = edist x y := by
      change edist (x : X) (m : X) + edist (m : X) (y : X) = edist (x : X) (y : X)
      rw [edist_dist, edist_dist, edist_dist, hdxm, hdmy,
        ← ENNReal.ofReal_add (mul_nonneg t.2.1 dist_nonneg)
          (mul_nonneg (by linarith [t.2.2]) dist_nonneg)]
      congr 1
      ring
    calc
      edist (w x) (w y) ≤ edist (w x) (w m) + edist (w m) (w y) :=
        edist_triangle _ _ _
      _ = edist (f₁ x) (f₁ m) + edist (f₂ m) (f₂ y) := by
        have hwx : w x = f₁ x := hw₁ x hxc
        have hwm1 : w m = f₁ m := hw₁ m hmc.le
        have hwm2 : w m = f₂ m := hw₂ m hmc.ge
        have hwy : w y = f₂ y := hw₂ y hyc
        congr 1
        · rw [hwx, hwm1]
        · rw [hwm2, hwy]
      _ ≤ K * edist x m + K * edist m y := by
        gcongr
        · exact h₁ x m hxc hmc.le
        · exact h₂ m y hmc.ge hyc
      _ = K * edist x y := by rw [← mul_add, hsum]
  rcases le_total (ψ x) c with hxc | hxc <;> rcases le_total (ψ y) c with hyc | hyc
  · rw [hw₁ x hxc, hw₁ y hyc]
    exact h₁ x y hxc hyc
  · exact hcross x y hxc hyc
  · rw [edist_comm (w x) (w y), edist_comm x y]
    exact hcross y x hyc hxc
  · rw [hw₂ x hxc, hw₂ y hyc]
    exact h₂ x y hxc hyc
