module

public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Topology.Manifold.AddCircle.ArcDiffeomorphism
public import DifferentialGeometry.Topology.Manifold.LeftInverse
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Slice
public import DifferentialGeometry.Topology.Morse.Strip.Foundations.SaddleModel
public import DifferentialGeometry.Topology.Morse.Strip.SaddleBoxDynamics
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SaddleSlabProof.Components

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm)

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.SaddleSlabProof

section Glue

def topBox (ε : ℝ) : Set (MorseModel 2) := {y | |saddleQ y - ε| < ε / 2 ∧ |saddleK y| < 2 * ε}

theorem isOpen_topBox (ε : ℝ) : IsOpen (topBox ε) :=
  (isOpen_lt (continuous_abs.comp (continuous_saddleQ.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_saddleK) continuous_const)

variable {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {M M' : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  {I : ModelWithCorners ℝ (MorseModel 2) H} {I' : ModelWithCorners ℝ (MorseModel 2) H'}
  [IsManifold I ∞ M] [IsManifold I' ∞ M'] {f : M → ℝ} {f' : M' → ℝ} {a b a' b' : ℝ} {p : M}
  {p' : M'}

theorem lt_rmD_of_bounds (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D)
    {y : MorseModel 2} (hy : |saddleQ y| + |saddleK y| < 8 * eps D) :
    morseNorm 2 y < rmD D := by
  have hr := r₀_pos D
  have hn := normSq_le_two_mul y
  rw [morseNorm_lt_iff (by linarith)]
  unfold eps at hy
  nlinarith

theorem mem_ball_of_bounds (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D)
    {y : MorseModel 2} (hy : |saddleQ y| + |saddleK y| < 8 * eps D) :
    y ∈ Metric.ball (0 : MorseModel 2) (ch D).R' :=
  lt_rmD_subset_ball D (lt_rmD_of_bounds D hrm hy)

theorem chart_symm_chart (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D)
    {y : MorseModel 2} (hy : |saddleQ y| + |saddleK y| < 8 * eps D) :
    (ch D).χ.symm ((ch D).χ y) = y :=
  (ch D).χ.left_inv ((ch D).hball (mem_ball_of_bounds D hrm hy))

theorem f_chart_of_bounds (D : GradientLikeStrip I f a b {p}) (hk : (ch D).k = 1)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) {y : MorseModel 2}
    (hy : |saddleQ y| + |saddleK y| < 8 * eps D) : f ((ch D).χ y) = f p + saddleQ y :=
  f_chart D hk (lt_rmD_of_bounds D hrm hy)

theorem bounds_of_openBox {ε : ℝ} {y : MorseModel 2} (hy : y ∈ openBox (2 * ε)) :
    |saddleQ y| + |saddleK y| < 8 * ε := by
  linarith [hy.1, hy.2, abs_nonneg (saddleQ y), abs_nonneg (saddleK y)]

theorem bounds_of_topBox {ε : ℝ} (hε : 0 < ε) {y : MorseModel 2} (hy : y ∈ topBox ε) :
    |saddleQ y| + |saddleK y| < 8 * ε := by
  have h1 := abs_lt.mp hy.1
  have h2 : |saddleQ y| < 2 * ε := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  linarith [hy.2]

variable [T2Space M] [T2Space M'] [I.Boundaryless] [I'.Boundaryless]

def regI (D : GradientLikeStrip I f a b {p}) : Set M := (ch D).χ '' openBox (2 * eps D)

def regII (D : GradientLikeStrip I f a b {p}) : Set M :=
  {x | f p + eps D / 2 < f x ∧ D.flow (f x - (f p + eps D)) x ∈ (ch D).χ '' topBox (eps D)}

def mapI (D : GradientLikeStrip I f a b {p}) (D' : GradientLikeStrip I' f' a' b' {p'})
    (x : M) : M' :=
  (ch D').χ ((ch D).χ.symm x)

def mapII (D : GradientLikeStrip I f a b {p}) (D' : GradientLikeStrip I' f' a' b' {p'})
    (ψ : ℝ → ℝ) (x : M) : M' :=
  D'.flow (-(ψ (f x) - (f' p' + eps D'))) (mapI D D' (D.flow (f x - (f p + eps D)) x))

def mapIII (D : GradientLikeStrip I f a b {p}) (D' : GradientLikeStrip I' f' a' b' {p'})
    (ψ : ℝ → ℝ) (h : M → M') (x : M) : M' :=
  D'.flow (-(ψ (f x) - a')) (h (D.π a x))

open Classical in
def glue (D : GradientLikeStrip I f a b {p}) (D' : GradientLikeStrip I' f' a' b' {p'})
    (ψ : ℝ → ℝ) (h : M → M') (x : M) : M' :=
  if x ∈ regI D then mapI D D' x else if x ∈ regII D then mapII D D' ψ x else mapIII D D' ψ h x

omit [T2Space M] [T2Space M'] [I.Boundaryless] [I'.Boundaryless] in
theorem boxSet_subset_regI (D : GradientLikeStrip I f a b {p}) : boxSet D ⊆ regI D :=
  image_mono (saddleBox_subset_openBox (eps_pos D))

theorem f_flow_to_level (D : GradientLikeStrip I f a b {p}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) {x : M} {ℓ : ℝ} (hx : f x ∈ Icc a b) (hℓ : ℓ ∈ Icc a b)
    (hxp : f p + eps D / 2 ≤ f x) (hℓp : f p + eps D / 2 ≤ ℓ) :
    ∀ s ∈ uIcc 0 (f x - ℓ), f (D.flow s x) = f x - s :=
  GradientLikeStrip.f_flow_eq_sub_of_levels hf hx (by rw [sub_sub_cancel]; exact hℓ)
    fun y hy q hq hyq => by
      obtain rfl := Finset.mem_singleton.mp hq
      have h1 := GradientLikeStrip.abs_f_sub_lt_of_mem_smallBall (D := D) hq hyq
      have h1c : |f y - f q| < (ch D).r₀ ^ 2 / 2 := by
        simpa only [ch] using h1
      rw [sub_sub_cancel, mem_uIcc] at hy
      unfold eps at hxp hℓp
      rw [abs_lt] at h1c
      rcases hy with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith [h1c.2]

theorem mem_regions (D : GradientLikeStrip I f a b {p}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) (hrm : 8 * (ch D).r₀ ≤ rmD D) (ha : a < f p - 2 * eps D)
    (hb : f p + 2 * eps D < b) {x : M} (hx : f x ∈ Icc a b) :
    x ∈ regI D ∨ x ∈ regII D ∨ x ∈ lowDomain D := by
  have hε := eps_pos D
  by_cases hbox : x ∈ boxSet D
  · exact Or.inl (boxSet_subset_regI D hbox)
  right
  by_cases hle : f x ≤ f p + eps D
  · right
    intro s hs
    rw [uIcc_of_le (by linarith [hx.1])] at hs
    exact flow_notMem_boxSet_desc D hf hk hrm hbox hle hx (T := f x - a) (by linarith) s hs
  push Not at hle
  set s₀ := f x - (f p + eps D) with hs₀
  set z := D.flow s₀ x with hz
  have hfz : f z = f p + eps D := by
    have h := f_flow_to_level D hf hk hx (ℓ := f p + eps D) ⟨by linarith, by linarith⟩
      (by linarith) (by linarith) s₀ right_mem_uIcc
    rw [hz, h, hs₀]
    ring
  by_cases hzb : z ∈ boxSet D
  · left
    refine ⟨by linarith, ?_⟩
    obtain ⟨w, hw, hwz⟩ := hzb
    refine ⟨w, ⟨?_, ?_⟩, hwz⟩
    · have h1 := f_chart D hk (saddleBox_subset_lt D hrm hw)
      rw [hwz, hfz] at h1
      have hq : saddleQ w = eps D := by linarith
      rw [hq, sub_self, abs_zero]
      linarith
    · have := hw.2
      unfold eps at hε ⊢
      linarith
  · right
    intro s hs
    have hs0 : 0 ≤ f x - a := by linarith [hx.1]
    rw [uIcc_of_le hs0] at hs
    rcases lt_trichotomy s s₀ with hlt | heq | hgt
    · intro hmem
      have h1 := (f_mem_of_mem_boxSet D hk hrm hmem).2
      have h2 := GradientLikeStrip.sub_le_f_flow (D := D) hf x hs.1
      unfold eps at hs₀ hle
      linarith
    · rw [heq]
      exact hzb
    · have hdesc := flow_notMem_boxSet_desc D hf hk hrm hzb hfz.le
        ⟨by rw [hfz]; linarith, by rw [hfz]; linarith⟩ (T := f p + eps D - a)
        (by rw [hfz]; linarith) (s - s₀) ⟨by linarith, by linarith [hs.2]⟩
      rwa [hz, ← GradientLikeStrip.flow_add, add_sub_cancel] at hdesc

omit [T2Space M] [T2Space M'] [I.Boundaryless] [I'.Boundaryless] in
theorem eps_eq (D : GradientLikeStrip I f a b {p}) (D' : GradientLikeStrip I' f' a' b' {p'})
    (hr : (ch D').r₀ = (ch D).r₀) : eps D' = eps D := by
  unfold eps
  rw [hr]

theorem arc_of_bottom (D : GradientLikeStrip I f a b {p}) {z : MorseModel 2} {σ : ℝ}
    (hzσ : z = footPt (eps D) σ (z 1)) :
    D.flow (f p - eps D - a) ((ch D).χ z) = arc D σ (z 1) := by
  unfold arc
  rw [← hzσ]

omit [T2Space M] [I.Boundaryless] in
theorem arc_of_bottom' (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (hr : (ch D').r₀ = (ch D).r₀) {z : MorseModel 2}
    {σ : ℝ} (hzσ : z = footPt (eps D) σ (z 1)) :
    D'.flow (f' p' - eps D - a') ((ch D').χ z) = arc D' σ (z 1) := by
  unfold arc
  rw [eps_eq D D' hr, ← hzσ]

theorem mapIII_eq_mapI (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'})
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D')
    (ha : a < f p - 2 * eps D) {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Icc (f p - 2 * eps D) (f p + 2 * eps D), ψ t = t - f p + f' p') {h : M → M'}
    (hH : ∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h (arc D σ t) = arc D' σ t) {x : M}
    (hI : x ∈ regI D) (hIII : x ∈ lowDomain D) : mapIII D D' ψ h x = mapI D D' x := by
  have hε := eps_pos D
  have hεr : (ch D).r₀ ^ 2 = eps D := rfl
  have hε' := eps_eq D D' hr
  obtain ⟨y, hy, rfl⟩ := hI
  have hyb := bounds_of_openBox hy
  have hfy := f_chart_of_bounds D hk hrm hyb
  have hQ := abs_lt.mp hy.1
  have hK := hy.2
  unfold mapI
  rw [chart_symm_chart D hrm hyb]
  by_cases hA : |saddleK y| ≤ eps D ∧ -eps D ≤ saddleQ y
  · exfalso
    by_cases hQe : saddleQ y ≤ eps D
    · apply hIII 0 left_mem_uIcc
      rw [GradientLikeStrip.flow_zero]
      exact ⟨y, ⟨abs_le.mpr ⟨hA.2, hQe⟩, hA.1⟩, rfl⟩
    · push Not at hQe
      obtain ⟨z, hz, -, hzq, hzk, -⟩ := flow_chart_pair D D' hk hk' hr hrm hrm'
        (y := y) (T := saddleQ y - eps D) 1 fun w hwk hwq => by
          rw [sub_sub_cancel, uIcc_of_ge hQe.le] at hwq
          refine ⟨good_of_bounds (r₀_pos D) (Or.inl ?_) ?_, saddle_coord_one_ne_zero (Or.inr ?_)⟩
          · rw [abs_of_pos (by linarith [hwq.1]), show (ch D).r₀ ^ 2 = eps D from rfl]
            linarith [hwq.1]
          · rw [hwk, abs_of_pos (by linarith [hwq.1]), show (ch D).r₀ ^ 2 = eps D from rfl]
            linarith [hwq.2]
          · linarith [hwq.1]
      apply hIII (saddleQ y - eps D)
      · rw [hfy, uIcc_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [hz]
        refine ⟨z, ⟨abs_le.mpr ⟨by rw [hzq]; linarith, by rw [hzq]; linarith⟩, ?_⟩, rfl⟩
        rw [hzk]
        exact hA.1
  · have hcase : eps D < |saddleK y| ∨ saddleQ y < -eps D := by
      by_contra hc
      push Not at hc
      exact hA ⟨hc.1, hc.2⟩
    obtain ⟨z, hz, hz', hzq, hzk, -⟩ := flow_chart_pair D D' hk hk' hr hrm hrm'
      (y := y) (T := saddleQ y + eps D) 0 fun w hwk hwq => by
        rw [show saddleQ y - (saddleQ y + eps D) = -eps D by ring] at hwq
        have hwq' : |saddleQ w| < 2 * eps D := by
          rw [mem_uIcc] at hwq
          rw [abs_lt]
          rcases hwq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        refine ⟨good_of_bounds (r₀_pos D) ?_ ?_, saddle_coord_zero_ne_zero ?_⟩
        · rcases hcase with hc | hc
          · right
            rw [hwk]
            unfold eps at hc
            linarith
          · left
            rw [mem_uIcc] at hwq
            have : saddleQ w ≤ -eps D := by
              rcases hwq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
            rw [abs_of_neg (by linarith)]
            unfold eps at this
            linarith
        · rw [hwk]
          unfold eps at hwq' hK
          linarith
        · rcases hcase with hc | hc
          · left
            rw [hwk]
            intro h0
            rw [h0, abs_zero] at hc
            linarith
          · right
            rw [mem_uIcc] at hwq
            rcases hwq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hzq' : saddleQ z = -eps D := by rw [hzq]; ring
    obtain ⟨σ, hσ, hzσ⟩ := eq_footPt_of_saddleQ_eq_neg hzq'
    have ht : z 1 ^ 2 ≤ 2 * eps D := sq_le_of_abs_saddleK_footPt hε hσ (by
      rw [← hzσ, hzk]
      unfold eps at hK ⊢
      linarith)
    have hπ : D.π a ((ch D).χ y) = arc D σ (z 1) := by
      change D.flow (f ((ch D).χ y) - a) ((ch D).χ y) = _
      rw [hfy, show f p + saddleQ y - a = (saddleQ y + eps D) + (f p - eps D - a) by ring,
        GradientLikeStrip.flow_add, hz, arc_of_bottom D hzσ]
    have hψy : ψ (f ((ch D).χ y)) = f' p' + saddleQ y := by
      rw [hfy, hψ _ ⟨by linarith [hQ.1], by linarith [hQ.2]⟩]
      ring
    unfold mapIII
    rw [hπ, hH σ (z 1) hσ ht, ← arc_of_bottom' D D' hr hzσ, hψy, GradientLikeStrip.flow_flow,
      show f' p' - eps D - a' + -(f' p' + saddleQ y - a') = -(saddleQ y + eps D) by ring, ← hz',
      GradientLikeStrip.flow_neg_flow]

theorem regII_data (D : GradientLikeStrip I f a b {p}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) (hrm : 8 * (ch D).r₀ ≤ rmD D) (hb : f p + 2 * eps D < b)
    (ha : a < f p - 2 * eps D) {x : M} (hx : f x ∈ Icc a b) (hII : x ∈ regII D) :
    ∃ w ∈ topBox (eps D), saddleQ w = eps D ∧
      D.flow (f x - (f p + eps D)) x = (ch D).χ w := by
  have hε := eps_pos D
  obtain ⟨hfx, w, hw, hwx⟩ := hII
  have h1 := f_flow_to_level D hf hk hx (ℓ := f p + eps D) ⟨by linarith, by linarith⟩
    hfx.le (by linarith) (f x - (f p + eps D)) right_mem_uIcc
  have h2 := f_chart_of_bounds D hk hrm (bounds_of_topBox hε hw)
  rw [hwx, h1] at h2
  exact ⟨w, hw, by linarith, hwx.symm⟩

theorem mapII_eq_mapI (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'})
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D') {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Icc (f p - 2 * eps D) (f p + 2 * eps D), ψ t = t - f p + f' p') {x : M}
    (hI : x ∈ regI D) (hII : x ∈ regII D) : mapII D D' ψ x = mapI D D' x := by
  have hε := eps_pos D
  have hεr : (ch D).r₀ ^ 2 = eps D := rfl
  have hε' := eps_eq D D' hr
  obtain ⟨y, hy, rfl⟩ := hI
  have hyb := bounds_of_openBox hy
  have hfy := f_chart_of_bounds D hk hrm hyb
  have hQ := abs_lt.mp hy.1
  have hK := hy.2
  have hQy : eps D / 2 < saddleQ y := by have := hII.1; rw [hfy] at this; linarith
  obtain ⟨z, hz, hz', hzq, hzk, -⟩ := flow_chart_pair D D' hk hk' hr hrm hrm'
    (y := y) (T := saddleQ y - eps D) 1 fun w hwk hwq => by
      rw [sub_sub_cancel] at hwq
      have hw1 : eps D / 2 < saddleQ w := by
        rw [mem_uIcc] at hwq
        rcases hwq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hw2 : saddleQ w < 2 * eps D := by
        rw [mem_uIcc] at hwq
        rcases hwq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      refine ⟨good_of_bounds (r₀_pos D) (Or.inl ?_) ?_, saddle_coord_one_ne_zero (Or.inr (by linarith))⟩
      · rw [abs_of_pos (by linarith), hεr]
        linarith
      · rw [hwk, abs_of_pos (by linarith), hεr]
        linarith
  have hzb : |saddleQ z| + |saddleK z| < 8 * eps D := by
    rw [hzq, hzk, show saddleQ y - (saddleQ y - eps D) = eps D by ring, abs_of_pos hε]
    linarith
  unfold mapII mapI
  rw [hfy, chart_symm_chart D hrm hyb, show f p + saddleQ y - (f p + eps D) =
    saddleQ y - eps D by ring, hz, chart_symm_chart D hrm hzb, ← hz',
    hψ _ ⟨by linarith, by linarith⟩, hε', show f p + saddleQ y - f p + f' p' - (f' p' + eps D) =
    saddleQ y - eps D by ring, GradientLikeStrip.flow_neg_flow]

theorem mapII_eq_mapIII (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D')
    (ha : a < f p - 2 * eps D) (hb : f p + 2 * eps D < b) {ψ : ℝ → ℝ} {h : M → M'}
    (hH : ∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h (arc D σ t) = arc D' σ t) {x : M}
    (hx : f x ∈ Icc a b) (hII : x ∈ regII D) (hIII : x ∈ lowDomain D) :
    mapII D D' ψ x = mapIII D D' ψ h x := by
  have hε := eps_pos D
  have hεr : (ch D).r₀ ^ 2 = eps D := rfl
  have hε' := eps_eq D D' hr
  obtain ⟨w, hw, hwq, hwx⟩ := regII_data D hf hk hrm hb ha hx hII
  have hwb := bounds_of_topBox hε hw
  have hfx := hII.1
  set s₀ := f x - (f p + eps D) with hs₀
  have hKw : eps D < |saddleK w| := by
    by_contra hcon
    push Not at hcon
    by_cases hs : 0 ≤ s₀
    · apply hIII s₀
      · rw [uIcc_of_le (by linarith [hx.1])]
        exact ⟨hs, by linarith⟩
      · rw [hwx]
        refine ⟨w, ⟨abs_le.mpr ⟨by rw [hwq, hεr]; linarith, by rw [hwq, hεr]⟩, ?_⟩, rfl⟩
        rw [hεr]
        exact hcon
    · push Not at hs
      obtain ⟨z₀, hz₀, hz₀q, hz₀k, -⟩ := flow_chart_eq D hk (y := w) (T := -s₀) 1
        fun v hvk hvq => by
          rw [hwq, sub_neg_eq_add] at hvq
          have hv1 : eps D / 2 < saddleQ v ∧ saddleQ v ≤ eps D := by
            rw [mem_uIcc] at hvq
            rcases hvq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
          refine ⟨annulus_of_good D hrm (good_of_bounds (r₀_pos D) (Or.inl ?_) ?_),
            saddle_coord_one_ne_zero (Or.inr (by linarith))⟩
          · rw [abs_of_pos (by linarith), hεr]
            linarith
          · rw [hvk, abs_of_pos (by linarith), hεr]
            linarith [hw.2]
      have hxz : x = (ch D).χ z₀ := by
        rw [← hz₀, ← hwx, GradientLikeStrip.flow_flow, add_neg_cancel,
          GradientLikeStrip.flow_zero]
      apply hIII 0 left_mem_uIcc
      rw [GradientLikeStrip.flow_zero, hxz]
      refine ⟨z₀, ⟨abs_le.mpr ⟨by rw [hz₀q, hwq, hεr]; linarith, by rw [hz₀q, hwq, hεr]; linarith⟩,
        ?_⟩, rfl⟩
      rw [hz₀k, hεr]
      exact hcon
  have hKw2 := hw.2
  obtain ⟨z, hz, hz', hzq, hzk, -⟩ := flow_chart_pair D D' hk hk' hr hrm hrm'
    (y := w) (T := 2 * eps D) 0 fun v hvk hvq => by
      rw [hwq, show eps D - 2 * eps D = -eps D by ring] at hvq
      have hv1 : |saddleQ v| ≤ eps D := by
        rw [mem_uIcc] at hvq
        rw [abs_le]
        rcases hvq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      refine ⟨good_of_bounds (r₀_pos D) (Or.inr ?_) ?_, saddle_coord_zero_ne_zero (Or.inl ?_)⟩
      · rw [hvk, hεr]
        linarith
      · rw [hvk, hεr]
        linarith
      · rw [hvk]
        intro h0
        rw [h0, abs_zero] at hKw
        linarith
  have hzq' : saddleQ z = -eps D := by rw [hzq, hwq]; ring
  obtain ⟨σ, hσ, hzσ⟩ := eq_footPt_of_saddleQ_eq_neg hzq'
  have ht : z 1 ^ 2 ≤ 2 * eps D := sq_le_of_abs_saddleK_footPt hε hσ (by
    rw [← hzσ, hzk]
    linarith)
  have hπ : D.π a x = arc D σ (z 1) := by
    change D.flow (f x - a) x = _
    rw [show f x - a = s₀ + (2 * eps D + (f p - eps D - a)) by rw [hs₀]; ring,
      GradientLikeStrip.flow_add, hwx, GradientLikeStrip.flow_add, hz, arc_of_bottom D hzσ]
  have hwb' : |saddleQ w| + |saddleK w| < 8 * eps D := hwb
  unfold mapIII mapII mapI
  rw [hπ, hH σ (z 1) hσ ht, ← arc_of_bottom' D D' hr hzσ, ← hz', hwx, chart_symm_chart D hrm hwb',
    GradientLikeStrip.flow_flow, GradientLikeStrip.flow_flow, hε']
  congr 1
  ring

omit [T2Space M] [T2Space M'] [I.Boundaryless] [I'.Boundaryless] in
theorem isOpen_regI (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D) :
    IsOpen (regI D) :=
  ((ch D).χ.isOpen_image_iff_of_subset_source fun _ hy =>
    (ch D).hball (mem_ball_of_bounds D hrm (bounds_of_openBox hy))).2 (isOpen_openBox _)

omit [T2Space M] [T2Space M'] [I.Boundaryless] [I'.Boundaryless] in
theorem isOpen_chart_topBox (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D) :
    IsOpen ((ch D).χ '' topBox (eps D)) :=
  ((ch D).χ.isOpen_image_iff_of_subset_source fun _ hy =>
    (ch D).hball (mem_ball_of_bounds D hrm (bounds_of_topBox (eps_pos D) hy))).2
    (isOpen_topBox _)

theorem isOpen_regII (D : GradientLikeStrip I f a b {p}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) : IsOpen (regII D) :=
  (isOpen_lt continuous_const hf.continuous).inter
    ((isOpen_chart_topBox D hrm).preimage (D.continuous_π hf (f p + eps D)))

omit [T2Space M] [T2Space M'] [I.Boundaryless] [I'.Boundaryless] in
theorem contMDiffAt_mapI (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D') {y : MorseModel 2}
    (hy : |saddleQ y| + |saddleK y| < 8 * eps D) :
    ContMDiffAt I I' ∞ (mapI D D') ((ch D).χ y) := by
  have hball := mem_ball_of_bounds D hrm hy
  have hball' := mem_ball_of_bounds D' hrm' (by rw [eps_eq D D' hr]; exact hy)
  have h1 := (ch D).contMDiffAt_symm (mem_image_of_mem _ hball)
  have h2 := (ch D').contMDiffAt_chart hball'
  rw [← chart_symm_chart D hrm hy] at h2
  exact h2.comp ((ch D).χ y) h1

theorem glue_eq_mapI (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (ψ : ℝ → ℝ) (h : M → M') {x : M}
    (hx : x ∈ regI D) : glue D D' ψ h x = mapI D D' x := by
  unfold glue
  rw [ite_eq_left hx]

theorem glue_eq_mapII (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'})
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D') {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Icc (f p - 2 * eps D) (f p + 2 * eps D), ψ t = t - f p + f' p') (h : M → M')
    {x : M} (hx : x ∈ regII D) : glue D D' ψ h x = mapII D D' ψ x := by
  unfold glue
  by_cases hI : x ∈ regI D
  · rw [ite_eq_left hI, mapII_eq_mapI D D' hk hk' hr hrm hrm' hψ hI hx]
  · rw [ite_eq_right hI, ite_eq_left hx]

theorem glue_eq_mapIII (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D')
    (ha : a < f p - 2 * eps D) (hb : f p + 2 * eps D < b) {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Icc (f p - 2 * eps D) (f p + 2 * eps D), ψ t = t - f p + f' p') {h : M → M'}
    (hH : ∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h (arc D σ t) = arc D' σ t) {x : M}
    (hx : f x ∈ Icc a b) (hIII : x ∈ lowDomain D) : glue D D' ψ h x = mapIII D D' ψ h x := by
  unfold glue
  by_cases hI : x ∈ regI D
  · rw [ite_eq_left hI, mapIII_eq_mapI D D' hk hk' hr hrm hrm' ha hψ hH hI hIII]
  · rw [ite_eq_right hI]
    by_cases hII : x ∈ regII D
    · rw [ite_eq_left hII, mapII_eq_mapIII D D' hf hk hk' hr hrm hrm' ha hb hH hx hII hIII]
    · rw [ite_eq_right hII]

theorem contMDiffWithinAt_glue (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D')
    (ha : a < f p - 2 * eps D) (hb : f p + 2 * eps D < b) {ψ : ℝ → ℝ} (hψs : ContDiff ℝ ∞ ψ)
    (hψ : ∀ t ∈ Icc (f p - 2 * eps D) (f p + 2 * eps D), ψ t = t - f p + f' p') {h : M → M'}
    (hH : ∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h (arc D σ t) = arc D' σ t)
    (hsm : ∀ x ∈ lowDomain D, f x ∈ Icc a b →
      ContMDiffWithinAt I I' ∞ (fun y => h (D.π a y)) (f ⁻¹' Icc a b) x)
    {x : M} (hx : f x ∈ Icc a b) :
    ContMDiffWithinAt I I' ∞ (glue D D' ψ h) (f ⁻¹' Icc a b) x := by
  have hε := eps_pos D
  have hreal : ∀ c : ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => -(ψ (f y) - c)) := fun c =>
    ((hψs.contMDiff.comp hf).sub contMDiff_const).neg
  rcases mem_regions D hf hk hrm (by linarith) (by linarith) hx with hI | hII | hIII
  · obtain ⟨y, hy, rfl⟩ := hI
    have heq : glue D D' ψ h =ᶠ[𝓝 ((ch D).χ y)] mapI D D' :=
      eventually_of_mem ((isOpen_regI D hrm).mem_nhds ⟨y, hy, rfl⟩) fun z hz =>
        glue_eq_mapI D D' ψ h hz
    exact ((contMDiffAt_mapI D D' hr hrm hrm' (bounds_of_openBox hy)).congr_of_eventuallyEq
      heq).contMDiffWithinAt
  · have heq : glue D D' ψ h =ᶠ[𝓝 x] mapII D D' ψ :=
      eventually_of_mem ((isOpen_regII D hf hrm).mem_nhds hII) fun z hz =>
        glue_eq_mapII D D' hk hk' hr hrm hrm' hψ h hz
    obtain ⟨w, hw, -, hwx⟩ := regII_data D hf hk hrm hb ha hx hII
    have hπ : ContMDiffAt I I' ∞ (fun y => mapI D D' (D.π (f p + eps D) y)) x := by
      have h1 := contMDiffAt_mapI D D' hr hrm hrm' (bounds_of_topBox hε hw)
      have hπx : D.π (f p + eps D) x = (ch D).χ w := hwx
      rw [← hπx] at h1
      exact h1.comp x (D.contMDiff_π hf _).contMDiffAt
    have hII' : ContMDiffAt I I' ∞ (mapII D D' ψ) x :=
      D'.contMDiff_flow_joint.contMDiffAt.comp x ((hreal _).contMDiffAt.prodMk hπ)
    exact (hII'.congr_of_eventuallyEq heq).contMDiffWithinAt
  · have heq : glue D D' ψ h =ᶠ[𝓝[f ⁻¹' Icc a b] x] mapIII D D' ψ h := by
      have hmem : f ⁻¹' Icc a b ∩ lowDomain D ∈ 𝓝[f ⁻¹' Icc a b] x :=
        inter_mem_nhdsWithin _ ((isOpen_lowDomain D hf.continuous hrm).mem_nhds hIII)
      exact eventually_of_mem hmem fun z hz =>
        glue_eq_mapIII D D' hf hk hk' hr hrm hrm' ha hb hψ hH hz.1 hz.2
    have hIII' : ContMDiffWithinAt I I' ∞ (mapIII D D' ψ h) (f ⁻¹' Icc a b) x :=
      D'.contMDiff_flow_joint.contMDiffAt.comp_contMDiffWithinAt x
        ((hreal a').contMDiffAt.contMDiffWithinAt.prodMk (hsm x hIII hx))
    exact hIII'.congr_of_eventuallyEq heq (glue_eq_mapIII D D' hf hk hk' hr hrm hrm' ha hb hψ hH
      hx hIII)

end Glue

section Inverse

variable {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {M M' : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  {I : ModelWithCorners ℝ (MorseModel 2) H} {I' : ModelWithCorners ℝ (MorseModel 2) H'}
  [IsManifold I ∞ M] [IsManifold I' ∞ M'] {f : M → ℝ} {f' : M' → ℝ} {a b a' b' : ℝ} {p : M}
  {p' : M'} [T2Space M] [T2Space M'] [I.Boundaryless] [I'.Boundaryless]

theorem f_π_of_lowDomain (D : GradientLikeStrip I f a b {p}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (hx : f x ∈ Icc a b) (hIII : x ∈ lowDomain D) : f (D.π a x) = a := by
  have h := GradientLikeStrip.f_flow_eq_sub_of_avoid_uIcc (D := D) hf (x := x) (T := f x - a) hx
    ⟨by linarith, by linarith [hx.1, hx.2]⟩
    (fun v hv q hq hvq => by
      obtain rfl := Finset.mem_singleton.mp hq
      exact hIII v hv (smallBall_subset_boxSet D hq hvq))
    (f x - a) right_mem_uIcc
  change f (D.flow (f x - a) x) = a
  rw [h]
  ring

theorem glue_spec (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f')
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D')
    (ha : a < f p - 2 * eps D) (hb : f p + 2 * eps D < b)
    (ha' : a' < f' p' - 2 * eps D) (hb' : f' p' + 2 * eps D < b')
    {ψ ψ' : ℝ → ℝ} (hψm : StrictMono ψ) (hψa : ψ a = a') (hψb : ψ b = b')
    (hψ : ∀ t ∈ Icc (f p - 2 * eps D) (f p + 2 * eps D), ψ t = t - f p + f' p')
    (hψ'ψ : ∀ t, ψ' (ψ t) = t)
    (hψ' : ∀ t ∈ Icc (f' p' - 2 * eps D) (f' p' + 2 * eps D), ψ' t = t - f' p' + f p)
    {h : M → M'} {h' : M' → M} (hL : ∀ z, f z = a → f' (h z) = a')
    (hh : ∀ z, f z = a → h' (h z) = z)
    (hH : ∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h (arc D σ t) = arc D' σ t)
    (hH' : ∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h' (arc D' σ t) = arc D σ t)
    {x : M} (hx : f x ∈ Icc a b) :
    f' (glue D D' ψ h x) = ψ (f x) ∧ glue D' D ψ' h' (glue D D' ψ h x) = x := by
  have hε := eps_pos D
  have hεr : (ch D).r₀ ^ 2 = eps D := rfl
  have hε' := eps_eq D D' hr
  have hr' : (ch D).r₀ = (ch D').r₀ := hr.symm
  have hψ'' : ∀ t ∈ Icc (f' p' - 2 * eps D') (f' p' + 2 * eps D'), ψ' t = t - f' p' + f p := by
    rw [hε']
    exact hψ'
  have hH'' : ∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D' → h' (arc D' σ t) = arc D σ t := by
    rw [hε']
    exact hH'
  have hψI : ψ (f x) ∈ Icc a' b' :=
    ⟨hψa ▸ hψm.monotone hx.1, hψb ▸ hψm.monotone hx.2⟩
  rcases mem_regions D hf hk hrm (by linarith) (by linarith) hx with hI | hII | hIII
  · obtain ⟨y, hy, rfl⟩ := hI
    have hyb := bounds_of_openBox hy
    have hyb' : |saddleQ y| + |saddleK y| < 8 * eps D' := by rw [hε']; exact hyb
    have hQ := abs_lt.mp hy.1
    have hF : glue D D' ψ h ((ch D).χ y) = (ch D').χ y := by
      rw [glue_eq_mapI D D' ψ h ⟨y, hy, rfl⟩]
      unfold mapI
      rw [chart_symm_chart D hrm hyb]
    rw [hF]
    refine ⟨?_, ?_⟩
    · rw [f_chart_of_bounds D' hk' hrm' hyb', f_chart_of_bounds D hk hrm hyb,
        hψ _ ⟨by linarith, by linarith⟩]
      ring
    · have hy' : y ∈ openBox (2 * eps D') := by rw [hε']; exact hy
      rw [glue_eq_mapI D' D ψ' h' ⟨y, hy', rfl⟩]
      unfold mapI
      rw [chart_symm_chart D' hrm' hyb']
  · obtain ⟨w, hw, hwq, hwx⟩ := regII_data D hf hk hrm hb ha hx hII
    have hwb := bounds_of_topBox hε hw
    have hwb' : |saddleQ w| + |saddleK w| < 8 * eps D' := by rw [hε']; exact hwb
    have hfx := hII.1
    have hψx : f' p' + eps D / 2 < ψ (f x) := by
      have h1 := hψm hfx
      rwa [hψ _ ⟨by linarith, by linarith⟩, show f p + eps D / 2 - f p + f' p' =
        f' p' + eps D / 2 by ring] at h1
    set q := (ch D').χ w with hq
    have hfq : f' q = f' p' + eps D := by
      rw [hq, f_chart_of_bounds D' hk' hrm' hwb', hwq]
    have hF : glue D D' ψ h x = D'.flow (-(ψ (f x) - (f' p' + eps D))) q := by
      rw [glue_eq_mapII D D' hk hk' hr hrm hrm' hψ h hII]
      unfold mapII mapI
      rw [hwx, chart_symm_chart D hrm hwb, hε']
    have hlev : f' (glue D D' ψ h x) = ψ (f x) := by
      have h1 := f_flow_to_level D' hf' hk' (x := q) (ℓ := ψ (f x))
        ⟨by rw [hfq]; linarith, by rw [hfq]; linarith⟩ hψI
        (by rw [hfq, hε']; linarith) (by rw [hε']; linarith)
        (f' q - ψ (f x)) right_mem_uIcc
      rw [hF, show -(ψ (f x) - (f' p' + eps D)) = f' q - ψ (f x) by rw [hfq]; ring, h1]
      ring
    refine ⟨hlev, ?_⟩
    have hback : D'.flow (f' (glue D D' ψ h x) - (f' p' + eps D')) (glue D D' ψ h x) = q := by
      rw [hlev, hF, GradientLikeStrip.flow_flow, hε', neg_add_cancel,
        GradientLikeStrip.flow_zero]
    have hII' : glue D D' ψ h x ∈ regII D' :=
      ⟨by rw [hlev, hε']; exact hψx, by rw [hback, hε']; exact ⟨w, hw, rfl⟩⟩
    have hψ'' : ∀ t ∈ Icc (f' p' - 2 * eps D') (f' p' + 2 * eps D'), ψ' t = t - f' p' + f p :=
      hψ''
    rw [glue_eq_mapII D' D hk' hk hr' hrm' hrm hψ'' h' hII']
    unfold mapII mapI
    rw [hback, hq, chart_symm_chart D' hrm' hwb', hlev, hψ'ψ, ← hwx, ← eps_eq D D' hr,
      GradientLikeStrip.flow_neg_flow]
  · set z := D.π a x with hz
    have hfz : f z = a := f_π_of_lowDomain D hf hx hIII
    have hxz : x = D.flow (-(f x - a)) z := by
      rw [hz]
      exact (GradientLikeStrip.flow_neg_flow D x (f x - a)).symm
    set s' := ψ (f x) - a' with hs'
    have hs'0 : 0 ≤ s' := by linarith [hψI.1]
    have hfhz : f' (h z) = a' := hL z hfz
    have havoid : ∀ u ∈ Icc 0 s', D'.flow (-u) (h z) ∉ boxSet D' := by
      intro u hu hmem
      obtain ⟨σ, t, hσ, ht, hzt, hs⟩ := eq_arc_of_flow_mem_boxSet D' hf' hk' hrm'
        (by rw [hε']; linarith) hfhz (s := s') (by linarith [hψI.2]) hu hmem
      have ht2 : t ^ 2 ≤ 2 * eps D' := sq_le_of_abs_saddleK_footPt (eps_pos D') hσ
        (ht.trans (by linarith [eps_pos D']))
      have hzarc : z = arc D σ t := by
        rw [← hh z hfz, hzt, hH'' σ t hσ ht2]
      have hfx' : f p - eps D ≤ f x := by
        by_contra hcon
        push Not at hcon
        have h1 := hψm hcon
        rw [hψ (f p - eps D) ⟨by linarith, by linarith⟩] at h1
        rw [hε'] at hs
        linarith
      apply hIII (f x - (f p - eps D))
      · rw [uIcc_of_le (by linarith [hx.1])]
        exact ⟨by linarith, by linarith⟩
      · have hfl : D.flow (-(f p - eps D - a)) z = D.flow (f x - (f p - eps D)) x := by
          change D.flow _ (D.flow (f x - a) x) = _
          rw [GradientLikeStrip.flow_flow]
          congr 1
          ring
        rw [← hfl, hzarc]
        unfold arc
        rw [GradientLikeStrip.flow_neg_flow]
        have ht2' : t ^ 2 ≤ 2 * eps D := by rw [← hε']; exact ht2
        refine ⟨footPt (eps D) σ t, ⟨?_, ?_⟩, rfl⟩
        · rw [saddleQ_footPt hε.le hσ, abs_neg, abs_of_pos hε, hεr]
        · rw [hεr, ← hε']
          exact ht
    have hunit : ∀ u ∈ Icc 0 s', f' (D'.flow (-u) (h z)) = a' + u := by
      intro u hu
      have h1 := GradientLikeStrip.f_flow_eq_sub_of_avoid_uIcc (D := D') hf' (x := h z)
        (T := -s') ⟨hfhz.ge, by rw [hfhz]; linarith [hψI.2, hs'0]⟩
        ⟨by linarith, by linarith [hψI.2]⟩
        (fun v hv q hq hvq => by
          obtain rfl := Finset.mem_singleton.mp hq
          rw [uIcc_of_ge (by linarith)] at hv
          refine havoid (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ ?_
          rw [neg_neg]
          exact smallBall_subset_boxSet D' hq hvq)
        (-u) (by rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      rw [h1, hfhz]
      ring
    have hF : glue D D' ψ h x = D'.flow (-s') (h z) := by
      rw [glue_eq_mapIII D D' hf hk hk' hr hrm hrm' ha hb hψ hH hx hIII]
      rfl
    have hlev : f' (glue D D' ψ h x) = ψ (f x) := by
      rw [hF, hunit s' ⟨hs'0, le_rfl⟩, hs']
      ring
    refine ⟨hlev, ?_⟩
    have hlow' : glue D D' ψ h x ∈ lowDomain D' := by
      intro u hu
      rw [hlev, ← hs', uIcc_of_le hs'0] at hu
      rw [hF, GradientLikeStrip.flow_flow, show -s' + u = -(s' - u) by ring]
      exact havoid (s' - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hx' : f' (glue D D' ψ h x) ∈ Icc a' b' := hlev ▸ hψI
    have ha'' : a' < f' p' - 2 * eps D' := by rw [hε']; exact ha'
    have hb'' : f' p' + 2 * eps D' < b' := by rw [hε']; exact hb'
    rw [glue_eq_mapIII D' D hf' hk' hk hr' hrm' hrm ha'' hb'' hψ'' hH'' hx' hlow']
    unfold mapIII
    have hπ' : D'.π a' (glue D D' ψ h x) = h z := by
      change D'.flow (f' (glue D D' ψ h x) - a') (glue D D' ψ h x) = h z
      rw [hlev, ← hs', hF, GradientLikeStrip.flow_flow, neg_add_cancel,
        GradientLikeStrip.flow_zero]
    rw [hπ', hh z hfz, hlev, hψ'ψ, ← hxz]

end Inverse

variable {H : Type} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ (MorseModel 2) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {p : M}

theorem mfderiv_arc_ne_zero (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D)
    {σ t : ℝ} (hσ : σ ^ 2 = 1) (ht : t ^ 2 ≤ 3 * eps D) :
    mfderiv 𝓘(ℝ, ℝ) I (arc D σ) t 1 ≠ 0 := by
  have hε := eps_pos D
  have hball := footPt_mem_ball D hrm hσ ht
  set y := footPt (eps D) σ t with hy
  have hfoot : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, MorseModel 2) (footPt (eps D) σ) t :=
    ((contDiff_footPt hε σ).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hχ : MDifferentiableAt 𝓘(ℝ, MorseModel 2) I (ch D).χ y :=
    (ch D).mdifferentiableAt_chart hball
  have hχs : MDifferentiableAt I 𝓘(ℝ, MorseModel 2) (ch D).χ.symm ((ch D).χ y) :=
    (ch D).mdifferentiableAt_symm (mem_image_of_mem _ hball)
  have hfl : MDifferentiableAt I I (D.flow (f p - eps D - a)) ((ch D).χ y) :=
    (D.contMDiff_flow _).contMDiffAt.mdifferentiableAt (by simp)
  have hfl' : MDifferentiableAt I I (D.flow (-(f p - eps D - a)))
      (D.flow (f p - eps D - a) ((ch D).χ y)) :=
    (D.contMDiff_flow _).contMDiffAt.mdifferentiableAt (by simp)
  have hinjχ : Injective (mfderiv 𝓘(ℝ, MorseModel 2) I (ch D).χ y) :=
    DifferentialGeometry.Manifold.injective_mfderiv_of_eventually_leftInverse hχ hχs
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hball) fun z hz =>
        (ch D).χ.left_inv ((ch D).hball hz))
  have hinjfl : Injective (mfderiv I I (D.flow (f p - eps D - a)) ((ch D).χ y)) :=
    DifferentialGeometry.Manifold.injective_mfderiv_of_eventually_leftInverse hfl hfl'
      (Eventually.of_forall fun z => GradientLikeStrip.flow_neg_flow D z _)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (arc D σ) t =
      (mfderiv I I (D.flow (f p - eps D - a)) ((ch D).χ y)).comp
        ((mfderiv 𝓘(ℝ, MorseModel 2) I (ch D).χ y).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, MorseModel 2) (footPt (eps D) σ) t)) := by
    have h1 := mfderiv_comp t hχ hfoot
    have h2 := mfderiv_comp t hfl (hχ.comp t hfoot)
    exact h2.trans (congrArg (ContinuousLinearMap.comp _) h1)
  have hfd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, MorseModel 2) (footPt (eps D) σ) t 1 ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (footPt (eps D) σ) t 1 ≠ 0
    rw [fderiv_apply_one_eq_deriv]
    exact deriv_footPt_ne_zero hε σ t
  rw [hcomp]
  intro h0
  apply hfd
  apply hinjχ
  rw [map_zero]
  apply hinjfl
  rw [map_zero]
  exact h0

theorem arc_injOn (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D) {σ : ℝ}
    (hσ : σ ^ 2 = 1) {t t' : ℝ} (ht : t ^ 2 ≤ 3 * eps D) (ht' : t' ^ 2 ≤ 3 * eps D)
    (h : arc D σ t = arc D σ t') : t = t' := by
  unfold arc at h
  have h1 := GradientLikeStrip.flow_injective D _ h
  have h2 := (ch D).χ.injOn ((ch D).hball (footPt_mem_ball D hrm hσ ht))
    ((ch D).hball (footPt_mem_ball D hrm hσ ht')) h1
  have h3 := congrFun h2 1
  simpa [footPt_one] using h3

theorem continuousOn_arc (D : GradientLikeStrip I f a b {p}) (hrm : 8 * (ch D).r₀ ≤ rmD D)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ContinuousOn (arc D σ) (Icc (-Real.sqrt (3 * eps D)) (Real.sqrt (3 * eps D))) := by
  intro t ht
  have ht2 : t ^ 2 ≤ 3 * eps D := by
    have h := abs_le.mpr ⟨ht.1, ht.2⟩
    have := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    rwa [Real.sq_sqrt (by linarith [eps_pos D])] at this
  exact (contMDiffAt_arc D hrm hσ ht2).continuousAt.continuousWithinAt

theorem exists_circle (D : GradientLikeStrip I f a b {p}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) (hrm : 8 * (ch D).r₀ ≤ rmD D) (ha : a < f p - 2 * eps D)
    (hb : f p + 2 * eps D < b) (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hcpt : IsCompact (f ⁻¹' Icc a b)) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ ι : AddCircle (1 : ℝ) → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ ι ∧ Injective ι ∧
      range ι = connectedComponentIn (f ⁻¹' {a}) (arc D σ 0) ∧
      (∀ x ∈ range ι, ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ (invFun ι) (range ι) x) ∧
      (∀ t, t ^ 2 ≤ 3 * eps D → arc D σ t ∈ range ι) ∧
      (∀ t ∈ Ioo (-Real.sqrt (3 * eps D)) (Real.sqrt (3 * eps D)),
        ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => invFun ι (arc D σ s)) t) ∧
      InjOn (fun s => invFun ι (arc D σ s)) (Ioo (-Real.sqrt (3 * eps D)) (Real.sqrt (3 * eps D)))
      ∧ ∀ t ∈ Ioo (-Real.sqrt (3 * eps D)) (Real.sqrt (3 * eps D)),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => invFun ι (arc D σ s)) t ≠ 0 := by
  have hε := eps_pos D
  have hab : a < b := by linarith
  have h0 : (0 : ℝ) ^ 2 ≤ 3 * eps D := by linarith
  obtain ⟨ι, hι, hιinj, hrange, hinv⟩ := exists_levelCircle (Module.finrank_fin_fun ℝ) hf hab
    hreg hcpt (f_arc D hf hk hrm (by linarith) (by linarith) hσ h0)
  set T := Real.sqrt (3 * eps D) with hT
  have hmemI : ∀ t, t ^ 2 ≤ 3 * eps D → t ∈ Icc (-T) T := fun t ht =>
    abs_le.mp (Real.abs_le_sqrt ht)
  have hsqI : ∀ t ∈ Icc (-T) T, t ^ 2 ≤ 3 * eps D := fun t ht => by
    have := sq_le_sq' ht.1 ht.2
    rwa [hT, Real.sq_sqrt (by linarith)] at this
  have harcmem : ∀ t, t ^ 2 ≤ 3 * eps D → arc D σ t ∈ range ι := by
    intro t ht
    rw [hrange]
    have hpre : IsPreconnected (arc D σ '' Icc (-T) T) :=
      isPreconnected_Icc.image _ (continuousOn_arc D hrm hσ)
    refine hpre.subset_connectedComponentIn ⟨0, hmemI 0 h0, rfl⟩ ?_ ⟨t, hmemI t ht, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    exact f_arc D hf hk hrm (by linarith) (by linarith) hσ (hsqI s hs)
  have hIoo : ∀ t ∈ Ioo (-T) T, t ^ 2 ≤ 3 * eps D := fun t ht =>
    (DifferentialGeometry.Analysis.Real.sq_lt_of_mem_Ioo_sqrt (by linarith) ht).le
  have hsm : ∀ t ∈ Ioo (-T) T,
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => invFun ι (arc D σ s)) t := by
    intro t ht
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (invFun ι ∘ arc D σ) (Ioo (-T) T) t :=
      (hinv _ (harcmem t (hIoo t ht))).comp t
        (contMDiffAt_arc D hrm hσ (hIoo t ht)).contMDiffWithinAt
        fun s hs => harcmem s (hIoo s hs)
    exact h1.contMDiffAt (isOpen_Ioo.mem_nhds ht)
  refine ⟨ι, hι, hιinj, hrange, hinv, harcmem, hsm, ?_, ?_⟩
  · intro t ht t' ht' htt
    have h1 := congrArg ι htt
    simp only [invFun_eq (harcmem t (hIoo t ht)), invFun_eq (harcmem t' (hIoo t' ht'))] at h1
    exact arc_injOn D hrm hσ (hIoo t ht) (hIoo t' ht') h1
  · intro t ht h0
    apply mfderiv_arc_ne_zero D hrm hσ (hIoo t ht)
    have hev : (ι ∘ fun s => invFun ι (arc D σ s)) =ᶠ[𝓝 t] arc D σ :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => invFun_eq (harcmem s (hIoo s hs))
    have hβ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => invFun ι (arc D σ s)) t :=
      (hsm t ht).mdifferentiableAt (by simp)
    have hιd : MDifferentiableAt 𝓘(ℝ, ℝ) I ι (invFun ι (arc D σ t)) :=
      hι.contMDiffAt.mdifferentiableAt (by simp)
    have hc := mfderiv_comp t hιd hβ
    have h2 : mfderiv 𝓘(ℝ, ℝ) I (arc D σ) t = 0 := by
      refine (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)).symm.trans (hc.trans ?_)
      rw [h0, ContinuousLinearMap.comp_zero]
      rfl
    rw [h2]
    rfl

theorem component_cases (D : GradientLikeStrip I f a b {p}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hk : (ch D).k = 1) (hrm : 8 * (ch D).r₀ ≤ rmD D) (ha : a < f p - 2 * eps D)
    (hb : f p + 2 * eps D < b) (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hcpt : IsCompact (f ⁻¹' Icc a b)) (hconn : IsPreconnected (f ⁻¹' Icc a b))
    (hlow : ¬ IsPreconnected (f ⁻¹' {a})) :
    (∀ y, f y = a → y ∈ connectedComponentIn (f ⁻¹' {a}) (arc D 1 0) ∨
      y ∈ connectedComponentIn (f ⁻¹' {a}) (arc D (-1) 0)) ∧
    Disjoint (connectedComponentIn (f ⁻¹' {a}) (arc D 1 0))
      (connectedComponentIn (f ⁻¹' {a}) (arc D (-1) 0)) := by
  have hε := eps_pos D
  have hcover : ∀ y, f y = a → y ∈ connectedComponentIn (f ⁻¹' {a}) (arc D 1 0) ∨
      y ∈ connectedComponentIn (f ⁻¹' {a}) (arc D (-1) 0) := by
    intro y hy
    rcases connectedComponentIn_eq_arc D hf hk hrm (by linarith) (by linarith) hreg hcpt hconn hy
      with h | h
    · left
      rw [← connectedComponentIn_eq h]
      exact mem_connectedComponentIn (show y ∈ f ⁻¹' {a} from hy)
    · right
      rw [← connectedComponentIn_eq h]
      exact mem_connectedComponentIn (show y ∈ f ⁻¹' {a} from hy)
  refine ⟨hcover, Set.disjoint_left.mpr fun z hz1 hz2 => hlow ?_⟩
  have heq : connectedComponentIn (f ⁻¹' {a}) (arc D 1 0) =
      connectedComponentIn (f ⁻¹' {a}) (arc D (-1) 0) :=
    (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
  have hall : f ⁻¹' {a} = connectedComponentIn (f ⁻¹' {a}) (arc D 1 0) := by
    refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
    rcases hcover y hy with h | h
    · exact h
    · rw [heq]
      exact h
  rw [hall]
  exact isPreconnected_connectedComponentIn

theorem contMDiffWithinAt_branch (D : GradientLikeStrip I f a b {p})
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hrm : 8 * (ch D).r₀ ≤ rmD D) (hab : a < b)
    (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {H'' : Type}
    [TopologicalSpace H''] {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
    {I'' : ModelWithCorners ℝ (MorseModel 2) H''} {ι : AddCircle (1 : ℝ) → M}
    {κ : AddCircle (1 : ℝ) → M''} (hκ : ContMDiff 𝓘(ℝ, ℝ) I'' ∞ κ)
    (k : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) ∞)
    (hinv : ∀ x ∈ range ι, ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ (invFun ι) (range ι) x) {y₀ : M}
    (hy₀ : f y₀ = a) (hrange : range ι = connectedComponentIn (f ⁻¹' {a}) y₀) {F : M → M''}
    (hF : ∀ z ∈ range ι, F z = κ (k (invFun ι z))) {x : M} (hx : x ∈ lowDomain D)
    (hz : D.π a x ∈ range ι) :
    ContMDiffWithinAt I I'' ∞ (fun y => F (D.π a y)) (f ⁻¹' Icc a b) x := by
  obtain ⟨V, hV, hVeq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_open_inter_eq_connectedComponentIn_level
      hf hab hreg hy₀
  rw [← hrange] at hVeq
  set W := lowDomain D ∩ D.π a ⁻¹' V with hW
  have hWo : IsOpen W := (isOpen_lowDomain D hf.continuous hrm).inter
    (hV.preimage (D.continuous_π hf a))
  have hxW : x ∈ W := ⟨hx, (hVeq ▸ hz : D.π a x ∈ V ∩ f ⁻¹' {a}).1⟩
  have hmaps : MapsTo (D.π a) (f ⁻¹' Icc a b ∩ W) (range ι) := fun y hy => by
    rw [← hVeq]
    exact ⟨hy.2.2, f_π_of_lowDomain D hf hy.1 hy.2.1⟩
  rw [← contMDiffWithinAt_inter' (inter_mem_nhdsWithin _ (hWo.mem_nhds hxW) |>
    Filter.mem_of_superset <| inter_subset_right)]
  have hc := (hκ.comp k.contMDiff).contMDiffAt.comp_contMDiffWithinAt x
    ((hinv (D.π a x) hz).comp x ((D.contMDiff_π hf a).contMDiffAt.contMDiffWithinAt) hmaps)
  exact hc.congr (fun y hy => hF _ (hmaps hy)) (hF _ hz)

variable {H' : Type} [TopologicalSpace H'] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] {I' : ModelWithCorners ℝ (MorseModel 2) H'} [IsManifold I' ∞ M']
  [T2Space M'] [I'.Boundaryless] {f' : M' → ℝ} {a' b' : ℝ} {p' : M'}

open Classical in
theorem exists_levelMatching (D : GradientLikeStrip I f a b {p})
    (D' : GradientLikeStrip I' f' a' b' {p'}) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f')
    (hk : (ch D).k = 1) (hk' : (ch D').k = 1) (hr : (ch D').r₀ = (ch D).r₀)
    (hrm : 8 * (ch D).r₀ ≤ rmD D) (hrm' : 8 * (ch D').r₀ ≤ rmD D')
    (ha : a < f p - 2 * eps D) (hb : f p + 2 * eps D < b)
    (ha' : a' < f' p' - 2 * eps D) (hb' : f' p' + 2 * eps D < b')
    (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hreg' : ∀ x, f' x = a' ∨ f' x = b' → mfderiv I' 𝓘(ℝ, ℝ) f' x ≠ 0)
    (hcpt : IsCompact (f ⁻¹' Icc a b)) (hcpt' : IsCompact (f' ⁻¹' Icc a' b'))
    (hconn : IsPreconnected (f ⁻¹' Icc a b)) (hconn' : IsPreconnected (f' ⁻¹' Icc a' b'))
    (hlow : ¬ IsPreconnected (f ⁻¹' {a})) (hlow' : ¬ IsPreconnected (f' ⁻¹' {a'})) :
    ∃ (h : M → M') (h' : M' → M), (∀ z, f z = a → f' (h z) = a') ∧
      (∀ z, f' z = a' → f (h' z) = a) ∧ (∀ z, f z = a → h' (h z) = z) ∧
      (∀ z, f' z = a' → h (h' z) = z) ∧
      (∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h (arc D σ t) = arc D' σ t) ∧
      (∀ σ t, σ ^ 2 = 1 → t ^ 2 ≤ 2 * eps D → h' (arc D' σ t) = arc D σ t) ∧
      (∀ x ∈ lowDomain D, f x ∈ Icc a b →
        ContMDiffWithinAt I I' ∞ (fun y => h (D.π a y)) (f ⁻¹' Icc a b) x) ∧
      ∀ x ∈ lowDomain D', f' x ∈ Icc a' b' →
        ContMDiffWithinAt I' I ∞ (fun y => h' (D'.π a' y)) (f' ⁻¹' Icc a' b') x := by
  have hε := eps_pos D
  have hε' := eps_eq D D' hr
  have ha'' : a' < f' p' - 2 * eps D' := by rw [hε']; exact ha'
  have hb'' : f' p' + 2 * eps D' < b' := by rw [hε']; exact hb'
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨ι₁, hι₁, hι₁i, hr₁, hinv₁, harc₁, hsm₁, hinj₁, himm₁⟩ :=
    exists_circle D hf hk hrm ha hb hreg hcpt h1
  obtain ⟨ι₂, hι₂, hι₂i, hr₂, hinv₂, harc₂, hsm₂, hinj₂, himm₂⟩ :=
    exists_circle D hf hk hrm ha hb hreg hcpt h2
  obtain ⟨κ₁, hκ₁, hκ₁i, hs₁, hinvκ₁, harcκ₁, hsmκ₁, hinjκ₁, himmκ₁⟩ :=
    exists_circle D' hf' hk' hrm' ha'' hb'' hreg' hcpt' h1
  obtain ⟨κ₂, hκ₂, hκ₂i, hs₂, hinvκ₂, harcκ₂, hsmκ₂, hinjκ₂, himmκ₂⟩ :=
    exists_circle D' hf' hk' hrm' ha'' hb'' hreg' hcpt' h2
  obtain ⟨hcov, hdisj⟩ := component_cases D hf hk hrm ha hb hreg hcpt hconn hlow
  obtain ⟨hcov', hdisj'⟩ := component_cases D' hf' hk' hrm' ha'' hb'' hreg' hcpt' hconn' hlow'
  rw [← hr₁, ← hr₂] at hcov hdisj
  rw [← hs₁, ← hs₂] at hcov' hdisj'
  rw [hε'] at harcκ₁ harcκ₂ hsmκ₁ hsmκ₂ hinjκ₁ hinjκ₂ himmκ₁ himmκ₂
  set T₁ := Real.sqrt (2 * eps D) with hT₁
  set T := Real.sqrt (3 * eps D) with hT
  have hT₁0 : 0 ≤ T₁ := Real.sqrt_nonneg _
  have hT₁T : T₁ < T := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  obtain ⟨k₁, hk₁⟩ := Manifold.AddCircle.exists_addCircle_diffeo_arc hT₁0 hT₁T hsm₁ hsmκ₁ hinj₁ hinjκ₁ himm₁ himmκ₁
  obtain ⟨k₂, hk₂⟩ := Manifold.AddCircle.exists_addCircle_diffeo_arc hT₁0 hT₁T hsm₂ hsmκ₂ hinj₂ hinjκ₂ himm₂ himmκ₂
  have hIcc : ∀ t, t ^ 2 ≤ 2 * eps D → t ∈ Icc (-T₁) T₁ := fun t ht =>
    abs_le.mp (Real.abs_le_sqrt ht)
  have h23 : ∀ t, t ^ 2 ≤ 2 * eps D → t ^ 2 ≤ 3 * eps D := fun t ht => by linarith
  have hlevel : ∀ {ι : AddCircle (1 : ℝ) → M} {σ : ℝ}, σ ^ 2 = 1 →
      range ι = connectedComponentIn (f ⁻¹' {a}) (arc D σ 0) → ∀ z ∈ range ι, f z = a := by
    intro ι σ _ hr z hz
    rw [hr] at hz
    exact (connectedComponentIn_subset (f ⁻¹' {a}) (arc D σ 0) hz : z ∈ f ⁻¹' {a})
  have hlevel' : ∀ {κ : AddCircle (1 : ℝ) → M'} {σ : ℝ}, σ ^ 2 = 1 →
      range κ = connectedComponentIn (f' ⁻¹' {a'}) (arc D' σ 0) → ∀ z ∈ range κ, f' z = a' := by
    intro κ σ _ hr z hz
    rw [hr] at hz
    exact (connectedComponentIn_subset (f' ⁻¹' {a'}) (arc D' σ 0) hz : z ∈ f' ⁻¹' {a'})
  set h : M → M' := fun x => if x ∈ range ι₁ then κ₁ (k₁ (invFun ι₁ x))
    else κ₂ (k₂ (invFun ι₂ x)) with hhdef
  set h' : M' → M := fun x => if x ∈ range κ₁ then ι₁ (k₁.symm (invFun κ₁ x))
    else ι₂ (k₂.symm (invFun κ₂ x)) with hh'def
  have hh1 : ∀ z ∈ range ι₁, h z = κ₁ (k₁ (invFun ι₁ z)) := fun z hz => by
    simp only [hhdef, hz, ite_true]
  have hh2 : ∀ z ∈ range ι₂, h z = κ₂ (k₂ (invFun ι₂ z)) := fun z hz => by
    simp only [hhdef, Set.disjoint_right.mp hdisj hz, ite_false]
  have hh'1 : ∀ z ∈ range κ₁, h' z = ι₁ (k₁.symm (invFun κ₁ z)) := fun z hz => by
    simp only [hh'def, hz, ite_true]
  have hh'2 : ∀ z ∈ range κ₂, h' z = ι₂ (k₂.symm (invFun κ₂ z)) := fun z hz => by
    simp only [hh'def, Set.disjoint_right.mp hdisj' hz, ite_false]
  have hab : a < b := by linarith
  have hab' : a' < b' := by linarith
  have hf₁ : f (arc D 1 0) = a := hlevel h1 hr₁ _ (harc₁ 0 (by linarith))
  have hf₂ : f (arc D (-1) 0) = a := hlevel h2 hr₂ _ (harc₂ 0 (by linarith))
  have hf₁' : f' (arc D' 1 0) = a' := hlevel' h1 hs₁ _ (harcκ₁ 0 (by linarith))
  have hf₂' : f' (arc D' (-1) 0) = a' := hlevel' h2 hs₂ _ (harcκ₂ 0 (by linarith))
  refine ⟨h, h', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hcov z hz with hz1 | hz2
    · rw [hh1 z hz1]
      exact hlevel' h1 hs₁ _ (mem_range_self _)
    · rw [hh2 z hz2]
      exact hlevel' h2 hs₂ _ (mem_range_self _)
  · intro z hz
    rcases hcov' z hz with hz1 | hz2
    · rw [hh'1 z hz1]
      exact hlevel h1 hr₁ _ (mem_range_self _)
    · rw [hh'2 z hz2]
      exact hlevel h2 hr₂ _ (mem_range_self _)
  · intro z hz
    rcases hcov z hz with hz1 | hz2
    · rw [hh1 z hz1, hh'1 _ (mem_range_self _), leftInverse_invFun hκ₁i,
        Diffeomorph.symm_apply_apply, invFun_eq hz1]
    · rw [hh2 z hz2, hh'2 _ (mem_range_self _), leftInverse_invFun hκ₂i,
        Diffeomorph.symm_apply_apply, invFun_eq hz2]
  · intro z hz
    rcases hcov' z hz with hz1 | hz2
    · rw [hh'1 z hz1, hh1 _ (mem_range_self _), leftInverse_invFun hι₁i,
        Diffeomorph.apply_symm_apply, invFun_eq hz1]
    · rw [hh'2 z hz2, hh2 _ (mem_range_self _), leftInverse_invFun hι₂i,
        Diffeomorph.apply_symm_apply, invFun_eq hz2]
  · intro σ t hσ ht
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · have hk := hk₁ t (hIcc t ht)
      rw [hh1 _ (harc₁ t (h23 t ht)), hk, invFun_eq (harcκ₁ t (h23 t ht))]
    · have hk := hk₂ t (hIcc t ht)
      rw [hh2 _ (harc₂ t (h23 t ht)), hk, invFun_eq (harcκ₂ t (h23 t ht))]
  · intro σ t hσ ht
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · have hk := hk₁ t (hIcc t ht)
      rw [hh'1 _ (harcκ₁ t (h23 t ht)), ← hk, Diffeomorph.symm_apply_apply,
        invFun_eq (harc₁ t (h23 t ht))]
    · have hk := hk₂ t (hIcc t ht)
      rw [hh'2 _ (harcκ₂ t (h23 t ht)), ← hk, Diffeomorph.symm_apply_apply,
        invFun_eq (harc₂ t (h23 t ht))]
  · intro x hx hxS
    rcases hcov _ (f_π_of_lowDomain D hf hxS hx) with hz1 | hz2
    · exact contMDiffWithinAt_branch D hf hrm hab hreg hκ₁ k₁ hinv₁ hf₁ hr₁ hh1 hx hz1
    · exact contMDiffWithinAt_branch D hf hrm hab hreg hκ₂ k₂ hinv₂ hf₂ hr₂ hh2 hx hz2
  · intro x hx hxS
    rcases hcov' _ (f_π_of_lowDomain D' hf' hxS hx) with hz1 | hz2
    · exact contMDiffWithinAt_branch D' hf' hrm' hab' hreg' hι₁ k₁.symm hinvκ₁ hf₁' hs₁ hh'1
        hx hz1
    · exact contMDiffWithinAt_branch D' hf' hrm' hab' hreg' hι₂ k₂.symm hinvκ₂ hf₂' hs₂ hh'2
        hx hz2

end DifferentialGeometry.Topology.ThreeManifold.Seifert.SaddleSlabProof
