module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Average
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.HigherOrder
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem exists_cutoff_ball
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    ∃ χ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      Set.range χ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ R, χ x = 1) ∧
      tsupport χ ⊆ Metric.closedBall x₀ (3 * R / 2) := by
  classical
  have hδ_pos : (0 : ℝ) < R / 4 := by linarith
  have hclosed : IsClosed (Metric.closedBall x₀ R) := Metric.isClosed_closedBall
  have hopen_thick :
      IsOpen (Metric.thickening (R / 4) (Metric.closedBall x₀ R)) :=
    isOpen_thickening
  have hsub : Metric.closedBall x₀ R ⊆
      Metric.thickening (R / 4) (Metric.closedBall x₀ R) :=
    Metric.self_subset_thickening hδ_pos _
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E)
      (s := Metric.thickening (R / 4) (Metric.closedBall x₀ R))
      (t := Metric.closedBall x₀ R)
      hopen_thick hclosed hsub with
    ⟨χ, hχ_smooth, hχ_range, hχ_support, hχ_one_iff⟩
  have h_support_in_closedBall :
      tsupport χ ⊆ Metric.closedBall x₀ (3 * R / 2) := by
    have h_closed : IsClosed (Metric.closedBall x₀ (3 * R / 2)) :=
      Metric.isClosed_closedBall
    rw [tsupport, hχ_support]
    refine closure_minimal ?_ h_closed
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨z, hz_mem, hyz⟩
    rw [Metric.mem_closedBall] at hz_mem ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ R / 4 + R := by
          have hyz_le : dist y z ≤ R / 4 := le_of_lt hyz
          linarith
      _ ≤ 3 * R / 2 := by linarith
  refine ⟨χ, contMDiff_iff_contDiff.mp hχ_smooth, ?_, hχ_range, ?_,
    h_support_in_closedBall⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (3 * R / 2)) ?_
    exact (subset_tsupport _).trans h_support_in_closedBall
  · intro x hx
    exact (hχ_one_iff x).1 hx

private theorem tower_to_supercritical
    {Ω : Set E} (hΩ_open : IsOpen Ω) (m : ℕ) :
    ∀ (s : ℕ) {p : ℝ}, 1 ≤ p →
      Sobolev.Manifold.Embedding.IsRegular (d : ℝ) p (s + 1) →
      (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p →
      ∀ {f : E → ℝ}, HasCompactSupport f → tsupport f ⊆ Ω →
        MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p) f Ω →
          ∃ q : ℝ, 1 ≤ q ∧ (d : ℝ) < q ∧
            MemWkp (d := d) (m + 1) (ENNReal.ofReal q) f Ω := by
  intro s
  induction s with
  | zero =>
      intro p hp_one _hreg hkp f _hf_compact _hf_support hf
      have hp_dim : (d : ℝ) < p := by
        have : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [this, one_mul] at hkp
        exact hkp
      exact ⟨p, hp_one, hp_dim, by simpa using hf⟩
  | succ s ih =>
      intro p hp_one hreg hkp f hf_compact hf_support hf
      have hp_ne_d : p ≠ (d : ℝ) := hreg.p_ne_n_of_one_le (by omega)
      rcases lt_or_gt_of_ne hp_ne_d with hp_lt | hp_gt
      · have hp_pos : 0 < p := by linarith
        have hf' : MemWkp (d := d) ((m + 1 + s) + 1) (ENNReal.ofReal p) f Ω := by
          have h_idx : m + 1 + (s + 1) = (m + 1 + s) + 1 := by ring
          rw [h_idx] at hf
          exact hf
        obtain ⟨h_mem_p1, _h_norm_p1⟩ :=
          Sobolev.Manifold.Embedding.MemWkp_subcritical_iterated (d := d) (m + 1 + s)
            hp_one hp_lt hΩ_open hf_compact hf_support hf'
        set p_1 : ℝ := (d : ℝ) * p / ((d : ℝ) - p) with hp_1_def
        have hd_pos : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
        have hd_p_pos : 0 < (d : ℝ) - p := by linarith
        have hp_1_ge_p : p ≤ p_1 := by
          rw [hp_1_def, le_div_iff₀ hd_p_pos]
          nlinarith [hp_pos]
        have hp_1_one : 1 ≤ p_1 := le_trans hp_one hp_1_ge_p
        have hkp_next : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p_1 := by
          have h_form : (d : ℝ) < ((s + 1 : ℕ) + 1 : ℝ) * p := by
            have hkp_cast : ((s + 1 + 1 : ℕ) : ℝ) * p =
                ((s + 1 : ℕ) + 1 : ℝ) * p := by push_cast; ring
            rw [hkp_cast] at hkp
            exact hkp
          have h_id :=
            Sobolev.Manifold.Embedding.kp1_real_gt_d_of_kp1p_gt_d d (s + 1) p hp_pos hp_lt h_form
          rw [hp_1_def]
          exact h_id
        have hreg_p_1 : Sobolev.Manifold.Embedding.IsRegular (d : ℝ) p_1 (s + 1) := by
          rw [hp_1_def]
          exact hreg.tower_step hp_one hp_lt
        have h_mem_p1' : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p_1) f Ω := by
          rw [hp_1_def]; exact h_mem_p1
        exact ih hp_1_one hreg_p_1 hkp_next hf_compact hf_support h_mem_p1'
      · exact ⟨p, hp_one, hp_gt, MemWkp.le_of_le (by omega) hf⟩

private theorem exists_contDiff_m_rep_ball_general_gt_one
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {v : E → ℝ} (hv_compact : HasCompactSupport v)
    (hv_support_closed : tsupport v ⊆ Metric.closedBall x₀ (3 * R))
    (m s : ℕ) {p : ℝ} (hp_gt : 1 < p)
    (hs : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p)
    (hv_mem : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p) v
      (Metric.ball x₀ (4 * R))) :
    ∃ f : E → ℝ,
      ContDiff ℝ m f ∧
      v =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
  classical
  have hball_open : IsOpen (Metric.ball x₀ (4 * R)) := Metric.isOpen_ball
  have hv_support_ball : tsupport v ⊆ Metric.ball x₀ (4 * R) := by
    refine hv_support_closed.trans ?_
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hK_meas : volume (Metric.closedBall x₀ (3 * R)) ≠ ⊤ :=
    (measure_closedBall_lt_top (x := x₀) (r := 3 * R)).ne
  let qE : ℝ := (d : ℝ) - 2 + 2 * (0 : ℝ)
  obtain ⟨q, hq_one, hq_dim, hvq⟩ : ∃ q : ℝ, 1 ≤ q ∧ (d : ℝ) < q ∧
      MemWkp (d := d) (m + 1) (ENNReal.ofReal q) v (Metric.ball x₀ (4 * R)) := by
    obtain ⟨p₀, hp₀_one, hp₀_lt, hp₀_cond, hp₀_reg⟩ :=
      Sobolev.Manifold.Embedding.exists_regular_exponent_below (d : ℝ) (s + 1)
        (by omega) hp_gt hs
    have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₀ := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_le_ofReal hp₀_one
    have hq_le : ENNReal.ofReal p₀ ≤ ENNReal.ofReal p :=
      ENNReal.ofReal_le_ofReal hp₀_lt.le
    have hv0 : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p₀) v
        (Metric.ball x₀ (4 * R)) :=
      Sobolev.Manifold.Embedding.memWkp_mono_exponent_of_tsupport_subset
        (d := d) (m + 1 + s) hball_open Metric.isClosed_closedBall hK_meas
        hq_enn hq_le hv_support_closed hv_mem
    exact tower_to_supercritical (d := d) hball_open m s hp₀_one hp₀_reg
      hp₀_cond hv_compact hv_support_ball hv0
  have hvq' : MemWkp (d := d) (m + 1) (ENNReal.ofReal q) v
      (Metric.ball x₀ (2 * R)) := by
    refine MemWkp.mono_set (d := d) ?_ Metric.isOpen_ball ?_ hvq
    · rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_le_ofReal hq_one
    · intro y hy
      rw [Metric.mem_ball] at hy ⊢
      linarith
  obtain ⟨f, hf_cdiff, hf_ae⟩ :=
    Sobolev.Euclidean.Embedding.Morrey.morrey_iteratedFDeriv_representative (d := d) (p := q)
      (x₀ := x₀) (R := 2 * R) (u := v) hq_dim (by linarith) m hvq'
  refine ⟨f, hf_cdiff, ?_⟩
  have h_ball_eq : Metric.ball x₀ (2 * R / 4) = Metric.ball x₀ (R / 2) := by
    congr 1; ring
  rw [← h_ball_eq]
  exact hf_ae

private theorem exists_contDiff_m_rep_ball_general
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} {Ω : Set E}
    (hball : Metric.ball x₀ (4 * R) ⊆ Ω)
    (m s : ℕ) {p : ℝ} (hp_gt : 1 < p)
    (hs : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p)
    (hu : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p) u Ω) :
    ∃ f : E → ℝ,
      ContDiff ℝ m f ∧
      u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
  classical
  have hp_one : 1 ≤ p := le_of_lt hp_gt
  have hp_one_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have h4R_pos : (0 : ℝ) < 4 * R := by linarith
  have h5R_pos : (0 : ℝ) < 5 * R := by linarith
  have hball_open : IsOpen (Metric.ball x₀ (4 * R)) := Metric.isOpen_ball
  have hU_open : IsOpen (Metric.ball x₀ (5 * R)) := Metric.isOpen_ball
  have hclosure_subset : closure (Metric.ball x₀ (4 * R)) ⊆ Metric.ball x₀ (5 * R) := by
    rw [closure_ball _ h4R_pos.ne']
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hcompact : IsCompact (closure (Metric.ball x₀ (4 * R))) := by
    rw [closure_ball _ h4R_pos.ne']
    exact isCompact_closedBall (x := x₀) (r := 4 * R)
  obtain ⟨χ, hχ_smooth, hχ_compact, _hχ_range, hχ_one, hχ_support⟩ :=
    exists_cutoff_ball (d := d) (x₀ := x₀) (R := 2 * R) (by linarith)
  let v : E → ℝ := fun x => χ x * u x
  have hu_ball : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p) u
      (Metric.ball x₀ (4 * R)) :=
    MemWkp.mono_set (d := d) hp_one_enn hball_open hball hu
  have hχ_cd : ContDiffOn ℝ (⊤ : ℕ∞) χ (Metric.ball x₀ (5 * R)) :=
    hχ_smooth.contDiffOn
  have hv_mem : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p) v
      (Metric.ball x₀ (4 * R)) :=
    MemWkp.mul_contDiffOn (d := d) (k := m + 1 + s) hp_one_enn
      hball_open hU_open hcompact hclosure_subset hχ_cd hu_ball
  have hv_support_subset : Function.support v ⊆ Function.support χ := by
    intro x hx
    have hvx : v x ≠ 0 := hx
    intro hχx
    exact hvx (by simp only [v, hχx, zero_mul])
  have hv_tsupport : tsupport v ⊆ tsupport χ := closure_mono hv_support_subset
  have hv_support_closed : tsupport v ⊆ Metric.closedBall x₀ (3 * R) := by
    have hχ_support' : tsupport χ ⊆ Metric.closedBall x₀ (3 * (2 * R) / 2) := hχ_support
    convert hv_tsupport.trans hχ_support' using 1
    ring_nf
  have h3R4R : Metric.closedBall x₀ (3 * R) ⊆ Metric.ball x₀ (4 * R) := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hv_support_ball : tsupport v ⊆ Metric.ball x₀ (4 * R) :=
    hv_support_closed.trans h3R4R
  have hv_compact : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (3 * R))
      ((subset_tsupport _).trans hv_support_closed)
  have hmain : ∃ f : E → ℝ, ContDiff ℝ m f ∧
      v =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f :=
    exists_contDiff_m_rep_ball_general_gt_one (d := d) hR hv_compact
      hv_support_closed m s hp_gt hs hv_mem
  obtain ⟨f, hf_cdiff, hf_ae⟩ := hmain
  refine ⟨f, hf_cdiff, ?_⟩
  have hu_eq_v : u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] v := by
    refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mpr ?_
    exact Filter.Eventually.of_forall (fun x hx => by
      have hx_closed : x ∈ Metric.closedBall x₀ (2 * R) := by
        rw [Metric.mem_ball] at hx
        rw [Metric.mem_closedBall]
        linarith
      simp only [v, hχ_one x hx_closed, one_mul])
  exact hu_eq_v.trans hf_ae

private theorem exists_contDiffOn_rep_nhd_of_memWkp
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {m k : ℕ}
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hkm : (m : ℝ) + (d : ℝ) / p.toReal < k)
    (hu : MemWkp (d := d) k p u Ω) {x : E} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ f : E → ℝ,
        ContDiffOn ℝ m f (Metric.ball x r) ∧
        u =ᵐ[volume.restrict (Metric.ball x r)] f := by
  have hmk : m < k := by
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos
      (ne_of_gt (lt_trans zero_lt_one hp)) hp_top
    have hdiv_nonneg : 0 ≤ (d : ℝ) / p.toReal := div_nonneg hd_nonneg hp_pos.le
    have hlt : (m : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast hlt
  let s : ℕ := k - m - 1
  have hks : m + 1 + s = k := by dsimp only [s]; omega
  have hs : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p.toReal := by
    have hcast : (m : ℝ) + 1 + (s : ℝ) = (k : ℝ) := by exact_mod_cast hks
    have hspos : 0 < p.toReal := ENNReal.toReal_pos
      (ne_of_gt (lt_trans zero_lt_one hp)) hp_top
    have hk_sub : (d : ℝ) / p.toReal < (k : ℝ) - (m : ℝ) := by linarith
    have hmul := (div_lt_iff₀ hspos).mp hk_sub
    have hkmul : (d : ℝ) < ((k - m : ℕ) : ℝ) * p.toReal := by
      simpa only [Nat.cast_sub (Nat.le_of_lt hmk)] using hmul
    have hs_eq : s + 1 = k - m := by
      dsimp only [s]
      omega
    simpa only [hs_eq] using hkmul
  obtain ⟨ρ, hρ_pos, hρ_subset⟩ := Metric.isOpen_iff.mp hΩ x hx
  set R : ℝ := ρ / 8 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; linarith
  have hball_subset : Metric.ball x (4 * R) ⊆ Ω := by
    intro y hy
    refine hρ_subset ?_
    rw [Metric.mem_ball] at hy ⊢
    have h4R : 4 * R ≤ ρ := by rw [hR_def]; linarith
    exact lt_of_lt_of_le hy h4R
  have hp_real_one : 1 < p.toReal := by
    have h := (ENNReal.ofReal_lt_iff_lt_toReal (a := 1) zero_le_one hp_top).mp ?_
    · simpa using h
    · simpa using hp
  have hu' : MemWkp (d := d) k (ENNReal.ofReal p.toReal) u Ω := by
    simpa only [ENNReal.ofReal_toReal hp_top] using hu
  have hu'' : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p.toReal) u Ω := by
    simpa only [← hks] using hu'
  obtain ⟨f, hf, hfae⟩ :=
    exists_contDiff_m_rep_ball_general (d := d) hR_pos hball_subset m s
      hp_real_one hs hu''
  exact ⟨R / 2, by linarith, fun y hy => hball_subset (by
    rw [Metric.mem_ball] at hy ⊢; linarith), f, hf.contDiffOn, hfae⟩

theorem exists_contDiffOn_ae_eq_of_memWkp
    {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / p.toReal < k)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemWkp k p u Ω) :
    ∃ v, ContDiffOn ℝ m v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  classical
  have h_choice : ∀ x : Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : EuclideanSpace ℝ (Fin d)) r ⊆ Ω ∧
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ m f (Metric.ball (x : EuclideanSpace ℝ (Fin d)) r) ∧
        u =ᵐ[volume.restrict (Metric.ball (x : EuclideanSpace ℝ (Fin d)) r)] f := fun x =>
    exists_contDiffOn_rep_nhd_of_memWkp (d := d) hΩ hp hp_top hkm hu x.2
  choose rad hrad_pos hball_subset frep hfrep_cdiff hfrep_ae using h_choice
  set S : Ω → Set (EuclideanSpace ℝ (Fin d)) := fun x => Metric.ball (x : EuclideanSpace ℝ (Fin d)) (rad x) with hS_def
  have hS_open : ∀ x : Ω, IsOpen (S x) := fun x => Metric.isOpen_ball
  have hS_subset : ∀ x : Ω, S x ⊆ Ω := hball_subset
  have hx_mem_S : ∀ x : Ω, (x : EuclideanSpace ℝ (Fin d)) ∈ S x := fun x => by
    rw [hS_def]; exact Metric.mem_ball_self (hrad_pos x)
  have hΩ_subset_iUnion : Ω ⊆ ⋃ x : Ω, S x := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx_mem_S ⟨y, hy⟩⟩
  have hfrep_cont : ∀ x : Ω, ContinuousOn (frep x) (S x) := fun x =>
    (hfrep_cdiff x).continuousOn
  have h_consistent : ∀ (x y : Ω) (z : EuclideanSpace ℝ (Fin d)) (hzx : z ∈ S x) (hzy : z ∈ S y),
      frep x z = frep y z := by
    intro x y z hzx hzy
    set W : Set (EuclideanSpace ℝ (Fin d)) := S x ∩ S y with hW_def
    have hW_open : IsOpen W := (hS_open x).inter (hS_open y)
    have hW_sub_x : W ⊆ S x := Set.inter_subset_left
    have hW_sub_y : W ⊆ S y := Set.inter_subset_right
    have hae_x : u =ᵐ[volume.restrict W] frep x :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_x (hfrep_ae x)
    have hae_y : u =ᵐ[volume.restrict W] frep y :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_y (hfrep_ae y)
    have hae_xy : frep x =ᵐ[volume.restrict W] frep y := (hae_x.symm).trans hae_y
    have h_eqOn : Set.EqOn (frep x) (frep y) W :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hae_xy hW_open
        ((hfrep_cont x).mono hW_sub_x) ((hfrep_cont y).mono hW_sub_y)
    exact h_eqOn ⟨hzx, hzy⟩
  set gΩ : ↥Ω → ℝ :=
    Set.iUnionLift S (fun x z => frep x (z : EuclideanSpace ℝ (Fin d)))
      (fun x y z hzx hzy => h_consistent x y z hzx hzy) Ω hΩ_subset_iUnion
    with hgΩ_def
  set v : EuclideanSpace ℝ (Fin d) → ℝ := fun y => if h : y ∈ Ω then gΩ ⟨y, h⟩ else 0
    with hv_def
  have h_v_eq : ∀ (x : Ω) (z : EuclideanSpace ℝ (Fin d)), z ∈ S x →
      v z = frep x z := by
    intro x z hz
    have hz_Ω : z ∈ Ω := hS_subset x hz
    have h_lift : gΩ ⟨z, hz_Ω⟩ = frep x (z : EuclideanSpace ℝ (Fin d)) :=
      Set.iUnionLift_of_mem (S := S) (T := (Ω : Set (EuclideanSpace ℝ (Fin d)))) ⟨z, hz_Ω⟩ hz
    rw [hv_def]
    simp only [hz_Ω, dite_eq_left]
    exact h_lift
  refine ⟨v, ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn ?_
    intro y hy
    refine ⟨S ⟨y, hy⟩, hS_open ⟨y, hy⟩, hx_mem_S ⟨y, hy⟩, ?_⟩
    refine ((hfrep_cdiff ⟨y, hy⟩).mono (Set.inter_subset_right)).congr ?_
    intro z hz
    exact h_v_eq ⟨y, hy⟩ z hz.2
  · obtain ⟨T, hT_countable, hT_cover⟩ :=
      TopologicalSpace.isOpen_iUnion_countable S hS_open
    have hΩ_sub_biUnion : Ω ⊆ ⋃ x ∈ T, S x := by
      rw [hT_cover]; exact hΩ_subset_iUnion
    have hae_each : ∀ x ∈ T, u =ᵐ[volume.restrict (S x)] v := by
      intro x _hxT
      have h1 : u =ᵐ[volume.restrict (S x)] frep x := hfrep_ae x
      refine h1.trans ?_
      refine (ae_restrict_iff' (hS_open x).measurableSet).mpr ?_
      exact Filter.Eventually.of_forall fun z hz => (h_v_eq x z hz).symm
    have hae_biUnion :
        u =ᵐ[volume.restrict (⋃ x ∈ T, S x)] v :=
      (MeasureTheory.ae_eq_restrict_biUnion_iff S hT_countable u v).mpr hae_each
    exact hae_biUnion.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hΩ_sub_biUnion le_rfl))

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
