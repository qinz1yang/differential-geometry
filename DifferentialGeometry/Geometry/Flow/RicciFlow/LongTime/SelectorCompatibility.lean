import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.ActivationAdapter
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapBirthSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionCutoffParameters
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpineInterfaces
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)

def εSel.{v} : ClosedBirthConstants → ClosedBirthConstants → ℝ :=
  fun _ _ => Classical.choose (backwardDistance_le_add_one_of_cutoffSlot.{v})

theorem εSel_pos.{v} : ∀ Γ Γf, 0 < εSel.{v} Γ Γf :=
  fun _ _ => (Classical.choose_spec (backwardDistance_le_add_one_of_cutoffSlot.{v})).1

theorem exists_common_eps {m : ℕ} (e : Fin (m + 1) → ℝ) (he : ∀ i, 0 < e i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ e i := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty e, ?_,
    fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty e
  rw [hi]
  exact he i

theorem timeDerivativeSupply_of_chainDiagonal {pB : CutoffParameters} {Γf : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : DifferentialGeometry.RicciFlow.LongTime.BlockTower pB Γf P g Cdist cMax Dstar εReserve)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (DifferentialGeometry.RicciFlow.LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (DifferentialGeometry.RicciFlow.LongTime.chainDiagonal T.toChain).neckRadius t) :
    DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Γf.Ctime :=
  DifferentialGeometry.RicciFlow.LongTime.timeDerivativeSupply_of_blockTower T F hF q
    (DifferentialGeometry.RicciFlow.LongTime.neckRadius_antitone_of_chainDiagonal T.toChain q hq)
    (DifferentialGeometry.RicciFlow.LongTime.hpref_of_chainDiagonal T.toChain q (fun t ht => (hq t ht).2))

def selT₀ (Θ : ℕ → ℝ) : ℕ → ℝ := ⇑(partialSups Θ)

theorem selT₀_mono (Θ : ℕ → ℝ) : Monotone (selT₀ Θ) :=
  (partialSups Θ).monotone

theorem le_selT₀ (Θ : ℕ → ℝ) (n : ℕ) : Θ n ≤ selT₀ Θ n :=
  le_partialSups Θ n

theorem theta_max {Θ₁ Θ₂ T₀ : ℕ → ℝ} (h : ∀ n, max (Θ₁ n) (Θ₂ n) ≤ T₀ n) :
    (∀ n, Θ₁ n ≤ T₀ n) ∧ (∀ n, Θ₂ n ≤ T₀ n) :=
  ⟨fun n => (le_max_left _ _).trans (h n), fun n => (le_max_right _ _).trans (h n)⟩

theorem common_T₀ (Θ₁ Θ₂ Θ₃ Θ₄ : ℕ → ℝ) :
    let T₀ := selT₀ (fun n => max (max (Θ₁ n) (Θ₂ n)) (max (Θ₃ n) (Θ₄ n)))
    Monotone T₀ ∧ (∀ n, Θ₁ n ≤ T₀ n) ∧ (∀ n, Θ₂ n ≤ T₀ n) ∧ (∀ n, Θ₃ n ≤ T₀ n) ∧
      ∀ n, Θ₄ n ≤ T₀ n := by
  intro T₀
  have h := le_selT₀ (fun n => max (max (Θ₁ n) (Θ₂ n)) (max (Θ₃ n) (Θ₄ n)))
  refine ⟨selT₀_mono _, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (h n))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (h n))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (h n))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (h n))

theorem lateDelta_of_theta (q : CutoffParameters) (hδq : Tendsto q.delta atTop (𝓝 0))
    (Cb : ℝ≥0 → ℕ → ℝ) (hCb : ∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n) (Ctime₀ : ℝ≥0)
    (Θ₀ T₀ : ℕ → ℝ)
    (hT : ∀ n, max (Θ₀ n) (lateDeltaThr q hδq (Cb := fun n => Cb Ctime₀ n)
      (fun n => hCb Ctime₀ n) n) ≤ T₀ n) :
    (∀ n, Θ₀ n ≤ T₀ n) ∧ ∀ (n : ℕ) (t : ℝ), T₀ n ≤ t →
      q.recenterConstant * q.delta t ≤ 1 / 2 ∧ 2 * q.delta t ^ 2 ≤ Cb Ctime₀ n := by
  obtain ⟨h1, h2⟩ := theta_max hT
  exact ⟨h1, fun n t ht => lateDelta_of_thr q hδq (fun n => hCb Ctime₀ n)
    ((h2 n).trans ht)⟩

def cgSel : ℝ := 4

def theta0 (Ctime : ℝ≥0) (Cg : ℝ) : ℝ :=
  min (1 / 2) (1 / (4 * ((Ctime : ℝ) + 1) * Cg))

theorem theta0_spec (Ctime : ℝ≥0) {Cg : ℝ} (hCg : 4 ≤ Cg) :
    0 < theta0 Ctime Cg ∧ theta0 Ctime Cg ≤ 1 / 2 ∧
      theta0 Ctime Cg * Ctime * Cg ≤ 1 / 4 ∧
      (Ctime : ℝ) * (2 * Cg) * theta0 Ctime Cg ≤ 1 / 2 ∧ 1 ≤ Cg := by
  have hC : (0 : ℝ) ≤ Ctime := Ctime.2
  have hCg0 : 0 < Cg := by linarith
  have hD : 0 < 4 * ((Ctime : ℝ) + 1) * Cg := by positivity
  have hle : theta0 Ctime Cg ≤ 1 / (4 * ((Ctime : ℝ) + 1) * Cg) := min_le_right _ _
  have hpos : 0 < theta0 Ctime Cg := lt_min (by norm_num) (by positivity)
  have hkey : theta0 Ctime Cg * (4 * ((Ctime : ℝ) + 1) * Cg) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hle hD.le
    rwa [one_div, inv_mul_cancel₀ hD.ne'] at this
  have hA : theta0 Ctime Cg * Ctime * Cg ≤ 1 / 4 := by nlinarith
  refine ⟨hpos, min_le_left _ _, hA, by nlinarith, by linarith⟩

theorem theta0_cgSel (Ctime : ℝ≥0) :
    0 < theta0 Ctime cgSel ∧ theta0 Ctime cgSel ≤ 1 / 2 ∧
      theta0 Ctime cgSel * Ctime * cgSel ≤ 1 / 4 ∧
      (Ctime : ℝ) * (2 * cgSel) * theta0 Ctime cgSel ≤ 1 / 2 ∧ 1 ≤ cgSel :=
  theta0_spec Ctime (le_refl 4)

theorem q_le_cg_mul {Q R Cg : ℝ} (hQ : Q ≤ R) (hR : 0 ≤ R) (hCg : 1 ≤ Cg) : Q ≤ Cg * R := by
  nlinarith

theorem strictMono_comp {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    StrictMono (φ ∘ ψ) :=
  hφ.comp hψ

theorem exists_refine {Tno : ℕ → ℝ} (h : Tendsto Tno atTop atTop) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (Θ : ℕ → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, Θ n ≤ Tno (φ (ψ n)) := by
  have h' : Tendsto (Tno ∘ φ) atTop atTop := h.comp hφ.tendsto_atTop
  have hev : ∀ n, ∀ᶠ k in atTop, Θ n ≤ (Tno ∘ φ) k := fun n => h'.eventually_ge_atTop (Θ n)
  obtain ⟨ψ, hψ, hψΘ⟩ := Filter.extraction_forall_of_eventually hev
  exact ⟨ψ, hψ, hψΘ⟩

theorem index_mono_transfer (Pr : ℕ → ℕ → Prop)
    (hPr : ∀ m n k, n ≤ m → Pr m k → Pr n k) {φ ψ : ℕ → ℕ} (hφ : ∀ m, Pr m (φ m))
    (hψ : StrictMono ψ) : ∀ n, Pr n (φ (ψ n)) :=
  fun n => hPr (ψ n) n _ (hψ.id_le n) (hφ (ψ n))

theorem exists_common_subseq {Tno : ℕ → ℝ} (h : Tendsto Tno atTop atTop)
    (Pr : ℕ → ℕ → Prop) (hPr : ∀ m n k, n ≤ m → Pr m k → Pr n k)
    (hA4 : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, Pr m (φ m)) (Θ : ℕ → ℝ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ (∀ n, Pr n (χ n)) ∧ ∀ n, Θ n ≤ Tno (χ n) := by
  obtain ⟨φ, hφ, hPφ⟩ := hA4
  obtain ⟨ψ, hψ, hΘ⟩ := exists_refine h hφ Θ
  exact ⟨φ ∘ ψ, hφ.comp hψ, fun n => index_mono_transfer Pr hPr hPφ hψ n, hΘ⟩

theorem natCast_add_one_le_comp_of_strictMono {T : ℕ → ℝ} (hT : ∀ k : ℕ, (k : ℝ) + 1 ≤ T k) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : ∀ k : ℕ, (k : ℝ) + 1 ≤ T (χ k) := by
  intro k
  have : (k : ℝ) ≤ (χ k : ℝ) := by exact_mod_cast hχ.id_le k
  linarith [hT (χ k)]

theorem eventually_comp_of_strictMono {Q : ℕ → Prop} (hQ : ∀ᶠ k in atTop, Q k) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : ∀ᶠ n in atTop, Q (χ n) :=
  hχ.tendsto_atTop.eventually hQ

end DifferentialGeometry.RicciFlow.Surgery.Topology
