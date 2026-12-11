module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Chart
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Collar
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CornerChart
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Embedding
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.WhitneyArcs
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.WhitneyFrame

public section

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology

namespace BlockConfig
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {ℓ : ℕ}

theorem exists_whitney_filling (h6 : 6 ≤ n) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints) {x₁ x₂ : M} {r : ℝ}
    (hr : 0 < r) (hr4 : r < 1 / 4) {N : Set (Fin 2 → ℝ)} {ψ₀ : (Fin 2 → ℝ) → M}
    (hN : whitneyBand r ⊆ N)
    (hcol : B.D.IsWhitneyCollar B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε x₁ x₂ N ψ₀)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    ∃ F : (Fin 2 → ℝ) → M, ContinuousOn F whitneyHalf ∧ (∀ y ∈ whitneyHalf, f (F y) = B.c) ∧
      (∀ y ∈ whitneyBand (r / 2), F y = ψ₀ y) ∧
      (ℓ = 2 → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 2) → F y ∉ B.rightSphere p) ∧
      (ℓ + 3 = n → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 2) → F y ∉ B.leftSphere q) := by
  classical
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hRS : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
    simp [BlockConfig.rightSphere, hpc]
  have hLS : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
    simp [BlockConfig.leftSphere, hqc]
  obtain ⟨Y, hY, hYc, hYR, hYL, hYmem⟩ : ∃ Y : Set M, SimplyConnectedSpace ↥Y ∧
      (∀ x ∈ Y, f x = B.c) ∧ (ℓ = 2 → ∀ x ∈ Y, x ∉ B.rightSphere p) ∧
      (ℓ + 3 = n → ∀ x ∈ Y, x ∉ B.leftSphere q) ∧
      (∀ x, f x = B.c → x ∉ B.rightSphere p → x ∉ B.leftSphere q → x ∈ Y) := by
    by_cases h2 : ℓ = 2
    · exact ⟨f ⁻¹' {B.c} \ B.rightSphere p, hπR h2, fun x hx => hx.1, fun _ x hx => hx.2,
        fun h => absurd h (by have := hℓ; have := hℓn; omega), fun x hx hR _ => ⟨hx, hR⟩⟩
    · by_cases h3 : ℓ + 3 = n
      · exact ⟨f ⁻¹' {B.c} \ B.leftSphere q, hπL h3, fun x hx => hx.1,
          fun h => absurd h h2, fun _ x hx => hx.2, fun x hx _ hL => ⟨hx, hL⟩⟩
      · exact ⟨f ⁻¹' {B.c}, hπ, fun x hx => hx, fun h => absurd h h2, fun h => absurd h h3,
          fun x hx _ _ => hx⟩
  set R : ℝ := 1 - r / 2 with hRdef
  have hR0 : 0 < R := by rw [hRdef]; linarith
  have hR1 : R < 1 := by rw [hRdef]; linarith
  have hnsq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
    intro z
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | r / 2 ≤ z.ofLp 1} ∩ Metric.closedBall 0 R with hSdef
  have hS_closed : IsClosed S := by
    refine IsClosed.inter ?_ Metric.isClosed_closedBall
    exact isClosed_le continuous_const
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  have hS_mem : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ S ↔ r / 2 ≤ z.ofLp 1 ∧ ‖z‖ ≤ R := by
    intro z
    simp [hSdef]
  have hint : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ interior S ↔ r / 2 < z.ofLp 1 ∧ ‖z‖ < R := by
    intro z
    constructor
    · intro hz
      have hz' : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hz'
      constructor
      · let v : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) (δ / 2)
        have hv : ‖v‖ = δ / 2 := by
          simp only [v, PiLp.norm_single, Real.norm_eq_abs]
          exact abs_of_pos (by linarith)
        have hmem : z - v ∈ S := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv]
          linarith
        have h1 := ((hS_mem _).1 hmem).1
        have : (z - v).ofLp 1 = z.ofLp 1 - δ / 2 := by
          simp [v]
        linarith
      · have hzS : z ∈ S := interior_subset hz
        have hzR := ((hS_mem z).1 hzS).2
        rcases lt_or_eq_of_le hzR with h | h
        · exact h
        · exfalso
          have hmem : (1 + δ / (2 * R)) • z ∈ S := by
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have : (1 + δ / (2 * R)) • z - z = (δ / (2 * R)) • z := by
              rw [add_smul, one_smul]; abel
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), h]
            field_simp
            linarith
          have h2 := ((hS_mem _).1 hmem).2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), h] at h2
          have : 0 < δ / (2 * R) * R := by positivity
          nlinarith
    · rintro ⟨h1, h2⟩
      have hO : IsOpen {z : EuclideanSpace ℝ (Fin 2) | r / 2 < z.ofLp 1 ∧ ‖z‖ < R} := by
        refine IsOpen.inter (s := {z : EuclideanSpace ℝ (Fin 2) | r / 2 < z.ofLp 1})
          (t := {z | ‖z‖ < R}) ?_ ?_
        · exact isOpen_lt continuous_const
            ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
        · exact isOpen_lt continuous_norm continuous_const
      refine interior_maximal ?_ hO ⟨h1, h2⟩
      rintro w ⟨hw1, hw2⟩
      exact (hS_mem w).2 ⟨hw1.le, hw2.le⟩
  have hS_conv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_closedBall 0 R)
    exact convex_halfSpace_ge
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).isLinear) (r / 2)
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset inter_subset_right
  have hS_ne : (interior S).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 1 / 2], (hint _).2 ⟨?_, ?_⟩⟩
    · simp; linarith
    · rw [← sq_lt_sq₀ (norm_nonneg _) hR0.le, hnsq]
      simp; nlinarith
  obtain ⟨h, hhi, hhc, hhf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hS_conv hS_ne hS_bdd
  rw [hS_closed.closure_eq] at hhc
  rw [hS_closed.frontier_eq] at hhf
  have hsqy : ∀ y : Fin 2 → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    intro y; rw [hnsq]
  have hSy : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ S ↔ r / 2 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ R ^ 2 := by
    intro y
    rw [hS_mem, ← hsqy, sq_le_sq₀ (norm_nonneg _) hR0.le]
  have hinty : ∀ y : Fin 2 → ℝ,
      WithLp.toLp 2 y ∈ interior S ↔ r / 2 < y 1 ∧ y 0 ^ 2 + y 1 ^ 2 < R ^ 2 := by
    intro y
    rw [hint, ← hsqy, sq_lt_sq₀ (norm_nonneg _) hR0.le]
  have hband_out : ∀ y ∈ whitneyBand (r / 2), WithLp.toLp 2 y ∉ interior S := by
    intro y hy hin
    rw [hinty] at hin
    rcases hy.2 with h1 | h1
    · linarith [hin.1]
    · rw [hRdef] at hin; linarith [hin.2]
  have hin_of : ∀ y ∈ whitneyHalf, WithLp.toLp 2 y ∉ interior S → y ∈ whitneyBand (r / 2) := by
    intro y hy hin
    refine ⟨hy, ?_⟩
    rw [hinty, not_and_or, not_lt, not_lt] at hin
    rcases hin with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [hRdef] at h1; exact h1)
  have hband_mono : whitneyBand (r / 2) ⊆ whitneyBand r := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    rcases hy.2 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (le_trans (by nlinarith) h1)
  have hψc : ContinuousOn ψ₀ N := hcol.smooth.continuousOn
  have hfr : ∀ w ∈ S \ interior S, w.ofLp ∈ whitneyBand (r / 2) ∧ r / 2 ≤ w.ofLp 1 ∧
      w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 ≤ R ^ 2 := by
    intro w hw
    rw [← WithLp.toLp_ofLp 2 w] at hw
    have h1 := (hSy _).1 hw.1
    refine ⟨hin_of _ ⟨by nlinarith, by linarith⟩ hw.2, h1⟩
  have hfrψ : ∀ w ∈ S \ interior S, f (ψ₀ w.ofLp) = B.c ∧ ψ₀ w.ofLp ∉ B.rightSphere p ∧
      ψ₀ w.ofLp ∉ B.leftSphere q := by
    intro w hw
    obtain ⟨hb, h1, h2⟩ := hfr w hw
    have hwN : w.ofLp ∈ N := hN (hband_mono hb)
    refine ⟨hcol.level _ hwN, ?_, ?_⟩
    · rw [hRS, hcol.memB _ hwN]
      intro h
      nlinarith
    · rw [hLS, hcol.memA _ hwN]
      intro h
      linarith
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)]
  have he_cont : Continuous e := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  have he_sph : ∀ θ, e θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro θ
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hnsq]
    simp [e]
  have he_surj : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ θ, e θ = w := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw2 : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by rw [← hnsq, hw]; norm_num
    let ζ : ℂ := ⟨w.ofLp 0, w.ofLp 1⟩
    have hζ : ‖ζ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
      simp only [ζ]; nlinarith
    have hζ0 : ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
    refine ⟨ζ.arg / (2 * Real.pi), ?_⟩
    have harg : 2 * Real.pi * (ζ.arg / (2 * Real.pi)) = ζ.arg := by
      field_simp
    ext i
    fin_cases i
    · simp [e, harg, Complex.cos_arg hζ0, hζ, ζ]
    · simp [e, harg, Complex.sin_arg, hζ, ζ]
  have he_per : ∀ θ, e (θ + 1) = e θ := by
    intro θ
    have h1 : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
    simp only [e, h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsymm : ∀ θ, h.symm (e θ) ∈ S \ interior S := by
    intro θ
    have : e θ ∈ h '' (S \ interior S) := by rw [hhf]; exact he_sph θ
    obtain ⟨w, hw, hwe⟩ := this
    rw [← hwe, Homeomorph.symm_apply_apply]
    exact hw
  let γ : ℝ → M := fun θ => ψ₀ (h.symm (e θ)).ofLp
  have hγc : Continuous γ := by
    refine hψc.comp_continuous ((PiLp.continuous_ofLp 2 _).comp
      (h.symm.continuous.comp he_cont)) fun θ => ?_
    exact hN (hband_mono (hfr _ (hsymm θ)).1)
  have hγY : ∀ θ, γ θ ∈ Y := by
    intro θ
    obtain ⟨h1, h2, h3⟩ := hfrψ _ (hsymm θ)
    exact hYmem _ h1 h2 h3
  have hγper : ∀ θ, γ (θ + 1) = γ θ := by
    intro θ
    simp only [γ, he_per]
  obtain ⟨F₀, hF₀c, hF₀Y, hF₀e⟩ := exists_disc_of_simplyConnected hY γ hγc hγY hγper
  have hbdry : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ S \ interior S →
      F₀ (h (WithLp.toLp 2 y)) = ψ₀ y := by
    intro y hy
    have hsph : h (WithLp.toLp 2 y) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [← hhf]; exact mem_image_of_mem _ hy
    obtain ⟨θ, hθ⟩ := he_surj _ hsph
    have := hF₀e θ
    change F₀ (e θ) = γ θ at this
    rw [← hθ, this]
    simp only [γ, hθ, Homeomorph.symm_apply_apply, WithLp.ofLp_toLp]
  have hmapsS : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ S →
      h (WithLp.toLp 2 y) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y hy
    rw [← hhc]; exact mem_image_of_mem _ hy
  let F : (Fin 2 → ℝ) → M := fun y =>
    if WithLp.toLp 2 y ∈ interior S then F₀ (h (WithLp.toLp 2 y)) else ψ₀ y
  have hFint : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ interior S → F y ∈ Y := by
    intro y hy
    simp only [F, hy, ↓reduceIte]
    exact hF₀Y (hmapsS y (interior_subset hy))
  have hFband : ∀ y ∈ whitneyBand (r / 2), F y = ψ₀ y := by
    intro y hy
    simp only [F, hband_out y hy, ↓reduceIte]
  have hA_closed : IsClosed (whitneyBand (r / 2)) := by
    have : whitneyBand (r / 2) = ({y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1}) ∩
        ({y | y 1 ≤ r / 2} ∪ {y | (1 - r / 2) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2}) := by
      ext y; simp [whitneyBand, whitneyHalf]
    rw [this]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.union ?_ ?_)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
  have hB_closed : IsClosed {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} :=
    hS_closed.preimage (PiLp.continuous_toLp 2 _)
  have hcover : whitneyHalf ⊆ whitneyBand (r / 2) ∪ {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} := by
    intro y hy
    by_cases hin : WithLp.toLp 2 y ∈ interior S
    · exact Or.inr (show WithLp.toLp 2 y ∈ S from interior_subset hin)
    · exact Or.inl (hin_of y hy hin)
  have hFcA : ContinuousOn F (whitneyBand (r / 2)) :=
    (hψc.mono (hband_mono.trans hN)).congr hFband
  have hFcB : ContinuousOn F {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} := by
    have hG : ContinuousOn (fun y : Fin 2 → ℝ => F₀ (h (WithLp.toLp 2 y)))
        {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} :=
      hF₀c.comp (h.continuous.comp (PiLp.continuous_toLp 2 _)).continuousOn
        (fun y hy => hmapsS y hy)
    refine hG.congr fun y hy => ?_
    by_cases hin : WithLp.toLp 2 y ∈ interior S
    · simp only [F, hin, ↓reduceIte]
    · simp only [F, hin, ↓reduceIte]
      exact (hbdry y ⟨hy, hin⟩).symm
  refine ⟨F, ((hFcA.union_of_isClosed hFcB hA_closed hB_closed).mono hcover), ?_, hFband, ?_, ?_⟩
  · intro y hy
    by_cases hin : WithLp.toLp 2 y ∈ interior S
    · exact hYc _ (hFint y hin)
    · rw [hFband y (hin_of y hy hin)]
      exact hcol.level _ (hN (hband_mono (hin_of y hy hin)))
  · intro h2 y hy hyb
    have hin : WithLp.toLp 2 y ∈ interior S := by
      by_contra hin; exact hyb (hin_of y hy hin)
    exact hYR h2 _ (hFint y hin)
  · intro h3 y hy hyb
    have hin : WithLp.toLp 2 y ∈ interior S := by
      by_contra hin; exact hyb (hin_of y hy hin)
    exact hYL h3 _ (hFint y hin)

theorem exists_whitneyDisc (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1) (hne : w₁ ≠ w₂)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    Nonempty (B.D.WhitneyDisc B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε
      (B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)))
      (B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂)))) := by
  classical
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hkp : (B.D.chart p hpc).k = ℓ := by
    rw [← (B.D.chart p hpc).hkidx]; exact (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hkq : (B.D.chart q hqc).k = ℓ + 1 := by
    rw [← (B.D.chart q hqc).hkidx]; exact (B.mem_upperIndexCriticalPoints.1 hq).2
  have hfp : f p = B.α := B.hP p hpc (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hfq : f q = B.β := B.hQ q hqc (B.mem_upperIndexCriticalPoints.1 hq).2
  have hv : B.D.sardValid B.ε p hqc hpc := B.sardValid hp hq
  have hc₁ : f p + B.ε < B.c := by rw [hfp]; exact B.hαc
  have hc₂ : B.c < f q - B.ε := by rw [hfq]; exact B.hcβ
  have htr' : B.D.isSardTransverse p hqc B.ε B.c hpc := by
    obtain ⟨_, _, h⟩ := htr
    exact h
  have hεR : ∀ x (hx : x ∈ B.crit), 2 * B.ε ≤ (B.D.chart x hx).R ^ 2 := by
    intro x hx
    have h1 := (B.D.hrm x hx).2
    have h2 := B.D.rm_pos x hx
    have h3 := B.hrm x hx
    have h4 : B.D.rm x hx ^ 2 ≤ (B.D.chart x hx).R ^ 2 := pow_le_pow_left₀ h2.le h1 2
    linarith [B.hε]
  obtain ⟨U₁, φ₁, hφ₁⟩ := GradientLikeStrip.exists_cornerChart hfs B.D hpc hqc hkp hkq h6 hℓn
    hv hc₁ hc₂ hw₁ htr'
  obtain ⟨U₂, φ₂, hφ₂⟩ := GradientLikeStrip.exists_cornerChart hfs B.D hpc hqc hkp hkq h6 hℓn
    hv hc₁ hc₂ hw₂ htr'
  obtain ⟨γA, γB, a₁, a₂, b₁, b₂, δ, harcs⟩ := GradientLikeStrip.exists_whitney_arcs hfs B.D
    hpc hqc hkp hkq hℓ hℓn hv hc₁ hc₂ hw₁ hw₂ hne (sardZeros_finite hf B hp hq htr) hφ₁ hφ₂
  obtain ⟨r, hr, hr4, N, ψ₀, hN, hcol⟩ := GradientLikeStrip.exists_whitneyCollar hfs B.D hpc hqc
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hφ₁ hφ₂ harcs
  obtain ⟨F, hF, hFc, hFψ, hFR, hFL⟩ :=
    exists_whitney_filling h6 B hℓ hℓn hp hq hr hr4 hN hcol hπ hπR hπL
  have hRS : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
    simp only [BlockConfig.rightSphere, hpc, ↓reduceDIte]
  have hLS : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
    simp only [BlockConfig.leftSphere, hqc, ↓reduceDIte]
  rw [hRS] at hFR
  rw [hLS] at hFL
  set SR := B.D.rightSphere p hpc B.ε B.c with hSR
  set SL := B.D.leftSphere q hqc B.ε B.c with hSL
  have hSRc : IsClosed SR := (B.D.isCompact_rightSphere p hpc (hεR p hpc) B.c).isClosed
  have hSLc : IsClosed SL := (B.D.isCompact_leftSphere q hqc (hεR q hqc) B.c).isClosed
  set O : Set M := {x | (ℓ = 2 → x ∉ SR) ∧ (ℓ + 3 = n → x ∉ SL)} with hOdef
  have hO : IsOpen O := by
    have e : O = {x | ℓ = 2 → x ∉ SR} ∩ {x | ℓ + 3 = n → x ∉ SL} := rfl
    rw [e]
    refine IsOpen.inter ?_ ?_
    · by_cases h : ℓ = 2
      · have e' : {x | ℓ = 2 → x ∉ SR} = SRᶜ := by
          ext x; simp [h]
        rw [e']; exact hSRc.isOpen_compl
      · have e' : {x | ℓ = 2 → x ∉ SR} = univ := by
          ext x; simp [h]
        rw [e']; exact isOpen_univ
    · by_cases h : ℓ + 3 = n
      · have e' : {x | ℓ + 3 = n → x ∉ SL} = SLᶜ := by
          ext x; simp [h]
        rw [e']; exact hSLc.isOpen_compl
      · have e' : {x | ℓ + 3 = n → x ∉ SL} = univ := by
          ext x; simp [h]
        rw [e']; exact isOpen_univ
  have hband : whitneyBand (r / 2) ⊆ whitneyBand r := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    rcases hy.2 with h | h
    · left; linarith
    · right
      have : (1 - r) ^ 2 ≤ (1 - r / 2) ^ 2 := by nlinarith
      linarith
  have hFO : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) → F y ∈ O := by
    intro y hy hy4
    have hy1 : r / 4 < y 1 := by
      by_contra h
      exact hy4 ⟨hy, Or.inl (not_lt.1 h)⟩
    have hy2 : y 0 ^ 2 + y 1 ^ 2 < (1 - r / 4) ^ 2 := by
      by_contra h
      exact hy4 ⟨hy, Or.inr (not_lt.1 h)⟩
    by_cases hb : y ∈ whitneyBand (r / 2)
    · rw [hFψ y hb]
      have hyN : y ∈ N := hN (hband hb)
      have hA : ψ₀ y ∉ SL := by
        intro hmem
        have := (hcol.memA y hyN).1 hmem
        linarith
      have hB : ψ₀ y ∉ SR := by
        intro hmem
        have := (hcol.memB y hyN).1 hmem
        have : (1 - r / 4) ^ 2 < 1 := by nlinarith
        linarith
      exact ⟨fun _ => hB, fun _ => hA⟩
    · exact ⟨fun h2 => hFR h2 y hy hb, fun h3 => hFL h3 y hy hb⟩
  set κ : ℝ := min (B.c - (B.α + B.ε)) (B.β - B.ε - B.c) with hκdef
  have hκ : 0 < κ := lt_min (by linarith [B.hαc]) (by linarith [B.hcβ])
  have hκ1 : κ ≤ B.c - (B.α + B.ε) := min_le_left _ _
  have hκ2 : κ ≤ B.β - B.ε - B.c := min_le_right _ _
  have hcκ : a ≤ B.c - κ ∧ B.c + κ ≤ b := by
    constructor
    · linarith [B.haα, B.hε]
    · linarith [B.hβb, B.hε]
  have hU : ∀ y, f y ∈ Icc (B.c - κ) (B.c + κ) → ∀ x hx, y ∉ B.D.smallBall x hx := by
    intro y hy x hx
    exact B.hlev y ⟨by linarith [hy.1], by linarith [hy.2]⟩ x hx
  obtain ⟨W₁, N', ψ₁, hW₁, hHW₁, hψ₁, hψ₁c, hN'o, hN', hN'N, hψ₁ψ₀, hψ₁O⟩ :=
    GradientLikeStrip.exists_whitney_smoothing hfs B.D hκ hcκ hU hr hcol.isOpen_N hN
      hcol.smooth hcol.level hF hFc hFψ hO hFO
  obtain ⟨W₂, N'', ψ, _, hHW₂, hψ, hψc, hN''o, hN'', hN''N, hψψ₀, himm, hinj, havoid⟩ :=
    GradientLikeStrip.exists_whitney_embedding hfs B.D hpc hqc hkp hkq h6 hℓ hℓn hv hc₁ hc₂
      hr hr4 hcol hW₁ hHW₁ hψ₁ hψ₁c hN'o hN' hN'N hψ₁ψ₀
      (fun h3 y hy hy4 => (hψ₁O y hy hy4).2 h3) (fun h2 y hy hy4 => (hψ₁O y hy hy4).1 h2)
  exact GradientLikeStrip.whitneyDisc_of_embedding B.D hpc hqc hr hr4 hcol hHW₂ hψ
    hψc hN''o hN'' hN''N hψψ₀ himm hinj havoid

theorem exists_whitneyChart (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hs₁ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₁ = 1)
    (hs₂ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₂ = -1)
    (hrm : ∀ x hx, B.D.rm x hx ^ 2 < B.c - B.α ∧ B.D.rm x hx ^ 2 < B.β - B.c)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    ∃ η κ : ℝ, 0 < η ∧ ∃ Ch : B.D.CollarChart B.c κ, Ch.U = whitneyDom (n - 1) η ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.leftSphere q ↔ y ∈ whitneyA (n - 1) ℓ) ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.rightSphere p ↔ y ∈ whitneyB (n - 1) ℓ) ∧
      Ch.φ (whitneyPt (n - 1) (-1)) =
        B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
          ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)) ∧
      Ch.φ (whitneyPt (n - 1) 1) =
        B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
          ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂)) := by
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hkp : (B.D.chart p hpc).k = ℓ := by
    rw [← (B.D.chart p hpc).hkidx]; exact (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hkq : (B.D.chart q hqc).k = ℓ + 1 := by
    rw [← (B.D.chart q hqc).hkidx]; exact (B.mem_upperIndexCriticalPoints.1 hq).2
  have hpα : f p = B.α := B.hP p hpc (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hqβ : f q = B.β := B.hQ q hqc (B.mem_upperIndexCriticalPoints.1 hq).2
  have hc₁ : f p + B.ε < B.c := by rw [hpα]; exact B.hαc
  have hc₂ : B.c < f q - B.ε := by rw [hqβ]; exact B.hcβ
  have hv : B.D.sardValid B.ε p hqc hpc := B.sardValid hp hq
  have hrm' : ∀ x hx, B.D.rm x hx ^ 2 < 2 * |f x - B.c| := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrm x hx
    have hsq := sq_nonneg (B.D.rm x hx)
    have hmin := B.hmin x hx
    rcases Nat.lt_or_ge (ℓ + 1) (morseIndex I f x) with hlt | hle
    · have hfx := B.hhigh x hx hlt
      rw [abs_of_pos (by linarith)]
      linarith
    · rcases Nat.eq_or_lt_of_le hmin with heq | hlt
      · have hfx := B.hP x hx heq.symm
        rw [hfx, abs_of_neg (by linarith [B.hαc, B.hε])]
        linarith
      · have heq : morseIndex I f x = ℓ + 1 := by omega
        have hfx := B.hQ x hx heq
        rw [hfx, abs_of_pos (by linarith [B.hcβ, B.hε])]
        linarith
  have hne : w₁ ≠ w₂ := by
    intro heq
    have h := hs₁
    rw [heq, hs₂] at h
    norm_num at h
  obtain ⟨Wd⟩ := B.exists_whitneyDisc h6 hf hℓ hℓn hp hq htr hw₁ hw₂ hne hπ hπR hπL
  obtain ⟨Ys, hframe, hA, hB⟩ := GradientLikeStrip.exists_whitneyFrame hf.smooth B.D hpc hqc
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hw₁ hw₂ hs₁ hs₂ Wd
  obtain ⟨η, κ, hη, Ch, hU, hAs, hBs, hx₁, hx₂⟩ := GradientLikeStrip.whitneyChart_of_frame
    hf.smooth B.D hpc hqc hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hrm' Wd Ys hframe hA hB
  have hL : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
    simp only [BlockConfig.leftSphere, hqc, ↓reduceDIte]
  have hR : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
    simp only [BlockConfig.rightSphere, hpc, ↓reduceDIte]
  refine ⟨η, κ, hη, Ch, hU, ?_, ?_, hx₁, hx₂⟩
  · rw [hL]; exact hAs
  · rw [hR]; exact hBs

theorem whitney_removes_pair (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) {p q : M}
    (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints) (htr : B.pairTransverse p q)
    {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hs₁ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₁ = 1)
    (hs₂ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₂ = -1)
    {η κ : ℝ} (hη : 0 < η) (Ch : B.D.CollarChart B.c κ) (hU : Ch.U = whitneyDom (n - 1) η)
    (hA : ∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.leftSphere q ↔ y ∈ whitneyA (n - 1) ℓ)
    (hB : ∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.rightSphere p ↔ y ∈ whitneyB (n - 1) ℓ)
    (hx₁ : Ch.φ (whitneyPt (n - 1) (-1)) =
      B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)))
    (hx₂ : Ch.φ (whitneyPt (n - 1) 1) =
      B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂)))
    {K : Set (Fin (n - 1) → ℝ)} (hK : IsCompact K) (hKU : K ⊆ whitneyDom (n - 1) η)
    {H₁ : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)} (hH₁K : ∀ y, y ∉ K → H₁ y = y)
    (hH₁bij : Function.Bijective H₁)
    (hH₁ : ∀ y ∈ whitneyA (n - 1) ℓ, y ∈ whitneyDom (n - 1) η → H₁ y ∉ whitneyB (n - 1) ℓ)
    {Z : (x : M) → TangentSpace I x} (hZ : Ch.realizes K H₁ Z)
    (E : GradientLikeStrip I f a b B.crit) (hE : ∀ x, E.V x = B.D.V x + Z x)
    (hEchart : ∀ x hx, E.chart x hx = B.D.chart x hx) :
    E.isSardTransverse p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 ∧
      E.sardCount p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 =
        B.D.sardCount p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 ∧
      (E.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1).ncard + 2 =
        (B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1).ncard := by
  classical
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hpα : f p = B.α := B.hP p hpc (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hqβ : f q = B.β := B.hQ q hqc (B.mem_upperIndexCriticalPoints.1 hq).2
  have hε := B.hε
  have hαc := B.hαc
  have hcβ := B.hcβ
  have haα := B.haα
  have hβb := B.hβb
  have hεR : 2 * B.ε ≤ (B.D.chart q hqc).R ^ 2 := by
    have h1 := (B.D.hrm q hqc).2
    have h2 := B.D.rm_pos q hqc
    have h3 := B.hrm q hqc
    nlinarith
  have hεRp : 2 * B.ε ≤ (B.D.chart p hpc).R ^ 2 := by
    have h1 := (B.D.hrm p hpc).2
    have h2 := B.D.rm_pos p hpc
    have h3 := B.hrm p hpc
    nlinarith
  have hlevel : ∀ (x : M) (t : ℝ), f x ∈ Icc (B.α + B.ε) (B.β - B.ε) →
      f x - t ∈ Icc (B.α + B.ε) (B.β - B.ε) → f (B.D.flow t x) = f x - t := by
    intro x t hx hxt
    refine GradientLikeStrip.f_flow_eq_sub_of_levels (D := B.D) hfs
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hxt.1], by linarith [hxt.2]⟩
      (fun y hy => B.hlev y (Set.uIcc_subset_Icc hx hxt hy)) t right_mem_uIcc
  set T₁ : ℝ := f q - B.ε - B.c with hT₁
  set T₂ : ℝ := B.c - (f p + B.ε) with hT₂
  have hT₁0 : 0 < T₁ := by rw [hT₁, hqβ]; linarith
  have hT₂0 : 0 < T₂ := by rw [hT₂, hpα]; linarith
  set x₁ : (Fin (B.D.chart q hqc).k → ℝ) → M :=
    fun w => (B.D.chart q hqc).χ ((B.D.chart q hqc).sphereParam B.ε w) with hx₁def
  set z : (Fin (B.D.chart q hqc).k → ℝ) → M := fun w => B.D.flow T₁ (x₁ w) with hzdef
  have hfx₁ : ∀ w, w ≠ 0 → f (x₁ w) = f q - B.ε := fun w hw =>
    (B.D.chart q hqc).f_chart_of_mem_leftModelSphere hεR
      ((B.D.chart q hqc).sphereParam_mem_leftModelSphere hε.le hw)
  have hfz : ∀ w, w ≠ 0 → f (z w) = B.c := by
    intro w hw
    have h := hlevel (x₁ w) T₁ (by rw [hfx₁ w hw, hqβ]; constructor <;> linarith)
      (by rw [hfx₁ w hw, show f q - B.ε - T₁ = B.c by rw [hT₁]; ring]; constructor <;> linarith)
    change f (B.D.flow T₁ (x₁ w)) = B.c
    rw [h, hfx₁ w hw, hT₁]; ring
  have hLdef : ∀ w, B.D.landing p hqc B.ε B.c B.ε w = B.D.flow T₂ (z w) := fun w => rfl
  have hLS : ∀ w, w ≠ 0 → z w ∈ B.leftSphere q := by
    intro w hw
    have hL : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
      simp only [BlockConfig.leftSphere, hqc, ↓reduceDIte]
    rw [hL]
    exact ⟨x₁ w, ⟨_, (B.D.chart q hqc).sphereParam_mem_leftModelSphere hε.le hw, rfl⟩, rfl⟩
  have hRS : ∀ X, B.D.flow T₂ X ∈ (B.D.chart p hpc).χ '' (B.D.chart p hpc).rightModelSphere B.ε →
      X ∈ B.rightSphere p := by
    intro X hX
    have hR : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
      simp only [BlockConfig.rightSphere, hpc, ↓reduceDIte]
    rw [hR]
    refine ⟨_, hX, ?_⟩
    rw [GradientLikeStrip.flow_flow, show T₂ + (f p + B.ε - B.c) = 0 by rw [hT₂]; ring,
      GradientLikeStrip.flow_zero]
  have hright : ∀ X, X ∈ (B.D.chart p hpc).χ '' {y | morseNorm n y < (B.D.chart p hpc).R} →
      f X = f p + B.ε → Morse.Strip.Foundations.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm X) = 0 →
      X ∈ (B.D.chart p hpc).χ '' (B.D.chart p hpc).rightModelSphere B.ε := by
    rintro _ ⟨y, hyR, rfl⟩ hfl hJ
    have hyR' : morseNorm n y < (B.D.chart p hpc).R := hyR
    rw [(B.D.chart p hpc).χ.left_inv ((B.D.chart p hpc).hsrc y hyR'.le)] at hJ
    rw [(B.D.chart p hpc).hnorm y hyR'.le] at hfl
    have hv : posPart (B.D.chart p hpc).hk y ≠ 0 :=
      Morse.Strip.Foundations.posPart_ne_zero_of_lt_nf _ (c := f p) (by rw [hfl]; linarith)
    have hu : negPart (B.D.chart p hpc).hk y = 0 := (Morse.Strip.Foundations.scaledNegativePart_eq_zero_iff _ hv).1 hJ
    have hn := Morse.Rearrangement.nf_sub_eq (B.D.chart p hpc).hk (f p) y
    rw [hfl, hu, norm_zero] at hn
    refine ⟨y, ⟨hu, ?_⟩, rfl⟩
    linarith
  have hfland : ∀ ζ, f ζ = B.c → f (B.D.flow T₂ ζ) = f p + B.ε := by
    intro ζ hζ
    rw [hlevel ζ T₂ (by rw [hζ]; constructor <;> linarith)
      (by rw [hζ, show B.c - T₂ = f p + B.ε by rw [hT₂]; ring, hpα]; constructor <;> linarith), hζ]
    rw [hT₂]; ring
  have hDzeroR : ∀ v, v ∈ B.D.sardDom p hqc B.ε B.c B.ε hpc →
      B.D.sardMap p hqc B.ε B.c B.ε hpc v = 0 →
      B.D.flow T₂ (z v) ∈ (B.D.chart p hpc).χ '' (B.D.chart p hpc).rightModelSphere B.ε := by
    rintro v ⟨hv0, hvL⟩ hS
    exact hright _ hvL (hfland _ (hfz v hv0)) hS
  obtain ⟨hw₁D, hw₁n, hw₁S⟩ := hw₁
  obtain ⟨hw₂D, hw₂n, hw₂S⟩ := hw₂
  have hw₁0 : w₁ ≠ 0 := hw₁D.1
  have hw₂0 : w₂ ≠ 0 := hw₂D.1
  have hx₁' : Ch.φ (whitneyPt (n - 1) (-1)) = z w₁ := hx₁
  have hx₂' : Ch.φ (whitneyPt (n - 1) 1) = z w₂ := hx₂
  have hcw : ∀ (σ : ℝ) (j : ℕ), 1 ≤ j → coordN (whitneyPt (n - 1) σ) j = 0 := by
    intro σ j hj
    unfold coordN whitneyPt
    split_ifs with h1 h2
    · simp at h2; omega
    · rfl
    · rfl
  have hcw0 : ∀ σ : ℝ, coordN (whitneyPt (n - 1) σ) 0 ^ 2 ≤ σ ^ 2 := by
    intro σ
    unfold coordN whitneyPt
    split_ifs with h1 h2
    · exact le_rfl
    · simp at h2
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hPdom : ∀ σ : ℝ, σ ^ 2 = 1 → whitneyPt (n - 1) σ ∈ whitneyDom (n - 1) η := by
    intro σ hσ
    refine ⟨?_, ?_, ?_⟩
    · rw [hcw σ 1 le_rfl]
      have := hcw0 σ
      nlinarith
    · rw [hcw σ 1 le_rfl]; linarith
    · intro j hj
      rw [hcw σ j (by omega), abs_zero]; exact hη
  have hP₁dom := hPdom (-1) (by norm_num)
  have hP₂dom := hPdom 1 (by norm_num)
  have hKU' : K ⊆ Ch.U := by rw [hU]; exact hKU
  have hP₁A : whitneyPt (n - 1) (-1) ∈ whitneyA (n - 1) ℓ :=
    (hA _ hP₁dom).1 (by rw [hx₁']; exact hLS w₁ hw₁0)
  have hP₂A : whitneyPt (n - 1) 1 ∈ whitneyA (n - 1) ℓ :=
    (hA _ hP₂dom).1 (by rw [hx₂']; exact hLS w₂ hw₂0)
  have hP₁B : whitneyPt (n - 1) (-1) ∈ whitneyB (n - 1) ℓ :=
    (hB _ hP₁dom).1 (by rw [hx₁']; exact hRS _ (hDzeroR w₁ hw₁D hw₁S))
  have hP₂B : whitneyPt (n - 1) 1 ∈ whitneyB (n - 1) ℓ :=
    (hB _ hP₂dom).1 (by rw [hx₂']; exact hRS _ (hDzeroR w₂ hw₂D hw₂S))
  have hP₁K : whitneyPt (n - 1) (-1) ∈ K := by
    by_contra h
    exact hH₁ _ hP₁A hP₁dom (by rw [hH₁K _ h]; exact hP₁B)
  have hP₂K : whitneyPt (n - 1) 1 ∈ K := by
    by_contra h
    exact hH₁ _ hP₂A hP₂dom (by rw [hH₁K _ h]; exact hP₂B)
  have hH₁KK : ∀ y ∈ K, H₁ y ∈ K := by
    intro y hy
    by_contra h
    have h' := hH₁K _ h
    rw [hH₁bij.1 h'] at h
    exact h hy
  have hmodel : ∀ x (hx : x ∈ B.crit) (y : Fin n → ℝ), morseNorm n y ^ 2 = 2 * B.ε →
      (B.D.chart x hx).χ y ∈ (B.D.chart x hx).χ '' {u | morseNorm n u < B.D.rm x hx} := by
    intro x hx y hy
    refine ⟨y, ?_, rfl⟩
    have h1 := B.hrm x hx
    have h2 := B.D.rm_pos x hx
    change morseNorm n y < B.D.rm x hx
    exact lt_of_pow_lt_pow_left₀ 2 h2.le (by rw [hy]; linarith)
  have hκ₁ : κ < T₁ := by
    by_contra h
    push Not at h
    refine Ch.avoid _ (by rw [hU]; exact hP₁dom) (-T₁) ⟨by linarith, by linarith⟩ q hqc ?_
    rw [hx₁', GradientLikeStrip.flow_neg_flow]
    exact hmodel q hqc _ ((B.D.chart q hqc).morseNorm_sq_of_mem_leftModelSphere
      ((B.D.chart q hqc).sphereParam_mem_leftModelSphere hε.le hw₁0))
  have hκ₂ : κ < T₂ := by
    by_contra h
    push Not at h
    refine Ch.avoid _ (by rw [hU]; exact hP₂dom) T₂ ⟨by linarith, h⟩ p hpc ?_
    rw [hx₂']
    obtain ⟨y, hy, hyeq⟩ := hDzeroR w₂ hw₂D hw₂S
    rw [← hyeq]
    exact hmodel p hpc y ((B.D.chart p hpc).morseNorm_sq_of_mem_rightModelSphere hy)
  have hκ := Ch.hκ
  have hsuppZ : ∀ x ∈ tsupport Z, f x ∈ Ioo (B.c - κ) (B.c + κ) := by
    intro x hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hZ.2.2.2.1 hx
    have hyc : f (Ch.φ y) = B.c := Ch.level y (hKU' hy)
    have hft := hlevel (Ch.φ y) t (by rw [hyc]; constructor <;> linarith)
      (by rw [hyc]; constructor <;> linarith [ht.1, ht.2, hpα, hqβ])
    change f (B.D.flow t (Ch.φ y)) ∈ Ioo (B.c - κ) (B.c + κ)
    rw [hft, hyc]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hfl1, hfl2⟩ := Ch.flow_of_realizes hfs hZ hKU' E hE
  have hbelow : ∀ u, f u ≤ B.c - κ → ∀ t, 0 ≤ t → E.flow t u = B.D.flow t u := by
    intro u hu t ht
    refine hfl1 u t fun s hs hsZ => ?_
    rw [min_eq_left ht, max_eq_right ht] at hs
    have h1 := GradientLikeStrip.f_flow_le (D := B.D) hfs u hs.1
    have h2 := hsuppZ _ hsZ
    linarith [h2.1]
  have habove : ∀ w, w ≠ 0 → E.flow (T₁ - κ) (x₁ w) = B.D.flow (-κ) (z w) := by
    intro w hw
    rw [hfl1 (x₁ w) (T₁ - κ) fun s hs hsZ => ?_]
    · change B.D.flow (T₁ - κ) (x₁ w) = B.D.flow (-κ) (B.D.flow T₁ (x₁ w))
      rw [GradientLikeStrip.flow_flow]; ring_nf
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
      have h1 := hlevel (x₁ w) s (by rw [hfx₁ w hw, hqβ]; constructor <;> linarith)
        (by rw [hfx₁ w hw]; constructor <;> linarith [hs.1, hs.2, hpα, hqβ])
      have h2 := hsuppZ _ hsZ
      rw [h1, hfx₁ w hw] at h2
      linarith [h2.2, hs.2]
  have hEsplit : ∀ w, E.flow T₂ (E.flow T₁ (x₁ w)) =
      E.flow (T₂ - κ) (E.flow (2 * κ) (E.flow (T₁ - κ) (x₁ w))) := by
    intro w
    simp only [GradientLikeStrip.flow_flow]
    ring_nf
  have hEout : ∀ w, w ≠ 0 → z w ∉ Ch.φ '' K →
      E.flow T₂ (E.flow T₁ (x₁ w)) = B.D.flow T₂ (z w) := by
    intro w hw hzK
    rw [hEsplit, habove w hw]
    have hlev' : f (B.D.flow (-κ) (z w)) = B.c + κ := by
      rw [hlevel (z w) (-κ) (by rw [hfz w hw]; constructor <;> linarith)
        (by rw [hfz w hw]; constructor <;> linarith [hpα, hqβ]), hfz w hw]; ring
    rw [hfl2 _ hlev' (by
      rintro ⟨_, ⟨y, hy, rfl⟩, hyz⟩
      exact hzK ⟨y, hy, B.D.flow_injective _ hyz⟩)]
    rw [GradientLikeStrip.flow_flow, show -κ + 2 * κ = κ by ring]
    have hlevκ : f (B.D.flow κ (z w)) = B.c - κ := by
      rw [hlevel (z w) κ (by rw [hfz w hw]; constructor <;> linarith)
        (by rw [hfz w hw]; constructor <;> linarith [hpα, hqβ]), hfz w hw]
    rw [hbelow _ hlevκ.le _ (by linarith), GradientLikeStrip.flow_flow]
    ring_nf
  have hEin : ∀ w, w ≠ 0 → ∀ y ∈ K, z w = Ch.φ y →
      E.flow T₂ (E.flow T₁ (x₁ w)) = B.D.flow T₂ (Ch.φ (H₁ y)) := by
    intro w hw y hy hzy
    rw [hEsplit, habove w hw, hzy, hZ.2.2.2.2 E hE y (hKU' hy)]
    have hyc : f (Ch.φ (H₁ y)) = B.c := Ch.level _ (hKU' (hH₁KK y hy))
    have hlevκ : f (B.D.flow κ (Ch.φ (H₁ y))) = B.c - κ := by
      rw [hlevel _ κ (by rw [hyc]; constructor <;> linarith)
        (by rw [hyc]; constructor <;> linarith [hpα, hqβ]), hyc]
    rw [hbelow _ hlevκ.le _ (by linarith), GradientLikeStrip.flow_flow]
    ring_nf
  have hAB : ∀ y, y ∈ whitneyA (n - 1) ℓ → y ∈ whitneyB (n - 1) ℓ →
      y = whitneyPt (n - 1) 1 ∨ y = whitneyPt (n - 1) (-1) := by
    rintro y ⟨hA1, hAj⟩ ⟨hB0, hBj⟩
    have hz : ∀ j, 1 ≤ j → coordN y j = 0 := by
      intro j hj
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · rw [show j = 1 by omega]; exact hA1
      · rcases Nat.lt_or_ge ℓ j with h3 | h3
        · exact hAj j (by omega)
        · exact hBj j h2 h3
    have hci : ∀ i : Fin (n - 1), coordN y i = y i := fun i => by simp [coordN, i.isLt]
    have h0 : coordN y 0 = 1 ∨ coordN y 0 = -1 := by
      rw [hA1] at hB0
      have : (coordN y 0 - 1) * (coordN y 0 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hgen : ∀ σ : ℝ, coordN y 0 = σ → y = whitneyPt (n - 1) σ := by
      intro σ hσ
      funext i
      simp only [whitneyPt]
      split_ifs with hi
      · rw [← hci i, hi, hσ]
      · rw [← hci i, hz i (by omega)]
    rcases h0 with h | h
    · exact Or.inl (hgen 1 h)
    · exact Or.inr (hgen (-1) h)
  have hzinj : ∀ v v', v ≠ 0 → v' ≠ 0 → ‖v‖ = 1 → ‖v'‖ = 1 → z v = z v' → v = v' := by
    intro v v' hv hv' hn hn' h
    have h1 : x₁ v = x₁ v' := B.D.flow_injective T₁ h
    have h2 : (B.D.chart q hqc).sphereParam B.ε v = (B.D.chart q hqc).sphereParam B.ε v' :=
      (B.D.chart q hqc).χ.injOn
        ((B.D.chart q hqc).hsrc _ ((B.D.chart q hqc).morseNorm_sphereParam_le hε.le hεR hv))
        ((B.D.chart q hqc).hsrc _ ((B.D.chart q hqc).morseNorm_sphereParam_le hε.le hεR hv')) h1
    have h3 := congrArg (negPart (B.D.chart q hqc).hk) h2
    rw [(B.D.chart q hqc).negPart_sphereParam, (B.D.chart q hqc).negPart_sphereParam] at h3
    have hs : 0 < Real.sqrt (2 * B.ε) := Real.sqrt_pos.2 (by linarith)
    have hE0 : 0 < ‖(B.D.chart q hqc).toE v‖ :=
      norm_pos_iff.2 ((B.D.chart q hqc).toE_ne_zero hv)
    have hE0' : 0 < ‖(B.D.chart q hqc).toE v'‖ :=
      norm_pos_iff.2 ((B.D.chart q hqc).toE_ne_zero hv')
    set A := Real.sqrt (2 * B.ε) / ‖(B.D.chart q hqc).toE v‖ with hAdef
    set A' := Real.sqrt (2 * B.ε) / ‖(B.D.chart q hqc).toE v'‖ with hA'def
    have hA0 : 0 < A := div_pos hs hE0
    have hA0' : 0 < A' := div_pos hs hE0'
    have h4 : (B.D.chart q hqc).toE v' = (B.D.chart q hqc).toE ((A / A') • v) := by
      have hmap : (B.D.chart q hqc).toE ((A / A') • v) =
          (A / A') • (B.D.chart q hqc).toE v :=
        (EuclideanSpace.equiv (Fin (B.D.chart q hqc).k) ℝ).symm.map_smul (A / A') v
      rw [hmap, div_eq_inv_mul, ← smul_smul, h3, smul_smul,
        inv_mul_cancel₀ hA0'.ne', one_smul]
    have h5 : v' = (A / A') • v :=
      (EuclideanSpace.equiv (Fin (B.D.chart q hqc).k) ℝ).symm.injective h4
    have h6 : A / A' = 1 := by
      have := congrArg norm h5
      rw [norm_smul, hn, hn', mul_one, Real.norm_eq_abs, abs_of_pos (div_pos hA0 hA0')] at this
      exact this.symm
    rw [h5, h6, one_smul]
  have hKc : IsClosed (Ch.φ '' K) := (hK.image_of_continuousOn (Ch.smooth.continuousOn.mono hKU')).isClosed
  set G : Set (Fin (B.D.chart q hqc).k → ℝ) := {v | v ≠ 0} ∩ z ⁻¹' (Ch.φ '' K)ᶜ with hGdef
  have hzc : ContinuousOn z {v | v ≠ 0} := by
    have h := (B.D.continuous_flow (-T₂)).comp_continuousOn
      (GradientLikeStrip.continuousOn_landing (D := B.D) (p := p) (c := B.c) (η := B.ε) hε.le hεR)
    refine h.congr fun v _ => ?_
    change B.D.flow T₁ (x₁ v) = B.D.flow (-T₂) (B.D.flow T₂ (z v))
    rw [GradientLikeStrip.flow_neg_flow]
  have hGo : IsOpen G := hzc.isOpen_inter_preimage isOpen_ne hKc.isOpen_compl
  set S := B.D.sardMap p hqc B.ε B.c B.ε hpc with hSdef
  set Dom := B.D.sardDom p hqc B.ε B.c B.ε hpc with hDomdef
  have hDomo : IsOpen Dom := GradientLikeStrip.isOpen_sardDom hε.le hεR
  set U₀ := Dom ∩ G with hU₀def
  have hU₀o : IsOpen U₀ := hDomo.inter hGo
  have hk : (E.chart q hqc).k = (B.D.chart q hqc).k := by rw [hEchart]
  have hl : (E.chart p hpc).k = (B.D.chart p hpc).k := by rw [hEchart]
  have hgenq : ∀ (d d' : MorseNormalChart I f q) (_ : d' = d) (hk : d'.k = d.k)
      (w : Fin d.k → ℝ), d'.χ (d'.sphereParam B.ε (w ∘ Fin.cast hk)) = d.χ (d.sphereParam B.ε w) ∧
        (w ∘ Fin.cast hk = 0 ↔ w = 0) := by
    intro d d' h hk w
    subst h
    exact ⟨rfl, Iff.rfl⟩
  have hgenp : ∀ (d d' : MorseNormalChart I f p) (_ : d' = d) (hl : d'.k = d.k) (X : M)
      (j : Fin d'.k), Morse.Strip.Foundations.scaledNegativePart d'.hk (d'.χ.symm X) j =
        Morse.Strip.Foundations.scaledNegativePart d.hk (d.χ.symm X) (Fin.cast hl j) := by
    intro d d' h hl X j
    subst h
    rfl
  have hball : (E.chart p hpc).χ '' {y | morseNorm n y < (E.chart p hpc).R} =
      (B.D.chart p hpc).χ '' {y | morseNorm n y < (B.D.chart p hpc).R} := by rw [hEchart]
  have hEland : ∀ w, E.landing p hqc B.ε B.c B.ε (w ∘ Fin.cast hk) =
      E.flow T₂ (E.flow T₁ (x₁ w)) := by
    intro w
    unfold GradientLikeStrip.landing
    rw [(hgenq _ _ (hEchart q hqc) hk w).1]
  have hE0 : ∀ w, (w ∘ Fin.cast hk = 0 ↔ w = 0) := fun w => (hgenq _ _ (hEchart q hqc) hk w).2
  have hEmap : ∀ w (j : Fin (E.chart p hpc).k),
      (E.sardMap p hqc B.ε B.c B.ε hpc (w ∘ Fin.cast hk)) j =
        Morse.Strip.Foundations.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm (E.flow T₂ (E.flow T₁ (x₁ w))))
          (Fin.cast hl j) := by
    intro w j
    unfold GradientLikeStrip.sardMap
    rw [hEland w]
    exact hgenp _ _ (hEchart p hpc) hl _ j
  have hEdom : ∀ w, w ∘ Fin.cast hk ∈ E.sardDom p hqc B.ε B.c B.ε hpc ↔
      w ≠ 0 ∧ E.flow T₂ (E.flow T₁ (x₁ w)) ∈
        (B.D.chart p hpc).χ '' {y | morseNorm n y < (B.D.chart p hpc).R} := by
    intro w
    change (w ∘ Fin.cast hk ≠ 0 ∧ E.landing p hqc B.ε B.c B.ε (w ∘ Fin.cast hk) ∈
        (E.chart p hpc).χ '' {y | morseNorm n y < (E.chart p hpc).R}) ↔ _
    rw [hEland w, hball, Ne, hE0 w]
  have hJzero : ∀ (X : M), (∀ j : Fin (E.chart p hpc).k,
      Morse.Strip.Foundations.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm X) (Fin.cast hl j) = 0) ↔
      Morse.Strip.Foundations.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm X) = 0 := by
    intro X
    constructor
    · intro h
      ext i
      have := h (Fin.cast hl.symm i)
      simpa using this
    · intro h j
      rw [h]; rfl
  have hagreeG : ∀ v ∈ G, (v ∈ Dom ↔ v ∘ Fin.cast hk ∈ E.sardDom p hqc B.ε B.c B.ε hpc) ∧
      ∀ j, (E.sardMap p hqc B.ε B.c B.ε hpc (v ∘ Fin.cast hk)) j = (S v) (Fin.cast hl j) := by
    rintro v ⟨hv0, hvK⟩
    have hL := hEout v hv0 hvK
    refine ⟨?_, fun j => ?_⟩
    · rw [hEdom v, hL]
      exact ⟨fun h => ⟨hv0, h.2⟩, fun h => ⟨hv0, h.2⟩⟩
    · rw [hEmap v j, hL]
      rfl
  have hSz : ∀ v ∈ G, (E.sardMap p hqc B.ε B.c B.ε hpc (v ∘ Fin.cast hk) = 0 ↔ S v = 0) := by
    intro v hv
    have h := (hagreeG v hv).2
    constructor
    · intro h0
      ext i
      have := h (Fin.cast hl.symm i)
      rw [h0] at this
      simpa using this.symm
    · intro h0
      ext j
      rw [h j, h0]
      rfl
  have hEG : ∀ v, v ∘ Fin.cast hk ∈ E.sardDom p hqc B.ε B.c B.ε hpc →
      E.sardMap p hqc B.ε B.c B.ε hpc (v ∘ Fin.cast hk) = 0 → v ∈ G := by
    intro v hvD hvS
    obtain ⟨hv0, hvL⟩ := (hEdom v).1 hvD
    refine ⟨hv0, fun hvK => ?_⟩
    obtain ⟨y, hy, hyz⟩ := hvK
    have hL := hEin v hv0 y hy hyz.symm
    have hJ : Morse.Strip.Foundations.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm
        (B.D.flow T₂ (Ch.φ (H₁ y)))) = 0 := by
      rw [← hJzero, ← hL]
      intro j
      rw [← hEmap v j, hvS]
      rfl
    have hH₁y := hH₁KK y hy
    have hmem := hright _ (hL ▸ hvL) (hfland _ (Ch.level _ (hKU' hH₁y))) hJ
    have hyA : y ∈ whitneyA (n - 1) ℓ := (hA y (hKU hy)).1 (by rw [hyz]; exact hLS v hv0)
    exact hH₁ y hyA (hKU hy) ((hB _ (hKU hH₁y)).1 (hRS _ hmem))
  have hcd := Morse.Handle.Middle.Configuration.congr_data hk hl hU₀o (S := S) (U := U₀)
    (S' := E.sardMap p hqc B.ε B.c B.ε hpc) (U' := E.sardDom p hqc B.ε B.c B.ε hpc)
    (fun w => ⟨fun h => ⟨(hagreeG w h.1.2).1.1 h.1.1, (hSz w h.1.2).2 h.2⟩,
      fun h => by
        have hG := hEG w h.1 h.2
        exact ⟨⟨(hagreeG w hG).1.2 h.1, hG⟩, (hSz w hG).1 h.2⟩⟩)
    (fun w hw _ => Filter.mem_of_superset (hU₀o.mem_nhds hw)
      (fun v hv => ⟨(hagreeG v hv.2).1.1 hv.1, (hagreeG v hv.2).2⟩))
  have hw₁Z : w₁ ∈ Morse.Handle.Middle.Configuration.zeros S Dom := ⟨hw₁D, hw₁n, hw₁S⟩
  have hw₂Z : w₂ ∈ Morse.Handle.Middle.Configuration.zeros S Dom := ⟨hw₂D, hw₂n, hw₂S⟩
  have hw₁K : z w₁ ∈ Ch.φ '' K := ⟨_, hP₁K, hx₁'⟩
  have hw₂K : z w₂ ∈ Ch.φ '' K := ⟨_, hP₂K, hx₂'⟩
  have hne : w₁ ≠ w₂ := by
    intro heq
    have h := hs₁
    rw [heq, hs₂] at h
    norm_num at h
  have hZset : Morse.Handle.Middle.Configuration.zeros S U₀ = Morse.Handle.Middle.Configuration.zeros S Dom \ {w₁, w₂} := by
    ext v
    constructor
    · rintro ⟨⟨hvD, hvG⟩, hvn, hvS⟩
      refine ⟨⟨hvD, hvn, hvS⟩, ?_⟩
      rintro (rfl | rfl)
      · exact hvG.2 hw₁K
      · exact hvG.2 hw₂K
    · rintro ⟨⟨hvD, hvn, hvS⟩, hvw⟩
      have hv0 : v ≠ 0 := hvD.1
      refine ⟨⟨hvD, hv0, fun hvK => ?_⟩, hvn, hvS⟩
      obtain ⟨y, hy, hyz⟩ := hvK
      have hyA : y ∈ whitneyA (n - 1) ℓ := (hA y (hKU hy)).1 (by rw [hyz]; exact hLS v hv0)
      have hyB : y ∈ whitneyB (n - 1) ℓ :=
        (hB y (hKU hy)).1 (by rw [hyz]; exact hRS _ (hDzeroR v hvD hvS))
      apply hvw
      rcases hAB y hyA hyB with rfl | rfl
      · right
        exact hzinj v w₂ hv0 hw₂0 hvn hw₂n (hyz.symm.trans hx₂')
      · left
        exact hzinj v w₁ hv0 hw₁0 hvn hw₁n (hyz.symm.trans hx₁')
  have hfin : (Morse.Handle.Middle.Configuration.zeros S Dom).Finite := B.sardZeros_finite hf hp hq htr
  have hdecomp : Morse.Handle.Middle.Configuration.zeros S Dom =
      insert w₁ (insert w₂ (Morse.Handle.Middle.Configuration.zeros S Dom \ {w₁, w₂})) := by
    ext v
    simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · intro hv
      by_cases h1 : v = w₁
      · exact Or.inl h1
      · by_cases h2 : v = w₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hv, by rintro (h | h) <;> contradiction⟩)
    · rintro (rfl | rfl | ⟨hv, -⟩)
      · exact hw₁Z
      · exact hw₂Z
      · exact hv
  have hfin' : (Morse.Handle.Middle.Configuration.zeros S Dom \ {w₁, w₂}).Finite := hfin.subset sdiff_subset
  have hn₂ : w₂ ∉ Morse.Handle.Middle.Configuration.zeros S Dom \ {w₁, w₂} := fun h => h.2 (Or.inr rfl)
  have hn₁ : w₁ ∉ insert w₂ (Morse.Handle.Middle.Configuration.zeros S Dom \ {w₁, w₂}) := by
    rintro (h | h)
    · exact hne h
    · exact h.2 (Or.inl rfl)
  obtain ⟨_, _, htr'⟩ := htr
  have htrS : Morse.Handle.Middle.Configuration.transverse S Dom := htr'
  change Morse.Handle.Middle.Configuration.transverse (E.sardMap p hqc B.ε B.c B.ε hpc) (E.sardDom p hqc B.ε B.c B.ε hpc) ∧
    Morse.Handle.Middle.Configuration.count (E.sardMap p hqc B.ε B.c B.ε hpc) (E.sardDom p hqc B.ε B.c B.ε hpc) =
      Morse.Handle.Middle.Configuration.count S Dom ∧
    (Morse.Handle.Middle.Configuration.zeros (E.sardMap p hqc B.ε B.c B.ε hpc) (E.sardDom p hqc B.ε B.c B.ε hpc)).ncard + 2 =
      (Morse.Handle.Middle.Configuration.zeros S Dom).ncard
  refine ⟨hcd.1.2 fun w hw hSw => htrS w hw.1 hSw, ?_, ?_⟩
  · rw [hcd.2.1]
    unfold Morse.Handle.Middle.Configuration.count
    rw [hZset]
    conv_rhs => rw [hdecomp, finsum_mem_insert _ hn₁ (hfin'.insert w₂), finsum_mem_insert _ hn₂ hfin']
    have h1 : Morse.Handle.Middle.Configuration.sign S w₁ = 1 := hs₁
    have h2 : Morse.Handle.Middle.Configuration.sign S w₂ = -1 := hs₂
    rw [h1, h2]
    ring
  · rw [hcd.2.2, hZset]
    conv_rhs => rw [hdecomp, Set.ncard_insert_of_notMem hn₁ (hfin'.insert w₂),
      Set.ncard_insert_of_notMem hn₂ hfin']

end BlockConfig

end DifferentialGeometry.Topology
end
