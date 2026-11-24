module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis

theorem abs_derivWithin_parabolic_le {φ : ℝ → ℝ} {t Q C s : ℝ}
    (hQ : 0 < Q) (hC : 0 ≤ C)
    (hb : |derivWithin φ (Iic (t + s / Q)) (t + s / Q)| ≤ C * φ (t + s / Q) ^ 2) :
    |derivWithin (fun s' => Q⁻¹ * φ (t + s' / Q)) (Iic s) s| ≤
      C * (Q⁻¹ * φ (t + s / Q)) ^ 2 := by
  have htime : HasDerivAt (fun s' : ℝ => t + s' / Q) Q⁻¹ s := by
    have hh : HasDerivAt (fun s' : ℝ => s' / Q) (1 / Q) s := (hasDerivAt_id s).div_const Q
    rw [one_div] at hh
    exact hh.const_add t
  have hmaps : MapsTo (fun s' : ℝ => t + s' / Q) (Iic s) (Iic (t + s / Q)) := by
    intro s' hs'
    have : s' / Q ≤ s / Q := div_le_div_of_nonneg_right hs' hQ.le
    change t + s' / Q ≤ t + s / Q
    linarith
  by_cases hd : DifferentiableWithinAt ℝ φ (Iic (t + s / Q)) (t + s / Q)
  · have hcomp : HasDerivWithinAt (fun s' : ℝ => φ (t + s' / Q))
        (derivWithin φ (Iic (t + s / Q)) (t + s / Q) * Q⁻¹) (Iic s) s :=
      hd.hasDerivWithinAt.comp_of_eq s htime.hasDerivWithinAt hmaps rfl
    rw [((hcomp.const_mul Q⁻¹).derivWithin (uniqueDiffWithinAt_Iic s))]
    have hQi : 0 < Q⁻¹ := inv_pos.mpr hQ
    rw [abs_mul, abs_mul, abs_of_pos hQi]
    calc Q⁻¹ * (|derivWithin φ (Iic (t + s / Q)) (t + s / Q)| * Q⁻¹)
        ≤ Q⁻¹ * (C * φ (t + s / Q) ^ 2 * Q⁻¹) := by gcongr
      _ = C * (Q⁻¹ * φ (t + s / Q)) ^ 2 := by ring
  · have hnd : ¬ DifferentiableWithinAt ℝ (fun s' => Q⁻¹ * φ (t + s' / Q)) (Iic s) s := by
      intro hg
      apply hd
      have hback : HasDerivAt (fun v : ℝ => (v - t) * Q) Q (t + s / Q) := by
        simpa using ((hasDerivAt_id (t + s / Q)).sub_const t).mul_const Q
      have hmaps' : MapsTo (fun v : ℝ => (v - t) * Q) (Iic (t + s / Q)) (Iic s) := by
        intro v hv
        have hv' : v - t ≤ s / Q := by change v ≤ t + s / Q at hv; linarith
        change (v - t) * Q ≤ s
        calc (v - t) * Q ≤ s / Q * Q := mul_le_mul_of_nonneg_right hv' hQ.le
          _ = s := div_mul_cancel₀ s hQ.ne'
      have hpt : (t + s / Q - t) * Q = s := by field_simp; ring
      have hg' : DifferentiableWithinAt ℝ (fun s' => Q⁻¹ * φ (t + s' / Q)) (Iic s)
          ((t + s / Q - t) * Q) := by rw [hpt]; exact hg
      have h1 : DifferentiableWithinAt ℝ
          (fun v => Q * (Q⁻¹ * φ (t + (v - t) * Q / Q))) (Iic (t + s / Q)) (t + s / Q) :=
        (hg'.comp (t + s / Q) hback.differentiableAt.differentiableWithinAt hmaps').const_mul Q
      have key : ∀ v, Q * (Q⁻¹ * φ (t + (v - t) * Q / Q)) = φ v := fun v => by
        rw [mul_div_cancel_right₀ _ hQ.ne', add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hQ.ne',
          one_mul]
      exact h1.congr (fun v _ => (key v).symm) (key _).symm
    rw [derivWithin_zero_of_not_differentiableWithinAt hnd, abs_zero]
    positivity

theorem norm_lt_one_of_inner_fderiv_pos
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2)} {η : ℝ}
    (hd : ∀ s ∈ Ioo (-η) η, DifferentiableAt ℝ G (z, s))
    (hpos : ∀ s ∈ Ioo (-η) η, 0 < inner ℝ (G (z, s)) (fderiv ℝ G (z, s) (0, 1)))
    (h0 : ‖G (z, 0)‖ = 1) {s : ℝ} (hs : s ∈ Ioo (-η) 0) : ‖G (z, s)‖ < 1 := by
  have hη : 0 < η := by linarith [hs.1, hs.2]
  have hder : ∀ x ∈ Ioo (-η) η, HasDerivAt (fun s : ℝ => ‖G (z, s)‖ ^ 2)
      (2 * inner ℝ (G (z, x)) (fderiv ℝ G (z, x) (0, 1))) x := by
    intro x hx
    have h1 : HasFDerivAt (fun s : ℝ => ‖G (z, s)‖ ^ 2)
        (2 • (innerSL ℝ (G (z, x))).comp ((fderiv ℝ G (z, x)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) x :=
      ((hd x hx).hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x)).norm_sq
    have h2 := h1.hasDerivAt
    have h3 : (2 • (innerSL ℝ (G (z, x))).comp ((fderiv ℝ G (z, x)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) (1 : ℝ) =
        2 * inner ℝ (G (z, x)) (fderiv ℝ G (z, x) (0, 1)) := by
      change (2 : ℕ) • inner ℝ (G (z, x)) (fderiv ℝ G (z, x) (0, 1)) = _
      rw [two_nsmul]
      ring
    rwa [h3] at h2
  have hmono : StrictMonoOn (fun s : ℝ => ‖G (z, s)‖ ^ 2) (Ioo (-η) η) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-η) η)
    · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hder x hx).deriv]
      exact mul_pos two_pos (hpos x hx)
  have hlt := hmono ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith, hη⟩ hs.2
  simp only [h0, one_pow] at hlt
  have := norm_nonneg (G (z, s))
  nlinarith

theorem hasDerivAt_section {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (fun y => f (p, y)) (fderiv ℝ f (p, x) (0, 1)) x := by
  have hd : DifferentiableAt ℝ f (p, x) := hf.differentiable (by simp) _
  have hs : HasDerivAt (fun y : ℝ => (p, y)) ((0 : ℝ × ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x p).prodMk (hasDerivAt_id x)
  exact hd.hasFDerivAt.comp_hasDerivAt x hs

theorem deriv_section {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) (x : ℝ) :
    deriv (fun y => f (p, y)) x = fderiv ℝ f (p, x) (0, 1) :=
  (hasDerivAt_section hf p x).deriv

end DifferentialGeometry.Analysis
end

section AffineLineSecond

noncomputable section

namespace DifferentialGeometry.Analysis

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem deriv_deriv_comp_affine_line
    {f : E → F} {y v : E} {t : 𝕜}
    (hf : ContDiffAt 𝕜 2 f (y + t • v)) :
    deriv (deriv (fun r : 𝕜 => f (y + r • v))) t =
      iteratedFDeriv 𝕜 2 f (y + t • v) ![v, v] := by
  have hline (r : 𝕜) : HasDerivAt (fun s : 𝕜 => y + s • v) v r := by
    have h :=
      HasDerivAt.add (hasDerivAt_const r y) ((hasDerivAt_id r).smul_const v)
    simp only [id_eq, one_smul, zero_add] at h
    have heq : ((fun _ : 𝕜 => y) + fun s : 𝕜 => s • v) =
        (fun s : 𝕜 => y + s • v) := by
      funext s
      rfl
    rw [heq] at h
    exact h
  have hlineDeriv : deriv (fun s : 𝕜 => y + s • v) = fun _ => v :=
    funext fun r => (hline r).deriv
  have hlineSecond : iteratedDeriv 2 (fun s : 𝕜 => y + s • v) t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hlineDeriv]
    exact deriv_const t v
  have hlineSmooth : ContDiffAt 𝕜 2 (fun r : 𝕜 => y + r • v) t := by
    simpa only [id_eq] using contDiffAt_const.add (contDiffAt_id.smul_const v)
  have htuple : (fun _ : Fin 2 => v) = ![v, v] :=
    funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have hcomp := iteratedDeriv_vcomp_two hf hlineSmooth
  calc
    deriv (deriv (fun r : 𝕜 => f (y + r • v))) t =
        iteratedDeriv 2 (f ∘ fun r : 𝕜 => y + r • v) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      rfl
    _ = iteratedFDeriv 𝕜 2 f (y + t • v) (fun _ => deriv
          (fun r : 𝕜 => y + r • v) t) +
        fderiv 𝕜 f (y + t • v) (iteratedDeriv 2 (fun r : 𝕜 => y + r • v) t) := hcomp
    _ = iteratedFDeriv 𝕜 2 f (y + t • v) ![v, v] := by
      rw [hlineDeriv, hlineSecond]
      simp only [map_zero, add_zero, htuple]

end DifferentialGeometry.Analysis
end
end AffineLineSecond

section Diagonal

namespace DifferentialGeometry.Analysis

theorem deriv_diagonal {F : ℝ × ℝ → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (t, t)) :
    deriv (fun s => F (s, s)) t =
      deriv (fun s => F (s, t)) t + deriv (fun s => F (t, s)) t := by
  have hd := hF.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, s)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t))
  have hl := hF.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, t)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t t))
  have hr := hF.hasFDerivAt.comp_hasDerivAt (f := fun s => (t, s)) t
    ((hasDerivAt_const t t).prodMk (hasDerivAt_id t))
  dsimp only [Function.comp_def] at hd hl hr
  rw [hd.deriv, hl.deriv, hr.deriv, show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp,
    map_add]

end DifferentialGeometry.Analysis

section

open Set Filter

namespace DifferentialGeometry.Analysis

theorem derivWithin_diagonal {F : ℝ × ℝ → ℝ} {T : Set ℝ} {t : ℝ}
    (hT : UniqueDiffWithinAt ℝ T t) (ht : t ∈ T)
    (hF : DifferentiableWithinAt ℝ F (T ×ˢ T) (t, t)) :
    derivWithin (fun s => F (s, s)) T t =
      derivWithin (fun s => F (s, t)) T t + derivWithin (fun s => F (t, s)) T t := by
  have hd := hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, s)) t
    (((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt (s := T))
    (fun s hs => ⟨hs, hs⟩)
  have hl := hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, t)) t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t t)).hasDerivWithinAt (s := T))
    (fun s hs => ⟨hs, ht⟩)
  have hr := hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (t, s)) t
    (((hasDerivAt_const t t).prodMk (hasDerivAt_id t)).hasDerivWithinAt (s := T))
    (fun s hs => ⟨ht, hs⟩)
  dsimp only [Function.comp_def] at hd hl hr
  rw [hd.derivWithin hT, hl.derivWithin hT, hr.derivWithin hT,
    show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp, map_add]

end DifferentialGeometry.Analysis

end
end Diagonal

section ClosedInterval

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_Icc_endpoints_of_tendsto_deriv
    {f : ℝ → E} {a b : ℝ} {La Lb : E} (hab : a < b)
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hfa : ContinuousWithinAt f (Ioo a b) a)
    (hfb : ContinuousWithinAt f (Ioo a b) b)
    (hla : Tendsto (deriv f) (𝓝[>] a) (𝓝 La))
    (hlb : Tendsto (deriv f) (𝓝[<] b) (𝓝 Lb)) :
    HasDerivWithinAt f La (Icc a b) a ∧ HasDerivWithinAt f Lb (Icc a b) b := by
  constructor
  · exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hfa
      (Ioo_mem_nhdsGT hab) hla).mono Icc_subset_Ici_self
  · exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hfb
      (Ioo_mem_nhdsLT hab) hlb).mono Icc_subset_Iic_self


theorem derivWithin_abs_Icc_inter_Iic_ne_derivWithin_abs_Icc :
    derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0) 0 ≠
      derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 := by
  have hset : Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0 = Set.Icc (-1 : ℝ) 0 := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, h2⟩
  have hleft : derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0) 0 = -1 := by
    rw [hset]
    have hder : HasDerivWithinAt (fun s : ℝ => |s|) (-1) (Set.Icc (-1 : ℝ) 0) 0 :=
      (hasDerivWithinAt_neg (0 : ℝ) (Set.Icc (-1 : ℝ) 0)).congr_of_mem
        (fun s hs => abs_of_nonpos hs.2) ⟨by norm_num, le_rfl⟩
    exact hder.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩)
  have hright : derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 = 0 := by
    have hnot : ¬ DifferentiableWithinAt ℝ (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 :=
      fun hd => not_differentiableAt_abs_zero
        (hd.differentiableAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
    rw [derivWithin_zero_of_not_differentiableWithinAt hnot]
  rw [hleft, hright]
  norm_num

theorem derivWithin_id_closedOpen_leftEndpoint (T : ℝ) (hT : 0 < T) :
    derivWithin (fun s : ℝ => s) ((DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iic 0) 0 =
        0 ∧
      derivWithin (fun s : ℝ => s) (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT).carrier 0 = 1 := by
  refine ⟨DifferentialGeometry.Geometry.Curvature.derivWithin_closedOpen_inter_Iic_leftEndpoint (fun s : ℝ => s) hT, ?_⟩
  exact ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ico (0 : ℝ) T 0 ⟨le_rfl, hT⟩)

theorem not_forall_derivWithin_inter_Iic_eq :
    ¬ (∀ (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ), derivWithin f (s ∩ Set.Iic t) t = derivWithin f s t) :=
  fun h => derivWithin_abs_Icc_inter_Iic_ne_derivWithin_abs_Icc
    (h (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0)
end DifferentialGeometry.Analysis
end ClosedInterval
