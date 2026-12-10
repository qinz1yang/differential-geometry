module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve.IsSolutionOn

end ProductCurve.IsSolutionOn

namespace ProductCurve.IsRampOn

end ProductCurve.IsRampOn

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

structure RampUniformExtension
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) where
  localTime : ℝ
  local_time_pos : 0 < localTime
  exists_from_start : ∀ c₀ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c₀.SmoothOn (I := I) {a} →
    c₀.IsRampOn B.family.metric lambda {a} →
    ∃ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      c.IsSolutionOn B.family.metric lambda (Icc a (a + localTime)) ∧
      c.IsRampOn B.family.metric lambda (Icc a (a + localTime)) ∧
      (∀ z, c.map z a = c₀.map z a) ∧
      ∀ x t, t ∈ Icc a (min b (a + localTime)) →
        c.curvature B.family.metric lambda x t ≤
          c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t
  extend : ∀ (T : ℝ) (c c₀ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M),
    a ≤ T → T < b → c₀.SmoothOn (I := I) {a} →
    c₀.IsRampOn B.family.metric lambda {a} →
    (∀ z, c.map z a = c₀.map z a) →
    c.IsSolutionOn B.family.metric lambda (Icc a T) →
    c.IsRampOn B.family.metric lambda (Icc a T) →
    (∀ x t, t ∈ Icc a T →
      c.curvature B.family.metric lambda x t ≤
        c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t) →
    ∃ c' : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      c'.IsSolutionOn B.family.metric lambda (Icc a (T + localTime)) ∧
      c'.IsRampOn B.family.metric lambda (Icc a (T + localTime)) ∧
      (∀ z t, t ∈ Icc a T → c'.map z t = c.map z t) ∧
      ∀ x t, t ∈ Icc a (min b (T + localTime)) →
        c'.curvature B.family.metric lambda x t ≤
          c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t

def RampLocalUniqueness
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (s t₁ t₂ : ℝ), a ≤ s → s < t₁ → s < t₂ → t₁ ≤ b → t₂ ≤ b →
    ∀ c₁ c₂ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      c₁.IsSolutionOn B.family.metric lambda (Icc s t₁) →
      c₂.IsSolutionOn B.family.metric lambda (Icc s t₂) →
      (∀ z, c₁.map z s = c₂.map z s) →
      ∀ z t, t ∈ Icc s (min t₁ t₂) → c₁.map z t = c₂.map z t

namespace RampExistenceInput

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem of_uniformExtension_and_localUniqueness
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ)
    (H : RampUniformExtension (I := I) (M := M) (D := D) (a := a) (b := b) B lambda)
    (U : RampLocalUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda) :
    RampExistenceInput (I := I) (M := M) (D := D) (a := a) (b := b) B lambda := by
  refine ⟨?_, ?_⟩
  · intro c₀ hsmooth hramp₀
    have hτ : 0 < H.localTime := H.local_time_pos
    have key : ∀ n : ℕ, 1 ≤ n → ∃ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
        c.IsSolutionOn B.family.metric lambda (Icc a (min b (a + (n : ℝ) * H.localTime))) ∧
        c.IsRampOn B.family.metric lambda (Icc a (min b (a + (n : ℝ) * H.localTime))) ∧
        (∀ z, c.map z a = c₀.map z a) ∧
        ∀ x t, t ∈ Icc a (min b (a + (n : ℝ) * H.localTime)) →
          c.curvature B.family.metric lambda x t ≤
            c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        obtain ⟨c, hsol, hramp, hdat, hcurv⟩ := H.exists_from_start c₀ hsmooth hramp₀
        have hgoal : min b (a + ((1 : ℕ) : ℝ) * H.localTime) = min b (a + H.localTime) := by
          norm_num
        rw [hgoal]
        exact ⟨c,
          DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.IsSolutionOn.mono_Icc le_rfl (min_le_right _ _)
            (lt_min B.lt (by linarith)) hsol,
          hramp.mono (Icc_subset_Icc le_rfl (min_le_right _ _)),
          hdat,
          hcurv⟩
      | succ n hn ih =>
        obtain ⟨c, hsol, hramp, hdat, hcurv⟩ := ih
        by_cases hb : min b (a + (n : ℝ) * H.localTime) = b
        · have hnext : min b (a + (((n + 1 : ℕ) : ℝ)) * H.localTime) =
              min b (a + (n : ℝ) * H.localTime) := by
            have hge : b ≤ a + (n : ℝ) * H.localTime := min_eq_left_iff.mp hb
            have hcast : a + (((n + 1 : ℕ) : ℝ)) * H.localTime =
                a + (n : ℝ) * H.localTime + H.localTime := by
              push_cast
              ring
            rw [hcast, min_eq_left (by linarith), hb]
          refine ⟨c, ?_, ?_, hdat, ?_⟩
          · rw [hnext]; exact hsol
          · rw [hnext]; exact hramp
          · intro x t ht
            rw [hnext] at ht
            exact hcurv x t ht
        · have hlt : min b (a + (n : ℝ) * H.localTime) < b :=
            lt_of_le_of_ne (min_le_left _ _) hb
          have hnonneg : (0 : ℝ) ≤ (n : ℝ) * H.localTime :=
            mul_nonneg (Nat.cast_nonneg n) hτ.le
          have hle : a ≤ min b (a + (n : ℝ) * H.localTime) := le_min B.lt.le (by linarith)
          have heq : min b (a + (n : ℝ) * H.localTime) = a + (n : ℝ) * H.localTime :=
            min_eq_right_of_lt (lt_of_not_ge fun hxb => by
              rw [min_eq_left hxb] at hlt
              exact absurd hlt (lt_irrefl b))
          obtain ⟨c', hsol', hramp', hagree, hcurv'⟩ :=
            H.extend (min b (a + (n : ℝ) * H.localTime)) c c₀ hle hlt hsmooth hramp₀
              hdat hsol hramp hcurv
          have hnext : min b (min b (a + (n : ℝ) * H.localTime) + H.localTime) =
              min b (a + (((n + 1 : ℕ) : ℝ)) * H.localTime) := by
            rw [heq]
            congr 1
            push_cast
            ring
          have hle' : min b (a + (((n + 1 : ℕ) : ℝ)) * H.localTime) ≤
              min b (a + (n : ℝ) * H.localTime) + H.localTime := by
            rw [← hnext]
            exact min_le_right _ _
          have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * H.localTime :=
            mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hτ
          refine ⟨c',
            DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.IsSolutionOn.mono_Icc le_rfl hle' (lt_min B.lt (by linarith)) hsol',
            hramp'.mono (Icc_subset_Icc le_rfl hle'), ?_, ?_⟩
          · intro z
            rw [hagree z a ⟨le_rfl, hle⟩]
            exact hdat z
          · intro x t ht
            rw [← hnext] at ht
            exact hcurv' x t ht
    obtain ⟨c, hsol, hramp, hdat, hcurv⟩ :=
      key (Nat.ceil ((b - a) / H.localTime))
        (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (sub_pos.mpr B.lt) hτ)))
    have hmul : (b - a) / H.localTime ≤ (Nat.ceil ((b - a) / H.localTime) : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ hτ] at hmul
    have hmin : min b (a + (Nat.ceil ((b - a) / H.localTime) : ℝ) * H.localTime) = b :=
      min_eq_left (by linarith [hmul])
    rw [hmin] at hsol hramp hcurv
    exact ⟨c, hsol, hramp, hdat, hcurv⟩
  · intro c₀ c d hc hd hc₀ hd₀ z t ht
    exact (U a b b le_rfl B.lt B.lt le_rfl le_rfl c d hc hd
      (fun z => by rw [hc₀ z, hd₀ z]) z t (by simpa using ht)).symm

end RampExistenceInput

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
