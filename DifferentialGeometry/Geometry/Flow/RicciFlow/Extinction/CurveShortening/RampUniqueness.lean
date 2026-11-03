module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.RampContinuation
public import DifferentialGeometry.Topology.Connected.LocalContinuation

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

namespace ProductCurve

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem continuousOn_map {J : Set ℝ} {c : ProductCurve M} (hc : c.SmoothOn (I := I) J)
    (z : Surgery.Topology.Circle) : ContinuousOn (fun t : ℝ => c.map z t) J := by
  obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
  rw [← hx]
  have hmap : (fun t : ℝ => c.map (x : Surgery.Topology.Circle) t) =
      fun t : ℝ => (c.projection.lift x t, (c.y x t : Surgery.Topology.Circle)) := by
    funext t
    exact Prod.ext rfl (c.lift_eq x t).symm
  rw [hmap]
  refine ((CurveMap.time_slice_contMDiffOn c.projection J hc.1 x).continuousOn).prodMk ?_
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn
    ((hc.2.comp (by fun_prop : ContDiffOn ℝ ∞ (fun t : ℝ => (x, t)) J)
      (fun t ht => ⟨mem_univ x, ht⟩)).continuousOn)

end ProductCurve

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

def RampShortTimeUniqueness
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (s T : ℝ), a ≤ s → s < T → T ≤ b →
    ∀ c₁ c₂ : ProductCurve M,
      c₁.IsSolutionOn B.family.metric lambda (Icc s T) →
      c₂.IsSolutionOn B.family.metric lambda (Icc s T) →
      (∀ z, c₁.map z s = c₂.map z s) →
      ∃ δ > 0, ∀ z t, t ∈ Icc s (min T (s + δ)) → c₁.map z t = c₂.map z t

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem RampShortTimeUniqueness.of_localUniqueness
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ)
    (U : RampLocalUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda) :
    RampShortTimeUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda := by
  intro s T has hsT hTb c₁ c₂ hc₁ hc₂ h₀
  have hst : s + (T - s) = T := by ring
  exact ⟨T - s, by linarith,
    fun z t ht => U s T T has hsT hsT hTb hTb c₁ c₂ hc₁ hc₂ h₀ z t (by
      simpa only [hst, min_self] using ht)⟩

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem RampLocalUniqueness.of_shortTime
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ)
    (H : RampShortTimeUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda) :
    RampLocalUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda := by
  intro s t₁ t₂ has hs₁ hs₂ hb₁ hb₂ c₁ c₂ hc₁ hc₂ h₀
  let L := min t₁ t₂
  have hLt₁ : L ≤ t₁ := min_le_left t₁ t₂
  have hLt₂ : L ≤ t₂ := min_le_right t₁ t₂
  have hLb : L ≤ b := hLt₁.trans hb₁
  let F : ℝ → Surgery.Topology.Circle → M × Surgery.Topology.Circle := fun t z => c₁.map z t
  let G : ℝ → Surgery.Topology.Circle → M × Surgery.Topology.Circle := fun t z => c₂.map z t
  have hF : ContinuousOn F (Icc s L) := by
    apply continuousOn_pi.2
    intro z
    exact (ProductCurve.continuousOn_map hc₁.smooth z).mono
      (Icc_subset_Icc le_rfl hLt₁)
  have hG : ContinuousOn G (Icc s L) := by
    apply continuousOn_pi.2
    intro z
    exact (ProductCurve.continuousOn_map hc₂.smooth z).mono
      (Icc_subset_Icc le_rfl hLt₂)
  have hEq : EqOn F G (Icc s L) := by
    apply DifferentialGeometry.Topology.eqOn_Icc_of_local_eqOn_of_eq_at hF hG
    · funext z
      exact h₀ z
    · intro u hu heq
      have hsu : s ≤ u := hu.1
      have huL : u < L := hu.2
      obtain ⟨δ, hδ, hagree⟩ :=
        H u L (has.trans hsu) huL hLb c₁ c₂
          (hc₁.mono_Icc hsu hLt₁ huL) (hc₂.mono_Icc hsu hLt₂ huL)
          (fun z => congrFun heq z)
      refine ⟨δ, hδ, ?_⟩
      intro t ht
      funext z
      exact hagree z t ht
  intro z t ht
  have ht' : t ∈ Icc s L := ht
  exact congrFun (hEq ht') z

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
