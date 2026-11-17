module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Topology.Manifold.AffineBallIsotopy
public import DifferentialGeometry.Topology.Manifold.PartialChartSupportedExtension
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.ConnectedInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

section Isotopy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
theorem interiorIsotopy_comp {Ψ₁ Ψ₂ : ℝ → Diffeomorph I I M M ∞}
    (h₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ₁ q.1 q.2))
    (h₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ₂ q.1 q.2))
    (h₁0 : Ψ₁ 0 = Diffeomorph.refl I M ∞) (h₂0 : Ψ₂ 0 = Diffeomorph.refl I M ∞)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁I : K₁ ⊆ I.interior M) (hK₂I : K₂ ⊆ I.interior M)
    (hfix₁ : ∀ t x, x ∉ K₁ → Ψ₁ t x = x) (hfix₂ : ∀ t x, x ∉ K₂ → Ψ₂ t x = x) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ((Ψ₁ q.1).trans (Ψ₂ q.1)) q.2) ∧
      (fun t => (Ψ₁ t).trans (Ψ₂ t)) 0 = Diffeomorph.refl I M ∞ ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M ∧
        ∀ t x, x ∉ K → ((Ψ₁ t).trans (Ψ₂ t)) x = x := by
  refine ⟨?_, ?_, K₁ ∪ K₂, hK₁.union hK₂, union_subset hK₁I hK₂I, ?_⟩
  · exact h₂.comp (contMDiff_fst.prodMk h₁)
  · apply Diffeomorph.ext
    intro x
    change Ψ₂ 0 (Ψ₁ 0 x) = x
    rw [h₁0, h₂0]
    rfl
  · intro t x hx
    change Ψ₂ t (Ψ₁ t x) = x
    rw [hfix₁ t x (fun h => hx (Or.inl h)), hfix₂ t x (fun h => hx (Or.inr h))]

omit [IsManifold I ∞ M] in
theorem exists_interiorIsotopy_translate_in_chart
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (hφI : ∀ y ∈ φ.target, I.IsInteriorPoint y)
    {a b : E} {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε < δ)
    (htube : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (a + t • (b - a)) δ ⊆ φ.source) :
    ∃ Ψ : ℝ → Diffeomorph I I M M ∞,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      Ψ 0 = Diffeomorph.refl I M ∞ ∧
      (∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M ∧ ∀ t x, x ∉ K → Ψ t x = x) ∧
      ∀ y ∈ closedBall a ε, Ψ 1 (φ y) = φ (y + (b - a)) := by
  classical
  obtain ⟨T, hT, hTi, hT0, hT1, K, hK, hKs, hTfix⟩ :=
    DifferentialGeometry.Analysis.exists_compact_isotopy_translate_of_tube hε hεδ htube
  let e := φ.symm.toOpenPartialHomeomorph
  have hKt : K ⊆ e.target := hKs
  obtain ⟨J, hJ, -, hJe, hKi, hKit, hJfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_extension_of_partial_chart_family e
      φ.contMDiffOn_invFun φ.contMDiffOn_toFun T hT hTi hK hKt hTfix
  refine ⟨J, hJ, ?_, ⟨e.symm '' K, hKi, fun y hy => hφI y (hKit hy), fun t x hx =>
    (hJfix t x hx).1⟩, ?_⟩
  · apply Diffeomorph.ext
    intro x
    rw [(hJe 0 x).1, hT0]
    by_cases hx : x ∈ e.source
    · change (if x ∈ e.source then e.symm (e x) else x) = x
      rw [ite_eq_left hx, e.left_inv hx]
    · exact ite_eq_right hx
  · intro y hy
    have hyS : y ∈ φ.source := htube 0 ⟨le_rfl, zero_le_one⟩
      (by simpa only [zero_smul, add_zero] using _root_.Metric.closedBall_subset_closedBall hεδ.le hy)
    have hφy : φ y ∈ e.source := φ.map_source hyS
    rw [(hJe 1 (φ y)).1]
    rw [show DifferentialGeometry.Topology.Manifold.extendChartById e (T 1) (φ y) =
      e.symm (T 1 (e (φ y))) from ite_eq_left hφy]
    change φ (T 1 (φ.symm (φ y))) = _
    have hi : φ.symm.toPartialEquiv (φ.toPartialEquiv y) = y := φ.left_inv hyS
    rw [hi, hT1 y hy]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem isInteriorPoint_imp_of_chart_moves [PreconnectedSpace M] {P : M → Prop}
    (hmove : ∀ (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (a b : E) (δ : ℝ), 0 < δ →
      (∀ y ∈ φ.target, I.IsInteriorPoint y) →
      (∀ t ∈ Icc (0 : ℝ) 1, closedBall (a + t • (b - a)) δ ⊆ φ.source) → P (φ a) → P (φ b))
    {q₀ : M} (hq₀ : I.IsInteriorPoint q₀) (h₀ : P q₀) {q : M} (hq : I.IsInteriorPoint q) :
    P q := by
  have hloc : ∀ p : M, I.IsInteriorPoint p → ∃ N : Set M, IsOpen N ∧ p ∈ N ∧
      ∀ p' ∈ N, (P p ↔ P p') := by
    intro p hp
    let φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).symm
    have hpS : p ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source :=
      (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ p).mpr hp
    let a₀ : E := DifferentialGeometry.Manifold.interiorChart I ∞ p p
    have ha₀ : a₀ ∈ φ.source :=
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_source hpS
    have hφa₀ : φ a₀ = p := (DifferentialGeometry.Manifold.interiorChart I ∞ p).left_inv hpS
    have hφI : ∀ y ∈ φ.target, I.IsInteriorPoint y := fun y hy =>
      DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source I ∞
        (by simp) hy
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp φ.open_source a₀ ha₀
    let r := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have htube : ∀ c d : E, c ∈ ball a₀ r → d ∈ ball a₀ r →
        ∀ t ∈ Icc (0 : ℝ) 1, closedBall (c + t • (d - c)) (r / 2) ⊆ φ.source := by
      intro c d hc hd t ht z hz
      apply hball
      have hct : dist (c + t • (d - c)) a₀ < r := by
        have hseg : c + t • (d - c) = (1 - t) • c + t • d := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [hseg]
        exact (convex_ball a₀ r) hc hd (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [mem_ball]
      calc dist z a₀ ≤ dist z (c + t • (d - c)) + dist (c + t • (d - c)) a₀ :=
            dist_triangle _ _ _
        _ < r / 2 + r := by
            have := mem_closedBall.mp hz
            linarith
        _ < r₀ := by simp only [r]; linarith
    refine ⟨φ '' ball a₀ r, φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      isOpen_ball (fun z hz => hball (_root_.Metric.ball_subset_ball (by simp only [r]; linarith) hz)),
      ⟨a₀, mem_ball_self hr, hφa₀⟩, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    have ha₀b : a₀ ∈ ball a₀ r := mem_ball_self hr
    constructor
    · intro hP
      rw [← hφa₀] at hP
      exact hmove φ a₀ d (r / 2) (half_pos hr) hφI (htube a₀ d ha₀b hd) hP
    · intro hP
      rw [← hφa₀]
      exact hmove φ d a₀ (r / 2) (half_pos hr) hφI (htube d a₀ hd ha₀b) hP
  choose N hNo hpN hNP using hloc
  let U : Set M := ⋃ (p : M) (hp : I.IsInteriorPoint p) (_ : P p), N p hp
  let V : Set M := ⋃ (p : M) (hp : I.IsInteriorPoint p) (_ : ¬ P p), N p hp
  have hU : IsOpen U := isOpen_iUnion fun p => isOpen_iUnion fun hp => isOpen_iUnion fun _ =>
    hNo p hp
  have hV : IsOpen V := isOpen_iUnion fun p => isOpen_iUnion fun hp => isOpen_iUnion fun _ =>
    hNo p hp
  have hcover : I.interior M ⊆ U ∪ V := by
    intro p hp
    by_cases hPp : P p
    · exact Or.inl (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, mem_iUnion.mpr ⟨hPp, hpN p hp⟩⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, mem_iUnion.mpr ⟨hPp, hpN p hp⟩⟩⟩)
  have hmemU : ∀ p ∈ U, P p := by
    intro p hpU
    obtain ⟨p₁, hp₁⟩ := mem_iUnion.mp hpU
    obtain ⟨hp₁I, hp₁'⟩ := mem_iUnion.mp hp₁
    obtain ⟨hP₁, hpN₁⟩ := mem_iUnion.mp hp₁'
    exact (hNP p₁ hp₁I p hpN₁).mp hP₁
  by_contra hPq
  have hqV : q ∈ V :=
    mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, mem_iUnion.mpr ⟨hPq, hpN q hq⟩⟩⟩
  have hq₀U : q₀ ∈ U :=
    mem_iUnion.mpr ⟨q₀, mem_iUnion.mpr ⟨hq₀, mem_iUnion.mpr ⟨h₀, hpN q₀ hq₀⟩⟩⟩
  obtain ⟨p, -, hpU, hpV⟩ :=
    DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior (I := I) (M := M)
      U V hU hV hcover ⟨q₀, hq₀, hq₀U⟩ ⟨q, hq, hqV⟩
  obtain ⟨p₂, hp₂⟩ := mem_iUnion.mp hpV
  obtain ⟨hp₂I, hp₂'⟩ := mem_iUnion.mp hp₂
  obtain ⟨hP₂, hpN₂⟩ := mem_iUnion.mp hp₂'
  exact hP₂ ((hNP p₂ hp₂I p hpN₂).mpr (hmemU p hpU))
end Isotopy

end DifferentialGeometry.Topology.Manifold
