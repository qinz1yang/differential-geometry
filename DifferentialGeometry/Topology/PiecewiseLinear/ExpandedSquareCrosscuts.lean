module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Topology.LocalAtTarget
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleFourPoints
public import DifferentialGeometry.Topology.PiecewiseLinear.CollaredCylinderFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.CollaredFillingCylinderSquare
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralAnnulusLevels

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem square_shell_top_frontier {c : ℝ} (hc : 0 ≤ c) :
    (fun p : ℝ × ℝ => squareShellFlatten c (p, c)) ''
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
        frontier (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) := by
  let η := fun t : ℝ => (1 + 2 * c) * t + -c
  have hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) (Icc (-c) (1 + c)) :=
    isPLHomeomorphOn_mul_add_Icc (by linarith) (by ring) (by ring)
  have htop (x : ℝ) (hx : 0 ≤ x) : squareShellScalar c x c = η x := by
    unfold squareShellScalar
    rw [max_eq_right (by nlinarith [mul_nonneg hc hx])]
    dsimp only [η]
    ring
  have heq : EqOn (fun p : ℝ × ℝ => squareShellFlatten c (p, c))
      (Prod.map η η) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    intro p hp
    have hp' := (isClosed_Icc.prod isClosed_Icc).frontier_subset hp
    exact Prod.ext (htop p.1 hp'.1.1) (htop p.2 hp'.2.1)
  exact (image_congr heq).trans ((hη.prodMap hη).image_frontier rfl
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc))

theorem IsCylindricalDiagram.frontier_eq_top_collar
    {R V : Set (EuclideanSpace ℝ (Fin 3))}
    {g H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    (hH : IsCylindricalDiagram H (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) V)
    (hc : 0 < c)
    (hfront : frontier R = g ''
      (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1))
    (hshell : ∀ p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ∀ s ∈ Icc (0 : ℝ) 1, H (squareShellFlatten c (p, c), s) = ρ (g (p, s), c)) :
    frontier V = ρ '' (frontier R ×ˢ {c}) := by
  have hbase : IsPLBall 2 (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) :=
    isPLBall_two_prod (isPLBall_Icc (by linarith)) (isPLBall_Icc (by linarith))
  rw [hH.frontier_eq_image_base_frontier hbase (by simp) (by simp)]
  apply Subset.antisymm
  · rintro _ ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (square_shell_top_frontier hc.le).symm.subset hq
    exact ⟨(g (p, s), c), ⟨hfront.symm.subset ⟨(p, s), ⟨hp, hs⟩, rfl⟩, rfl⟩,
      (hshell p hp s hs).symm⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    change t = c at ht
    subst t
    obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hfront.subset hx
    exact ⟨(squareShellFlatten c (p, c), s),
      ⟨(square_shell_top_frontier hc.le).subset (mem_image_of_mem _ hp), hs⟩,
      hshell p hp s hs⟩

theorem inter_frontier_of_image_trace
    {E M : Type*} [TopologicalSpace E] {u : E → M} {P V X K : Set E} {A : Set M}
    (hu : InjOn u P) (hV : IsClosed V) (hVP : V ⊆ P) (hXP : X ⊆ P) (hKP : K ⊆ P)
    (hX : u '' X = u '' V ∩ A) (hK : u '' K = u '' frontier V ∩ A) :
    X ∩ frontier V = K := by
  apply (hu.image_eq_image_iff (inter_subset_left.trans hXP) hKP).mp
  rw [hu.image_inter hXP (hV.frontier_subset.trans hVP), hX, hK]
  ext y
  have hs : u '' frontier V ⊆ u '' V := image_mono hV.frontier_subset
  simp only [mem_inter_iff]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLHomeomorphOn_square_shell_path {c : ℝ} (hc : 0 < c)
    {γ : ℝ → ℝ × ℝ} (hγ : IsPiecewiseAffineOn γ (Icc 0 c))
    (hγbd : MapsTo γ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :
    let η := fun t : ℝ => squareShellFlatten c (γ t, t)
    IsPLHomeomorphOn η (Icc 0 c) (η '' Icc 0 c) ∧
      η '' Icc 0 c ⊆ Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c) ∧
      η 0 = γ 0 ∧
      (η '' Icc 0 c) ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = {γ 0} ∧
      (η '' Icc 0 c) ∩ frontier (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) = {η c} := by
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let η := fun t : ℝ => squareShellFlatten c (γ t, t)
  have hσ := isPLHomeomorphOn_squareShellFlatten hc
  have hγQ (t) (ht : t ∈ Icc (0 : ℝ) c) : γ t ∈ Q :=
    (isClosed_Icc.prod isClosed_Icc).frontier_subset (hγbd ht)
  have hgraph : IsPiecewiseAffineOn (fun t : ℝ => (γ t, t)) (Icc 0 c) :=
    hγ.prod_mk isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn
  have hηpa : IsPiecewiseAffineOn η (Icc 0 c) := by
    simpa only [η, Function.comp_def, preimage_univ, inter_univ] using
      (isPiecewiseAffineOn_squareShellFlatten c).comp hgraph
  have hηinj : InjOn η (Icc 0 c) := by
    intro s hs t ht heq
    exact congrArg Prod.snd (hσ.bijOn.injOn
      (Or.inr ⟨hγbd hs, hs⟩) (Or.inr ⟨hγbd ht, ht⟩) heq)
  have hzero : η 0 = γ 0 :=
    square_shell_flatten_zero hc.le (hγQ 0 ⟨le_rfl, hc.le⟩)
  refine ⟨isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hηpa hηinj.bijOn_image,
    ?_, hzero, ?_, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact hσ.bijOn.mapsTo (Or.inr ⟨hγbd ht, ht⟩)
  · apply Subset.antisymm
    · rintro y ⟨⟨t, ht, rfl⟩, hy⟩
      have heq : squareShellFlatten c (γ t, t) =
          squareShellFlatten c (η t, 0) :=
        (square_shell_flatten_zero hc.le hy).symm
      have ht0 : t = 0 := congrArg Prod.snd
        (hσ.bijOn.injOn (Or.inr ⟨hγbd ht, ht⟩)
          (show (η t, (0 : ℝ)) ∈ Q ×ˢ {0} ∪ frontier Q ×ˢ Icc 0 c from
            Or.inl ⟨hy, rfl⟩) heq)
      exact (congrArg η ht0).trans hzero
    · intro y hy
      have hy0 : y = γ 0 := hy
      rw [hy0]
      exact ⟨⟨0, ⟨le_rfl, hc.le⟩, hzero⟩, hγQ 0 ⟨le_rfl, hc.le⟩⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨t, ht, rfl⟩, hy⟩
      obtain ⟨p, hp, heq⟩ := (square_shell_top_frontier hc.le).symm.subset hy
      have htc : t = c := congrArg Prod.snd
        (hσ.bijOn.injOn (Or.inr ⟨hγbd ht, ht⟩)
          (Or.inr ⟨hp, hc.le, le_rfl⟩) heq.symm)
      exact congrArg η htc
    · intro y hy
      have hyc : y = η c := hy
      rw [hyc]
      exact ⟨mem_image_of_mem η ⟨hc.le, le_rfl⟩,
        (square_shell_top_frontier hc.le).subset
          ⟨γ c, hγbd ⟨hc.le, le_rfl⟩, rfl⟩⟩

theorem square_shell_path_inter_of_pointwise_ne {c : ℝ} (hc : 0 < c)
    {γ δ : ℝ → ℝ × ℝ}
    (hγ : MapsTo γ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hδ : MapsTo δ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hzero : γ 0 = δ 0) (hne : ∀ t ∈ Ioc (0 : ℝ) c, γ t ≠ δ t) :
    (fun t : ℝ => squareShellFlatten c (γ t, t)) '' Icc 0 c ∩
      (fun t : ℝ => squareShellFlatten c (δ t, t)) '' Icc 0 c = {γ 0} := by
  have hσ := isPLHomeomorphOn_squareShellFlatten hc
  have hγ0 : γ 0 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (isClosed_Icc.prod isClosed_Icc).frontier_subset (hγ ⟨le_rfl, hc.le⟩)
  have hz := square_shell_flatten_zero hc.le hγ0
  apply Subset.antisymm
  · rintro y ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
    have heq := hσ.bijOn.injOn (Or.inr ⟨hγ hs, hs⟩) (Or.inr ⟨hδ ht, ht⟩)
      (hsy.trans hty.symm)
    have hst : s = t := congrArg Prod.snd heq
    have heq' : γ s = δ s := by simpa only [hst] using congrArg Prod.fst heq
    have hs0 : s = 0 := le_antisymm (not_lt.mp fun h => hne s ⟨h, hs.2⟩ heq') hs.1
    exact hsy.symm.trans (hs0 ▸ hz)
  · intro y hy
    have hy0 : y = γ 0 := hy
    rw [hy0]
    exact ⟨⟨0, ⟨le_rfl, hc.le⟩, hz⟩,
      ⟨0, ⟨le_rfl, hc.le⟩, by simpa only [← hzero] using hz⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem square_shell_paths_disjoint_of_disjoint_base_images {c : ℝ} (hc : 0 < c)
    {γ δ : ℝ → ℝ × ℝ}
    (hγ : MapsTo γ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hδ : MapsTo δ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hdis : Disjoint (γ '' Icc 0 c) (δ '' Icc 0 c)) :
    Disjoint ((fun t : ℝ => squareShellFlatten c (γ t, t)) '' Icc 0 c)
      ((fun t : ℝ => squareShellFlatten c (δ t, t)) '' Icc 0 c) := by
  apply disjoint_left.mpr
  rintro y ⟨s, hs, hsy⟩ ⟨t, ht, hty⟩
  have heq := (isPLHomeomorphOn_squareShellFlatten hc).bijOn.injOn
    (Or.inr ⟨hγ hs, hs⟩) (Or.inr ⟨hδ ht, ht⟩) (hsy.trans hty.symm)
  exact disjoint_left.mp hdis (mem_image_of_mem _ hs)
    ⟨t, ht, (congrArg Prod.fst heq).symm⟩

theorem exists_PL_arc_of_two_external_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A P U₀ U₁ : Set E} {δ η₀ η₁ : ℝ → E} {c : ℝ} (hc : 0 < c)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hAP : A ⊆ P)
    (hη₀ : IsPLHomeomorphOn η₀ (Icc 0 c) U₀)
    (hη₁ : IsPLHomeomorphOn η₁ (Icc 0 c) U₁)
    (hzero₀ : η₀ 0 = δ 0) (hzero₁ : η₁ 0 = δ 1)
    (hU₀ : U₀ ∩ P = {δ 0}) (hU₁ : U₁ ∩ P = {δ 1}) (hdis : Disjoint U₀ U₁) :
    ∃ α : ℝ → E, IsPLHomeomorphOn α (Icc 0 1) (A ∪ (U₀ ∪ U₁)) ∧
      α 0 = η₀ c ∧ α 1 = η₁ c := by
  have hscale : IsPLHomeomorphOn (fun t : ℝ => c * t) (Icc 0 1) (Icc 0 c) := by
    simpa only [add_zero] using
      (isPLHomeomorphOn_mul_add_Icc hc (show c * 0 + 0 = 0 by ring)
        (show c * 1 + 0 = c by ring))
  have hα₀ := isPLHomeomorphOn_comp_one_sub (hscale.trans hη₀)
  have hα₁ := hscale.trans hη₁
  have hmeet₀ : U₀ ∩ A = {δ 0} := Subset.antisymm
    (fun _ h => hU₀.subset ⟨h.1, hAP h.2⟩)
    (fun _ h => by
      have heq : _ = δ 0 := h
      rw [heq]
      exact ⟨(hU₀.symm.subset rfl).1, hδ.bijOn.mapsTo (by norm_num)⟩)
  have hmeet₁ : A ∩ U₁ = {δ 1} := Subset.antisymm
    (fun _ h => hU₁.subset ⟨h.2, hAP h.1⟩)
    (fun _ h => by
      have heq : _ = δ 1 := h
      rw [heq]
      exact ⟨hδ.bijOn.mapsTo (by norm_num), (hU₁.symm.subset rfl).1⟩)
  obtain ⟨l, hl, hlzero, -, hlone⟩ := exists_isPLHomeomorphOn_Icc_concat hα₀ hδ
    (by simp only [Function.comp_apply, sub_self, mul_zero, hzero₀])
    (by simpa only [Function.comp_apply, sub_self, mul_zero, hzero₀] using hmeet₀)
  have hmeet : (U₀ ∪ A) ∩ U₁ = {l 1} := by
    rw [union_inter_distrib_right, hdis.inter_eq, empty_union, hmeet₁, hlone]
  obtain ⟨α, hα, hαzero, -, hαone⟩ := exists_isPLHomeomorphOn_Icc_concat hl hα₁
    (by simpa only [Function.comp_apply, mul_zero, hzero₁] using hlone.symm) hmeet
  refine ⟨α, ?_, ?_, ?_⟩
  · simpa only [union_assoc, union_left_comm U₀ A U₁] using hα
  · simpa only [Function.comp_apply, sub_zero, mul_one] using hαzero.trans hlzero
  · simpa only [Function.comp_apply, mul_one] using hαone

theorem inter_two_external_arc_unions
    {E : Type*} {A B P U₀ U₁ V₀ V₁ : Set E} {p₀ p₁ : E}
    (hAP : A ⊆ P) (hBP : B ⊆ P) (hAB : A ∩ B = {p₀, p₁})
    (hU₀ : U₀ ∩ P = {p₀}) (hU₁ : U₁ ∩ P = {p₁})
    (hV₀ : V₀ ∩ P = {p₀}) (hV₁ : V₁ ∩ P = {p₁})
    (h₀ : U₀ ∩ V₀ = {p₀}) (h₁ : U₁ ∩ V₁ = {p₁})
    (h01 : Disjoint U₀ V₁) (h10 : Disjoint U₁ V₀) :
    (A ∪ (U₀ ∪ U₁)) ∩ (B ∪ (V₀ ∪ V₁)) = {p₀, p₁} := by
  apply Subset.antisymm
  · rintro x ⟨ha | hu₀ | hu₁, hb | hv₀ | hv₁⟩
    · exact hAB.subset ⟨ha, hb⟩
    · exact Or.inl (hV₀.subset ⟨hv₀, hAP ha⟩)
    · exact Or.inr (hV₁.subset ⟨hv₁, hAP ha⟩)
    · exact Or.inl (hU₀.subset ⟨hu₀, hBP hb⟩)
    · exact Or.inl (h₀.subset ⟨hu₀, hv₀⟩)
    · exact (disjoint_left.mp h01 hu₀ hv₁).elim
    · exact Or.inr (hU₁.subset ⟨hu₁, hBP hb⟩)
    · exact (disjoint_left.mp h10 hu₁ hv₀).elim
    · exact Or.inr (h₁.subset ⟨hu₁, hv₁⟩)
  · intro x hx
    obtain ⟨hxA, hxB⟩ := hAB.symm.subset hx
    exact ⟨Or.inl hxA, Or.inl hxB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem half_path_data {γ : ℝ → ℝ × ℝ} {c d : ℝ} (hc : c ≤ 2 * d)
    (hγ : IsPiecewiseAffineOn γ (Icc (-d) d))
    (hbd : γ '' Icc (-d) d ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (b : Bool) :
    let σ := fun r : ℝ => if b then -r / 2 else r / 2
    IsPiecewiseAffineOn (γ ∘ σ) (Icc 0 c) ∧
      MapsTo (γ ∘ σ) (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      MapsTo σ (Icc 0 c) (Icc (-d) d) := by
  let σ := fun r : ℝ => if b then -r / 2 else r / 2
  have hmaps : MapsTo σ (Icc 0 c) (Icc (-d) d) := by
    intro r hr
    cases b <;> simp only [σ, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
      constructor <;> linarith [hr.1, hr.2]
  have hσ : IsPiecewiseAffineOn σ (Icc 0 c) := by
    have h := isPiecewiseAffineOn_of_affine_of_isHPolytope (P := Icc (0 : ℝ) c)
      ((if b then (-1 / 2 : ℝ) else 1 / 2) • AffineMap.id ℝ ℝ) isHPolytope_Icc
    apply h.congr
    intro r _
    change (if b then -r / 2 else r / 2) = (if b then (-1 / 2 : ℝ) else 1 / 2) * r
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hinter : Icc (0 : ℝ) c ∩ σ ⁻¹' Icc (-d) d = Icc 0 c := inter_eq_left.mpr hmaps
  exact ⟨hinter ▸ hγ.comp hσ, fun r hr => hbd (mem_image_of_mem γ (hmaps hr)), hmaps⟩

theorem exists_expanded_square_crosscuts
    {A B : Set (ℝ × ℝ)} {δ ε : ℝ → ℝ × ℝ}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hA : A ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hB : B ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hAB : A ∩ B = {δ 0, δ 1}) {γ : Fin 2 → ℝ → ℝ × ℝ} {c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ 2 * d)
    (hγ : ∀ k, IsPLHomeomorphOn (γ k) (Icc (-d) d) (γ k '' Icc (-d) d))
    (hγbd : ∀ k, γ k '' Icc (-d) d ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hγzero : γ 0 0 = δ 0) (hγone : γ 1 0 = δ 1)
    (hdis : Disjoint (γ 0 '' Icc (-d) d) (γ 1 '' Icc (-d) d)) :
    let ηX := fun (k : Fin 2) (r : ℝ) => squareShellFlatten c (γ k (-r / 2), r)
    let ηY := fun (k : Fin 2) (r : ℝ) => squareShellFlatten c (γ k (r / 2), r)
    let X := A ∪ (ηX 0 '' Icc 0 c ∪ ηX 1 '' Icc 0 c)
    let Y := B ∪ (ηY 0 '' Icc 0 c ∪ ηY 1 '' Icc 0 c)
    let Q := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
    ∃ α β : ℝ → ℝ × ℝ, IsPLHomeomorphOn α (Icc 0 1) X ∧
      IsPLHomeomorphOn β (Icc 0 1) Y ∧
      α 0 = ηX 0 c ∧ α 1 = ηX 1 c ∧ β 0 = ηY 0 c ∧ β 1 = ηY 1 c ∧
      X ⊆ Q ∧ Y ⊆ Q ∧
      X ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = A ∧
      Y ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B ∧
      X ∩ frontier Q = {α 0, α 1} ∧ Y ∩ frontier Q = {β 0, β 1} ∧
      X ∩ Y = {δ 0, δ 1} := by
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let Q := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
  let σ := fun (b : Bool) (r : ℝ) => if b then -r / 2 else r / 2
  let η := fun (b : Bool) (k : Fin 2) (r : ℝ) =>
    squareShellFlatten c (γ k (σ b r), r)
  let T := fun b k => η b k '' Icc 0 c
  have hhalf (b : Bool) (k : Fin 2) :=
    half_path_data hcd (hγ k).isPiecewiseAffineOn (hγbd k) b
  have harc (b : Bool) (k : Fin 2) :=
    isPLHomeomorphOn_square_shell_path hc (hhalf b k).1 (hhalf b k).2.1
  have hηzero (b : Bool) (k : Fin 2) : η b k 0 = γ k 0 := by
    simpa only [η, σ, Function.comp_apply, neg_zero, zero_div, ite_self] using (harc b k).2.2.1
  have hTP (b : Bool) (k : Fin 2) : T b k ∩ P = {γ k 0} := by
    simpa only [T, η, σ, Function.comp_apply, neg_zero, zero_div, ite_self, P] using
      (harc b k).2.2.2.1
  have hTQ (b : Bool) (k : Fin 2) : T b k ⊆ Q := (harc b k).2.1
  have hTfront (b : Bool) (k : Fin 2) : T b k ∩ frontier Q = {η b k c} :=
    (harc b k).2.2.2.2
  have h01 (b b' : Bool) : Disjoint (T b 0) (T b' 1) := by
    apply square_shell_paths_disjoint_of_disjoint_base_images hc
      (hhalf b 0).2.1 (hhalf b' 1).2.1
    have hs₀ : (γ 0 ∘ σ b) '' Icc 0 c ⊆ γ 0 '' Icc (-d) d := by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_image_of_mem (γ 0) ((hhalf b 0).2.2 hr)
    have hs₁ : (γ 1 ∘ σ b') '' Icc 0 c ⊆ γ 1 '' Icc (-d) d := by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_image_of_mem (γ 1) ((hhalf b' 1).2.2 hr)
    exact hdis.mono hs₀ hs₁
  have hsame (k : Fin 2) : T true k ∩ T false k = {γ k 0} := by
    have hz : (γ k ∘ σ true) 0 = (γ k ∘ σ false) 0 := by simp [σ]
    have hne : ∀ r ∈ Ioc (0 : ℝ) c, (γ k ∘ σ true) r ≠ (γ k ∘ σ false) r := by
      intro r hr heq
      have heq' := (hγ k).bijOn.injOn ((hhalf true k).2.2 ⟨hr.1.le, hr.2⟩)
        ((hhalf false k).2.2 ⟨hr.1.le, hr.2⟩) heq
      change -r / 2 = r / 2 at heq'
      linarith [hr.1]
    have h := square_shell_path_inter_of_pointwise_ne hc (hhalf true k).2.1
      (hhalf false k).2.1 hz hne
    simpa only [T, η, σ, Function.comp_apply, neg_zero, zero_div, ite_self] using h
  have hAP : A ⊆ P := hA.trans (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have hBP : B ⊆ P := hB.trans (isClosed_Icc.prod isClosed_Icc).frontier_subset
  obtain ⟨α, hα, hαzero, hαone⟩ := exists_PL_arc_of_two_external_arcs hc hδ hAP
    (harc true 0).1 (harc true 1).1 ((hηzero true 0).trans hγzero)
    ((hηzero true 1).trans hγone)
    (hγzero ▸ hTP true 0) (hγone ▸ hTP true 1) (h01 true true)
  obtain ⟨β, hβ, hβzero, hβone⟩ := exists_PL_arc_of_two_external_arcs hc hε hBP
    (harc false 0).1 (harc false 1).1 ((hηzero false 0).trans (hγzero.trans hεzero.symm))
    ((hηzero false 1).trans (hγone.trans hεone.symm))
    ((hγzero.trans hεzero.symm) ▸ hTP false 0)
    ((hγone.trans hεone.symm) ▸ hTP false 1) (h01 false false)
  have hPQ : P ⊆ interior Q := by
    rw [interior_prod_eq, interior_Icc]
    rintro p hp
    exact ⟨by constructor <;> linarith [hp.1.1, hp.1.2],
      by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hAfront : A ∩ frontier Q = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_sdiff_self_right.mono_left (hAP.trans hPQ)
  have hBfront : B ∩ frontier Q = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_sdiff_self_right.mono_left (hBP.trans hPQ)
  refine ⟨α, β, hα, hβ, hαzero, hαone, hβzero, hβone,
    union_subset (hAP.trans (hPQ.trans interior_subset)) (union_subset (hTQ true 0) (hTQ true 1)),
    union_subset (hBP.trans (hPQ.trans interior_subset)) (union_subset (hTQ false 0) (hTQ false 1)),
    ?_, ?_, ?_, ?_, ?_⟩
  · change (A ∪ (T true 0 ∪ T true 1)) ∩ P = A
    rw [union_inter_distrib_right, union_inter_distrib_right,
      inter_eq_self_of_subset_left hAP, hTP, hTP, hγzero, hγone]
    exact union_eq_self_of_subset_right (union_subset (singleton_subset_iff.mpr
      (hδ.bijOn.mapsTo (by norm_num))) (singleton_subset_iff.mpr (hδ.bijOn.mapsTo (by norm_num))))
  · change (B ∪ (T false 0 ∪ T false 1)) ∩ P = B
    rw [union_inter_distrib_right, union_inter_distrib_right,
      inter_eq_self_of_subset_left hBP, hTP, hTP, hγzero, hγone, ← hεzero, ← hεone]
    exact union_eq_self_of_subset_right (union_subset (singleton_subset_iff.mpr
      (hε.bijOn.mapsTo (by norm_num))) (singleton_subset_iff.mpr (hε.bijOn.mapsTo (by norm_num))))
  · change (A ∪ (T true 0 ∪ T true 1)) ∩ frontier Q = {α 0, α 1}
    rw [union_inter_distrib_right, union_inter_distrib_right, hAfront, empty_union,
      hTfront, hTfront, hαzero, hαone, singleton_union]
    rfl
  · change (B ∪ (T false 0 ∪ T false 1)) ∩ frontier Q = {β 0, β 1}
    rw [union_inter_distrib_right, union_inter_distrib_right, hBfront, empty_union,
      hTfront, hTfront, hβzero, hβone, singleton_union]
    rfl
  · exact inter_two_external_arc_unions hAP hBP hAB
      (hγzero ▸ hTP true 0) (hγone ▸ hTP true 1)
      (hγzero ▸ hTP false 0) (hγone ▸ hTP false 1)
      (hγzero ▸ hsame 0) (hγone ▸ hsame 1) (h01 true false) (h01 false true).symm

end DifferentialGeometry.Topology.PiecewiseLinear
