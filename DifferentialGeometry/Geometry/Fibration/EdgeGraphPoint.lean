module

public import DifferentialGeometry.Geometry.Fibration.EdgeSlimAffineComparison
public import DifferentialGeometry.Geometry.Fibration.EdgeGraphBlocks

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

def signClamp (a : ℝ) : ℝ := max (-1) (min 1 a)

theorem abs_signClamp_le (a : ℝ) : |signClamp a| ≤ 1 := by
  rw [signClamp, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem signClamp_of_sign {a : ℝ} (ha : a = 1 ∨ a = -1) : signClamp a = a := by
  rcases ha with rfl | rfl <;> norm_num [signClamp]

section Defs

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

def egpTagSign (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (aS aE aZ : X → ℝ) :
    GlobalBlockIndex L Z → ℝ
  | .inl _ => 1
  | .inr (.inl j) => signClamp (aS j.1)
  | .inr (.inr (.inl j)) => signClamp (aE j.1)
  | .inr (.inr (.inr (.inl k))) => signClamp (aZ k.1)
  | .inr (.inr (.inr (.inr _))) => 1

def egpTagShift (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : X) : GlobalBlockIndex L Z → ℝ
  | .inl _ => 0
  | .inr (.inl j) => ρ j.1 / ρ i * sgpRaw L.slim j.1 i
  | .inr (.inr (.inl j)) => ρ j.1 / ρ i * egpRaw L.edge j.1 i
  | .inr (.inr (.inr (.inl k))) =>
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial i
  | .inr (.inr (.inr (.inr _))) => 0

theorem abs_egpTagSign_le
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (aS aE aZ : X → ℝ)
    (t : GlobalBlockIndex L Z) : |egpTagSign L Z aS aE aZ t| ≤ 1 := by
  rcases t with j | j | j | k | q
  · simp [egpTagSign]
  · exact abs_signClamp_le _
  · exact abs_signClamp_le _
  · exact abs_signClamp_le _
  · simp [egpTagSign]

end Defs

section Family

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN_KC4
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_KC4
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_KC4
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem edgeGraph_tags
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσc : σc ≤ 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {i : X} (hi : i ∈ P.edge.centres)
    (aS aE aZ : X → ℝ)
    (hEe : ∀ j ∈ egpEdgeList P.toLocalChartFamily i, (aE j = 1 ∨ aE j = -1) ∧
      ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * P.edge.coord j y - (aE j * P.edge.coord i y + ρ j / ρ i * egpRaw P.edge j i)| <
            θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.edge.coord j) y w -
              aE j * mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) y w| < θ)
    (hEs : ∀ j (hj : j ∈ P.slim.centres),
      (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      (aS j = 1 ∨ aS j = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * (P.slim.centre j hj).coord y -
            (aS j * P.edge.coord i y + ρ j / ρ i * sgpRaw P.slim j i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord y w -
              aS j * mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) y w| < θ)
    (hEz : ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => annularCutoff cutoffProfile ((P.zero.zero k hk).radial y)) ∩
        ball i (20 * Δ * ρ i)).Nonempty →
      (aZ k = 1 ∨ aZ k = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial y -
            (aZ k * P.edge.coord i y +
              (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |(P.zero.zero k hk).radius / ρ i * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial y w -
              aZ k * mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) y w| < θ)
    {x : X} (hx : x ∈ ball i (100 * Δ * ρ i)) (hη : |P.edge.coord i x| ≤ 8 * Δ)
    (ht : cgpHeight P.toLocalChartFamily x ≤ 8 * Δ) (t : GlobalBlockIndex P.toLocalChartFamily P.zero) :
    (egpModelListed P.toLocalChartFamily P.zero i t →
      ‖(ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x t -
          egpModelComponent P.toLocalChartFamily P.zero i
            (egpTagSign P.toLocalChartFamily P.zero aS aE aZ)
            (egpTagShift P.toLocalChartFamily P.zero i) t (P.edge.coord i x)‖ ≤
          4 * (50 * (egpProfileConst + 1)) * θ ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => cgpGlobalMap P.toLocalChartFamily P.zero y t) x w -
            fderiv ℝ (egpModelComponent P.toLocalChartFamily P.zero i
              (egpTagSign P.toLocalChartFamily P.zero aS aE aZ)
              (egpTagShift P.toLocalChartFamily P.zero i) t) (P.edge.coord i x)
              (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w)‖ ≤
            4 * (50 * (egpProfileConst + 1)) * θ) ∧
      (¬ egpModelListed P.toLocalChartFamily P.zero i t →
        x ∉ tsupport (cgpCutoff P.toLocalChartFamily P.zero t) ∨
          t ∉ cgpEdgeProjectionTags P.toLocalChartFamily P.zero) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hri := hρ i
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := P.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hΔΛ0 : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith only [hLΛ]
  have hLΛ' : 1000000 * Δ * ((Real.toNNReal Λ : NNReal) : ℝ) < 1 / 100000 := by rwa [hc]
  have hmargin := edge_margin_rowE P.toLocalChartFamilyE hΛ hΔ0 hμ hτ hΔΛ
  have hζ1 : P.edge.cutoff i x = 1 := P.edge.cutoff_eq_one_of_le hΔ0 hi hx hη ht
  have hxD : x ∈ ball i (20 * Δ * ρ i) := by
    have hts : x ∈ tsupport (P.edge.cutoff i) :=
      subset_tsupport _ (by rw [Function.mem_support, hζ1]; exact one_ne_zero)
    have hrow := edge_cutoff_tsupport_subset_balls P.toLocalChartFamilyE hΛ hΔ0 hμ hτ hΔΛ hi
    exact hrow.2.1 (hrow.1 hts)
  have hda : ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
      |mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w| ≤ 2 := by
    intro w hw
    refine (P.edge.abs_deriv_le_max hi hx w hw).trans ?_
    exact max_le (by linarith only [hσc]) (by norm_num)
  obtain ⟨sgn, hsgn⟩ : ∃ f : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ,
      f = egpTagSign P.toLocalChartFamily P.zero aS aE aZ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ f : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ,
      f = egpTagShift P.toLocalChartFamily P.zero i := ⟨_, rfl⟩
  have hsignBound : ∀ tag, |sgn tag| ≤ 1 := by
    intro tag
    rw [hsgn]
    exact abs_egpTagSign_le P.toLocalChartFamily P.zero aS aE aZ tag
  have hzero : ∀ (D E : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ) (r a : ℝ),
      |r * D 0 - a * E 0| < θ := by
    intro D E r a
    simpa only [map_zero, mul_zero, sub_self, abs_zero] using hθ0
  have hzero_le : ∀ D : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ, |D 0| ≤ 2 := by
    intro D
    rw [map_zero, abs_zero]
    norm_num
  rw [← hsgn, ← hcdef]
  rcases t with j | j | j | k | q
  · exact ⟨fun hl => hl.elim, fun _ => Or.inr fun h =>
      Bool.false_ne_true (Finset.mem_filter.mp h).2⟩
  · have hjc : j.1 ∈ P.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
    refine ⟨fun hl => ?_, fun hl => Or.inl fun hxs => hl ⟨hjc, x, hxs, hxD⟩⟩
    have hjl : j.1 ∈ egpSlimList P.toLocalChartFamily i := hl
    have hball := (slim_meeting_ball P.toLocalChartFamilyE hΔ hΛ hLΛ hjc hjl.2).2
    have hs : 99 / 100 ≤ ρ j.1 / ρ i := by
      obtain ⟨y₀, hy1, hy2⟩ := hjl.2
      have hsl := slim_row P.toLocalChartFamily hΔ0 hjc
      have hm : (closedBall j.1 ((910000 * Δ) * ρ j.1) ∩ ball i ((20 * Δ) * ρ i)).Nonempty :=
        ⟨y₀, hsl.1 hy1, hy2⟩
      have hΛ1 : 250 * (Λ * (20 * Δ)) ≤ 1 := by
        have e : Λ * (20 * Δ) = 1 / 50000 * (1000000 * Δ * Λ) := by ring
        linarith only [hLΛ, e]
      have hΛ2 : 250 * (Λ * (910000 * Δ)) ≤ 1 := by
        have e : Λ * (910000 * Δ) = 91 / 100 * (1000000 * Δ * Λ) := by ring
        linarith only [hLΛ, e]
      exact (support_meeting_sharp_bounds hρL hri (hρ j.1) (a := 20 * Δ) (c := 910000 * Δ)
        (by positivity) (by positivity) (by rw [hc]; exact hΛ1) (by rw [hc]; exact hΛ2) hm).1.le
    have hcomparison := hEs j.1 hjc hjl.2
    have ha := hcomparison.1
    have hEC := hcomparison.2
    have hsg : sgn (.inr (.inl j)) = aS j.1 := by
      rw [hsgn]; exact signClamp_of_sign ha
    have hσ : |sgn (.inr (.inl j))| ≤ 1 := hsignBound _
    have hblock (w : TangentSpace 𝓘(ℝ, E3) x) :=
      slim_tag P.toLocalChartFamilyQ P.zero hΔ sgn c j hjl hs hθ1 hσ
        (hball hxD) w (by rw [hsg, hcdef]; exact (hEC x hxD).1)
    have hval := (hblock 0 (hzero _ _ _ _) (hzero_le _)).1
    refine ⟨hval, fun w hw => ?_⟩
    exact (hblock w (by rw [hsg]; exact (hEC x hxD).2 w hw) (hda w hw)).2
  · have hjc : j.1 ∈ P.edge.centres := (Set.Finite.mem_toFinset _).mp j.2
    refine ⟨fun hl => ?_, fun hl => Or.inl fun hxs => hl (Or.inr ⟨hjc, x, hxs, hxD⟩)⟩
    by_cases hji : j.1 = i
    · have hB0 := block_bounds.1
      have hδ : 0 ≤ 4 * (50 * (egpProfileConst + 1)) * θ := by positivity
      have hown := own_tag P.toLocalChartFamily P.zero hΔ0 hmargin hi sgn c j hji hx hη ht
      refine ⟨?_, fun w _ => ?_⟩
      · rw [(hown 0).1, sub_self, norm_zero]
        exact hδ
      · rw [(hown w).2, sub_self, norm_zero]
        exact hδ
    have hjl : j.1 ∈ egpEdgeList P.toLocalChartFamily i := hl.resolve_left hji
    obtain ⟨-, y₀, hy1, hy2⟩ := hjl
    have h14 := (edge_cutoff_tsupport_subset_balls P.toLocalChartFamilyE hΛ hΔ0 hμ hτ hΔΛ hjc).1 hy1
    have hm : (closedBall j.1 (15 * Δ * ρ j.1) ∩ ball i (20 * Δ * ρ i)).Nonempty := by
      refine ⟨y₀, _root_.Metric.closedBall_subset_closedBall ?_ h14, hy2⟩
      nlinarith only [hρ j.1, hΔ0]
    have hbounds := edge_comparison_list_edge_bounds hρL hri (hρ j.1) hΔ hLΛ' hm
    have hs1 := hbounds.1
    have hsub := hbounds.2.2.2
    have hxj : x ∈ ball j.1 (100 * Δ * ρ j.1) := by
      have h57 : dist x j.1 < 57 * Δ * ρ j.1 := hsub hxD
      have hΔρj : 0 < Δ * ρ j.1 := mul_pos hΔ0 (hρ j.1)
      exact mem_ball.mpr (by linarith only [h57, hΔρj])
    have hjl' : j.1 ∈ egpEdgeList P.toLocalChartFamily i := hl.resolve_left hji
    have hcomparison := hEe j.1 hjl'
    have ha := hcomparison.1
    have hEC := hcomparison.2
    have hsg : sgn (.inr (.inr (.inl j))) = aE j.1 := by
      rw [hsgn]; exact signClamp_of_sign ha
    have hσ : |sgn (.inr (.inr (.inl j)))| ≤ 1 := hsignBound _
    have hblock (w : TangentSpace 𝓘(ℝ, E3) x) :=
      edge_tag P.toLocalChartFamily P.zero hΔ hmargin sgn c j hji hjl'
        hs1.le hθ1 hσ hxj ht w (by rw [hsg, hcdef]; exact (hEC x hxD).1)
    have hval := (hblock 0 (hzero _ _ _ _) (hzero_le _)).1
    refine ⟨hval, fun w hw => ?_⟩
    exact (hblock w (by rw [hsg]; exact (hEC x hxD).2 w hw) (hda w hw)).2
  · have hT0 : 0 < T := by
      have : (0 : ℝ) < 1600 * (1000000 * Δ) := by positivity
      exact lt_of_lt_of_le this hT
    have hsmall : 2 * (20 * Δ / T) + 2 * (20 * Δ * Λ) ≤ 1 / 40 := by
      have h1 : 20 * Δ / T ≤ 1 / 80000 := by
        rw [div_le_iff₀ hT0]
        linarith only [hT, hΔ0]
      have h2 : 20 * Δ * Λ ≤ 1 / 5000000 := by nlinarith only [hLΛ]
      linarith only [h1, h2]
    have hcl := (zero_meeting_clauses P hΛ he hT0 i (by positivity) hsmall).2
    have hT20 : 1 ≤ T / 20 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (20 : ℝ) ≤ 1600 * (1000000 * Δ) := by nlinarith only [hΔ]
      linarith only [this, hT]
    have hkc : k.1 ∈ P.zero.centres := (Set.Finite.mem_toFinset _).mp k.2
    refine ⟨fun hl => ?_, fun hl => Or.inl fun hxs => hl ⟨hkc, x, hxs, hxD⟩⟩
    have hkl : k.1 ∈ zeroMeetingList P.zero i (20 * Δ) := hl
    have hk' := hkl.1
    have hmeet := hkl.2
    obtain ⟨hshell, O, hO, hDO, hsm⟩ := hcl k.1 hk' hmeet
    have hrad : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k.1 hkc).radial x :=
      (hsm.contMDiffAt (hO.mem_nhds (hDO hxD))).mdifferentiableAt (by simp)
    have hs : 1 ≤ (P.zero.zero k.1 hkc).radius / ρ i :=
      hT20.trans ((hshell i (mem_ball_self (by positivity))).2.2.2.2)
    have hcomparison := hEz k.1 hkc hmeet
    have ha := hcomparison.1
    have hEC := hcomparison.2
    have hsg : sgn (.inr (.inr (.inr (.inl k)))) = aZ k.1 := by
      rw [hsgn]; exact signClamp_of_sign ha
    have hσ : |sgn (.inr (.inr (.inr (.inl k))))| ≤ 1 := hsignBound _
    have hblock (w : TangentSpace 𝓘(ℝ, E3) x) :=
      zero_tag P.toLocalChartFamily P.zero sgn c k hl hs hθ1 hσ hrad w
        (by rw [hsg, hcdef]; exact (hEC x hxD).1)
    have hval := (hblock 0 (hzero _ _ _ _) (hzero_le _)).1
    refine ⟨hval, fun w hw => ?_⟩
    exact (hblock w (by rw [hsg]; exact (hEC x hxD).2 w hw) (hda w hw)).2
  · exact ⟨fun hl => hl.elim, fun _ => Or.inr fun h =>
      Bool.false_ne_true (Finset.mem_filter.mp h).2⟩

open Classical in
theorem edgeGraph_point
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσc : σc ≤ 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {i : X} (hi : i ∈ P.edge.centres)
    (aS aE aZ : X → ℝ)
    (hEe : ∀ j ∈ egpEdgeList P.toLocalChartFamily i, (aE j = 1 ∨ aE j = -1) ∧
      ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * P.edge.coord j y - (aE j * P.edge.coord i y + ρ j / ρ i * egpRaw P.edge j i)| <
            θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.edge.coord j) y w -
              aE j * mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) y w| < θ)
    (hEs : ∀ j (hj : j ∈ P.slim.centres),
      (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      (aS j = 1 ∨ aS j = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * (P.slim.centre j hj).coord y -
            (aS j * P.edge.coord i y + ρ j / ρ i * sgpRaw P.slim j i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord y w -
              aS j * mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) y w| < θ)
    (hEz : ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => annularCutoff cutoffProfile ((P.zero.zero k hk).radial y)) ∩
        ball i (20 * Δ * ρ i)).Nonempty →
      (aZ k = 1 ∨ aZ k = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial y -
            (aZ k * P.edge.coord i y +
              (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |(P.zero.zero k hk).radius / ρ i * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial y w -
              aZ k * mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) y w| < θ)
    {x : X} (hx : x ∈ ball i (100 * Δ * ρ i)) (hη : |P.edge.coord i x| ≤ 8 * Δ)
    (ht : cgpHeight P.toLocalChartFamily x ≤ 8 * Δ) :
    ‖(ρ i)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) x -
        egpModelGraph P.toLocalChartFamily P.zero i
          (egpTagSign P.toLocalChartFamily P.zero aS aE aZ)
          (egpTagShift P.toLocalChartFamily P.zero i) (P.edge.coord i x)‖ ≤
        (edgeSlimListCountBound + 2) * (4 * (50 * (egpProfileConst + 1)) * θ) ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) x w -
          fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i
            (egpTagSign P.toLocalChartFamily P.zero aS aE aZ)
            (egpTagShift P.toLocalChartFamily P.zero i)) (P.edge.coord i x)
            (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w)‖ ≤
          (edgeSlimListCountBound + 2) * (4 * (50 * (egpProfileConst + 1)) * θ) := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ0 : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith
  have hF : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
      (cgpGlobalMap P.toLocalChartFamily P.zero) x :=
    (rowE P.toLocalChartFamilyE P.zero hΛ hΔ0 hμ hτ hΔΛ (by linarith)
      x).mdifferentiableAt (by simp)
  have htag := fun t => edgeGraph_tags P hΛ hΔ hLΛ hμ hτ he hT hσc hθ0 hθ1 hi aS aE aZ hEe hEs
    hEz hx hη ht t
  obtain ⟨sgn, hsgn⟩ : ∃ f : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ,
      f = egpTagSign P.toLocalChartFamily P.zero aS aE aZ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ f : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ,
      f = egpTagShift P.toLocalChartFamily P.zero i := ⟨_, rfl⟩
  rw [← hsgn, ← hcdef] at htag ⊢
  obtain ⟨hB0, -, -, -⟩ := block_bounds
  have hδ : 0 ≤ 4 * (50 * (egpProfileConst + 1)) * θ := by positivity
  have hcard := egpModelListed_card_le P hΛ hΔ hLΛ he hT i
  have hcomp0 := egpModelComponent_eq_zero P.toLocalChartFamily P.zero i sgn c
  have hdiff : ∀ t, Differentiable ℝ (egpModelComponent P.toLocalChartFamily P.zero i sgn c t) :=
    fun t => (contDiff_egpModelComponent P.toLocalChartFamily P.zero i sgn c t).differentiable
      (by simp)
  have hQ : ∀ t, egpModelListed P.toLocalChartFamily P.zero i t →
      t ∈ cgpEdgeProjectionTags P.toLocalChartFamily P.zero := by
    intro t hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases t with j | j | j | k | q
    · exact hl.elim
    · rfl
    · rfl
    · rfl
    · exact hl.elim
  have hfin : ((Finset.univ.filter (egpModelListed P.toLocalChartFamily P.zero i)).card : ℝ) *
      (4 * (50 * (egpProfileConst + 1)) * θ) ≤
      (edgeSlimListCountBound + 2) * (4 * (50 * (egpProfileConst + 1)) * θ) :=
    mul_le_mul_of_nonneg_right hcard hδ
  constructor
  · refine (norm_le_card_mul_of_blocks _
      (Finset.univ.filter (egpModelListed P.toLocalChartFamily P.zero i)) hδ ?_ ?_).trans hfin
    · intro t htS
      have hl := (Finset.mem_filter.mp htS).2
      rw [PiLp.sub_apply, PiLp.smul_apply]
      change ‖(ρ i)⁻¹ • blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
          (cgpGlobalMap P.toLocalChartFamily P.zero x) t -
        egpModelComponent P.toLocalChartFamily P.zero i sgn c t (P.edge.coord i x)‖ ≤ _
      rw [blockRestrict_apply]
      simp only [hQ t hl, ↓reduceIte]
      exact ((htag t).1 hl).1
    · intro t htS
      have hl : ¬ egpModelListed P.toLocalChartFamily P.zero i t := fun h =>
        htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [PiLp.sub_apply, PiLp.smul_apply]
      change (ρ i)⁻¹ • blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
          (cgpGlobalMap P.toLocalChartFamily P.zero x) t -
        egpModelComponent P.toLocalChartFamily P.zero i sgn c t (P.edge.coord i x) = 0
      rw [blockRestrict_apply]
      by_cases hQt : t ∈ cgpEdgeProjectionTags P.toLocalChartFamily P.zero
      · simp only [hQt, ↓reduceIte]
        rcases (htag t).2 hl with hxs | hQ'
        · exact (unlisted_tag P.toLocalChartFamily P.zero i sgn c t hl hxs 0).1
        · exact absurd hQt hQ'
      · simp only [hQt, ↓reduceIte, smul_zero, hcomp0 t hl]
        simp
  · intro w hw
    have hfun : cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) =
        fun y => blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
          (cgpGlobalMap P.toLocalChartFamily P.zero y) := rfl
    have hD := mvfderiv_continuousLinearMap_comp_apply (I := 𝓘(ℝ, E3))
      (blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero))
      (f := cgpGlobalMap P.toLocalChartFamily P.zero) hF w
    rw [hfun]
    have hcompD : ∀ t, mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w t =
        mvfderiv 𝓘(ℝ, E3) (fun y => cgpGlobalMap P.toLocalChartFamily P.zero y t) x w :=
      fun t => mvfderiv_blockMap_apply_apply (R := cgpRadius P.toLocalChartFamily P.zero)
        (ζ := cgpCutoff P.toLocalChartFamily P.zero) (η := cgpCoord P.toLocalChartFamily P.zero)
        hF w t
    have hΦD : ∀ t, fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
        (P.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w) t =
        fderiv ℝ (egpModelComponent P.toLocalChartFamily P.zero i sgn c t) (P.edge.coord i x)
          (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w) :=
      fun t => fderiv_blockGraph_apply hdiff _ _ t
    rw [hD]
    refine (norm_le_card_mul_of_blocks _
      (Finset.univ.filter (egpModelListed P.toLocalChartFamily P.zero i)) hδ ?_ ?_).trans hfin
    · intro t htS
      have hl := (Finset.mem_filter.mp htS).2
      rw [PiLp.sub_apply, PiLp.smul_apply, blockRestrict_apply, hΦD t]
      simp only [hQ t hl, ↓reduceIte]
      rw [hcompD t]
      exact ((htag t).1 hl).2 w hw
    · intro t htS
      have hl : ¬ egpModelListed P.toLocalChartFamily P.zero i t := fun h =>
        htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [PiLp.sub_apply, PiLp.smul_apply, blockRestrict_apply, hΦD t]
      by_cases hQt : t ∈ cgpEdgeProjectionTags P.toLocalChartFamily P.zero
      · simp only [hQt, ↓reduceIte]
        rw [hcompD t]
        rcases (htag t).2 hl with hxs | hQ'
        · exact (unlisted_tag P.toLocalChartFamily P.zero i sgn c t hl hxs w).2
        · exact absurd hQt hQ'
      · simp only [hQt, ↓reduceIte, smul_zero, hcomp0 t hl, fderiv_zero]
        simp

end Family

end DifferentialGeometry.Geometry.Collapse
