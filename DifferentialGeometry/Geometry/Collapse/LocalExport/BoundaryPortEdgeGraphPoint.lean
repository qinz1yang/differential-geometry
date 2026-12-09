module

public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeGraphBlocks
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeSlimComparison
public import DifferentialGeometry.Geometry.Collapse.BoundarySlimOrZeroTags
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeGraphPoint

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local instance instMetricSpaceNBoundaryPortEdgeGraphPoint {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceNBoundaryPortEdgeGraphPoint {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceCBoundaryPortEdgeGraphPoint {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section Defs

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

def edgeModelBlockSign (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (aS aE aZ : X → ℝ) :
    BlockTag L Z → ℝ
  | .inl _ => 1
  | .inr (.inl j) => signClamp (aS j.1)
  | .inr (.inr (.inl j)) => signClamp (aE j.1)
  | .inr (.inr (.inr (.inl k))) => signClamp (aZ k.1)
  | .inr (.inr (.inr (.inr _))) => 1

def edgeModelBlockShift (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (i : X) : BlockTag L Z →
        ℝ
  | .inl _ => 0
  | .inr (.inl j) => ρ j.1 / ρ i * slimRaw L.slim j.1 i
  | .inr (.inr (.inl j)) => ρ j.1 / ρ i * edgeGraphCoordinate L.edgeB j.1 i
  | .inr (.inr (.inr (.inl k))) =>
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial i
  | .inr (.inr (.inr (.inr _))) => 0

theorem abs_edgeModelBlockSign_le_one
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (aS aE aZ : X → ℝ)
    (t : BlockTag L Z) : |edgeModelBlockSign L Z aS aE aZ t| ≤ 1 := by
  rcases t with j | j | j | k | q
  · simp [edgeModelBlockSign]
  · exact abs_signClamp_le _
  · exact abs_signClamp_le _
  · exact abs_signClamp_le _
  · simp [edgeModelBlockSign]

end Defs

section Family

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem edge_model_tag_comparison
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσc : σc ≤ 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {i : X} (hi : i ∈ P.edgeB.centres)
    (aS aE aZ : X → ℝ)
    (hEe : ∀ j ∈ edgeComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i, (aE j = 1 ∨ aE j = -1) ∧
      ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * P.edgeB.coord j y - (aE j * P.edgeB.coord i y + ρ j / ρ i *
            edgeGraphCoordinate P.edgeB j i)| <
            θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) y w -
              aE j * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) y w| < θ)
    (hEs : ∀ j (hj : j ∈ P.slim.centres),
      (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      (aS j = 1 ∨ aS j = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * (P.slim.centre j hj).coord y -
            (aS j * P.edgeB.coord i y + ρ j / ρ i * slimRaw P.slim j i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord y w -
              aS j * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) y w| < θ)
    (hEz : ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => annularCutoff cutoffProfile ((P.zero.zero k hk).radial y)) ∩
        ball i (20 * Δ * ρ i)).Nonempty →
      (aZ k = 1 ∨ aZ k = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial y -
            (aZ k * P.edgeB.coord i y +
              (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |(P.zero.zero k hk).radius / ρ i * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial y w -
              aZ k * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) y w| < θ)
    {x : X} (hx : x ∈ ball i (100 * Δ * ρ i)) (hη : |P.edgeB.coord i x| ≤ 8 * Δ)
    (ht : edgeHeight P.toLocalChartFamilyWithEdgeFamilyOn x ≤ 8 * Δ) (t : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn
        P.zero) :
    (edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i t →
      ‖(ρ i)⁻¹ • globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x t -
          edgeModelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
            (edgeModelBlockSign P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ)
            (edgeModelBlockShift P.toLocalChartFamilyWithEdgeFamilyOn P.zero i) t (P.edgeB.coord i x)‖ ≤
          4 * (50 * (egpProfileConst + 1)) * θ ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero y t) x w -
            fderiv ℝ (edgeModelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
              (edgeModelBlockSign P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ)
              (edgeModelBlockShift P.toLocalChartFamilyWithEdgeFamilyOn P.zero i) t) (P.edgeB.coord i x)
              (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w)‖ ≤
            4 * (50 * (egpProfileConst + 1)) * θ) ∧
      (¬ edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i t →
        x ∉ tsupport (blockCutoff P.toLocalChartFamilyWithEdgeFamilyOn P.zero t) ∨
          t ∉ zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero) := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hri := hρ i
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := P.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hΔΛ0 : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith only [hLΛ]
  have hLΛ' : 1000000 * Δ * ((Real.toNNReal Λ : NNReal) : ℝ) < 1 / 100000 := by rwa [hc]
  have hmargin : ∀ j ∈ P.edgeB.centres, tsupport (P.edgeB.cutoff j) ⊆
      ball j (100 * Δ * ρ j) := fun j hj => (LocalChartFamilyWithEdgeFamilyOn.tsupport_edgeB_cutoff_subset
          P.toLocalChartFamilyWithEdgeFamilyOn hΛ hΔ0 hμ hτ hΔΛ hj).2.2
  have hζ1 : P.edgeB.cutoff i x = 1 := P.edgeB.cutoff_eq_one_of_le hΔ0 hi hx hη ht
  have hxD : x ∈ ball i (20 * Δ * ρ i) := by
    have hts : x ∈ tsupport (P.edgeB.cutoff i) :=
      subset_tsupport _ (by rw [Function.mem_support, hζ1]; exact one_ne_zero)
    have h14 := (LocalChartFamilyWithEdgeFamilyOn.tsupport_edgeB_cutoff_subset P.toLocalChartFamilyWithEdgeFamilyOn hΛ hΔ0 hμ
        hτ hΔΛ hi).1 hts
    exact (LocalChartFamilyWithEdgeFamilyOn.tsupport_edgeB_cutoff_subset P.toLocalChartFamilyWithEdgeFamilyOn hΛ hΔ0 hμ hτ hΔΛ
        hi).2.1 h14
  have hda : ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
      |mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| ≤ 2 := by
    intro w hw
    refine (P.edgeB.abs_deriv_le_max hi hx w hw).trans ?_
    exact max_le (by linarith only [hσc]) (by norm_num)
  have hT0 : 0 < T := by
    have : (0 : ℝ) < 1600 * (1000000 * Δ) := by positivity
    linarith only [this, hT]
  have hsmall : 2 * (20 * Δ / T) + 2 * (20 * Δ * Λ) ≤ 1 / 40 := by
    have h1 : 20 * Δ / T ≤ 1 / 80000 := by
      rw [div_le_iff₀ hT0]
      linarith only [hT, hΔ0]
    have h2 : 20 * Δ * Λ ≤ 1 / 5000000 := by nlinarith only [hLΛ]
    linarith only [h1, h2]
  obtain ⟨-, hcl⟩ := zero_centres_unique_and_shell_of_meeting_ball P hΛ he hT0 i (by positivity) hsmall
  have hT20 : 1 ≤ T / 20 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (20 : ℝ) ≤ 1600 * (1000000 * Δ) := by linarith only [hΔ]
    linarith only [this, hT]
  obtain ⟨sgn, hsgn⟩ : ∃ f : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ,
      f = edgeModelBlockSign P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ f : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ,
      f = edgeModelBlockShift P.toLocalChartFamilyWithEdgeFamilyOn P.zero i := ⟨_, rfl⟩
  rw [← hsgn, ← hcdef]
  rcases t with j | j | j | k | q
  · exact ⟨fun hl => hl.elim, fun _ => Or.inr fun h =>
      Bool.false_ne_true (Finset.mem_filter.mp h).2⟩
  · have hjc : j.1 ∈ P.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
    refine ⟨fun hl => ?_, fun hl => Or.inl fun hxs => hl ⟨hjc, x, hxs, hxD⟩⟩
    have hjl : j.1 ∈ slimComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i := hl
    obtain ⟨hr1, hball⟩ := slim_centre_meeting_ball_scale_and_subset P.toLocalChartFamilyWithEdgeFamilyOn hΔ hΛ hLΛ hjc hjl.2
    have hs : 99 / 100 ≤ ρ j.1 / ρ i := by
      obtain ⟨y₀, hy1, hy2⟩ := hjl.2
      have hsl := slim_support P.toLocalChartFamilyWithEdgeFamilyOn hΔ0 hjc
      have hm : (closedBall j.1 ((910000 * Δ) * ρ j.1) ∩ ball i ((20 * Δ) * ρ i)).Nonempty :=
        ⟨y₀, hsl.1 hy1, hy2⟩
      have hΛ1 : 250 * (Λ * (20 * Δ)) ≤ 1 := by
        have e : Λ * (20 * Δ) = 1 / 50000 * (1000000 * Δ * Λ) := by ring
        linarith only [e, hLΛ]
      have hΛ2 : 250 * (Λ * (910000 * Δ)) ≤ 1 := by
        have e : Λ * (910000 * Δ) = 91 / 100 * (1000000 * Δ * Λ) := by ring
        linarith only [e, hLΛ]
      exact (support_meeting_sharp_bounds hρL hri (hρ j.1) (a := 20 * Δ) (c := 910000 * Δ)
        (by positivity) (by positivity) (by rw [hc]; exact hΛ1) (by rw [hc]; exact hΛ2) hm).1.le
    obtain ⟨ha, hEC⟩ := hEs j.1 hjc hjl.2
    have hsg : sgn (.inr (.inl j)) = aS j.1 := by
      rw [hsgn]; exact signClamp_of_sign ha
    have hσ : |sgn (.inr (.inl j))| ≤ 1 := by
      rw [hsgn]; exact abs_edgeModelBlockSign_le_one _ P.zero aS aE aZ _
    have hval := (edge_graph_slim_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ sgn c j hjl hs hθ1 hσ
      (hball hxD) 0 (by rw [hsg, hcdef]; exact (hEC x hxD).1)
      (by rw [map_zero, map_zero, mul_zero, mul_zero, sub_zero, abs_zero]; exact hθ0)
      (by rw [map_zero, abs_zero]; norm_num)).1
    refine ⟨hval, fun w hw => ?_⟩
    exact (edge_graph_slim_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ sgn c j hjl hs hθ1 hσ
      (hball hxD) w (by rw [hsg, hcdef]; exact (hEC x hxD).1)
      (by rw [hsg]; exact (hEC x hxD).2 w hw) (hda w hw)).2
  · have hjc : j.1 ∈ P.edgeB.centres := (Set.Finite.mem_toFinset _).mp j.2
    refine ⟨fun hl => ?_, fun hl => Or.inl fun hxs => hl (Or.inr ⟨hjc, x, hxs, hxD⟩)⟩
    by_cases hji : j.1 = i
    · obtain ⟨hB0, -, -, -⟩ := block_bounds
      have hδ : 0 ≤ 4 * (50 * (egpProfileConst + 1)) * θ := by positivity
      refine ⟨?_, fun w _ => ?_⟩
      · rw [(edge_graph_own_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ0 hmargin hi sgn c j hji hx hη ht
          0).1, sub_self, norm_zero]
        exact hδ
      · rw [(edge_graph_own_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ0 hmargin hi sgn c j hji hx hη ht
          w).2, sub_self, norm_zero]
        exact hδ
    have hjl : j.1 ∈ edgeComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i := hl.resolve_left hji
    obtain ⟨-, y₀, hy1, hy2⟩ := hjl
    have h14 := (LocalChartFamilyWithEdgeFamilyOn.tsupport_edgeB_cutoff_subset P.toLocalChartFamilyWithEdgeFamilyOn hΛ hΔ0 hμ
        hτ hΔΛ hjc).1 hy1
    have hm : (closedBall j.1 (15 * Δ * ρ j.1) ∩ ball i (20 * Δ * ρ i)).Nonempty := by
      refine ⟨y₀, _root_.Metric.closedBall_subset_closedBall ?_ h14, hy2⟩
      nlinarith only [hΔ0, hρ j.1]
    obtain ⟨hs1, -, -, hsub⟩ := edge_comparison_list_edge_bounds hρL hri (hρ j.1) hΔ hLΛ' hm
    have hxj : x ∈ ball j.1 (100 * Δ * ρ j.1) := by
      have h57 : dist x j.1 < 57 * Δ * ρ j.1 := hsub hxD
      have hΔρj : 0 < Δ * ρ j.1 := mul_pos hΔ0 (hρ j.1)
      exact mem_ball.mpr (by linarith only [h57, hΔρj])
    have hjl' : j.1 ∈ edgeComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i := hl.resolve_left hji
    obtain ⟨ha, hEC⟩ := hEe j.1 hjl'
    have hsg : sgn (.inr (.inr (.inl j))) = aE j.1 := by
      rw [hsgn]; exact signClamp_of_sign ha
    have hσ : |sgn (.inr (.inr (.inl j)))| ≤ 1 := by
      rw [hsgn]; exact abs_edgeModelBlockSign_le_one _ P.zero aS aE aZ _
    have hval := (edge_graph_edge_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ hmargin sgn c j hji hjl'
      hs1.le hθ1 hσ hxj ht 0
      (by rw [hsg, hcdef]; exact (hEC x hxD).1)
      (by rw [map_zero, map_zero, mul_zero, mul_zero, sub_zero, abs_zero]; exact hθ0)
      (by rw [map_zero, abs_zero]; norm_num)).1
    refine ⟨hval, fun w hw => ?_⟩
    exact (edge_graph_edge_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ hmargin sgn c j hji hjl' hs1.le
        hθ1
      hσ hxj ht w
      (by rw [hsg, hcdef]; exact (hEC x hxD).1) (by rw [hsg]; exact (hEC x hxD).2 w hw)
      (hda w hw)).2
  · have hkc : k.1 ∈ P.zero.centres := (Set.Finite.mem_toFinset _).mp k.2
    refine ⟨fun hl => ?_, fun hl => Or.inl fun hxs => hl ⟨hkc, x, hxs, hxD⟩⟩
    have hkl : k.1 ∈ Collapse.zeroMeetingListOn P.zero i (20 * Δ) := hl
    obtain ⟨hk', hmeet⟩ := hkl
    obtain ⟨hshell, O, hO, hDO, hsm⟩ := hcl k.1 hk' hmeet
    have hrad : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k.1 hkc).radial x :=
      (hsm.contMDiffAt (hO.mem_nhds (hDO hxD))).mdifferentiableAt (by simp)
    have hs : 1 ≤ (P.zero.zero k.1 hkc).radius / ρ i :=
      hT20.trans ((hshell i (mem_ball_self (by positivity))).2.2.2.2)
    obtain ⟨ha, hEC⟩ := hEz k.1 hkc hmeet
    have hsg : sgn (.inr (.inr (.inr (.inl k)))) = aZ k.1 := by
      rw [hsgn]; exact signClamp_of_sign ha
    have hσ : |sgn (.inr (.inr (.inr (.inl k))))| ≤ 1 :=
      by
      rw [hsgn]; exact abs_edgeModelBlockSign_le_one _ P.zero aS aE aZ _
    have hval := (edge_graph_zero_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero sgn c k hl hs hθ1 hσ hrad 0
      (by rw [hsg, hcdef]; exact (hEC x hxD).1)
      (by rw [map_zero, map_zero, mul_zero, mul_zero, sub_zero, abs_zero]; exact hθ0)
      (by rw [map_zero, abs_zero]; norm_num)).1
    refine ⟨hval, fun w hw => ?_⟩
    exact (edge_graph_zero_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero sgn c k hl hs hθ1 hσ hrad w
      (by rw [hsg, hcdef]; exact (hEC x hxD).1) (by rw [hsg]; exact (hEC x hxD).2 w hw)
      (hda w hw)).2
  · exact ⟨fun hl => hl.elim, fun _ => Or.inr fun h =>
      Bool.false_ne_true (Finset.mem_filter.mp h).2⟩

open Classical in
theorem edge_model_comparison
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσc : σc ≤ 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {i : X} (hi : i ∈ P.edgeB.centres)
    (aS aE aZ : X → ℝ)
    (hEe : ∀ j ∈ edgeComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i, (aE j = 1 ∨ aE j = -1) ∧
      ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * P.edgeB.coord j y - (aE j * P.edgeB.coord i y + ρ j / ρ i *
            edgeGraphCoordinate P.edgeB j i)| <
            θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) y w -
              aE j * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) y w| < θ)
    (hEs : ∀ j (hj : j ∈ P.slim.centres),
      (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      (aS j = 1 ∨ aS j = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * (P.slim.centre j hj).coord y -
            (aS j * P.edgeB.coord i y + ρ j / ρ i * slimRaw P.slim j i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord y w -
              aS j * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) y w| < θ)
    (hEz : ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => annularCutoff cutoffProfile ((P.zero.zero k hk).radial y)) ∩
        ball i (20 * Δ * ρ i)).Nonempty →
      (aZ k = 1 ∨ aZ k = -1) ∧ ∀ y ∈ ball i (20 * Δ * ρ i),
        |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial y -
            (aZ k * P.edgeB.coord i y +
              (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) y, (ρ i)⁻¹ ^ 2 * g.inner y w w = 1 →
            |(P.zero.zero k hk).radius / ρ i * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial y w -
              aZ k * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) y w| < θ)
    {x : X} (hx : x ∈ ball i (100 * Δ * ρ i)) (hη : |P.edgeB.coord i x| ≤ 8 * Δ)
    (ht : edgeHeight P.toLocalChartFamilyWithEdgeFamilyOn x ≤ 8 * Δ) :
    ‖(ρ i)⁻¹ • Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
        x -
        edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
          (edgeModelBlockSign P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ)
          (edgeModelBlockShift P.toLocalChartFamilyWithEdgeFamilyOn P.zero i) (P.edgeB.coord i x)‖ ≤
        (edgeSlimListCountBound + 2) * (4 * (50 * (egpProfileConst + 1)) * θ) ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero))
                x w -
          fderiv ℝ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
            (edgeModelBlockSign P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ)
            (edgeModelBlockShift P.toLocalChartFamilyWithEdgeFamilyOn P.zero i)) (P.edgeB.coord i x)
            (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w)‖ ≤
          (edgeSlimListCountBound + 2) * (4 * (50 * (egpProfileConst + 1)) * θ) := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hΔΛ0 : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith only [hLΛ]
  have hF : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
      (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x :=
    (contMDiff_globalBlockMap_of_edge_cutoff_tsupport_subset_ball P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ0 (by linarith only [he])
      (fun j hj => (LocalChartFamilyWithEdgeFamilyOn.tsupport_edgeB_cutoff_subset P.toLocalChartFamilyWithEdgeFamilyOn hΛ hΔ0
          hμ hτ hΔΛ hj).2.2) x).mdifferentiableAt (by simp)
  have htag := fun t => edge_model_tag_comparison P hΛ hΔ hLΛ hμ hτ he hT hσc hθ0 hθ1 hi aS aE aZ hEe hEs
    hEz hx hη ht t
  obtain ⟨sgn, hsgn⟩ : ∃ f : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ,
      f = edgeModelBlockSign P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ f : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ,
      f = edgeModelBlockShift P.toLocalChartFamilyWithEdgeFamilyOn P.zero i := ⟨_, rfl⟩
  rw [← hsgn, ← hcdef] at htag ⊢
  obtain ⟨hB0, -, -, -⟩ := block_bounds
  have hδ : 0 ≤ 4 * (50 * (egpProfileConst + 1)) * θ := by positivity
  have hcard := edgeModelListed_card_le P hΛ hΔ hLΛ he hT i
  have hcomp0 := edgeModelComponent_eq_zero_of_not_listed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c
  have hdiff : ∀ t, Differentiable ℝ (edgeModelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c
      t) :=
    fun t => (contDiff_edgeModelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c t).differentiable
      (by simp)
  have hQ : ∀ t, edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i t →
      t ∈ zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero := by
    intro t hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases t with j | j | j | k | q
    · exact hl.elim
    · rfl
    · rfl
    · rfl
    · exact hl.elim
  have hfin : Real.sqrt ((Finset.univ.filter
      (edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i)).card : ℝ) *
      (4 * (50 * (egpProfileConst + 1)) * θ) ≤
      (edgeSlimListCountBound + 2) * (4 * (50 * (egpProfileConst + 1)) * θ) :=
    mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_self_iff.mpr
        ((Nat.eq_zero_or_pos _).imp (fun h => by simp [h]) Nat.one_le_cast.mpr)).trans hcard) hδ
  constructor
  · refine (norm_le_of_active_blocks _
      (Finset.univ.filter (edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i)) hδ ?_ ?_).trans hfin
    · intro t htS
      have hl := (Finset.mem_filter.mp htS).2
      rw [PiLp.sub_apply, PiLp.smul_apply]
      change ‖(ρ i)⁻¹ • blockRestrict (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
          (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x) t -
        edgeModelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c t (P.edgeB.coord i x)‖ ≤ _
      rw [blockRestrict_apply]
      simp only [hQ t hl, ↓reduceIte]
      exact ((htag t).1 hl).1
    · intro t htS
      have hl : ¬ edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i t := fun h =>
        htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [PiLp.sub_apply, PiLp.smul_apply]
      change (ρ i)⁻¹ • blockRestrict (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
          (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x) t -
        edgeModelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c t (P.edgeB.coord i x) = 0
      rw [blockRestrict_apply]
      by_cases hQt : t ∈ zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      · simp only [hQt, ↓reduceIte]
        rcases (htag t).2 hl with hxs | hQ'
        · exact (edge_graph_unlisted_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c t hl hxs 0).1
        · exact absurd hQt hQ'
      · simp only [hQt, ↓reduceIte, smul_zero, hcomp0 t hl]
        simp
  · intro w hw
    have hfun : Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn
        P.zero) =
        fun y => blockRestrict (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
          (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero y) := rfl
    have hD := mvfderiv_clm_comp (Iint := 𝓘(ℝ, E3))
      (blockRestrict (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero))
      (f := globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) hF w
    rw [hfun]
    have hcompD : ∀ t, mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x w t =
        mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero y t) x w :=
      fun t => DifferentialGeometry.Geometry.Metric.mvfderiv_blockMap_apply (R := blockRadius P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
        (ζ := blockCutoff P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (η := blockCoord P.toLocalChartFamilyWithEdgeFamilyOn
            P.zero)
        hF w t
    have hΦD : ∀ t, fderiv ℝ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c)
        (P.edgeB.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w) t =
        fderiv ℝ (edgeModelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c t)
            (P.edgeB.coord i x)
          (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w) :=
      fun t => fderiv_blockGraph_apply hdiff _ _ t
    rw [hD]
    refine (norm_le_of_active_blocks _
      (Finset.univ.filter (edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i)) hδ ?_ ?_).trans hfin
    · intro t htS
      have hl := (Finset.mem_filter.mp htS).2
      rw [PiLp.sub_apply, PiLp.smul_apply, blockRestrict_apply, hΦD t]
      simp only [hQ t hl, ↓reduceIte]
      rw [hcompD t]
      exact ((htag t).1 hl).2 w hw
    · intro t htS
      have hl : ¬ edgeModelListed P.toLocalChartFamilyWithEdgeFamilyOn P.zero i t := fun h =>
        htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [PiLp.sub_apply, PiLp.smul_apply, blockRestrict_apply, hΦD t]
      by_cases hQt : t ∈ zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      · simp only [hQt, ↓reduceIte]
        rw [hcompD t]
        rcases (htag t).2 hl with hxs | hQ'
        · exact (edge_graph_unlisted_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c t hl hxs w).2
        · exact absurd hQt hQ'
      · simp only [hQt, ↓reduceIte, smul_zero, hcomp0 t hl, fderiv_zero]
        simp

end Family

end DifferentialGeometry.Geometry.Collapse
