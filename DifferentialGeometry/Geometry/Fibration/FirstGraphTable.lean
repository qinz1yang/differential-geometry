module

public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanOne
public import DifferentialGeometry.Geometry.Fibration.FirstGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Centre

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNR_PLNg
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNR_PLNg
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCR_PLNg
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

open Classical in
theorem centre_table
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) {eg θ : ℝ} (heg : 0 < eg) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hθ : θ ≤ eg / (100 * tcpGraphConst ^ 2))
    (hΔΛ : 1000 * tcpGraphConst * Δ * Λ < eg) {i : X} (hi : i ∈ P.circle.centres)
    (hCrow : ∀ j (hj : j ∈ P.circle.centres),
      (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
      ∃ A : ℝ² →L[ℝ] ℝ², A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
        ∀ x ∈ ball i (10 * ρ i),
          ‖(ρ j / ρ i) • cgpCircleCoord P.toLocalChartFamily j hj x -
              A (cgpCircleCoord P.toLocalChartFamily i hi x) -
              (ρ j / ρ i) • circleRaw P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas j i‖ ≤ θ / 2 ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(ρ j / ρ i) • mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x w -
                A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
              θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hSrow : ∀ j (hj : j ∈ P.slim.centres),
      (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
      ∃ A : ℝ² →L[ℝ] ℝ¹, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
        ∀ x ∈ ball i (10 * ρ i),
          ‖(ρ j / ρ i) • EuclideanSpace.single 0 ((P.slim.centre j hj).coord x) -
              A (cgpCircleCoord P.toLocalChartFamily i hi x) -
              (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawFirstCoord P.toLocalChartFamily j i)‖ ≤
            θ / 2 ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(ρ j / ρ i) • EuclideanSpace.single 0
                  (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w) -
                A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
              θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hErow : ∀ j ∈ P.edge.centres,
      (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
      ∃ A : ℝ² →L[ℝ] ℝ¹, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
        ∀ x ∈ ball i (10 * ρ i),
          ‖(ρ j / ρ i) • EuclideanSpace.single 0 (P.edge.coord j x) -
              A (cgpCircleCoord P.toLocalChartFamily i hi x) -
              (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRaw P.toLocalChartFamily j i)‖ ≤
            θ / 2 ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(ρ j / ρ i) • EuclideanSpace.single 0 (mvfderiv 𝓘(ℝ, E3) (P.edge.coord j) x w) -
                A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
              θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hZrow : ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
      ∃ A₀ : ℝ² →L[ℝ] ℝ¹,
        A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
        ∀ x ∈ ball i (10 * ρ i),
          ‖EuclideanSpace.single 0 ((P.zero.zero k hk).radius / ρ i *
                ((P.zero.zero k hk).radial x - (P.zero.zero k hk).radial i)) -
              A₀ (cgpCircleCoord P.toLocalChartFamily i hi x)‖ ≤ θ / 2 ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖EuclideanSpace.single 0 ((P.zero.zero k hk).radius / ρ i *
                  mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w) -
                A₀ (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
              θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hH : ((∀ j ∈ P.edge.centres, ¬ (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty) →
          ∀ j, ∀ x ∈ ball i (10 * ρ i), P.edge.cutoff j x = 0) ∧
        ((∃ j ∈ P.edge.centres, (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty) →
          (∀ x ∈ ball i (10 * ρ i), P.edge.smoothing x / ρ x < 3 * Δ / 20 ∧
            ∀ j ∈ P.edge.centres, x ∈ ball j (100 * Δ * ρ j) →
              P.edge.cutoff j x = edgeCoordinateProfile (P.edge.coord j x / Δ)) ∨
          ∃ B : ℝ² →L[ℝ] ℝ¹, B.comp (ContinuousLinearMap.adjoint B) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x ∈ ball i (10 * ρ i),
              Δ / 10 ≤ P.edge.smoothing x / ρ x ∧ P.edge.smoothing x / ρ x ≤ 181 * Δ / 20 ∧
              ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => P.edge.smoothing y / ρ y) x ∧
              ‖EuclideanSpace.single 0 (P.edge.smoothing x / ρ x - P.edge.smoothing i / ρ i) -
                  B (cgpCircleCoord P.toLocalChartFamily i hi x -
                    cgpCircleCoord P.toLocalChartFamily i hi i)‖ ≤ θ / 2 ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                ‖EuclideanSpace.single 0
                      (mvfderiv 𝓘(ℝ, E3) (fun y => P.edge.smoothing y / ρ y) x w) -
                    B (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
                  θ / 20 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) ∧
                |mvfderiv 𝓘(ℝ, E3) (fun y => P.edge.smoothing y / ρ y) x w| ≤
                  2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))) :
    ∃ (Ac : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ² →L[ℝ] ℝ²)
      (cc : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ²)
      (A1 : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ² →L[ℝ] ℝ)
      (c1 : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ),
      (∀ a, ‖fderiv ℝ (tcpModelGraph P.toLocalChartFamily P.zero i
            (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
            Ac cc A1 c1 Bτ cτ) a‖ ≤ tcpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (tcpModelGraph P.toLocalChartFamily P.zero i
            (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
            Ac cc A1 c1 Bτ cτ)) a‖ ≤ tcpGraphConst) ∧
      ∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x‖ ≤ 8 →
        ‖(ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x -
            (tcpModelGraph P.toLocalChartFamily P.zero i
            (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
            Ac cc A1 c1 Bτ cτ) (cgpCircleCoord P.toLocalChartFamily i hi x)‖ < eg ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w -
              fderiv ℝ (tcpModelGraph P.toLocalChartFamily P.zero i
            (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
            Ac cc A1 c1 Bτ cτ) (cgpCircleCoord P.toLocalChartFamily i hi x)
                (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
            eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hθ0' := hθ0.le
  have hΔΛs : 100 * Δ * Λ ≤ 1 / 100 := by linarith only [hLΛ]
  have he8 : e ≤ 1 / 8 := by linarith only [he]
  have hT20 : (20 : ℝ) ≤ T := by linarith only [hT, hΔ]
  have hΛ20 : Λ ≤ 1 / 20 := by
    have hΛΔ : Λ ≤ Δ * Λ := le_mul_of_one_le_left hΛ hΔ
    linarith only [hΛΔ, hLΛ]
  obtain ⟨hcnt, hcirc, hslim, hedge, -, hzero⟩ :=
    localChartFamily_support_bounds P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas hΛ hΔ hμ hτ hLΛ hLmax he hT i
  have hγ : 0 ≤ γ := circle_quality_nonneg P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas hi
  obtain ⟨-, -, hS1, hE1, -, -, -⟩ :=
    exists_comparison_list_of_circle_centre P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas hΛ hΔ hμ hτ hLΛ hLmax he hT hγ hi
  choose! Acf hAcf using hCrow
  choose! Asf hAsf using hSrow
  choose! Aef hAef using hErow
  choose! Azf hAzf using hZrow
  obtain ⟨τf, Bτ, cτ, hBτ, hcut, hτm, hτx⟩ := height_data
    P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas hΔ hi hθ0'
    (fun j hj hm => (hedge j hj hm).2.2.1.trans (hedge j hj hm).2.2.2.1) hH
  obtain ⟨hcount, hcountE⟩ := tcpListed_card P.toLocalChartFamily P.zero i hcnt
  set S := tcpListedTags P.toLocalChartFamily P.zero i with hSdef
  set Se := tcpListedEdges P.toLocalChartFamily i with hSedef
  set Ac := tcpAcOf P.toLocalChartFamily P.zero Acf with hAcdef
  set cc := tcpCcOf P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i with hccdef
  set A1 := affineBlockRow P.toLocalChartFamily P.zero i Asf Aef Azf with hA1def
  set c1 := tcpC1Of P.toLocalChartFamily P.zero i with hc1def
  have hown : ∀ j : P.circle.finite_centres.toFinset, j.1 = i →
      (.inl j : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ S :=
    fun j h => (mem_tcpListedTags (i := i)).mpr (Or.inl h)
  have hSe : ∀ j : P.toLocalChartFamily.edge.finite_centres.toFinset,
      (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∉ S :=
    fun j h => (mem_tcpListedTags (i := i)).mp h
  have hClist : ∀ j : P.circle.finite_centres.toFinset, j.1 ≠ i →
      (.inl j : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ S →
      (tsupport (P.circle.cutoff j.1) ∩ ball i (10 * ρ i)).Nonempty := by
    intro j hji hjS
    rcases (mem_tcpListedTags (i := i)).mp hjS with h | h
    · exact (hji h).elim
    · exact h
  have hzs : ∀ k : P.zero.finite_centres.toFinset,
      (.inr (.inr (.inr (.inl k))) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ S →
      1 ≤ (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i := by
    intro k hkS
    have hm := (mem_tcpListedTags (i := i)).mp hkS
    have hk := (Set.Finite.mem_toFinset _).mp k.2
    have hsh := ((hzero k.1 hk hm).1 i (mem_ball_self (by positivity))).2
    have hib : i ∈ ball k.1 (P.zero.zero k.1 hk).radius := by
      rw [mem_ball, dist_comm]
      have := (P.zero.zero k.1 hk).radius_pos
      linarith only [hsh, this]
    have h := LocalChartAtlasWithResidual.zero_ratio_of_meets P hT20 hΛ20 hk
      ⟨i, hib, mem_ball_self (by positivity)⟩
    have : (1 : ℝ) ≤ T / 20 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith only [hT20]
    linarith only [h, this]
  refine ⟨Ac, cc, A1, c1, Bτ, cτ, fun a => ?_, fun x hxi h8 => ?_⟩
  · refine firstGraph_model_bounds P.toLocalChartFamily P.zero i S Se Ac cc A1 c1 Bτ cτ hΔ hown
      (fun j hji hjS => ?_) (fun j hjS => ?_) (fun k hkS => ⟨?_, hzs k hkS⟩) (fun j hj => ?_)
      (hBτ.trans one_le_two) hcount hcountE a
    · have hm := hClist j hji hjS
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      exact ⟨_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ (hAcf j.1 hj hm).1,
        (hcirc j.1 hj hm).1⟩
    · have hm := (mem_tcpListedTags (i := i)).mp hjS
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      exact ⟨EuclideanSpace.norm_proj_zero_comp_le _
        (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ (hAsf j.1 hj hm).1),
        (hS1 j.1 hj hm).1.1.le⟩
    · have hm := (mem_tcpListedTags (i := i)).mp hkS
      have hk := (Set.Finite.mem_toFinset _).mp k.2
      exact EuclideanSpace.norm_proj_zero_comp_le _
        (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ (hAzf k.1 hk hm).1)
    · have hm := (mem_tcpListedEdges (i := i)).mp hj
      have hjc := (Set.Finite.mem_toFinset _).mp j.2
      have hr := (hedge j.1 hjc hm).1
      exact ⟨norm_edge_row_le hr.1 _
        (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ (hAef j.1 hjc hm).1), hr⟩
  · have hx : x ∈ ball i (10 * ρ i) :=
      mem_ball.mpr (LocalChartAtlasWithResidual.dist_lt_of_norm_coord_le P hi (mem_ball.mp hxi) h8)
    have hF : MDifferentiableAt 𝓘(ℝ, E3)
        𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (cgpGlobalMap P.toLocalChartFamily P.zero) x :=
      (rowE P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas.toLocalChartFamilyE P.zero hΛ hΔ0 hμ hτ
        hΔΛs he8).mdifferentiableAt (by simp)
    have hpt := firstGraph_point P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas hi S Se Ac cc A1 c1 Bτ cτ
      τf hθ0' hθ1 hΔ hΛ hF hx hxi h8 hown hSe (fun j hji hjS => ?_) (fun j hjS => ?_)
      (fun k hkS => ?_) (fun k => ?_) ?_ hcut
      (fun y hy k hk => image_eq_zero_of_notMem_tsupport
        (fun hyt => hk ((mem_tcpListedEdges (i := i)).mpr ⟨y, hyt, hy⟩)))
      hτm hcountE
      (fun j hji hjS hxt => hjS ((mem_tcpListedTags (i := i)).mpr (Or.inr ⟨x, hxt, hx⟩)))
      (fun j hjS hxt => hjS ((mem_tcpListedTags (i := i)).mpr ⟨x, hxt, hx⟩))
      (fun k hkS hxt => hkS ((mem_tcpListedTags (i := i)).mpr ⟨x, hxt, hx⟩))
    · have hcardA := tcpModelActive_card_le P.toLocalChartFamily P.zero S Se hcount
      have hlt := budget_lt heg hθ0' hθ hΔ hΛ hΔΛ hcardA
      refine ⟨hpt.1.trans_lt hlt, fun w => (hpt.2 w).trans ?_⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlt.le (Real.sqrt_nonneg _)
    · have hm := hClist j hji hjS
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      obtain ⟨hco, hTC⟩ := hAcf j.1 hj hm
      obtain ⟨hratio, -, hsub1, hsub2, -⟩ := hcirc j.1 hj hm
      exact ⟨hsub2 (hsub1 hx), hratio,
        _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ hco, (hTC x hx).1,
        (hTC x hx).2⟩
    · have hm := (mem_tcpListedTags (i := i)).mp hjS
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      obtain ⟨hco, hTC⟩ := hAsf j.1 hj hm
      obtain ⟨-, -, -, hsub, hsub', -⟩ := hslim j.1 hj hm
      obtain ⟨hratio', hsm⟩ := hS1 j.1 hj hm
      exact ⟨hsub' (hsub hx), hratio'.1.le,
        (hsm.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp),
        EuclideanSpace.norm_proj_zero_comp_le _
          (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ hco),
        EuclideanSpace.abs_mul_sub_proj_zero_sub_mul_le_of_norm_le _ _ (hTC x hx).1,
        fun w => EuclideanSpace.abs_mul_sub_proj_zero_le_of_norm_smul_single_le _ _
          ((hTC x hx).2 w)⟩
    · have hm := (mem_tcpListedTags (i := i)).mp hkS
      have hk := (Set.Finite.mem_toFinset _).mp k.2
      obtain ⟨hco, hTC⟩ := hAzf k.1 hk hm
      obtain ⟨-, O, hO, hDO, hsmO⟩ := hzero k.1 hk hm
      refine ⟨hzs k hkS, (hsmO.contMDiffAt (hO.mem_nhds (hDO hx))).mdifferentiableAt (by simp),
        EuclideanSpace.norm_proj_zero_comp_le _
          (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ hco),
        EuclideanSpace.abs_mul_sub_proj_zero_sub_mul_le_of_norm_single_le _ _ (hTC x hx).1,
        fun w => ?_⟩
      have h := (hTC x hx).2 w
      rw [DifferentialGeometry.Analysis.norm_single_sub] at h
      exact h
    · have hm := (mem_tcpListedEdges (i := i)).mp k.2
      have hjc := (Set.Finite.mem_toFinset _).mp k.1.2
      obtain ⟨hco, hTC⟩ := hAef k.1.1 hjc hm
      have hr := (hedge k.1.1 hjc hm).1
      obtain ⟨-, hsm⟩ := hE1 k.1.1 hjc hm
      refine ⟨hr, norm_edge_row_le hr.1 _
          (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint _ hco),
        hsm.contMDiffAt (isOpen_ball.mem_nhds hx),
        (edge_conv hr.1 _ _ (hTC x hx).1).trans (by linarith only [hθ0']), fun w => ?_⟩
      refine (edge_deriv_conv hr.1 _ _ ((hTC x hx).2 w)).trans (le_of_eq ?_)
      ring
    · obtain ⟨h1, h2, h3⟩ := hτx x hx
      refine ⟨h1, hBτ.trans one_le_two, h2.trans (by linarith only [hθ0']),
        fun w => (h3 w).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hθ0']) (Real.sqrt_nonneg _)

end Centre

local instance instMetricNC14_PLNr {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNr {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNr {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem row_table {eg ν : ℝ} (heg : 0 < eg) (heg1 : eg < 1 / 100) (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θ : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θ ∧
    θ < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
        e T V vs ζ Λz),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
      b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ →
      ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      1000 * tcpGraphConst * Δ * Λ < eg →
      ∀ i (hi : i ∈ P.circle.centres),
        ∃ (Ac : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ² →L[ℝ] ℝ²)
          (cc : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ²)
          (A1 : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ² →L[ℝ] ℝ)
          (c1 : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ),
          (∀ a, ‖fderiv ℝ (tcpModelGraph P.toLocalChartFamily P.zero i
                (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
                Ac cc A1 c1 Bτ cτ) a‖ ≤ tcpGraphConst ∧
            ‖fderiv ℝ (fderiv ℝ (tcpModelGraph P.toLocalChartFamily P.zero i
                (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
                Ac cc A1 c1 Bτ cτ)) a‖ ≤ tcpGraphConst) ∧
          ∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x‖ ≤ 8 →
            ‖(ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x -
                (tcpModelGraph P.toLocalChartFamily P.zero i
                (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
                Ac cc A1 c1 Bτ cτ) (cgpCircleCoord P.toLocalChartFamily i hi x)‖ < eg ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w -
                  fderiv ℝ (tcpModelGraph P.toLocalChartFamily P.zero i
                (tcpListedTags P.toLocalChartFamily P.zero i) (tcpListedEdges P.toLocalChartFamily i)
                Ac cc A1 c1 Bτ cτ) (cgpCircleCoord P.toLocalChartFamily i hi x)
                    (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
                eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  obtain ⟨hθ0, hθ1⟩ := firstGraph_theta heg heg1
  set θ := eg / (100 * tcpGraphConst ^ 2) with hθdef
  have hθ21 : θ ^ 2 / 1000 ≤ 1 := by
    have h1 : θ ^ 2 ≤ 1 := by nlinarith
    linarith
  obtain ⟨σ1, hσ1, hσ11, η21, hη21, γ01, hγ01, hcirc⟩ := circle_row hθ0 hθ1 hν hν1
  obtain ⟨σ2, hσ2, -, γ02, hγ02, hslim⟩ := slim_constant_comparison hθ0 hθ1 hν hν1
  obtain ⟨σ3, hσ3, -, γ03, hγ03, hedge⟩ := exists_edge_chart_comparison_of_circle_centre hθ0 hθ1 hν hν1
  obtain ⟨σ4, hσ4, -, η24, hη24, γ04, hγ04, η14, hη14, hzero⟩ := exists_coisometric_zero_comparison hθ0 hθ1 hν hν1
  obtain ⟨σ5, hσ5, -, η25, hη25, γ05, hγ05, ηc, hηc, hheight⟩ := height_comparison hθ0 hθ1 hν hν1
  set σ := min σ1 (min σ2 (min σ3 (min σ4 σ5))) with hσdef
  have hσ0 : 0 < σ := lt_min hσ1 (lt_min hσ2 (lt_min hσ3 (lt_min hσ4 hσ5)))
  have hσle1 : σ ≤ σ1 := min_le_left _ _
  have hσle2 : σ ≤ σ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσle3 : σ ≤ σ3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσle4 : σ ≤ σ4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hσle5 : σ ≤ σ5 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  set η₂ := min η21 (min η24 η25) with hη₂def
  set γ₀ := min γ01 (min γ02 (min γ03 (min γ04 γ05))) with hγ₀def
  refine ⟨σ, hσ0, hσle1.trans hσ11, η₂, γ₀, ηc, θ, lt_min hη21 (lt_min hη24 hη25),
    lt_min hγ01 (lt_min hγ02 (lt_min hγ03 (lt_min hγ04 hγ05))), hηc, hθ0, hθ1,
    fun Δ hΔ => ?_⟩
  obtain ⟨η12, hη12, hslimΔ⟩ := hslim Δ (by linarith)
  obtain ⟨η13, hη13, hedgeΔ⟩ := hedge Δ (by linarith)
  refine ⟨min η12 (min η13 η14), lt_min hη12 (lt_min hη13 hη14), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hμ hτ hLΛ hLmax he hT hε hε1 hσc0 hσcθ hμΔ hν3 hβ3 h3β2 hβ2 hγ hγc hγcγ hβc hb hβ1 hσs
    hσsθ hvs hζ hζθ hεr hΛz hσL hΔΛ i hi
  have hΔ1 : (1 : ℝ) ≤ Δ := le_trans (by norm_num) hΔ
  have hinv : ∀ σ' : ℝ, σ ≤ σ' → σ'⁻¹ ≤ Lmax := fun σ' h => (inv_anti₀ hσ0 h).trans hσL
  have hγ' : ∀ γ' : ℝ, γ₀ ≤ γ' → γ ≤ γ' := fun γ' h => hγ.trans h
  have hCrow := hcirc P.toLocalChartAtlas hΛ hΔ1 hμ hτ hLΛ hLmax he hT hν3 hβ3
    (h3β2.trans hσle1) (hβ2.trans (min_le_left _ _))
    (hγ' _ (min_le_left _ _)) (hinv _ hσle1) i hi
  have hSrow := hslimΔ P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithSlimValue hΛ hμ hτ hLΛ hLmax he hT hν3
    hβ3 (h3β2.trans hσle2) (hγ' _ ((min_le_right _ _).trans (min_le_left _ _)))
    (hβ1.trans (min_le_left _ _)) hσs hσsθ hvs (hinv _ hσle2) i hi
  have hErow := hedgeΔ P.toLocalChartAtlas hΛ hμ hτ hLΛ hLmax he hT hν3 hβ3 (h3β2.trans hσle3)
    (hγ' _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hb.trans ((min_le_right _ _).trans (min_le_left _ _))) hσcθ hμΔ (hinv _ hσle3) i hi
  have hZrow := hzero P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithZeroShell hΛ hΔ1 hLΛ he hT hν3 hβ3
    (h3β2.trans hσle4) (hβ2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hγ' _ ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
    (hβ1.trans ((min_le_right _ _).trans (min_le_right _ _))) hζ hζθ hεr hΛz (hinv _ hσle4) i hi
  have hH := hheight P.toLocalChartAtlas hΛ hΔ hμ hτ hLΛ hLmax he hT hε hε1 hσc0
    (hσcθ.trans hθ21) hν3 hβ3 (h3β2.trans hσle5)
    (hβ2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hγ' _ ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
    hγc (hγcγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))) hβc (hinv _ hσle5) i hi
  exact centre_table P.toLocalChartAtlasWithResidual hΛ hΔ1
    hμ hτ hLΛ hLmax he hT heg hθ0 hθ1.le le_rfl hΔΛ hi
    (fun j hj hm => by
      obtain ⟨A, hA, -, hTC⟩ := hCrow j hj hm
      exact ⟨A, hA, hTC⟩)
    (fun j hj hm => by
      obtain ⟨A, hA, -, hTC⟩ := hSrow j hj hm
      exact ⟨A, hA, hTC⟩)
    (fun j hj hm => by
      obtain ⟨A, hA, -, hTC⟩ := hErow j hj hm
      exact ⟨A, hA, hTC⟩)
    (fun k hk hm => by
      obtain ⟨A, hA, -, hTC⟩ := hZrow k hk hm
      exact ⟨A, hA, hTC⟩)
    hH

end DifferentialGeometry.Geometry.Collapse
