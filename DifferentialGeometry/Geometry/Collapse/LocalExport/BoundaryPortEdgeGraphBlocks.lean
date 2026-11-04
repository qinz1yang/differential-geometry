module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeGraphModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortQuantitativeApplications
public import DifferentialGeometry.Geometry.Fibration.EdgeGraphBlocks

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section Coordinate

theorem EdgeFamilyOn.coord_lipschitz_max
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X} (hj : j ∈
        F.centres)
    (y z : X) : |F.coord j y - F.coord j z| ≤ max (1 + σc) 0 / ρ j * dist y z := by
  have hrj := hρ j
  have he : ((Real.toNNReal (1 + σc) : NNReal) : ℝ) * ((ρ j)⁻¹ * dist y z) =
      max (1 + σc) 0 / ρ j * dist y z := by
    rw [Real.coe_toNNReal']
    field_simp
  unfold Collapse.EdgeFamilyOn.coord Collapse.EdgeFamilyOn.coordOfMem
  rw [dite_eq_left hj]
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have h := C.lipschitz.dist_le_mul y z
  change |C.coord y - C.coord z| ≤
    ((Real.toNNReal (1 + σc) : NNReal) : ℝ) * ((ρ j)⁻¹ * @dist X mX.toDist y z) at h
  change |C.coord y - C.coord z| ≤ max (1 + σc) 0 / ρ j * @dist X mX.toDist y z
  linarith

theorem EdgeFamilyOn.abs_deriv_le_max
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {i : X} (hi : i ∈
        F.centres)
    {x : X} (hx : x ∈ ball i (100 * Δ * ρ i)) (w : TangentSpace 𝓘(ℝ, E3) x)
    (hw : (ρ i)⁻¹ ^ 2 * g.inner x w w = 1) :
    |mvfderiv 𝓘(ℝ, E3) (F.coord i) x w| ≤ max (1 + σc) 0 := by
  have hri := hρ i
  have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (F.coord i) x :=
    ((F.contMDiffOn_coord hi).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by
        simp)
  have h := abs_mvfderiv_le_of_lipschitzOn_riem g hmetric isOpen_univ (mem_univ x) hud
    (fun y _ z _ => F.coord_lipschitz_max hi y z) w
  have hg : g.inner x w w = ρ i ^ 2 := by
    have h2 : (ρ i)⁻¹ ^ 2 * ρ i ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hri.ne', one_pow]
    have h3 : (ρ i)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hri.ne')
    exact mul_left_cancel₀ h3 (hw.trans h2.symm)
  rw [hg, Real.sqrt_sq hri.le] at h
  have he : max (1 + σc) 0 / ρ i * ρ i = max (1 + σc) 0 := by field_simp
  linarith

end Coordinate

section Tags

theorem edge_graph_own_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j))
    {i : X} (hi : i ∈ L.edgeB.centres) (sgn c : BlockTag L Z → ℝ)
    (j : L.edgeB.finite_centres.toFinset) (hj : j.1 = i) {x : X}
    (hx : x ∈ ball i (100 * Δ * ρ i)) (hη : |L.edgeB.coord i x| ≤ 8 * Δ)
    (ht : edgeHeight L x ≤ 8 * Δ) (w : TangentSpace 𝓘(ℝ, E3) x) :
    (ρ i)⁻¹ • globalBlockMap L Z x (.inr (.inr (.inl j))) =
        edgeModelComponent L Z i sgn c (.inr (.inr (.inl j))) (L.edgeB.coord i x) ∧
      (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y (.inr (.inr (.inl j)))) x w =
        fderiv ℝ (edgeModelComponent L Z i sgn c (.inr (.inr (.inl j)))) (L.edgeB.coord
            i x)
          (mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w) := by
  rcases j with ⟨j, hjm⟩
  dsimp only at hj
  subst hj
  have hri := hρ j
  have hζ1 : L.edgeB.cutoff j x = 1 := L.edgeB.cutoff_eq_one_of_le hΔ hi hx hη ht
  have hζle : ∀ y, L.edgeB.cutoff j y ≤ 1 := fun y => (edgeCutoff_mem_Icc L hΔ j y).2
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edgeB.cutoff j) x :=
    (L.edgeB.contMDiff_cutoff_of_margin hΔ L.contMDiff_scale.continuous (hmargin j hi)
      x).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => L.edgeB.cutoff j y - 1) x :=
    hζd.sub mdifferentiableAt_const
  have hmax : IsLocalMax (fun y => L.edgeB.cutoff j y - 1) x :=
    Eventually.of_forall fun y => by
      change L.edgeB.cutoff j y - 1 ≤ L.edgeB.cutoff j x - 1
      rw [hζ1]
      linarith [hζle y]
  have hdψ := hmax.mvfderiv_eq_zero (I := 𝓘(ℝ, E3)) BoundarylessManifold.isInteriorPoint
  have hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edgeB.coord j) x :=
    ((L.edgeB.contMDiffOn_coord hi).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, globalBlockMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))) =
      ρ j • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
        (1 * L.edgeB.coord j y)) + (L.edgeB.cutoff j y - 1) • (ρ j • blockLift
          ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) (L.edgeB.coord j
              y))) :=
    Eventually.of_forall fun y => own_block_split (ρ j) (L.edgeB.cutoff j y)
        (L.edgeB.coord j y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => globalBlockMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))))
    (W := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := L.edgeB.coord j) (ψ := fun y => L.edgeB.cutoff j y - 1)
    (r := ρ j) (s := 1) (R := ρ j) hB hcd (hW₀ _) (hW₀ _) hψd (by rw [hζ1, sub_self]) hdψ w
  have hown : edgeModelComponent L Z j sgn c (.inr (.inr (.inl ⟨j, hjm⟩))) =
      blockLift ∘ fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)) := by
    simp only [edgeModelComponent, ite_true]
    rfl
  rw [hown, fderiv_clm_comp_apply blockLift (hW₀ _), hv, hd, inv_smul_smul₀ hri.ne',
    inv_smul_smul₀ hri.ne', one_mul, one_mul]
  exact ⟨rfl, rfl⟩

theorem edge_graph_edge_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 1 ≤ Δ)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j))
    {i : X} (sgn c : BlockTag L Z → ℝ) (j : L.edgeB.finite_centres.toFinset) (hji : j.1 ≠ i)
    (hjl : j.1 ∈ edgeComparisonList L i) (hs : 99 / 100 ≤ ρ j.1 / ρ i) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hσ : |sgn (.inr (.inr (.inl j)))| ≤ 1) {x : X} (hxj : x ∈ ball j.1 (100 * Δ * ρ j.1))
    (ht : edgeHeight L x ≤ 8 * Δ) (w : TangentSpace 𝓘(ℝ, E3) x)
    (hu : |ρ j.1 / ρ i * L.edgeB.coord j.1 x - (sgn (.inr (.inr (.inl j))) *
        L.edgeB.coord i x +
      c (.inr (.inr (.inl j))))| < θ)
    (hdu : |ρ j.1 / ρ i * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord j.1) x w -
      sgn (.inr (.inr (.inl j))) * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ)
    (hda : |mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| ≤ 2) :
    ‖(ρ i)⁻¹ • globalBlockMap L Z x (.inr (.inr (.inl j))) -
        edgeModelComponent L Z i sgn c (.inr (.inr (.inl j))) (L.edgeB.coord i x)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ ∧
      ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y (.inr (.inr (.inl j)))) x w -
        fderiv ℝ (edgeModelComponent L Z i sgn c (.inr (.inr (.inl j)))) (L.edgeB.coord
            i x)
          (mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w)‖ ≤ 4 * (50 * (egpProfileConst + 1)) *
              θ := by
  rcases j with ⟨j, hjm⟩
  dsimp only at hji hjl hs hxj hσ hu hdu ⊢
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hri := hρ i
  have hrj := hρ j
  have hjc : j ∈ L.edgeB.centres := (Set.Finite.mem_toFinset _).mp hjm
  obtain ⟨sj, hsjdef⟩ : ∃ sj : ℝ, sj = ρ j / ρ i := ⟨_, rfl⟩
  rw [← hsjdef] at hs hu hdu
  have hsj0 : sj ≠ 0 := by rw [hsjdef]; exact (div_pos hrj hri).ne'
  have hrs : ρ i * sj = ρ j := by
    rw [hsjdef, mul_comm]
    exact div_mul_cancel₀ (ρ j) hri.ne'
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edgeB.cutoff j) x :=
    (L.edgeB.contMDiff_cutoff_of_margin hΔ0 L.contMDiff_scale.continuous (hmargin j hjc)
      x).mdifferentiableAt (by simp)
  have hcc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.edgeB.coord j) x :=
    (L.edgeB.contMDiffOn_coord hjc).contMDiffAt (isOpen_ball.mem_nhds hxj)
  have hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edgeB.coord j) x :=
    hcc.mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => scaledEdgeCoordinateProfile Δ (L.edgeB.coord j y)) x :=
    ((contDiff_scaledEdgeCoordinateProfile Δ).contMDiff.contMDiffAt.comp x
      hcc).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => L.edgeB.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edgeB.coord j y))
          x :=
    hζd.sub hφd
  have hψ0 : L.edgeB.cutoff j x - scaledEdgeCoordinateProfile Δ (L.edgeB.coord j x) =
      0 := by
    rw [L.edgeB.cutoff_eq_coordinateProfile_of_le hΔ0 hjc hxj ht, sub_eq_zero]
    rfl
  have hmax : IsLocalMax
      (fun y => L.edgeB.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edgeB.coord j y))
          x := by
    filter_upwards [isOpen_ball.mem_nhds hxj] with y hy
    change L.edgeB.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edgeB.coord j y) ≤
      L.edgeB.cutoff j x - scaledEdgeCoordinateProfile Δ (L.edgeB.coord j x)
    rw [hψ0, L.edgeB.cutoff_eq_formula hjc hy]
    have h1 := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9 (L.edgeB.coord j y / Δ)
    have h2 := descendingIntervalProfile_mem_Icc 8 9 (L.edgeB.smoothing y / ρ y / Δ)
    change intervalPlateauProfile (-9) (-8) 8 9 (L.edgeB.coord j y / Δ) *
        descendingIntervalProfile 8 9 (L.edgeB.smoothing y / ρ y / Δ) -
      intervalPlateauProfile (-9) (-8) 8 9 (L.edgeB.coord j y / Δ) ≤ 0
    exact sub_nonpos.mpr (mul_le_of_le_one_right h1.1 h2.2)
  have hdψ := hmax.mvfderiv_eq_zero (I := 𝓘(ℝ, E3)) BoundarylessManifold.isInteriorPoint
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hWd : Differentiable ℝ (scaledModelBlock Δ sj) :=
    (contDiff_scaledModelBlock Δ sj).differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, globalBlockMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))) =
      ρ i • blockLift (scaledModelBlock Δ sj (sj * L.edgeB.coord j y)) +
        (L.edgeB.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edgeB.coord j y)) •
          (ρ j • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) :
            WithLp 2 (ℝ × ℝ))) (L.edgeB.coord j y))) :=
    Eventually.of_forall fun y =>
      block_split (scaledEdgeCoordinateProfile Δ) hsj0 hrs (L.edgeB.cutoff j y)
        (L.edgeB.coord j y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => globalBlockMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))))
    (W := scaledModelBlock Δ sj)
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := L.edgeB.coord j)
    (ψ := fun y => L.edgeB.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edgeB.coord j
        y))
    (r := ρ i) (s := sj) (R := ρ j) hB hcd (hWd _) (hW₀ _) hψd hψ0 hdψ w
  have hcomp : edgeModelComponent L Z i sgn c (.inr (.inr (.inl ⟨j, hjm⟩))) =
      fun a => blockLift (scaledModelBlock Δ sj
        (sgn (.inr (.inr (.inl ⟨j, hjm⟩))) * a + c (.inr (.inr (.inl ⟨j, hjm⟩))))) := by
    simp only [edgeModelComponent, hji, hjl, ite_true, ite_false, hsjdef]
  obtain ⟨hB0, hBe, -, -⟩ := block_bounds
  have hb := scaledModelBlock_derivative_bounds hΔ hs
  exact tag_compare blockLift norm_blockLift_apply
    ((contDiff_scaledModelBlock Δ sj).of_le (by simp)) hB0
    (fun y => (hb y).1.trans hBe) (fun y => (hb y).2.trans hBe) hθ1 hri.ne' hu hdu hσ hda hcomp
    hv hd

theorem edge_graph_slim_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 1 ≤ Δ) {i : X}
    (sgn c : BlockTag L Z → ℝ) (j : L.slim.finite_centres.toFinset)
    (hjl : j.1 ∈ slimComparisonList L i) (hs : 99 / 100 ≤ ρ j.1 / ρ i) {θ : ℝ}
    (hθ1 : θ ≤ 1) (hσ : |sgn (.inr (.inl j))| ≤ 1) {x : X}
    (hxj : x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1)) (w : TangentSpace 𝓘(ℝ, E3) x)
    (hu : |ρ j.1 / ρ i * (L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x -
      (sgn (.inr (.inl j)) * L.edgeB.coord i x + c (.inr (.inl j)))| < θ)
    (hdu : |ρ j.1 / ρ i * mvfderiv 𝓘(ℝ, E3)
        (L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x w -
      sgn (.inr (.inl j)) * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ)
    (hda : |mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| ≤ 2) :
    ‖(ρ i)⁻¹ • globalBlockMap L Z x (.inr (.inl j)) -
        edgeModelComponent L Z i sgn c (.inr (.inl j)) (L.edgeB.coord i x)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ ∧
      ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (fun y => globalBlockMap L Z y (.inr (.inl j))) x w -
        fderiv ℝ (edgeModelComponent L Z i sgn c (.inr (.inl j)))
          (L.edgeB.coord i x) (mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ := by
  rcases j with ⟨j, hjm⟩
  dsimp only at hjl hs hxj hσ hu hdu ⊢
  have hΔ0 : 0 < Δ := by linarith
  have hri := hρ i
  have hrj := hρ j
  have hjc : j ∈ L.slim.centres := (Set.Finite.mem_toFinset _).mp hjm
  obtain ⟨sj, hsjdef⟩ : ∃ sj : ℝ, sj = ρ j / ρ i := ⟨_, rfl⟩
  rw [← hsjdef] at hs hu hdu
  have hsj0 : sj ≠ 0 := by rw [hsjdef]; exact (div_pos hrj hri).ne'
  have hrs : ρ i * sj = ρ j := by rw [hsjdef]; field_simp
  obtain ⟨cj, hcjdef⟩ : ∃ cj : X → ℝ, cj = (L.slim.centre j hjc).coord := ⟨_, rfl⟩
  have hcc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ cj x := by
    rw [hcjdef]
    exact (slim_support L hΔ0 hjc).2.2.2.contMDiffAt
      (isOpen_ball.mem_nhds hxj)
  have hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) cj x := hcc.mdifferentiableAt (by simp)
  have hcut : ∀ y ∈ ball j (10 ^ 6 * Δ * ρ j),
      L.slim.cutoff j y = sgpProfile (10 ^ 5 * Δ) (cj y) := by
    intro y hy
    have h := L.slim_cutoff_apply hjc y
    have hy' : dist y j < 10 ^ 6 * Δ * ρ j := hy
    simp only [hy', ↓reduceIte] at h
    rw [L.slim.cutoff_eq_centre_cutoff_of_mem hjc, h, hcjdef]
    rfl
  have hψev : (fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hxj] with y hy
    rw [hcut y hy, sub_self]
  have hψ0 : L.slim.cutoff j x - sgpProfile (10 ^ 5 * Δ) (cj x) = 0 := hψev.self_of_nhds
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) x :=
    mdifferentiableAt_const.congr_of_eventuallyEq hψev
  have hmax : IsLocalMax (fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) x := by
    filter_upwards [hψev] with y hy
    change L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y) ≤
      L.slim.cutoff j x - sgpProfile (10 ^ 5 * Δ) (cj x)
    rw [hy, hψ0]
  have hdψ := hmax.mvfderiv_eq_zero (I := 𝓘(ℝ, E3)) BoundarylessManifold.isInteriorPoint
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hWd : Differentiable ℝ (sgpModelBlock (10 ^ 5 * Δ) sj) :=
    (contDiff_sgpModelBlock (10 ^ 5 * Δ) sj).differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, globalBlockMap L Z y (.inr (.inl ⟨j, hjm⟩)) =
      ρ i • blockLift (sgpModelBlock (10 ^ 5 * Δ) sj (sj * cj y)) +
        (L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) •
          (ρ j • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) :
            WithLp 2 (ℝ × ℝ))) (cj y))) := by
    refine Eventually.of_forall fun y => ?_
    rw [hcjdef]
    exact block_split (sgpProfile (10 ^ 5 * Δ)) hsj0 hrs (L.slim.cutoff j y)
      ((L.slim.centre j hjc).coord y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => globalBlockMap L Z y (.inr (.inl ⟨j, hjm⟩)))
    (W := sgpModelBlock (10 ^ 5 * Δ) sj)
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := cj) (ψ := fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y))
    (r := ρ i) (s := sj) (R := ρ j) hB hcd (hWd _) (hW₀ _) hψd hψ0 hdψ w
  have hcomp : edgeModelComponent L Z i sgn c (.inr (.inl ⟨j, hjm⟩)) =
      fun a => blockLift (sgpModelBlock (10 ^ 5 * Δ) sj
        (sgn (.inr (.inl ⟨j, hjm⟩)) * a + c (.inr (.inl ⟨j, hjm⟩)))) := by
    simp only [edgeModelComponent, hjl, ite_true, hsjdef]
  obtain ⟨hB0, -, hBs, -⟩ := block_bounds
  have hℓ : 1 ≤ 10 ^ 5 * Δ := by linarith
  have hb := sgpModelBlock_derivative_bounds hℓ hs
  rw [← hcjdef] at hu hdu
  exact tag_compare blockLift norm_blockLift_apply
    ((contDiff_sgpModelBlock (10 ^ 5 * Δ) sj).of_le (by simp)) hB0
    (fun y => (hb y).1.trans hBs) (fun y => (hb y).2.trans hBs) hθ1 hri.ne' hu hdu hσ hda hcomp
    hv hd

theorem edge_graph_zero_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) {i : X}
    (sgn c : BlockTag L Z → ℝ) (k : Z.finite_centres.toFinset)
    (hkl : k.1 ∈ zeroMeetingList_BPE Z i (20 * Δ))
    (hs : 1 ≤ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i) {θ : ℝ}
    (hθ1 : θ ≤ 1) (hσ : |sgn (.inr (.inr (.inr (.inl k))))| ≤ 1) {x : X}
    (hrad : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)
    (w : TangentSpace 𝓘(ℝ, E3) x)
    (hu : |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x -
      (sgn (.inr (.inr (.inr (.inl k)))) * L.edgeB.coord i x + c (.inr (.inr (.inr (.inl
          k)))))| <
        θ)
    (hdu : |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i * mvfderiv 𝓘(ℝ, E3)
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x w -
      sgn (.inr (.inr (.inr (.inl k)))) * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ)
    (hda : |mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| ≤ 2) :
    ‖(ρ i)⁻¹ • globalBlockMap L Z x (.inr (.inr (.inr (.inl k)))) -
        edgeModelComponent L Z i sgn c (.inr (.inr (.inr (.inl k)))) (L.edgeB.coord i
            x)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ ∧
      ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (fun y => globalBlockMap L Z y (.inr (.inr (.inr (.inl k))))) x w -
        fderiv ℝ (edgeModelComponent L Z i sgn c (.inr (.inr (.inr (.inl k)))))
          (L.edgeB.coord i x) (mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ := by
  rcases k with ⟨k, hkm⟩
  dsimp only at hkl hs hσ hrad hu hdu ⊢
  have hri := hρ i
  have hkc : k ∈ Z.centres := (Set.Finite.mem_toFinset _).mp hkm
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = (Z.zero k hkc).radius := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : X → ℝ, u₀ = (Z.zero k hkc).radial := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ, s₀ = R₀ / ρ i := ⟨_, rfl⟩
  rw [← hR₀, ← hs₀def, ← hu₀] at hu hdu
  rw [← hR₀, ← hs₀def] at hs
  rw [← hu₀] at hrad
  have hs₀0 : s₀ ≠ 0 := by linarith
  have hrs : ρ i * s₀ = R₀ := by rw [hs₀def]; field_simp
  have hψ : (fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) =
      fun _ => (0 : ℝ) := funext fun y => sub_self _
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) x := by
    rw [hψ]
    exact mdifferentiableAt_const
  have hdψ : mvfderiv 𝓘(ℝ, E3)
      (fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) x = 0 := by
    rw [hψ]
    exact mvfderiv_const 0
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hWd : Differentiable ℝ (zeroModelBlock s₀) :=
    (contDiff_zeroModelBlock s₀).differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, globalBlockMap L Z y (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))) =
      ρ i • blockLift (zeroModelBlock s₀ (s₀ * u₀ y)) +
        (annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) •
          (R₀ • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) :
            WithLp 2 (ℝ × ℝ))) (u₀ y))) := by
    refine Eventually.of_forall fun y => ?_
    have hrs' : ρ i * s₀ = (Z.zero k hkc).radius := by rw [hrs, hR₀]
    rw [hR₀, hu₀]
    exact block_split (R := (Z.zero k hkc).radius) (annularCutoff cutoffProfile) hs₀0 hrs'
      (annularCutoff cutoffProfile ((Z.zero k hkc).radial y)) ((Z.zero k hkc).radial y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => globalBlockMap L Z y (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))))
    (W := zeroModelBlock s₀)
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := u₀)
    (ψ := fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y))
    (r := ρ i) (s := s₀) (R := R₀) hB hrad (hWd _) (hW₀ _) hψd (sub_self _) hdψ w
  have hcomp : edgeModelComponent L Z i sgn c (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))) =
      fun a => blockLift (zeroModelBlock s₀
        (sgn (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))) * a +
          c (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))))) := by
    simp only [edgeModelComponent, hkl, ite_true, hs₀def, hR₀]
  obtain ⟨hB0, -, -, hBz⟩ := block_bounds
  have hb := zeroModelBlock_derivative_bounds hs
  exact tag_compare blockLift norm_blockLift_apply
    ((contDiff_zeroModelBlock s₀).of_le (by simp)) hB0
    (fun y => (hb y).1.trans hBz) (fun y => (hb y).2.trans hBz) hθ1 hri.ne' hu hdu hσ hda hcomp
    hv hd

theorem edge_graph_unlisted_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (sgn c : BlockTag L Z → ℝ) (t : BlockTag L Z) (hl : ¬ edgeModelListed L Z i t) {x
        : X}
    (hx : x ∉ tsupport (blockCutoff L Z t)) (w : TangentSpace 𝓘(ℝ, E3) x) :
    (ρ i)⁻¹ • globalBlockMap L Z x t - edgeModelComponent L Z i sgn c t
        (L.edgeB.coord i x) = 0 ∧
      (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y t) x w -
        fderiv ℝ (edgeModelComponent L Z i sgn c t) (L.edgeB.coord i x)
          (mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w) = 0 := by
  have h0 := edgeModelComponent_eq_zero_of_not_listed L Z i sgn c t hl
  have hval : globalBlockMap L Z x t = 0 := by
    change blockMap (blockRadius L Z) (blockCutoff L Z) (blockCoord L Z) x t = 0
    rw [blockMap_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_smul]
    rfl
  have hder : mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y t) x w = 0 :=
    mvfderiv_block_eq_zero_of_notMem_tsupport (R := blockRadius L Z) (η := blockCoord L Z)
        hx w
  rw [h0, hval, hder, smul_zero]
  refine ⟨by simp, ?_⟩
  rw [fderiv_zero]
  simp

end Tags

end DifferentialGeometry.Geometry.Collapse
