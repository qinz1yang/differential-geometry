import DifferentialGeometry.Geometry.Fibration.StageChainEdgeCompactDomain
import DifferentialGeometry.Topology.Manifold.LinearChartMaps
import DifferentialGeometry.Analysis.FiniteDimensional.Rank

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem surjective_pair_of_comp {V B : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup B]
    [Module ℝ B] (hB : Module.finrank ℝ B = 1) (L₁ : V →ₗ[ℝ] B) (L₂ : V →ₗ[ℝ] ℝ)
    (u : B →ₗ[ℝ] ℝ) (h : ∀ r s : ℝ, ∃ v, u (L₁ v) = r ∧ L₂ v = s) :
    Function.Surjective (fun v => (L₁ v, L₂ v)) := by
  have hu : u ≠ 0 := by
    obtain ⟨v, hv, -⟩ := h 1 0
    intro h0
    rw [h0] at hv
    simp only [LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  have hu_inj : Function.Injective u := by
    obtain ⟨b₀, hb₀⟩ : ∃ b, u b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hu (LinearMap.ext hcon)
    have hb₀' : b₀ ≠ 0 := fun h0 => hb₀ (by rw [h0, map_zero])
    intro x y hxy
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' b₀ hb₀').mp hB x
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' b₀ hb₀').mp hB y
    have hx : u x = a * u b₀ := by rw [← ha, map_smul, smul_eq_mul]
    have hy : u y = c * u b₀ := by rw [← hc, map_smul, smul_eq_mul]
    have hac : a = c := by
      have hmul : u b₀ * a = u b₀ * c := by
        rw [mul_comm (u b₀) a, mul_comm (u b₀) c]
        rw [← hx, ← hy, hxy]
      exact (mul_right_inj' hb₀).mp hmul
    rw [← ha, ← hc, hac]
  have hsurj : Function.Surjective fun v => (u (L₁ v), L₂ v) := by
    rintro ⟨r, s⟩
    obtain ⟨v, hv1, hv2⟩ := h r s
    exact ⟨v, Prod.ext hv1 hv2⟩
  exact DifferentialGeometry.Analysis.surjective_prod_of_injective_comp_prod L₁ L₂ u hu_inj hsurj

theorem surjective_of_comp_functional {V B : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup B] [Module ℝ B] (hB : Module.finrank ℝ B = 1) (L : V →ₗ[ℝ] B)
    (u : B →ₗ[ℝ] ℝ) (h : ∀ r : ℝ, ∃ v, u (L v) = r) : Function.Surjective L := by
  obtain ⟨v₀, hv₀⟩ := h 1
  have hb₀ : L v₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hv₀
    exact zero_ne_one hv₀
  intro b
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (L v₀) hb₀).mp hB b
  refine ⟨a • v₀, ?_⟩
  rw [map_smul]
  exact ha

theorem surjective_pair_comp_functional {V B : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup B] [Module ℝ B] (L₁ : V →ₗ[ℝ] B) (L₂ : V →ₗ[ℝ] ℝ)
    (hL : Function.Surjective (fun v => (L₁ v, L₂ v))) (u : B →ₗ[ℝ] ℝ) (hu : u ≠ 0) :
    Function.Surjective (fun v => (u (L₁ v), L₂ v)) := 
  DifferentialGeometry.Analysis.surjective_prod_comp_of_surjective_prod L₁ L₂ hL u hu

section Subtype

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ EX HX} {Mf : Type*} [TopologicalSpace Mf] [ChartedSpace HX Mf]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mvfderiv_comp_subtype_val (U : TopologicalSpace.Opens Mf) {f : Mf → V}
    {g : U → V} (hg : ∀ z : U, g z = f z) (x : U)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (x : Mf)) :
    mvfderiv I g x = mvfderiv I f (x : Mf) := by
  unfold mvfderiv
  rw [hg x, mfderiv_comp_subtype_val U hg x hf]
  rfl

end Subtype

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

def edgeCoordG (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (k : L.edge.finite_centres.toFinset) : X → ℝ := fun z =>
  EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k (Ĉ.toChain.E z)) /
    ρ k.1

theorem contMDiff_edgeCoordG (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (k : L.edge.finite_centres.toFinset) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Ĉ.edgeCoordG k) :=
  (Ĉ.toChain.contMDiff_height_scale_and_normalized_coordinates).2.2.2.2 k

theorem contMDiff_edgeHeightGlobal (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ Ĉ.edgeHeightGlobal :=
  (Ĉ.toChain.contMDiff_height_scale_and_normalized_coordinates).2.2.2.1

theorem edge_coord_height_surj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (x : Ĉ.edgeSource) (hx : Ĉ.edgeHeight x = 4 * Δ) :
    ∃ k : L.edge.finite_centres.toFinset, ∀ r s : ℝ, ∃ v : TangentSpace 𝓘(ℝ, E3) (x : X),
      mvfderiv 𝓘(ℝ, E3) (Ĉ.edgeCoordG k) x.1 v = r ∧
        mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeightGlobal x.1 v = s := by
  have hxs := Ĉ.edgeSource_mem x.2
  obtain ⟨k, hv, hu₀⟩ := hxs.2
  have hΔ0 : 0 < Δ := by linarith
  have hk : k.1 ∈ L.edge.centres := (Set.Finite.mem_toFinset _).mp k.2
  have hrk := hρ k.1
  have hmark := Ĉ.edgeBase_marker_exact hΔ2 k hxs.1 hv.le hu₀
  have hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
        (Ĉ.toChain.E x.1))‖ < 4 * Δ * ρ k.1 := by
    rw [hmark] at hu₀
    exact hu₀
  obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.stageTwo_ratio_localization hΔ2 k hv hu₀
    (Or.inr ⟨(Ĉ.toChain.scale_pos x.1).2, hx.le⟩)
  have hga : |Ĉ.edgeCoordG k x.1| < 4 * Δ := by
    change |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
      (Ĉ.toChain.E x.1)) / ρ k.1| < 4 * Δ
    rw [abs_div, abs_of_pos hrk, div_lt_iff₀ hrk]
    rw [gafStageQ_edgeVector L.toLocalChartAtlas k (Ĉ.toChain.E x.1)] at hu
    exact lt_of_le_of_lt (abs_proj_zero_le_norm _) hu
  obtain ⟨-, -, -, hsurj, -⟩ := Ĉ.toChain.edge_vertical_rank (Ĉ.rough.cw_nonneg 0)
    (Ĉ.rough.sigma_le 0).le hc hϑ hε0 hε hγc hγc1 hβc1 hk x.1 hball
    (by linarith [hη]) (by linarith [ht]) hga hx
  have hfc : ∀ j, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (![Ĉ.edgeCoordG k, Ĉ.edgeHeightGlobal] j) x.1 := fun j => by
    fin_cases j
    · exact (Ĉ.contMDiff_edgeCoordG k).contMDiffAt
    · exact Ĉ.contMDiff_edgeHeightGlobal.contMDiffAt
  refine ⟨k, fun r s => ?_⟩
  obtain ⟨v, hv0⟩ := hsurj (WithLp.toLp 2 ![r, s])
  have hv' : mvfderiv 𝓘(ℝ, E3) (edgeReferenceCoordinates
      ![Ĉ.edgeCoordG k, Ĉ.edgeHeightGlobal]) x.1 v = WithLp.toLp 2 ![r, s] := hv0
  refine ⟨v, ?_, ?_⟩
  · have h0 := edgeReferenceCoordinates_derivative (I := 𝓘(ℝ, E3))
      (f := ![Ĉ.edgeCoordG k, Ĉ.edgeHeightGlobal]) hfc v 0
    rw [hv'] at h0
    simpa using h0.symm
  · have h0 := edgeReferenceCoordinates_derivative (I := 𝓘(ℝ, E3))
      (f := ![Ĉ.edgeCoordG k, Ĉ.edgeHeightGlobal]) hfc v 1
    rw [hv'] at h0
    simpa using h0.symm

theorem exists_descended_functional (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (k : L.edge.finite_centres.toFinset)
    (x : Ĉ.edgeSource) :
    let _ := A.edgeChartedSpace1
    ∃ u : TangentSpace (𝓡 1) (Ĉ.edgeProj x) →ₗ[ℝ] ℝ,
      ∀ v : TangentSpace 𝓘(ℝ, E3) (x : X),
        u (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x v) =
          mvfderiv 𝓘(ℝ, E3) (Ĉ.edgeCoordG k) x.1 v := by
  intro _
  let valB : Ĉ.edgeBaseOpens → BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) :=
    fun cc => ((cc : Ĉ.toChain.finalBase 1) :
      BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
  have hval : ContMDiff (𝓡 1)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∞ valB :=
    (A.edge_isManifold1.2.1).comp (contMDiff_subtype_val (I := 𝓡 1))
  have hproj := Ĉ.edgeProj_contMDiff A
  let ℓ : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) →L[ℝ] ℝ :=
    (ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k)
  have hℓ : ∀ z : Ĉ.edgeSource, ℓ (valB (Ĉ.edgeProj z)) = Ĉ.edgeCoordG k z.1 :=
    fun z => by
    change (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
      GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
        ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E z.1))) =
      EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
        (Ĉ.toChain.E z.1)) / ρ k.1
    rw [gafStageQ_edgeVector L.toLocalChartAtlas k (Ĉ.toChain.E z.1), div_eq_inv_mul]
    rfl
  have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero
      => ℝ²)) valB (Ĉ.edgeProj x) := (hval (Ĉ.edgeProj x)).mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x :=
    (hproj x).mdifferentiableAt (by simp)
  have hPv : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
      (valB ∘ Ĉ.edgeProj) x := hmd.comp x hpd
  have hchain : mvfderiv 𝓘(ℝ, E3) (valB ∘ Ĉ.edgeProj) x =
      (mvfderiv (𝓡 1) valB (Ĉ.edgeProj x)).comp
        (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x) := mvfderiv_comp x hmd hpd
  let u : TangentSpace (𝓡 1) (Ĉ.edgeProj x) →L[ℝ] ℝ :=
    ℓ.comp (mvfderiv (𝓡 1) valB (Ĉ.edgeProj x))
  refine ⟨u.toLinearMap, fun v => ?_⟩
  have h1 : mvfderiv 𝓘(ℝ, E3) (fun z : Ĉ.edgeSource => Ĉ.edgeCoordG k z.1) x =
      mvfderiv 𝓘(ℝ, E3) (Ĉ.edgeCoordG k) x.1 :=
    mvfderiv_comp_subtype_val Ĉ.edgeSource (fun _ => rfl) x
      ((Ĉ.contMDiff_edgeCoordG k).contMDiffAt.mdifferentiableAt (by simp))
  have h2 : (fun z : Ĉ.edgeSource => ℓ ((valB ∘ Ĉ.edgeProj) z)) =
      fun z : Ĉ.edgeSource => Ĉ.edgeCoordG k z.1 := funext fun z => hℓ z
  have h3 := mvfderiv_clm_comp_apply_of_mdifferentiableAt (I := 𝓘(ℝ, E3)) ℓ hPv v
  calc u (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x v)
      = ℓ (mvfderiv 𝓘(ℝ, E3) (valB ∘ Ĉ.edgeProj) x v) := by
        rw [hchain]
        rfl
    _ = mvfderiv 𝓘(ℝ, E3) (fun z : Ĉ.edgeSource => ℓ ((valB ∘ Ĉ.edgeProj) z)) x v :=
        h3.symm
    _ = mvfderiv 𝓘(ℝ, E3) (fun z : Ĉ.edgeSource => Ĉ.edgeCoordG k z.1) x v := by
        rw [h2]
    _ = mvfderiv 𝓘(ℝ, E3) (Ĉ.edgeCoordG k) x.1 v := by
        rw [h1]
        rfl

theorem edge_pair_surjective_of_coord (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (k : L.edge.finite_centres.toFinset)
    (x : Ĉ.edgeSource)
    (hsurj2 : ∀ r s : ℝ, ∃ v : TangentSpace 𝓘(ℝ, E3) (x : X),
      mvfderiv 𝓘(ℝ, E3) (Ĉ.edgeCoordG k) x.1 v = r ∧
        mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeightGlobal x.1 v = s) :
    let _ := A.edgeChartedSpace1
    Function.Surjective (fun v : TangentSpace 𝓘(ℝ, E3) (x : X) =>
      (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x v,
        mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) Ĉ.edgeHeight x v)) := by
  intro _
  obtain ⟨u, hu_eq⟩ := Ĉ.exists_descended_functional A k x
  have hT_eq : ∀ v, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) Ĉ.edgeHeight x v =
      mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeightGlobal x.1 v := fun v => by
    have h1 : mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeight x =
        mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeightGlobal x.1 :=
      mvfderiv_comp_subtype_val Ĉ.edgeSource (fun _ => rfl) x
        (Ĉ.contMDiff_edgeHeightGlobal.contMDiffAt.mdifferentiableAt (by simp))
    rw [← h1]
    rfl
  have hB : Module.finrank ℝ (TangentSpace (𝓡 1) (Ĉ.edgeProj x)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  refine surjective_pair_of_comp hB
    (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x).toLinearMap
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) Ĉ.edgeHeight x).toLinearMap u ?_
  intro r s
  obtain ⟨v, hv1, hv2⟩ := hsurj2 r s
  exact ⟨v, (hu_eq v).trans hv1, (hT_eq v).trans hv2⟩

theorem edge_proj_submersion (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (x : Ĉ.edgeSource) :
    let _ := A.edgeChartedSpace1
    Function.Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x) := by
  intro _
  obtain ⟨⟨k, hk, hη, ht⟩, -⟩ := x.2
  obtain ⟨u, hu_eq⟩ := Ĉ.exists_descended_functional A k x
  have hsub := (A.proj.edge_submersion k hk hη ht).2
  have hfun : (fun q => ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily
      L.zero k)) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E q))) =
      Ĉ.edgeCoordG k := funext fun q => by
    change (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
      GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
        ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E q))) =
      EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
        (Ĉ.toChain.E q)) / ρ k.1
    rw [gafStageQ_edgeVector L.toLocalChartAtlas k (Ĉ.toChain.E q), div_eq_inv_mul]
    rfl
  have hsub' : Function.Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (Ĉ.edgeCoordG k) x.1) :=
    (congrArg (fun f => Function.Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) f x.1)) hfun).mp hsub
  have hB : Module.finrank ℝ (TangentSpace (𝓡 1) (Ĉ.edgeProj x)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  refine surjective_of_comp_functional hB
    (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x).toLinearMap u ?_
  intro r
  obtain ⟨v, hv⟩ := hsub' r
  exact ⟨v, (hu_eq v).trans hv⟩

theorem edge_rank_two (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (x : Ĉ.edgeSource) (hx : Ĉ.edgeHeight x = 4 * Δ) :
    let _ := A.edgeChartedSpace1
    Function.Surjective (fun v : TangentSpace 𝓘(ℝ, E3) (x : X) =>
      (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x v,
        mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) Ĉ.edgeHeight x v)) := by
  obtain ⟨k, hk⟩ := Ĉ.edge_coord_height_surj hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 x hx
  exact Ĉ.edge_pair_surjective_of_coord A k x hk

theorem edge_corner_independence (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (x : Ĉ.edgeSource) (hx : Ĉ.edgeHeight x = 4 * Δ) :
    let _ := A.edgeChartedSpace1
    ∀ φ : Ĉ.edgeBaseOpens → ℝ, MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) φ (Ĉ.edgeProj x) →
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (Ĉ.edgeProj x) ≠ 0 →
      Function.Surjective (fun v : TangentSpace 𝓘(ℝ, E3) (x : X) =>
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (φ ∘ Ĉ.edgeProj) x v,
          mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) Ĉ.edgeHeight x v)) := by
  intro _ φ hφ hφ0
  have hr := Ĉ.edge_rank_two A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 x hx
  have hpd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x :=
    ((Ĉ.edgeProj_contMDiff A) x).mdifferentiableAt (by simp)
  rw [mfderiv_comp x hφ hpd]
  exact DifferentialGeometry.Analysis.surjective_prod_comp_of_surjective_prod
    (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x).toLinearMap
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) Ĉ.edgeHeight x).toLinearMap hr
    (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (Ĉ.edgeProj x)).toLinearMap
    (fun h0 => hφ0 (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v))

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
