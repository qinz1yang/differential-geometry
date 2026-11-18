module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBlockDerivativeBoundsApplications
public import DifferentialGeometry.Geometry.Metric.BlockMapDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMapBridge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeSupportCount
public import DifferentialGeometry.Geometry.Fibration.GlobalDerivative
public import DifferentialGeometry.Topology.FiniteSet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section BFRZ

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN LocalChartFamilyWithZeroModelsOn.instChartedN
  LocalChartFamilyWithZeroModelsOn.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem active_blockTag_excluding_scale_and_edge_ncard_le_supportBound_add_one
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (x : X) :
    {i : BlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero |
        i ≠ scaleBlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero ∧
        i ≠ edgeMarkerBlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero ∧
        x ∈ tsupport (blockCutoff F.toLocalChartFamilyWithEdgeFamilyOn F.zero i)}.ncard ≤
      supportCountBound + 1 := by
  have hx : x ∈ ball x (10 * ρ x) := mem_ball_self (mul_pos (by norm_num) (hρ x))
  set L := F.toLocalChartFamilyWithEdgeFamilyOn with hL
  set Z := F.zero with hZ
  let SC : Set L.circle.finite_centres.toFinset := {j | x ∈ tsupport (L.circle.cutoff j)}
  let SS : Set L.slim.finite_centres.toFinset := {j | x ∈ tsupport (L.slim.cutoff j)}
  let SE : Set L.edgeB.finite_centres.toFinset := {j | x ∈ tsupport (L.edgeB.cutoff j)}
  let SZ : Set Z.finite_centres.toFinset := {i | x ∈ tsupport (fun y =>
    Calculus.annularCutoff Calculus.cutoffProfile
      ((Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial y))}
  let fC : L.circle.finite_centres.toFinset → BlockTag L Z := Sum.inl
  let fS : L.slim.finite_centres.toFinset → BlockTag L Z := fun j => Sum.inr (Sum.inl j)
  let fE : L.edgeB.finite_centres.toFinset → BlockTag L Z :=
    fun j => Sum.inr (Sum.inr (Sum.inl j))
  let fZ : Z.finite_centres.toFinset → BlockTag L Z :=
    fun i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
  have hsub : {i : BlockTag L Z | i ≠ scaleBlockTag L Z ∧ i ≠ edgeMarkerBlockTag L Z ∧
      x ∈ tsupport (blockCutoff L Z i)} ⊆ fC '' SC ∪ fS '' SS ∪ fE '' SE ∪ fZ '' SZ := by
    rintro (j | j | j | i | bb) ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inl (Or.inl ⟨j, h3, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, h3, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, h3, rfl⟩)
    · exact Or.inr ⟨i, h3, rfl⟩
    · cases bb
      · exact absurd rfl h1
      · exact absurd rfl h2
  have h1 := Set.ncard_le_ncard hsub
  have h2 := (Set.ncard_union_le (fC '' SC ∪ fS '' SS ∪ fE '' SE) (fZ '' SZ)).trans
    (Nat.add_le_add_right ((Set.ncard_union_le (fC '' SC ∪ fS '' SS) (fE '' SE)).trans
      (Nat.add_le_add_right (Set.ncard_union_le (fC '' SC) (fS '' SS)) _)) _)
  have hC : (fC '' SC).ncard ≤
      (F.circle.centres ∩ {j | x ∈ tsupport (F.circle.cutoff j)}).ncard :=
    (Set.ncard_image_le).trans (Set.Finite.ncard_subtype_le_of_imp L.circle.finite_centres
      (p := fun y => x ∈ tsupport (L.circle.cutoff y))
      (q := fun y => x ∈ tsupport (L.circle.cutoff y)) fun _ _ hy => hy)
  have hS : (fS '' SS).ncard ≤
      (F.slim.centres ∩ {j | x ∈ tsupport (F.slim.cutoff j)}).ncard :=
    (Set.ncard_image_le).trans (Set.Finite.ncard_subtype_le_of_imp L.slim.finite_centres
      (p := fun y => x ∈ tsupport (L.slim.cutoff y))
      (q := fun y => x ∈ tsupport (L.slim.cutoff y)) fun _ _ hy => hy)
  have hE : (fE '' SE).ncard ≤
      (F.edgeB.centres ∩ {j | x ∈ tsupport (F.edgeB.cutoff j)}).ncard :=
    (Set.ncard_image_le).trans (Set.Finite.ncard_subtype_le_of_imp L.edgeB.finite_centres
      (p := fun y => x ∈ tsupport (L.edgeB.cutoff y))
      (q := fun y => x ∈ tsupport (L.edgeB.cutoff y)) fun _ _ hy => hy)
  have hZc : (fZ '' SZ).ncard ≤ (zeroMeetingListOn F.zero x 10).ncard := by
    refine (Set.ncard_image_le).trans ?_
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Set.ncard_le_ncard ?_ (F.zero.finite_centres.subset fun _ hk => hk.choose)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(Set.Finite.mem_toFinset _).mp i.2, x, hi, hx⟩
  have hlpa := pointwise_le F hΛ hΔ hLΛ hLmax x
  have hzero := zero_list_le_one F hΛ hΔ hLΛ he hT x (ℓ := 10) (by norm_num) (by nlinarith)
  omega

open Classical in
theorem cgp_active_edge_card_le
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (x : X) :
    ((Finset.univ.filter fun i : F.edgeB.finite_centres.toFinset =>
        x ∈ tsupport (F.edgeB.cutoff i)).card : ℝ) ≤ supportCountBound := by
  have hcard : (Finset.univ.filter fun i : F.edgeB.finite_centres.toFinset =>
      x ∈ tsupport (F.edgeB.cutoff i)).card ≤
        (F.edgeB.centres ∩ {j | x ∈ tsupport (F.edgeB.cutoff j)}).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
    exact Set.Finite.ncard_subtype_le_of_imp F.edgeB.finite_centres
      (p := fun y => x ∈ tsupport (F.edgeB.cutoff y))
      (q := fun y => x ∈ tsupport (F.edgeB.cutoff y)) fun _ _ hy => hy
  have hlpa := pointwise_le F hΛ hΔ hLΛ hLmax x
  have h : (Finset.univ.filter fun i : F.edgeB.finite_centres.toFinset =>
      x ∈ tsupport (F.edgeB.cutoff i)).card ≤ supportCountBound := by omega
  exact_mod_cast h

theorem norm_mvfderiv_globalBlockMap_le_of_localChartAtlas
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1) (x : X)
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero) x v‖ ≤
      1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 * Real.sqrt (g.inner x v v) := by
  have hP1 := cgpProfileBound_spec.1
  have hν : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith
  have hΛ1 : Λ ≤ 1 := by nlinarith
  set L := F.toLocalChartFamilyWithEdgeFamilyOn with hL
  set Z := F.zero with hZ
  have hmargin : ∀ j ∈ L.edgeB.centres,
      tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j) := fun _ hj =>
    (L.tsupport_edgeB_cutoff_subset hΛ hΔ0 hμ hτ hΔΛ hj).2.2
  have hF : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : BlockTag L Z => ℝ²))
      (blockMap (blockRadius L Z) (blockCutoff L Z) (blockCoord L Z)) x :=
    (contMDiff_cgpGlobalMap_family L Z hΛ hΔ0 hμ hτ hΔΛ (by linarith) x).mdifferentiableAt
      (by simp)
  have hN0 : (0 : ℝ) ≤ supportCountBound := Nat.cast_nonneg _
  have hρE : scaleBlockTag L Z ≠ edgeMarkerBlockTag L Z := by simp
  have hscale := global_scaleBlock_budget L Z hΛ x v
  have hEblock : x ∈ tsupport (blockCutoff L Z (edgeMarkerBlockTag L Z)) →
      ‖mvfderiv 𝓘(ℝ, E3) (fun y => blockMap (blockRadius L Z) (blockCutoff L Z)
        (blockCoord L Z) y (edgeMarkerBlockTag L Z)) x v‖ ≤
        500 * ((supportCountBound : ℝ) + 1) * cgpProfileBound ^ 2 *
          Real.sqrt (g.inner x v v) := by
    intro hx
    refine (global_edgeMarker_block_budget L Z hΔ hΛ hΔΛ hσc hγc hmargin hx v).trans
      (mul_le_mul_of_nonneg_right ?_ hν)
    have hn := cgp_active_edge_card_le F hΛ hΔ hLΛ hLmax x
    have hP2 : 0 ≤ cgpProfileBound ^ 2 := sq_nonneg _
    gcongr
  have hblock : ∀ i, i ≠ scaleBlockTag L Z → i ≠ edgeMarkerBlockTag L Z →
      x ∈ tsupport (blockCutoff L Z i) →
      ‖mvfderiv 𝓘(ℝ, E3) (fun y => blockMap (blockRadius L Z) (blockCutoff L Z)
        (blockCoord L Z) y i) x v‖ ≤
        (2 + 80 * cgpProfileBound) * Real.sqrt (g.inner x v v) := fun i h1 h2 hx =>
    global_remainingBlock_budget L Z hΔ hσs hσc hγc hεr (by linarith) hmargin i h1 h2
      hx v
  have hcount := active_blockTag_excluding_scale_and_edge_ncard_le_supportBound_add_one F hΛ hΔ hLΛ hLmax he hT x
  have h := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_blockMap_le_of_two_distinguished (R := blockRadius L Z)
    (ζ := blockCutoff L Z) (η := blockCoord L Z) hF v hν _ _ hρE hscale hEblock hblock
    hcount
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hν)
  have hB0 : (0 : ℝ) ≤ 2 + 80 * cgpProfileBound := by linarith
  have hcast : (((supportCountBound + 1 : ℕ) : ℝ)) = (supportCountBound : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  exact early_derivative_constant hN0 hP1 hΛ hΛ1 hB0 le_rfl (by positivity) le_rfl

end BFRZ

attribute [local instance] interiorCharted interiorManifold

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

theorem norm_mvfderiv_interiorMapOn_le (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1)
    (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1) (x : W.pieceInterior ⊤)
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) S.interiorMapOn x u‖ ≤
      1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 *
        Real.sqrt (S.completion.metric.inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rw [S.interiorMapOn_eq_cgpGlobalMap]
  exact norm_mvfderiv_globalBlockMap_le_of_localChartAtlas S.family hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσc hγc hεr x u

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
