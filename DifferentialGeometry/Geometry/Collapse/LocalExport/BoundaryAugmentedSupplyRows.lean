module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedModelCircle
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedModelTable
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem norm_circleRow_le_one (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) :
    ‖S.circleRow j i‖ ≤ 1 := by
  unfold circleRow
  split_ifs with h
  · exact Collapse.norm_circleRow_le_one _ (Classical.choose_spec (S.ba_spec.1 j h.1 i h.2)).1
  · rw [norm_zero]
    exact zero_le_one

theorem norm_edgeRow_le_one (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) :
    ‖S.edgeRow j i‖ ≤ 1 := by
  unfold edgeRow
  split_ifs with h
  · exact norm_sign_row_le_one (Classical.choose_spec (S.ba_spec.2.1 j h.1 i h.2)).1
  · rw [norm_zero]
    exact zero_le_one

theorem norm_slimRow_le_one (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) :
    ‖S.slimRow j i‖ ≤ 1 := by
  unfold slimRow
  split_ifs with h
  · exact norm_sign_row_le_one (Classical.choose_spec (S.ba_spec.2.2 j h.1 i h.2)).1
  · rw [norm_zero]
    exact zero_le_one

theorem circleRow_value_bound {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 0)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 0 j) :
    letI := inducedMetricSpace S.completion.metric
    ∀ y : W.pieceInterior ⊤, dist y j < 10 * S.rho j →
      |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
        S.circleRow j i (S.circleEta j y - S.circleEta j j)| < θ := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.circle.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (10 * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.circleRow j i = (EuclideanSpace.proj (0 : Fin 1)).comp
      (Classical.choose (S.ba_spec.1 j hj' i hmeet)) := by
    unfold circleRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : S.circleEta j =
      (let c := S.family.forgetZeroSublevelTypes.circle.chart j hj'
       letI := (inducedMetricSpace S.completion.metric).rescale (S.rho j)⁻¹
         (inv_pos.mpr (S.rho_pos j))
       c.coord) := by
    unfold BoundarySupplyCore.circleEta
    rw [dite_eq_left (show j ∈ S.family.circle.centres from hj)]
    rfl
  intro y hy
  have hle : |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
      S.circleRow j i (S.circleEta j y - S.circleEta j j)| ≤
      ‖EuclideanSpace.single 0
        ((S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j) -
        (Classical.choose (S.ba_spec.1 j hj' i hmeet))
          (S.circleEta j y - S.circleEta j j)‖ := by
    rw [hrow]
    have h := PiLp.norm_apply_le (EuclideanSpace.single 0
      ((S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j) -
      (Classical.choose (S.ba_spec.1 j hj' i hmeet))
        (S.circleEta j y - S.circleEta j j)) (0 : Fin 1)
    rw [Real.norm_eq_abs] at h
    convert h using 2
    simp
  exact lt_of_le_of_lt hle (by simpa [heta] using (Classical.choose_spec (S.ba_spec.1 j hj' i hmeet)).2.1 y hy)

theorem circleRow_deriv_bound {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 0)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 0 j) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x : W.pieceInterior ⊤, dist x j < 10 * S.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j)
            x u - S.circleRow j i (mvfderiv 𝓘(ℝ, E3) (S.circleEta j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((S.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (S.rho_pos j)) 2) S.completion.metric).inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.circle.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (10 * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.circleRow j i = (EuclideanSpace.proj (0 : Fin 1)).comp
      (Classical.choose (S.ba_spec.1 j hj' i hmeet)) := by
    unfold circleRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : S.circleEta j =
      (let c := S.family.forgetZeroSublevelTypes.circle.chart j hj'
       letI := (inducedMetricSpace S.completion.metric).rescale (S.rho j)⁻¹
         (inv_pos.mpr (S.rho_pos j))
       c.coord) := by
    unfold BoundarySupplyCore.circleEta
    rw [dite_eq_left (show j ∈ S.family.circle.centres from hj)]
    rfl
  intro x hx
  rw [hrow, heta]
  exact (Classical.choose_spec (S.ba_spec.1 j hj' i hmeet)).2.2 x hx

theorem edgeRow_value_and_deriv_bounds {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 1 j) :
    letI := inducedMetricSpace S.completion.metric
    (∀ y : W.pieceInterior ⊤, dist y j < 20 * Δ * S.rho j →
      |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
        S.edgeRow j i (S.edgeEta j y - S.edgeEta j j)| < θ) ∧
    ∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * S.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j)
            x u - S.edgeRow j i (mvfderiv 𝓘(ℝ, E3) (S.edgeEta j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((S.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (S.rho_pos j)) 2) S.completion.metric).inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.edgeB.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.edgeRow j i =
      Classical.choose (S.ba_spec.2.1 j hj' i hmeet) • ContinuousLinearMap.id ℝ ℝ := by
    unfold edgeRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : S.edgeEta j = S.family.forgetZeroSublevelTypes.edgeB.coordOfMem j hj' := by
    unfold BoundarySupplyCore.edgeEta
    rw [dite_eq_left (show j ∈ S.family.edgeB.centres from hj)]
    rfl
  have hspec := Classical.choose_spec (S.ba_spec.2.1 j hj' i hmeet)
  rw [hrow, heta]
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · exact hspec.2.1 y hy
  · obtain ⟨θ', hθ', hu⟩ := hspec.2.2 x hx
    exact ⟨θ', hθ', hu⟩

theorem slimRow_value_and_deriv_bounds {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 2)
    {i : Fin S.boundaryCollar.cusp.count} (hi : i ∈ S.boundaryList 2 j) :
    letI := inducedMetricSpace S.completion.metric
    (∀ y : W.pieceInterior ⊤, dist y j < 950000 * Δ * S.rho j →
      |(S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j -
        S.slimRow j i (S.slimEta j y - S.slimEta j j)| < θ) ∧
    ∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * S.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (S.boundaryCollar.height i y - S.boundaryCollar.height i j) / S.rho j)
            x u - S.slimRow j i (mvfderiv 𝓘(ℝ, E3) (S.slimEta j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((S.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (S.rho_pos j)) 2) S.completion.metric).inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.forgetZeroSublevelTypes.slim.centres := hj
  have hmeet : ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * S.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : S.slimRow j i =
      Classical.choose (S.ba_spec.2.2 j hj' i hmeet) • ContinuousLinearMap.id ℝ ℝ :=
    dite_eq_left ⟨hj', hmeet⟩
  have heta : S.slimEta j = (S.family.forgetZeroSublevelTypes.slim.centre j hj').coord :=
    dite_eq_left (show j ∈ S.family.slim.centres from hj)
  have hspec := Classical.choose_spec (S.ba_spec.2.2 j hj' i hmeet)
  exact hrow.symm ▸ heta.symm ▸ hspec.2

end BoundarySupply

section Binding

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {st : Fin 3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}

theorem BoundaryStageReferences.model_eq_augmented
    (R : BoundaryStageReferences Φ st E eta row) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres st) :
    R.planes.model a = augmentedModel (augIntProjCLM ∘ R.planes.model a)
      (S.boundaryList st a)
      (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) := by
  funext z
  refine PiLp.ext fun t => ?_
  rcases t with t | i
  · rfl
  · rw [augmentedModel_apply_inr]
    by_cases hi : i ∈ S.boundaryList st a
    · rw [R.model_listed a ha i hi z, augmentedBlocks_of_mem _ hi]
      rfl
    · rw [R.model_unlisted a ha i hi z, augmentedBlocks_of_notMem _ hi, Pi.zero_apply,
        map_zero]

theorem BoundaryStageReferences.model_slot_eq
    (R : BoundaryStageReferences Φ st E eta row) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres st) (i : Fin S.boundaryCollar.cusp.count) :
    (fun z => R.planes.model a z (Sum.inr i)) = fun z => planeBlockEmbed
      (augmentedBlocks (S.boundaryList st a)
        (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) i z) := by
  funext z
  rw [R.model_eq_augmented ha]
  rfl

theorem norm_planeBlockEmbed_comp_le (Tb : E →L[ℝ] ℝ × ℝ) :
    ‖planeBlockEmbed.comp Tb‖ ≤ 2 * ‖Tb‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (norm_planeBlockEmbed_le (Tb w)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Tb.le_opNorm w) zero_le_two

theorem BoundaryStageReferences.norm_fderiv_model_slot_le
    (R : BoundaryStageReferences Φ st E eta row) {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) (hrow : ∀ a i, ‖row a i‖ ≤ 1)
    {a : W.pieceInterior ⊤} (ha : a ∈ S.stageCentres st) (i : Fin S.boundaryCollar.cusp.count)
    (z : E) : ‖fderiv ℝ (fun z => R.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P := by
  rw [R.model_slot_eq ha i]
  have hP0 := nonneg_of_boundaryBlock_bound hP
  by_cases hi : i ∈ S.boundaryList st a
  · simp only [augmentedBlocks_of_mem _ hi]
    have hd := (hasFDerivAt_boundaryModel (S.boundaryCollar.height i a) (S.rho_pos a).ne' (row a i)
      (eta a a) z).differentiableAt
    have hcs : ContinuousSMul ℝ (WithLp 2 (ℝ² × ℝ)) := IsBoundedSMul.continuousSMul
    rw [show (fun z => planeBlockEmbed (bmBlocks (fun i => S.boundaryCollar.height i a)
        (S.rho a) (row a) (eta a a) i z)) = planeBlockEmbed ∘
        boundaryModel (S.boundaryCollar.height i a) (S.rho a) (row a i) (eta a a) from rfl,
      (planeBlockEmbed.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    refine (norm_planeBlockEmbed_comp_le _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_fderiv_boundaryModel_le hP _
      (S.rho_pos a).ne' (hrow a i) _ _) zero_le_two
  · simp only [augmentedBlocks_of_notMem _ hi, Pi.zero_apply, map_zero, fderiv_const_apply,
      norm_zero]
    positivity

end Binding

namespace BoundaryAugmentedData

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}

theorem norm_fderiv_model_slot_le (D : BoundaryAugmentedData S Φ) {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) (i : Fin S.boundaryCollar.cusp.count) :
    (∀ a ∈ S.stageCentres 0, ∀ z : ℝ²,
      ‖fderiv ℝ (fun z => D.circle.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P) ∧
    (∀ a ∈ S.stageCentres 1, ∀ z : ℝ,
      ‖fderiv ℝ (fun z => D.edge.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P) ∧
    ∀ a ∈ S.stageCentres 2, ∀ z : ℝ,
      ‖fderiv ℝ (fun z => D.slim.planes.model a z (Sum.inr i)) z‖ ≤ 2 * P :=
  ⟨fun _ ha z => D.circle.norm_fderiv_model_slot_le hP S.norm_circleRow_le_one ha i z,
    fun _ ha z => D.edge.norm_fderiv_model_slot_le hP S.norm_edgeRow_le_one ha i z,
    fun _ ha z => D.slim.norm_fderiv_model_slot_le hP S.norm_slimRow_le_one ha i z⟩

end BoundaryAugmentedData

end DifferentialGeometry.Geometry.Collapse
