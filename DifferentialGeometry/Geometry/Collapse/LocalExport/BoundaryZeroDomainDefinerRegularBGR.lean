import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefinerSmoothBGR

/-!
# BCG07 F3, step Z4 (part 3): regularity of the linearized definer at the zero face
(lane S-BCG-ROWS)

On `C : BoundaryGaf02ChainE DP …`: near ZSP02's face `H_k − 2/5 = (v_k/R_k)(u_k/v_k − 2/5)` on `W°`
(`zspDefiner_sub_eq_ZSP35_BGR`) and the retained ratio `u_k/v_k − 2/5` is regular on the face
(`zeroRatio_regular_BGR`, G21). Product rule at a zero of the ratio:

* `mfderiv_zspDefiner_ne_zero_BGR`: `d(H_k − 2/5) ≠ 0` on ZSP02's face set (in `W°`);
* `zeroDefinerW_regular_BGR`: the linearized definer of `W` has nonzero differential at each of
  its zeros (G16: `{F = 0}` is the actual face `= val '' (ZSP02 face)`).
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian GC.MetricGeometry
open DifferentialGeometry GC.Endpoint DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedDataPV3 S (actualSlotsV2_BAUGD S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

/-- **Product rule at a simple zero of a factor** (generic): if `F = r · a` near `y`, `r y = 0`,
`a y ≠ 0` and `dr(y) ≠ 0`, then `dF(y) ≠ 0`. -/
theorem mfderiv_eventually_mul_ne_zero_BGR {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {F r a : M → ℝ} {y : M} (hev : F =ᶠ[𝓝 y] fun z => r z * a z)
    (hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) r y) (ha : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) a y)
    (h0 : r y = 0) (hapos : a y ≠ 0) (hreg : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) r y ≠ 0) :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F y ≠ 0 := by
  rw [hev.mfderiv_eq, mfderiv_mul_of_eq_zero_ZSP35 hr ha h0]
  exact smul_ne_zero hapos hreg

private theorem mfderiv_eventually_ratio_mul_ne_zero_BGR {M : Type*}
    [TopologicalSpace M] [ChartedSpace E3 M] {F u v : M → ℝ} {y : M} {q R : ℝ}
    (hev : F =ᶠ[𝓝 y] fun z => (u z / v z - q) * (R⁻¹ * v z))
    (hv : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ v)
    (hR : 0 < R) (hvpos : 0 < v y) (hface : u y = q * v y)
    (hreg : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => u z / v z - q) y ≠ 0) :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F y ≠ 0 := by
  have hrd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => u z / v z - q) y := by
    by_contra hn
    exact hreg (mfderiv_zero_of_not_mdifferentiableAt hn)
  have hbd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => R⁻¹ * v z) y :=
    (contMDiffAt_const.mul (hv y)).mdifferentiableAt (by decide)
  have hr0 : u y / v y - q = 0 := by
    rw [hface, mul_div_assoc, div_self hvpos.ne', mul_one, sub_self]
  exact mfderiv_eventually_mul_ne_zero_BGR hev hrd hbd hr0
    (mul_pos (inv_pos.mpr hR) hvpos).ne' hreg

/-- **Scalar transfer on the thin band**: with `δ₀ < 1/1000` the marker bound
`(1 - δ₀)R < m` implies `99/100 · R < m` (the arithmetic used to pass from the band
marker to the `.99` bound of ZSP02's face set). -/
private theorem marker_band_lt_BGR {d R m : ℝ} (hδ : d < 1 / 1000) (hR : 0 < R)
    (hb : (1 - d) * R < m) : 99 / 100 * R < m := by
  have h1 : (99 / 100 : ℝ) < 1 - d := by linarith only [hδ]
  exact (mul_lt_mul_of_pos_right h1 hR).trans hb

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

include C in
/-- `0 ≤ 200 c₂ / T` on the enhanced chain. -/
theorem delta_zero_nonneg_E_BGR : 0 ≤ 200 * c 2 / T := by
  have hc := C.toChain.c_two_pos_BCG6K
  have hT := C.T_ge_one_BGR
  exact div_nonneg (mul_nonneg (by norm_num) hc.le) (by linarith only [hT])

/-- **The adjusted zero marker is positive on the thin band** `.39 < η_k < .41` (band `3/10 ..
4/5` of (ZE) and `δ₀ < 1/1000`). -/
theorem zeroMarker_pos_band_BGR (k : S.ZeroIdx_BAUGC) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ z, 39 / 100 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z →
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 41 / 100 →
      99 / 100 * (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
        (C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))).snd := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  intro z h1 h2
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hδ := C.delta_zero_lt_E_BGR
  have hZE := C.toChain.zeroBind_ZE_BGR (lt_of_lt_of_le zero_lt_one C.T_ge_one_BGR) C.e_lt_E_BGR k
  have hband : (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∈
      Icc (3 / 10 : ℝ) (4 / 5) := ⟨by linarith only [h1], by linarith only [h2]⟩
  obtain ⟨-, -, -, -, hone⟩ := zsp_radial_facts_ZSP35_BGR S.family.zero k
  obtain ⟨-, hF2⟩ := cgpGlobalMap_zeroBlock_GAF2_BGR S.family.toLocalPacketsOnB S.family.zero k z
  have hcut := hone z hband
  have hF2' : (cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))).snd = (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius :=
    hF2.trans ((congrArg (fun c => (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius * c) hcut).trans (mul_one (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius))
  have hsnd : |(((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)) - ((cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ))).snd| ≤ ‖(((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)) - ((cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)))‖ := by
    rw [← Real.norm_eq_abs]
    exact WithLp.norm_snd_le (x := (((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)) - ((cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ))))
  have hsub' : (((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)) - ((cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ))).snd = ((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)).snd - (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius :=
    (WithLp.sub_snd (x := ((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ))) (y := ((cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)))).trans
      (congrArg (fun x => ((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)).snd - x) hF2')
  have hbound : |((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)).snd - (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius| ≤ ‖(((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)) - ((cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)))‖ := by
    calc |((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)).snd - (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius|
        = |(((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)) - ((cgpGlobalMap_BAUGP S.family.toLocalPacketsOnB S.family.zero z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ))).snd| := by rw [hsub']
      _ ≤ _ := hsnd
  have hlt := (abs_lt.mp (lt_of_le_of_lt hbound (hZE z))).1
  have hb : (1 - 200 * c 2 / T) * (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius < ((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))) : WithLp 2 (ℝ² × ℝ)).snd := by
    linarith only [hlt]
  exact marker_band_lt_BGR hδ hR hb
/-- **Eventual factorization**: near a point of the thin band,
`H_k − 2/5 = (u_k/v_k − 2/5) · (R_k⁻¹ v_k)`. -/
theorem zspDefiner_sub_eventually_BGR (k : S.ZeroIdx_BAUGC) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ y, 39 / 100 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial y →
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial y < 41 / 100 →
      (fun z => zspDefiner_ZSP35_BGR S.family.toLocalPacketsOnB S.family.zero k
        C.toChain.zeroBindMap_BGR z - 2 / 5) =ᶠ[𝓝 y] fun z =>
        (((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) *
        (((S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          (C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))).snd) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  intro y h1 h2
  have hηc := (zsp_radial_facts_ZSP35_BGR S.family.zero k).1
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  filter_upwards [((isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const)).mem_nhds
    ⟨h1, h2⟩] with z hz
  have hvz := C.zeroMarker_pos_band_BGR k z hz.1 hz.2
  rw [zspDefiner_sub_eq_ZSP35_BGR S.family.toLocalPacketsOnB S.family.zero k
    C.toChain.zeroBindMap_BGR hz.1 hz.2 (by linarith only [hvz, hR])]
  ring
/-- The coordinate `u_k` and the marker `v_k` of `f = pr_int ∘ C.E ∘ val` are smooth on `W°`. -/
theorem contMDiff_zeroCoord_marker_E_BGR (k : S.ZeroIdx_BAUGC) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun z => ((C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun z => (C.toChain.zeroBindMap_BGR z (.inr (.inr (.inr (.inl k))))).snd) := by
  have hsm := C.contMDiff_zeroBindMap_E_BGR
  exact ⟨((EuclideanSpace.proj (0 : Fin 2)).comp (blockVectorCLM
      (V := fun _ : S.IntTag_BAUGA => ℝ²)
        (.inr (.inr (.inr (.inl k)))))).contDiff.comp_contMDiff hsm,
    (blockMarkerCLM (V := fun _ : S.IntTag_BAUGA => ℝ²)
      (.inr (.inr (.inr (.inl k))))).contDiff.comp_contMDiff hsm⟩

/-- **`H_k − 2/5` has nonzero differential on ZSP02's face set** (on `W°`): near the face
`H_k − .4 = (u_k/v_k − .4)·(v_k/R_k)` (`zspDefiner_sub_eq_ZSP35_BGR` on the thin band) and the
ratio is regular there (`zeroRatio_regular_BGR`). -/
theorem mfderiv_zspDefiner_ne_zero_BGR (hεr : εr < 1 / 2) (k : S.ZeroIdx_BAUGC) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ y ∈ zspFace_ZSP35_BGR S.family.toLocalPacketsOnB S.family.zero k C.toChain.zeroBindMap_BGR,
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => zspDefiner_ZSP35_BGR S.family.toLocalPacketsOnB
        S.family.zero k C.toChain.zeroBindMap_BGR z - 2 / 5) y ≠ 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  intro y hy
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hδ := C.delta_zero_lt_E_BGR
  have hZE := C.toChain.zeroBind_ZE_BGR (lt_of_lt_of_le zero_lt_one C.T_ge_one_BGR) C.e_lt_E_BGR k
  have hrad := zsp02_original_radial_BGR S.family.toLocalPacketsOnB S.family.zero k
    C.toChain.zeroBindMap_BGR hδ hZE
  have hyη := abs_lt.mp ((hrad y hy.1).2.2
    (hy.2.trans (by rw [show (4 / 10 : ℝ) = 2 / 5 by norm_num])))
  have hvy := C.zeroMarker_pos_band_BGR k y (by linarith only [hyη.1]) (by linarith only [hyη.2])
  have hvd := (C.contMDiff_zeroCoord_marker_E_BGR k).2
  have hvpos := (mul_pos (by norm_num : (0 : ℝ) < 99 / 100) hR).trans hvy
  exact mfderiv_eventually_ratio_mul_ne_zero_BGR
    (C.zspDefiner_sub_eventually_BGR k y (by linarith only [hyη.1]) (by linarith only [hyη.2]))
    hvd hR hvpos hy.2 (C.zeroRatio_regular_BGR hεr k y hy)
/-- **Chain-rule form of the regularity step**: if `H = F ∘ φ` on the nose and `dH(y) ≠ 0`,
then a vanishing `dF(φ y)` is impossible. -/
private theorem mfderiv_comp_ne_zero_of_eq_comp_BGR {F : W.Carrier → ℝ}
    {H : W.pieceInterior ⊤ → ℝ} {φ : W.pieceInterior ⊤ → W.Carrier} {y : W.pieceInterior ⊤}
    (hfun : H = F ∘ φ) (hF : MDifferentiableAt W.model 𝓘(ℝ, ℝ) F (φ y))
    (hφ : MDifferentiableAt 𝓘(ℝ, E3) W.model φ y)
    (hne : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) H y ≠ 0)
    (hd : mfderiv W.model 𝓘(ℝ, ℝ) F (φ y) = 0) :
    False := by
  rw [hfun, mfderiv_comp y hF hφ, hd] at hne
  exact hne (ContinuousLinearMap.ext fun v => rfl)

/-- **The linearized definer of `W` is regular at its zeros**: `{F = 0}` is the actual face
`= val '' (ZSP02 face)` (G16), `F ∘ val = H_k − 2/5` on `W°` and the inclusion `val` is
differentiable, so a vanishing `dF` at `val y` would kill `d(H_k − 2/5)(y)`. -/
theorem zeroDefinerW_regular_BGR (hεr : εr < 1 / 2) (k : S.ZeroIdx_BAUGC) :
    ∀ p, C.toChain.zeroDefinerW_BGR k p = 0 →
      mfderiv W.model 𝓘(ℝ, ℝ) (C.toChain.zeroDefinerW_BGR k) p ≠ 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, he, hT, -⟩ := C.std
  have hT1 : 1 ≤ T := C.T_ge_one_BGR
  intro p hp
  have hpf : p ∈ C.toChain.actualZeroFace_BIFc k := by
    rw [← C.toChain.zeroDefinerW_eq_zero_iff_BGR hΔ hT he k]
    exact hp
  rw [C.toChain.actualZeroFace_eq_image_BGR hT1 he k] at hpf
  obtain ⟨y, hy, rfl⟩ := hpf
  intro hd
  have hG := (C.contMDiff_zeroDefinerW_BGR k).mdifferentiableAt (n := ∞) (by decide) (x := y.val)
  have hfun := funext fun z => (C.toChain.zeroDefinerW_val_BGR k z).symm
  have hne := C.mfderiv_zspDefiner_ne_zero_BGR hεr k y hy
  exact mfderiv_comp_ne_zero_of_eq_comp_BGR (φ := Subtype.val) hfun hG
    (mdifferentiableAt_val_BCG7 W y) hne hd

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse
