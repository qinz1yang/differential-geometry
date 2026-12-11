module

public import DifferentialGeometry.Geometry.HarmonicMap.MinimalGraphEquation
public import DifferentialGeometry.Analysis.Elliptic.Linearization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Manifold MeasureTheory DifferentialGeometry Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Topology ContDiff Manifold Interval

namespace DifferentialGeometry.Geometry

private abbrev GraphJet := ℝ × (ℂ →L[ℝ] ℝ)

section MetricJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem graph_jet_gram_posDef
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {p x : M}
    (hx : x ∈ (chartAt E p).source)
    (L : ℂ →L[ℝ] E) (proj : E →L[ℝ] ℂ) (N : E)
    (hL : ∀ v, proj (L v) = v) (hN : proj N = 0)
    (ell : ℂ →L[ℝ] ℝ) :
    (show Matrix (Fin 2) (Fin 2) ℝ from fun i j => chartGramBilin g p x
      (L (![1, Complex.I] i) + ell (![1, Complex.I] i) • N)
      (L (![1, Complex.I] j) + ell (![1, Complex.I] j) • N)).PosDef := by
  classical
  let Q : LinearMap.BilinForm ℝ E := (chartGramBilin g p x).toLinearMap₁₂
  have hQmat : Q.toMatrix (Analysis.Multilinear.Coordinates.chartModelBasis E) = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g p x := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change chartGramBilin g p x (Analysis.Multilinear.Coordinates.chartModelBasis E i) (Analysis.Multilinear.Coordinates.chartModelBasis E j) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g p x i j
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_apply]
    simp only [Module.Basis.equivFun_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hQmatrix := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef g p hb
  have hQsym : Q.IsSymm := by
    apply (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm (Analysis.Multilinear.Coordinates.chartModelBasis E)).mp
    rw [hQmat]
    exact Matrix.isHermitian_iff_isSymm.mp hQmatrix.1
  have hQpos : Q.toQuadraticMap.PosDef := by
    apply (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix
      (Analysis.Multilinear.Coordinates.chartModelBasis E) Q hQsym).mpr
    rwa [hQmat]
  let K : ℂ →L[ℝ] E := L + ell.smulRight N
  have hK (v : ℂ) : proj (K v) = v := by
    simp only [K, add_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, hN, smul_zero, add_zero, hL]
  let G : LinearMap.BilinForm ℝ ℂ :=
    LinearMap.BilinForm.comp Q K.toLinearMap K.toLinearMap
  have hGsym : G.IsSymm := ⟨fun v w => hQsym.eq (K v) (K w)⟩
  have hGpos : G.toQuadraticMap.PosDef := by
    intro v hv
    apply hQpos
    intro h
    have hzero : K v = 0 := h
    have hc := hK v
    rw [hzero, map_zero] at hc
    exact hv hc.symm
  have hm : G.toMatrix Complex.basisOneI =
      (show Matrix (Fin 2) (Fin 2) ℝ from fun i j => chartGramBilin g p x
        (L (![1, Complex.I] i) + ell (![1, Complex.I] i) • N)
        (L (![1, Complex.I] j) + ell (![1, Complex.I] j) • N)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change chartGramBilin g p x (K (Complex.basisOneI i)) (K (Complex.basisOneI j)) =
      chartGramBilin g p x (L (![1, Complex.I] i) + ell (![1, Complex.I] i) • N)
        (L (![1, Complex.I] j) + ell (![1, Complex.I] j) • N)
    simp only [Complex.coe_basisOneI, K, add_apply, ContinuousLinearMap.smulRight_apply]
  rw [← hm]
  exact (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix
    Complex.basisOneI G hGsym).mp hGpos

theorem graph_jet_gram_smooth
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : Set T} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {Y : T → E} (hY : ContDiffOn ℝ ∞ Y D)
    (hchart : ∀ t ∈ D, Y t ∈ (extChartAt 𝓘(ℝ, E) p).target)
    {V : T → Fin 2 → E} (hV : ∀ i, ContDiffOn ℝ ∞ (fun t => V t i) D)
    (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun t => chartGramBilin g p
      ((extChartAt 𝓘(ℝ, E) p).symm (Y t)) (V t i) (V t j)) D := by
  have hG (k l : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g p
        ((extChartAt 𝓘(ℝ, E) p).symm (Y t)) k l) D :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn g p k l).comp hY hchart
  have hcoord (k : Fin (Module.finrank ℝ E)) (i : Fin 2) :
      ContDiffOn ℝ ∞ (fun t => (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFun (V t i) k) D :=
    (chartCoordCLM E k).contDiff.comp_contDiffOn (hV i)
  have hsum := ContDiffOn.sum (fun k (_ : k ∈ Finset.univ) =>
    ContDiffOn.sum (fun l (_ : l ∈ Finset.univ) =>
      ((hG k l).mul (hcoord k i)).mul (hcoord l j)))
  simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_apply] using hsum

end MetricJets

section Residual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
private def graphJetPosition (L : ℂ →L[ℝ] E) (N xa : E) (fa : ℂ)
    (t : ℂ × GraphJet) : E := xa + L (t.1 - fa) + t.2.1 • N

omit [FiniteDimensional ℝ E] in
private def graphJetTangent (L : ℂ →L[ℝ] E) (N : E)
    (ell : ℂ →L[ℝ] ℝ) (i : Fin 2) : E :=
  L (![1, Complex.I] i) + ell (![1, Complex.I] i) • N

private def graphJetGram (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (L : ℂ →L[ℝ] E) (N xa : E) (fa : ℂ) (t : ℂ × GraphJet) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  chartGramBilin g p ((extChartAt 𝓘(ℝ, E) p).symm (graphJetPosition L N xa fa t))
    (graphJetTangent L N t.2.2 i) (graphJetTangent L N t.2.2 j)

private def graphJetConductivity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (L : ℂ →L[ℝ] E) (N xa : E) (fa : ℂ) (t : ℂ × GraphJet) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let H := graphJetGram g p L N xa fa t
  Analysis.planarConductivity (H 0 0) (H 1 1) (H 0 1)

private def graphJetResidual (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (L : ℂ →L[ℝ] E) (proj : E →L[ℝ] ℂ) (eta : E →L[ℝ] ℝ)
    (N xa : E) (fa : ℂ) (h₂ : ℂ → ℝ) (t : ℂ × GraphJet) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    graphJetConductivity g p L N xa fa t i j *
      (fderiv ℝ (fderiv ℝ h₂) t.1 (![1, Complex.I] i) (![1, Complex.I] j) +
        (eta - t.2.2.comp proj)
          (chartChristoffelContraction g p (graphJetTangent L N t.2.2 i)
            (graphJetTangent L N t.2.2 j) (graphJetPosition L N xa fa t)))

private theorem graph_jet_residual_smooth
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (L : ℂ →L[ℝ] E) (proj : E →L[ℝ] ℂ) (eta : E →L[ℝ] ℝ)
    (N xa : E) (fa : ℂ)
    (hL : ∀ v, proj (L v) = v) (hN : proj N = 0)
    {O : Set ℂ} (hO : IsOpen O) {h₂ : ℂ → ℝ} (hh₂ : ContDiffOn ℝ ∞ h₂ O) :
    let D : Set (ℂ × GraphJet) :=
      (O ×ˢ univ) ∩ graphJetPosition L N xa fa ⁻¹' (extChartAt 𝓘(ℝ, E) p).target
    IsOpen D ∧ ContDiffOn ℝ ∞ (graphJetResidual g p L proj eta N xa fa h₂) D := by
  classical
  let Y := graphJetPosition L N xa fa
  let H := graphJetGram g p L N xa fa
  let A := graphJetConductivity g p L N xa fa
  let D : Set (ℂ × GraphJet) :=
    (O ×ˢ univ) ∩ Y ⁻¹' (extChartAt 𝓘(ℝ, E) p).target
  have hY : ContDiff ℝ ∞ Y := by
    change ContDiff ℝ ∞ (fun t : ℂ × GraphJet => xa + L (t.1 - fa) + t.2.1 • N)
    fun_prop
  have hD : IsOpen D := (hO.prod isOpen_univ).inter
    ((isOpen_extChartAt_target p).preimage hY.continuous)
  refine ⟨hD, ?_⟩
  have hV (i : Fin 2) : ContDiff ℝ ∞
      (fun t : ℂ × GraphJet => graphJetTangent L N t.2.2 i) := by
    dsimp [graphJetTangent]
    fun_prop
  have hH (i j : Fin 2) : ContDiffOn ℝ ∞ (fun t => H t i j) D :=
    graph_jet_gram_smooth g p hY.contDiffOn (fun _ ht => by exact ht.2)
      (fun k => (hV k).contDiffOn) i j
  have hHpos (t : ℂ × GraphJet) (ht : t ∈ D) : (H t).PosDef := by
    have hx : (extChartAt 𝓘(ℝ, E) p).symm (Y t) ∈ (chartAt E p).source := by
      simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target ht.2
    exact graph_jet_gram_posDef g hx L proj N hL hN t.2.2
  have hdet (t : ℂ × GraphJet) (ht : t ∈ D) :
      0 < H t 0 0 * H t 1 1 - H t 0 1 ^ 2 := by
    have hsym : H t 1 0 = H t 0 1 := by
      simpa only [star_trivial] using (hHpos t ht).1.apply 0 1
    simpa only [Matrix.det_fin_two, hsym, pow_two] using (hHpos t ht).det_pos
  have hA (i j : Fin 2) : ContDiffOn ℝ ∞ (fun t => A t i j) D :=
    Analysis.contDiffOn_planarConductivity (hH 0 0) (hH 1 1) (hH 0 1) hdet i j
  have hHess : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ h₂)) O :=
    (hh₂.fderiv_of_isOpen (m := ∞) hO (by simp)).fderiv_of_isOpen (m := ∞) hO (by simp)
  have hK (i j : Fin 2) : ContDiffOn ℝ ∞ (fun t : ℂ × GraphJet =>
      fderiv ℝ (fderiv ℝ h₂) t.1 (![1, Complex.I] i) (![1, Complex.I] j)) D :=
    ((hHess.comp contDiffOn_fst (fun _ ht => by exact ht.1.1)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  have hGamma (i j : Fin 2) : ContDiffOn ℝ ∞ (fun t =>
      chartChristoffelContraction g p (graphJetTangent L N t.2.2 i)
        (graphJetTangent L N t.2.2 j) (Y t)) D := by
    intro t ht
    have hy : Y t ∈ interior (extChartAt 𝓘(ℝ, E) p).target := by
      rw [(isOpen_extChartAt_target p).interior_eq]
      exact ht.2
    exact ((contDiffAt_chartChristoffelContraction g p _ _ _ hy).comp t
      ((hV i).contDiffAt.prodMk ((hV j).contDiffAt.prodMk hY.contDiffAt))).contDiffWithinAt
  have htheta : ContDiffOn ℝ ∞
      (fun t : ℂ × GraphJet => eta - t.2.2.comp proj) D :=
    contDiffOn_const.sub ((contDiffOn_snd.snd).clm_comp contDiffOn_const)
  exact ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) =>
    ContDiffOn.sum (fun j (_ : j ∈ Finset.univ) =>
      (hA i j).mul ((hK i j).add (htheta.clm_apply (hGamma i j)))))

end Residual

private theorem graph_lift_of_smooth_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℂ} (hs : IsOpen s) {X : ℂ → E} (hX : ContDiffOn ℝ ∞ X s)
    (proj : E →L[ℝ] ℂ) (eta : E →L[ℝ] ℝ) (N : E) (lift : ℂ → E)
    (hsplit : ∀ v : E, v = lift (proj v) + eta v • N) (hprojN : proj N = 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hesource : e.source ⊆ s)
    (he : (e : ℂ → ℂ) = fun z => proj (X z))
    (heinverse : ContDiffOn ℝ ∞ e.symm e.target) {y₀ : ℂ} (hy₀ : y₀ ∈ e.target) :
    ∃ L : ℂ →L[ℝ] E, (∀ v, L v = lift v) ∧ ∀ v, proj (L v) = v := by
  let F : ℂ → ℂ := fun z => proj (X z)
  have hF : ContDiffOn ℝ ∞ F s := proj.contDiff.comp_contDiffOn hX
  have hright (y : ℂ) (hy : y ∈ e.target) : F (e.symm y) = y := by
    change (e : ℂ → ℂ) = F at he
    rw [← he]
    exact e.right_inv hy
  have hDF (z : ℂ) (hz : z ∈ s) : fderiv ℝ F z = proj.comp (fderiv ℝ X z) :=
    (proj.hasFDerivAt.comp z
      ((hX.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hrightD : (fderiv ℝ F (e.symm y₀)).comp (fderiv ℝ e.symm y₀) =
      ContinuousLinearMap.id ℝ ℂ := by
    have hn : F ∘ e.symm =ᶠ[𝓝 y₀] id := by
      filter_upwards [e.open_target.mem_nhds hy₀] with y hy using hright y hy
    rw [← fderiv_comp y₀
      ((hF.contDiffAt (hs.mem_nhds (hesource (e.map_target hy₀)))).differentiableAt
        (by simp))
      ((heinverse.contDiffAt (e.open_target.mem_nhds hy₀)).differentiableAt (by simp)),
      hn.fderiv_eq, fderiv_id]
  let R₀ : ℂ →L[ℝ] E := (fderiv ℝ X (e.symm y₀)).comp (fderiv ℝ e.symm y₀)
  have hprojR (v : ℂ) : proj (R₀ v) = v := by
    have hh := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) hrightD
    rw [hDF _ (hesource (e.map_target hy₀))] at hh
    exact hh
  let L : ℂ →L[ℝ] E := R₀ - (eta.smulRight N).comp R₀
  have hL (v : ℂ) : L v = lift v := by
    have hh := hsplit (R₀ v)
    rw [hprojR] at hh
    change R₀ v - eta (R₀ v) • N = lift v
    exact sub_eq_iff_eq_add.mpr hh
  have hprojL (v : ℂ) : proj (L v) = v := by
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul, hprojN,
      smul_zero, sub_zero, hprojR]
  exact ⟨L, hL, hprojL⟩

private theorem graph_sum_affine_hessian
    (A C : Matrix (Fin 2) (Fin 2) ℝ) (K₁ K₂ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      A i j * (K₁ (![1, Complex.I] i) (![1, Complex.I] j) + C i j)) -
    (∑ i : Fin 2, ∑ j : Fin 2,
      A i j * (K₂ (![1, Complex.I] i) (![1, Complex.I] j) + C i j)) =
    ∑ i : Fin 2, ∑ j : Fin 2,
      A i j * (K₁ (![1, Complex.I] i) (![1, Complex.I] j) -
        K₂ (![1, Complex.I] i) (![1, Complex.I] j)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem graph_jet_residual_transport_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (L : ℂ →L[ℝ] E) (proj : E →L[ℝ] ℂ) (eta : E →L[ℝ] ℝ)
    (N xa : E) (fa : ℂ) (lift : ℂ → E)
    (hL : ∀ v, L v = lift v) (hprojL : ∀ v, proj (L v) = v) (hprojN : proj N = 0)
    {O : Set ℂ} (hO : IsOpen O) {h₂ : ℂ → ℝ} (hh₂ : ContDiffOn ℝ ∞ h₂ O) :
    let Y : ℂ → GraphJet → E := fun y q => xa + lift (y - fa) + q.1 • N
    let V : (ℂ →L[ℝ] ℝ) → Fin 2 → E := fun l i => lift (![1, Complex.I] i) + l (![1, Complex.I] i) • N
    let H : ℂ → GraphJet → Matrix (Fin 2) (Fin 2) ℝ := fun y q i j =>
      chartGramBilin g p ((extChartAt 𝓘(ℝ, E) p).symm (Y y q)) (V q.2 i) (V q.2 j)
    let A : ℂ → GraphJet → Matrix (Fin 2) (Fin 2) ℝ := fun y q =>
      DifferentialGeometry.Analysis.planarConductivity (H y q 0 0) (H y q 1 1) (H y q 0 1)
    let theta : (ℂ →L[ℝ] ℝ) → E →L[ℝ] ℝ := fun l => eta - l.comp proj
    let P : ℂ → GraphJet → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) → ℝ := fun y q K =>
      ∑ i : Fin 2, ∑ j : Fin 2,
        A y q i j * (K (![1, Complex.I] i) (![1, Complex.I] j) +
          theta q.2 (chartChristoffelContraction g p (V q.2 i) (V q.2 j) (Y y q)))
    let R : ℂ → GraphJet → ℝ := fun y q => P y q (fderiv ℝ (fderiv ℝ h₂) y)
    let D : Set (ℂ × GraphJet) :=
      (O ×ˢ univ) ∩ graphJetPosition L N xa fa ⁻¹' (extChartAt 𝓘(ℝ, E) p).target
    IsOpen D ∧ ContDiffOn ℝ ∞ (fun t : ℂ × GraphJet => R t.1 t.2) D := by
  obtain ⟨hD, hR₀⟩ := graph_jet_residual_smooth g p L proj eta N xa fa
    hprojL hprojN hO hh₂
  refine ⟨hD, hR₀.congr ?_⟩
  intro t _
  simp only [graphJetResidual, graphJetConductivity,
    graphJetGram, graphJetPosition, graphJetTangent, hL]

private theorem graph_single_sheet_jet_equation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconformal : ∀ z ∈ s, DiskMapConformalAt g U z)
    (htension : ∀ z ∈ s, diskMapTension g U z = 0)
    {a : ℂ} {p : M}
    (hchart : ∀ z ∈ s, U z ∈ (chartAt E p).source)
    {b : Fin (Module.finrank ℝ E) → ℂ} (N : E)
    (hunit : chartGramBilin g p (U a) N N = 1)
    (hprojN : chartLeadingPlaneProjection g p (U a) b N = 0)
    (hsplit : ∀ v : E,
      v = (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
          (fun i => (2 : ℝ) *
            (chartLeadingPlaneProjection g p (U a) b v * b i).re) +
        (chartGramBilin g p (U a) N v) • N)
    (e : OpenPartialHomeomorph ℂ ℂ) (hesource : e.source ⊆ s)
    (he : (e : ℂ → ℂ) = fun z => chartLeadingPlaneProjection g p (U a) b
      (extChartAt 𝓘(ℝ, E) p (U z)))
    (heinverse : ContDiffOn ℝ ∞ e.symm e.target) :
    let Q := chartGramBilin g p (U a)
    let proj := chartLeadingPlaneProjection g p (U a) b
    let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U z)
    let F : ℂ → ℂ := fun z => proj (X z)
    let lift : ℂ → E := fun w => (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
      (fun i => (2 : ℝ) * (w * b i).re)
    let h : ℂ → ℝ := fun y => Q N (X (e.symm y) - X a)
    let J : ℂ → GraphJet := fun y => (h y, fderiv ℝ h y)
    let Y : ℂ → GraphJet → E := fun y q => X a + lift (y - F a) + q.1 • N
    let V : (ℂ →L[ℝ] ℝ) → Fin 2 → E := fun l i =>
      lift (![1, Complex.I] i) + l (![1, Complex.I] i) • N
    let H : ℂ → GraphJet → Matrix (Fin 2) (Fin 2) ℝ := fun y q i j =>
      chartGramBilin g p ((extChartAt 𝓘(ℝ, E) p).symm (Y y q)) (V q.2 i) (V q.2 j)
    let A : ℂ → GraphJet → Matrix (Fin 2) (Fin 2) ℝ := fun y q =>
      Analysis.planarConductivity (H y q 0 0) (H y q 1 1) (H y q 0 1)
    let theta : (ℂ →L[ℝ] ℝ) → E →L[ℝ] ℝ := fun l => Q N - l.comp proj
    let P : ℂ → GraphJet → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) → ℝ := fun y q K =>
      ∑ i : Fin 2, ∑ j : Fin 2,
        A y q i j * (K (![1, Complex.I] i) (![1, Complex.I] j) +
          theta q.2 (chartChristoffelContraction g p (V q.2 i) (V q.2 j) (Y y q)))
    ContDiffOn ℝ ∞ h e.target ∧
    (∀ y ∈ e.target, Y y (J y) = X (e.symm y)) ∧
    (∀ y ∈ e.target, (extChartAt 𝓘(ℝ, E) p).symm (Y y (J y)) = U (e.symm y)) ∧
    (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun y => A y (J y) i j) e.target) ∧
    ∀ y ∈ e.target,
      (H y (J y)).PosDef ∧ (A y (J y)).PosDef ∧
      A y (J y) = Real.sqrt (H y (J y)).det • (H y (J y))⁻¹ ∧
      P y (J y) (fderiv ℝ (fderiv ℝ h) y) = 0 := by
  classical
  intro Q proj X F lift h J Y V H A theta P
  obtain ⟨hh, hg, hc, _, hH, hA, hP⟩ :=
    chartLeadingPlaneProjection_graph_equation (E := E) (M := M) g
      hs hU hconformal htension (a := a) (p := p) hchart (b := b) N
      hunit hprojN hsplit e hesource he heinverse
  change ContDiffOn ℝ ∞ h e.target at hh
  have hgraph (y : ℂ) (hy : y ∈ e.target) : Y y (J y) = X (e.symm y) :=
    (hg y hy).symm
  have hinv (y : ℂ) (hy : y ∈ e.target) :
      (extChartAt 𝓘(ℝ, E) p).symm (Y y (J y)) = U (e.symm y) := (hc y hy).2
  have hHid (y : ℂ) (hy : y ∈ e.target) : H y (J y) =
      fun i j => chartGramBilin g p (U (e.symm y))
        (V (fderiv ℝ h y) i) (V (fderiv ℝ h y) j) := by
    ext i j
    dsimp only [H, J]
    rw [hinv y hy]
  have hAid (y : ℂ) (hy : y ∈ e.target) : A y (J y) =
      Analysis.planarConductivity
        (chartGramBilin g p (U (e.symm y)) (V (fderiv ℝ h y) 0) (V (fderiv ℝ h y) 0))
        (chartGramBilin g p (U (e.symm y)) (V (fderiv ℝ h y) 1) (V (fderiv ℝ h y) 1))
        (chartGramBilin g p (U (e.symm y)) (V (fderiv ℝ h y) 0) (V (fderiv ℝ h y) 1)) := by
    dsimp only [A]
    rw [hHid y hy]
  refine ⟨hh, hgraph, hinv, ?_, ?_⟩
  · intro i j
    exact (hA i j).congr (fun y hy =>
      congrArg (fun K : Matrix (Fin 2) (Fin 2) ℝ => K i j) (hAid y hy))
  · intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hHid y hy]
      exact hH y hy
    · rw [hAid y hy]
      exact (hP y hy).1
    · rw [hAid y hy, hHid y hy]
      exact (hP y hy).2.1
    · dsimp only [P]
      rw [hAid y hy]
      exact (hP y hy).2.2

private theorem graph_two_sheet_jet_linearization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {s : Set ℂ} (hs : IsOpen s) {X : ℂ → E} (hX : ContDiffOn ℝ ∞ X s)
    (proj : E →L[ℝ] ℂ) (eta : E →L[ℝ] ℝ) (N : E) (lift : ℂ → E) (a : ℂ)
    (hsplit : ∀ v : E, v = lift (proj v) + eta v • N) (hprojN : proj N = 0)
    (e₁ e₂ : OpenPartialHomeomorph ℂ ℂ) (he₁source : e₁.source ⊆ s)
    (he₁ : (e₁ : ℂ → ℂ) = fun z => proj (X z))
    (he₁inverse : ContDiffOn ℝ ∞ e₁.symm e₁.target) {y₀ : ℂ} (hy₀ : y₀ ∈ e₁.target)
    {O : Set ℂ} (hO : IsOpen O) {h₁ h₂ : ℂ → ℝ}
    (hh₁ : ContDiffOn ℝ ∞ h₁ O) (hh₂ : ContDiffOn ℝ ∞ h₂ O)
    (hgraph₁ : ∀ y ∈ O,
      X a + lift (y - proj (X a)) + h₁ y • N = X (e₁.symm y))
    (hgraph₂ : ∀ y ∈ O,
      X a + lift (y - proj (X a)) + h₂ y • N = X (e₂.symm y))
    (hsegment : ∀ y ∈ O, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • X (e₂.symm y) + t • X (e₁.symm y) ∈
        (extChartAt 𝓘(ℝ, E) p).target) :
    let F : ℂ → ℂ := fun z => proj (X z)
    let w : ℂ → ℝ := fun y => h₁ y - h₂ y
    let dirs : Fin 2 → ℂ := ![1, Complex.I]
    let duals : Fin 2 → (ℂ →L[ℝ] ℝ) := ![Complex.reCLM, Complex.imCLM]
    let Jet : Type := ℝ × (ℂ →L[ℝ] ℝ)
    let J₁ : ℂ → Jet := fun y => (h₁ y, fderiv ℝ h₁ y)
    let J₂ : ℂ → Jet := fun y => (h₂ y, fderiv ℝ h₂ y)
    let J : ℂ → ℝ → Jet := fun y t => (1 - t) • J₂ y + t • J₁ y
    let Y : ℂ → Jet → E := fun y q => X a + lift (y - F a) + q.1 • N
    let V : (ℂ →L[ℝ] ℝ) → Fin 2 → E := fun l i => lift (dirs i) + l (dirs i) • N
    let H : ℂ → Jet → Matrix (Fin 2) (Fin 2) ℝ := fun y q i j =>
      chartGramBilin g p ((extChartAt 𝓘(ℝ, E) p).symm (Y y q)) (V q.2 i) (V q.2 j)
    let A : ℂ → Jet → Matrix (Fin 2) (Fin 2) ℝ := fun y q =>
      DifferentialGeometry.Analysis.planarConductivity (H y q 0 0) (H y q 1 1) (H y q 0 1)
    let theta : (ℂ →L[ℝ] ℝ) → E →L[ℝ] ℝ := fun l => eta - l.comp proj
    let P : ℂ → Jet → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) → ℝ := fun y q K =>
      ∑ i : Fin 2, ∑ j : Fin 2,
        A y q i j * (K (dirs i) (dirs j) +
          theta q.2 (chartChristoffelContraction g p (V q.2 i) (V q.2 j) (Y y q)))
    let R : ℂ → Jet → ℝ := fun y q => P y q (fderiv ℝ (fderiv ℝ h₂) y)
    let beta : ℂ → Fin 2 → ℝ := fun y i =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (0, duals i)
    let c : ℂ → ℝ := fun y =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (1, 0)
    (∀ y ∈ O, P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0) →
    (∀ y ∈ O, P y (J₂ y) (fderiv ℝ (fderiv ℝ h₂) y) = 0) →
    (∀ y ∈ O, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Y y (J y t) ∈ (extChartAt 𝓘(ℝ, E) p).target) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => beta y i) O) ∧
    ContDiffOn ℝ ∞ c O ∧
    ∀ y ∈ O,
      (∑ i : Fin 2, ∑ j : Fin 2,
        A y (J₁ y) i j * fderiv ℝ (fderiv ℝ w) y (dirs i) (dirs j)) +
        (∑ i : Fin 2, beta y i * fderiv ℝ w y (dirs i)) + c y * w y = 0 := by
  intro F w dirs duals Jet J₁ J₂ J Y V H A theta P R beta c hEq₁ hEq₂
  change ∀ y ∈ O, Y y (J₁ y) = X (e₁.symm y) at hgraph₁
  change ∀ y ∈ O, Y y (J₂ y) = X (e₂.symm y) at hgraph₂
  have hYsegment (y : ℂ) (hy : y ∈ O) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Y y (J y t) ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    have hposition : Y y (J y t) = (1 - t) • Y y (J₂ y) + t • Y y (J₁ y) := by
      let v := X a + lift (y - F a)
      have hv : (1 - t) • v + t • v = v := by
        rw [← add_smul, sub_add_cancel, one_smul]
      change v + ((1 - t) * h₂ y + t * h₁ y) • N =
        (1 - t) • (v + h₂ y • N) + t • (v + h₁ y • N)
      calc
        _ = ((1 - t) • v + t • v) +
            (((1 - t) * h₂ y) • N + (t * h₁ y) • N) := by rw [hv, add_smul]
        _ = (1 - t) • (v + h₂ y • N) + t • (v + h₁ y • N) := by
          simp only [smul_add, smul_smul]
          abel
    rw [hposition, hgraph₁ y hy, hgraph₂ y hy]
    exact hsegment y hy t ht
  obtain ⟨L, hL, hprojL⟩ := graph_lift_of_smooth_inverse hs hX proj eta N lift
    hsplit hprojN e₁ he₁source he₁ he₁inverse hy₀
  let D : Set (ℂ × GraphJet) :=
    (O ×ˢ univ) ∩ graphJetPosition L N (X a) (F a) ⁻¹' (extChartAt 𝓘(ℝ, E) p).target
  have hresidual : IsOpen D ∧ ContDiffOn ℝ ∞ (fun t : ℂ × GraphJet => R t.1 t.2) D := by
    with_reducible
      exact graph_jet_residual_transport_smooth g p L proj eta N (X a) (F a)
        lift hL hprojL hprojN hO hh₂
  obtain ⟨hD, hR⟩ := hresidual
  have hJs (y : ℂ) (hy : y ∈ O) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (y, (1 - t) • J₂ y + t • J₁ y) ∈ D := by
    refine ⟨⟨hy, mem_univ _⟩, ?_⟩
    change X a + L (y - F a) + ((1 - t) • J₂ y + t • J₁ y).1 • N ∈
      (extChartAt 𝓘(ℝ, E) p).target
    rw [hL]
    exact hYsegment y hy t ht
  have hAffine (y : ℂ) (q : Jet) (K₁ K₂ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
      P y q K₁ - P y q K₂ = ∑ i : Fin 2, ∑ j : Fin 2,
        A y q i j * (K₁ (dirs i) (dirs j) - K₂ (dirs i) (dirs j)) := by
    exact graph_sum_affine_hessian (A y q)
      (fun i j => theta q.2 (chartChristoffelContraction g p (V q.2 i) (V q.2 j) (Y y q))) K₁ K₂
  obtain ⟨hbeta, hc, hlinear⟩ :=
    DifferentialGeometry.Analysis.exists_linearized_quasilinear_equation
      hO hh₁ hh₂ P A hAffine hD hR hJs hEq₁ hEq₂
  exact ⟨hYsegment, hbeta, hc, hlinear⟩

end DifferentialGeometry.Geometry

theorem DifferentialGeometry.Geometry.chartLeadingPlaneProjection_two_graphs_height_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconformal : ∀ z ∈ s, DiskMapConformalAt g U z)
    (htension : ∀ z ∈ s, diskMapTension g U z = 0)
    {a : ℂ} {p : M}
    (hchart : ∀ z ∈ s, U z ∈ (chartAt E p).source)
    {b : Fin (Module.finrank ℝ E) → ℂ} (N : E)
    (hunit : chartGramBilin g p (U a) N N = 1)
    (hprojN : chartLeadingPlaneProjection g p (U a) b N = 0)
    (hsplit : ∀ v : E,
      v = (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
          (fun i => (2 : ℝ) *
            (chartLeadingPlaneProjection g p (U a) b v * b i).re) +
        (chartGramBilin g p (U a) N v) • N)
    (e₁ e₂ : OpenPartialHomeomorph ℂ ℂ)
    (he₁source : e₁.source ⊆ s) (he₂source : e₂.source ⊆ s)
    (he₁ : (e₁ : ℂ → ℂ) = fun z => chartLeadingPlaneProjection g p (U a) b
      (extChartAt 𝓘(ℝ, E) p (U z)))
    (he₂ : (e₂ : ℂ → ℂ) = fun z => chartLeadingPlaneProjection g p (U a) b
      (extChartAt 𝓘(ℝ, E) p (U z)))
    (he₁inverse : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (he₂inverse : ContDiffOn ℝ ∞ e₂.symm e₂.target)
    {O : Set ℂ} (hO : IsOpen O)
    (hO₁ : O ⊆ e₁.target) (hO₂ : O ⊆ e₂.target)
    (hsegment : ∀ y ∈ O, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • extChartAt 𝓘(ℝ, E) p (U (e₂.symm y)) +
        t • extChartAt 𝓘(ℝ, E) p (U (e₁.symm y)) ∈
          (extChartAt 𝓘(ℝ, E) p).target) :
    let Q := chartGramBilin g p (U a)
    let proj := chartLeadingPlaneProjection g p (U a) b
    let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U z)
    let F : ℂ → ℂ := fun z => proj (X z)
    let lift : ℂ → E := fun w => (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
      (fun i => (2 : ℝ) * (w * b i).re)
    let h₁ : ℂ → ℝ := fun y => Q N (X (e₁.symm y) - X a)
    let h₂ : ℂ → ℝ := fun y => Q N (X (e₂.symm y) - X a)
    let w : ℂ → ℝ := fun y => h₁ y - h₂ y
    let dirs : Fin 2 → ℂ := ![1, Complex.I]
    let duals : Fin 2 → (ℂ →L[ℝ] ℝ) := ![Complex.reCLM, Complex.imCLM]
    let Jet : Type := ℝ × (ℂ →L[ℝ] ℝ)
    let J₁ : ℂ → Jet := fun y => (h₁ y, fderiv ℝ h₁ y)
    let J₂ : ℂ → Jet := fun y => (h₂ y, fderiv ℝ h₂ y)
    let J : ℂ → ℝ → Jet := fun y t => (1 - t) • J₂ y + t • J₁ y
    let Y : ℂ → Jet → E := fun y q => X a + lift (y - F a) + q.1 • N
    let V : (ℂ →L[ℝ] ℝ) → Fin 2 → E := fun l i => lift (dirs i) + l (dirs i) • N
    let H : ℂ → Jet → Matrix (Fin 2) (Fin 2) ℝ := fun y q i j =>
      chartGramBilin g p ((extChartAt 𝓘(ℝ, E) p).symm (Y y q)) (V q.2 i) (V q.2 j)
    let A : ℂ → Jet → Matrix (Fin 2) (Fin 2) ℝ := fun y q =>
      DifferentialGeometry.Analysis.planarConductivity (H y q 0 0) (H y q 1 1) (H y q 0 1)
    let theta : (ℂ →L[ℝ] ℝ) → E →L[ℝ] ℝ := fun l => Q N - l.comp proj
    let P : ℂ → Jet → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) → ℝ := fun y q K =>
      ∑ i : Fin 2, ∑ j : Fin 2,
        A y q i j * (K (dirs i) (dirs j) +
          theta q.2 (chartChristoffelContraction g p (V q.2 i) (V q.2 j) (Y y q)))
    let R : ℂ → Jet → ℝ := fun y q => P y q (fderiv ℝ (fderiv ℝ h₂) y)
    let beta : ℂ → Fin 2 → ℝ := fun y i =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (0, duals i)
    let c : ℂ → ℝ := fun y =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (1, 0)
    ContDiffOn ℝ ∞ h₁ O ∧ ContDiffOn ℝ ∞ h₂ O ∧ ContDiffOn ℝ ∞ w O ∧
    (∀ y ∈ O,
      Y y (J₁ y) = X (e₁.symm y) ∧ Y y (J₂ y) = X (e₂.symm y) ∧
      (extChartAt 𝓘(ℝ, E) p).symm (Y y (J₁ y)) = U (e₁.symm y) ∧
      (extChartAt 𝓘(ℝ, E) p).symm (Y y (J₂ y)) = U (e₂.symm y)) ∧
    (∀ y ∈ O, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Y y (J y t) ∈ (extChartAt 𝓘(ℝ, E) p).target) ∧
    (∀ i j : Fin 2,
      ContDiffOn ℝ ∞ (fun y => A y (J₁ y) i j) O ∧
      ContDiffOn ℝ ∞ (fun y => A y (J₂ y) i j) O) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => beta y i) O) ∧
    ContDiffOn ℝ ∞ c O ∧
    ∀ y ∈ O,
      (H y (J₁ y)).PosDef ∧ (H y (J₂ y)).PosDef ∧
      (A y (J₁ y)).PosDef ∧ (A y (J₂ y)).PosDef ∧
      A y (J₁ y) = Real.sqrt (H y (J₁ y)).det • (H y (J₁ y))⁻¹ ∧
      A y (J₂ y) = Real.sqrt (H y (J₂ y)).det • (H y (J₂ y))⁻¹ ∧
      P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0 ∧
      P y (J₂ y) (fderiv ℝ (fderiv ℝ h₂) y) = 0 ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
          A y (J₁ y) i j * fderiv ℝ (fderiv ℝ w) y (dirs i) (dirs j)) +
        (∑ i : Fin 2, beta y i * fderiv ℝ w y (dirs i)) + c y * w y = 0 := by
  classical
  intro Q proj X F lift h₁ h₂ w dirs duals Jet J₁ J₂ J Y V H A theta P R beta c
  by_cases hempty : O = ∅
  · subst O
    refine ⟨contDiffOn_empty, contDiffOn_empty, contDiffOn_empty, ?_, ?_, ?_, ?_,
      contDiffOn_empty, ?_⟩
    · intro y hy
      exact hy.elim
    · intro y hy
      exact hy.elim
    · intro i j
      exact ⟨contDiffOn_empty, contDiffOn_empty⟩
    · intro i
      exact contDiffOn_empty
    · intro y hy
      exact hy.elim
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  have hsheet₁ :
      ContDiffOn ℝ ∞ h₁ e₁.target ∧
      (∀ y ∈ e₁.target, Y y (J₁ y) = X (e₁.symm y)) ∧
      (∀ y ∈ e₁.target, (extChartAt 𝓘(ℝ, E) p).symm (Y y (J₁ y)) = U (e₁.symm y)) ∧
      (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun y => A y (J₁ y) i j) e₁.target) ∧
      ∀ y ∈ e₁.target,
        (H y (J₁ y)).PosDef ∧ (A y (J₁ y)).PosDef ∧
        A y (J₁ y) = Real.sqrt (H y (J₁ y)).det • (H y (J₁ y))⁻¹ ∧
        P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0 := by
    with_reducible
      exact graph_single_sheet_jet_equation (E := E) (M := M) g
        hs hU hconformal htension (a := a) (p := p) hchart (b := b) N
        hunit hprojN hsplit e₁ he₁source he₁ he₁inverse
  have hsheet₂ :
      ContDiffOn ℝ ∞ h₂ e₂.target ∧
      (∀ y ∈ e₂.target, Y y (J₂ y) = X (e₂.symm y)) ∧
      (∀ y ∈ e₂.target, (extChartAt 𝓘(ℝ, E) p).symm (Y y (J₂ y)) = U (e₂.symm y)) ∧
      (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun y => A y (J₂ y) i j) e₂.target) ∧
      ∀ y ∈ e₂.target,
        (H y (J₂ y)).PosDef ∧ (A y (J₂ y)).PosDef ∧
        A y (J₂ y) = Real.sqrt (H y (J₂ y)).det • (H y (J₂ y))⁻¹ ∧
        P y (J₂ y) (fderiv ℝ (fderiv ℝ h₂) y) = 0 := by
    with_reducible
      exact graph_single_sheet_jet_equation (E := E) (M := M) g
        hs hU hconformal htension (a := a) (p := p) hchart (b := b) N
        hunit hprojN hsplit e₂ he₂source he₂ he₂inverse
  obtain ⟨hh₁, hgraph₁, hinv₁, hA₁, hEnd₁⟩ := hsheet₁
  obtain ⟨hh₂, hgraph₂, hinv₂, hA₂, hEnd₂⟩ := hsheet₂
  have hh₁O := hh₁.mono hO₁
  have hh₂O := hh₂.mono hO₂
  have hw : ContDiffOn ℝ ∞ w O := hh₁O.sub hh₂O
  have hAends (i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun y => A y (J₁ y) i j) O ∧
      ContDiffOn ℝ ∞ (fun y => A y (J₂ y) i j) O :=
    ⟨(hA₁ i j).mono hO₁, (hA₂ i j).mono hO₂⟩
  have hX : ContDiffOn ℝ ∞ X s := by
    intro z hz
    exact (((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (hchart z hz)).comp z
      (hU.contMDiffAt (hs.mem_nhds hz))).contDiffAt).contDiffWithinAt
  have hO₁mem : ∀ {y : ℂ}, y ∈ O → y ∈ e₁.target := fun {y} hy => hO₁ hy
  have hO₂mem : ∀ {y : ℂ}, y ∈ O → y ∈ e₂.target := fun {y} hy => hO₂ hy
  have hjet : (∀ y ∈ O, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Y y (J y t) ∈ (extChartAt 𝓘(ℝ, E) p).target) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => beta y i) O) ∧
    ContDiffOn ℝ ∞ c O ∧
    ∀ y ∈ O,
      (∑ i : Fin 2, ∑ j : Fin 2,
        A y (J₁ y) i j * fderiv ℝ (fderiv ℝ w) y (dirs i) (dirs j)) +
        (∑ i : Fin 2, beta y i * fderiv ℝ w y (dirs i)) + c y * w y = 0 := by
    with_reducible
      exact graph_two_sheet_jet_linearization (E := E) (M := M)
        (s := s) (X := X) (y₀ := y₀) (O := O) (h₁ := h₁) (h₂ := h₂)
        g p hs hX proj (Q N) N lift a
        hsplit hprojN e₁ e₂ he₁source he₁ he₁inverse (hO₁mem hy₀) hO hh₁O hh₂O
        (fun y hy => hgraph₁ y (hO₁mem hy)) (fun y hy => hgraph₂ y (hO₂mem hy)) hsegment
        (fun y hy => (hEnd₁ y (hO₁mem hy)).2.2.2) (fun y hy => (hEnd₂ y (hO₂mem hy)).2.2.2)
  obtain ⟨hYsegment, hbeta, hc, hlinear⟩ := hjet
  refine ⟨hh₁O, hh₂O, hw,
    fun y hy => ⟨hgraph₁ y (hO₁ hy), hgraph₂ y (hO₂ hy),
      hinv₁ y (hO₁ hy), hinv₂ y (hO₂ hy)⟩,
    hYsegment, hAends, hbeta, hc, ?_⟩
  intro y hy
  obtain ⟨hH1, hA1, hAi1, hEq1⟩ := hEnd₁ y (hO₁ hy)
  obtain ⟨hH2, hA2, hAi2, hEq2⟩ := hEnd₂ y (hO₂ hy)
  refine ⟨hH1, hH2, hA1, hA2, hAi1, hAi2, hEq1, hEq2, ?_⟩
  exact hlinear y hy
