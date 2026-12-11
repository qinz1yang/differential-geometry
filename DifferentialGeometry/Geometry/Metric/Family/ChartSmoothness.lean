module

public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness

public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem contMDiffOn_inner_localFrame_of_contMDiffOn_inner
    {ι : Type*} (b : Module.Basis ι ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set ℝ}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M =>
        (⟨q.2, (g q.1).inner q.2⟩ :
          TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (V ×ˢ (univ : Set M)))
    (x : M) (i j : ι) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        (g p.1).inner p.2
          ((trivializationAt E (TangentSpace I) x).localFrame b i p.2)
          ((trivializationAt E (TangentSpace I) x).localFrame b j p.2))
      (V ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x
  have hframe : ∀ k : ι, ContMDiffOn I I.tangent ∞
      (fun y : M =>
        (⟨y, e.localFrame b k y⟩ : TangentBundle I M)) e.baseSet :=
    fun k => (e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffOn k
  have h' : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M =>
        (⟨q.2, (g q.1).inner q.2⟩ :
          TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (V ×ˢ e.baseSet) :=
    h.mono (fun q hq => ⟨hq.1, mem_univ q.2⟩)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M =>
        (⟨q.2, e.localFrame b i q.2⟩ : TangentBundle I M)) (V ×ˢ e.baseSet) :=
    ContMDiffOn.comp (I := 𝓘(ℝ, ℝ).prod I) (I' := I)
      (s := V ×ˢ e.baseSet) (hframe i) contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M =>
        (⟨q.2, e.localFrame b j q.2⟩ : TangentBundle I M)) (V ×ˢ e.baseSet) :=
    ContMDiffOn.comp (I := 𝓘(ℝ, ℝ).prod I) (I' := I)
      (s := V ×ˢ e.baseSet) (hframe j) contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  have hsec := ContMDiffOn.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I)
    (E₃ := fun _ : M => ℝ) (b := Prod.snd)
    (ψ := fun q : ℝ × M => (g q.1).inner q.2)
    (v := fun q => e.localFrame b i q.2)
    (w := fun q => e.localFrame b j q.2)
    h' hv hw
  intro z hz
  exact (contMDiffWithinAt_totalSpace_iff.mp (hsec z hz)).2

theorem contMDiffOn_chartGramMatrix_of_contMDiffOn_inner
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set ℝ}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M =>
        (⟨q.2, (g q.1).inner q.2⟩ :
          TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (V ×ˢ (univ : Set M)))
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x p.2 i j)
      (V ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
  let b := Analysis.Multilinear.Coordinates.chartModelBasis E
  refine (contMDiffOn_inner_localFrame_of_contMDiffOn_inner (b := b) g h x i j).congr ?_
  intro p hp
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
    DifferentialGeometry.Geometry.Coordinates.Frame.localFrame_eq_chartBasisVec (I := I) x hp.2 i,
    DifferentialGeometry.Geometry.Coordinates.Frame.localFrame_eq_chartBasisVec (I := I) x hp.2 j]

theorem chartGramFamilySmoothWithinOn_of_contMDiffOn_inner
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (h : ∀ t ∈ J, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I)
        (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M =>
          (⟨q.2, (g q.1).inner q.2⟩ :
            TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
              (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (V ×ˢ (univ : Set M))) :
    ∀ x : M, DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilySmoothWithinOn g x J := by
  intro x
  apply DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g x
  intro i j
  apply contMDiffOn_of_locally_contMDiffOn
  intro q hq
  rcases q with ⟨t, y⟩
  obtain ⟨V, hV, htV, hsm⟩ := h t hq.1
  let e := trivializationAt E (TangentSpace I) x
  refine ⟨V ×ˢ e.baseSet, hV.prod e.open_baseSet, ⟨htV, hq.2⟩, ?_⟩
  exact (contMDiffOn_chartGramMatrix_of_contMDiffOn_inner g hsm x i j).mono
    (fun p hp => ⟨hp.2.1, hp.2.2⟩)

end DifferentialGeometry
