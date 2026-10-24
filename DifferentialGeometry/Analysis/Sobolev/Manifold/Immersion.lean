import DifferentialGeometry.Analysis.Sobolev.CompactLoopEmbedding

noncomputable section

open Set
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

omit [IsManifold I ∞ M] in
theorem continuous_ambientSobolev
    {D : Type*} (e : DifferentialGeometry.RicciFlow.Extinction.Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (s : ℝ)
    (map : D → AddCircle (1 : ℝ) → M)
    (phi : Fin N → D → C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hmap : ∀ d, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y : ℝ => map d (y : AddCircle (1 : ℝ))))
    (hphi : ∀ (i : Fin N) (d : D) (y : ℝ),
      (phi i d : AddCircle (1 : ℝ) → ℝ) (y : AddCircle (1 : ℝ)) =
        e.map (map d (y : AddCircle (1 : ℝ))) i) :
    @Continuous _ _ (ambientJetTopology (N := N) D
      (fun d y => e.map (map d y))) inferInstance
      (fun d => WithLp.toLp 2
        (fun i => ccTensorToHs g 0 s (scalarCc g (phi i d)))) :=
  continuous_sobolevClass_of_smoothImmersion e g s map phi hmap hphi

end DifferentialGeometry.Analysis.Sobolev

end
