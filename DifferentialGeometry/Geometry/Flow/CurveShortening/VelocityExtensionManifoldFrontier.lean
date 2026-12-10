module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.BoundaryIsotopy
public import DifferentialGeometry.Geometry.Flow.CurveShortening.BoundaryIsotopyFrontier
public import DifferentialGeometry.Geometry.Flow.CurveShortening.VelocityExtensionEuclidean

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [SigmaCompactSpace M]
variable {a b : ℝ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] hBoundary hT2 hCompact hNonempty
  [SigmaCompactSpace M] in
theorem loopFamilyVelocityExtensionProperty_of_allWindows
    (h : ∀ (a' b' : ℝ) (γ : ℝ → ContinuousFreeLoop M),
      (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a' b') →
      (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a' b') →
      (∀ t ∈ Icc a' b', Topology.IsEmbedding (γ t)) →
      LoopFamilyVelocityExtension (I := I) a' b' γ) :
    HasBoundaryIsotopyVelocityExtension (I := I) (M := M) a b :=
  fun γ hγ hi hemb => h a b γ hγ hi hemb

end Manifold

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {a b : ℝ}

def LoopFamilyGlobalSmoothExtension (a b : ℝ) (γ : ℝ → ContinuousFreeLoop E) : Prop :=
  ∃ γ' : ℝ → ContinuousFreeLoop E,
    (∀ t ∈ Icc a b, γ' t = γ t) ∧
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ' q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ∧
    (∀ t, Function.Injective (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => γ' t z)) ∧
    ∀ q, Function.Injective (fderiv ℝ (Geometry.VectorField.graphLift γ') q)

omit [FiniteDimensional ℝ E] in
theorem loopFamilyGlobalSmoothExtension_of_globalSmooth
    {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (hemb : ∀ t, Function.Injective (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => γ t z))
    (hi : ∀ q, Function.Injective (fderiv ℝ (Geometry.VectorField.graphLift γ) q)) :
    LoopFamilyGlobalSmoothExtension a b γ :=
  ⟨γ, fun _ _ => rfl, hγ, hemb, hi⟩

theorem loopFamilyVelocityExtension_modelSpace_of_globalSmoothExtension
    {γ : ℝ → ContinuousFreeLoop E} (h : LoopFamilyGlobalSmoothExtension a b γ) :
    LoopFamilyVelocityExtension (I := 𝓘(ℝ, E)) a b γ := by
  obtain ⟨γ', hagree, hγ', hemb', hi'⟩ := h
  obtain ⟨X, hX, hIco, hIoc⟩ := loopFamilyVelocityExtension_modelSpace a b γ' hemb' hγ' hi'
  refine ⟨X, hX, ?_, ?_⟩
  · intro t ht z
    have htIcc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hsub : Iio (t + (b - t)) ∩ Ici t ⊆ Icc a b := by
      rintro s ⟨hs1, hs2⟩
      refine ⟨le_trans ht.1 hs2, ?_⟩
      have : s < b := by
        have h1 : t + (b - t) = b := by ring
        rwa [h1] at hs1
      exact this.le
    have hmem : Icc a b ∈ 𝓝[Ici t] t :=
      mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by
            have h1 : t + (b - t) = b := by ring
            rw [h1]; exact ht.2)))
          self_mem_nhdsWithin) hsub
    have heq : (fun s : ℝ => γ s z) =ᶠ[𝓝[Ici t] t] (fun s : ℝ => γ' s z) :=
      eventually_of_mem hmem fun s hs =>
        (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree s hs)).symm
    have hx : γ t z = γ' t z :=
      (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree t htIcc)).symm
    have hbase := hIco t ht z
    rw [show X t (γ' t z) = X t (γ t z) from by rw [hx]] at hbase
    exact hbase.congr_of_eventuallyEq heq hx
  · intro t ht z
    have htIcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have hsub : Ioi (t - (t - a)) ∩ Iic t ⊆ Icc a b := by
      rintro s ⟨hs1, hs2⟩
      refine ⟨?_, le_trans hs2 ht.2⟩
      have : a < s := by
        have h1 : t - (t - a) = a := by ring
        rwa [h1] at hs1
      exact this.le
    have hmem : Icc a b ∈ 𝓝[Iic t] t :=
      mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by
            have h1 : t - (t - a) = a := by ring
            rw [h1]; exact ht.1)))
          self_mem_nhdsWithin) hsub
    have heq : (fun s : ℝ => γ s z) =ᶠ[𝓝[Iic t] t] (fun s : ℝ => γ' s z) :=
      eventually_of_mem hmem fun s hs =>
        (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree s hs)).symm
    have hx : γ t z = γ' t z :=
      (congrArg (fun f : ContinuousFreeLoop E => f z) (hagree t htIcc)).symm
    have hbase := hIoc t ht z
    rw [show X t (γ' t z) = X t (γ t z) from by rw [hx]] at hbase
    exact hbase.congr_of_eventuallyEq heq hx

end ModelSpace

end DifferentialGeometry.Geometry.Flow.CurveShortening
