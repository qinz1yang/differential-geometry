module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.BoundaryOrientationFrameChange
public import DifferentialGeometry.Topology.Manifold.BoundaryOrientationVariation
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Module Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
abbrev HypersurfaceOrientation.E2 := EuclideanSpace ℝ (Fin 2)
abbrev HypersurfaceOrientation.E3 := EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HypersurfaceOrientation.E2 M] [IsManifold (𝓡 2) ∞ M]

def surfaceDerivative (f : M → HypersurfaceOrientation.E3) (p : M) : HypersurfaceOrientation.E2 →L[ℝ] HypersurfaceOrientation.E3 :=
  mfderiv (𝓡 2) (𝓡 3) f p

def hypersurfaceNormalFrame (f N : M → HypersurfaceOrientation.E3) (p : M) : (ℝ × HypersurfaceOrientation.E2) →L[ℝ] HypersurfaceOrientation.E3 :=
  (ContinuousLinearMap.fst ℝ ℝ HypersurfaceOrientation.E2).smulRight (N p) +
    (surfaceDerivative f p).comp (ContinuousLinearMap.snd ℝ ℝ HypersurfaceOrientation.E2)

omit [IsManifold (𝓡 2) ∞ M] in
theorem hypersurfaceNormalFrame_apply (f N : M → HypersurfaceOrientation.E3) (p : M) (v : ℝ × HypersurfaceOrientation.E2) :
    let D : HypersurfaceOrientation.E2 →L[ℝ] HypersurfaceOrientation.E3 := mfderiv (𝓡 2) (𝓡 3) f p
    hypersurfaceNormalFrame f N p v = v.1 • N p + D v.2 := rfl

def hypersurfaceNormalFrameEquiv (f N : M → HypersurfaceOrientation.E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (p : M) : (ℝ × HypersurfaceOrientation.E2) ≃L[ℝ] HypersurfaceOrientation.E3 :=
  (LinearEquiv.ofBijective (hypersurfaceNormalFrame f N p).toLinearMap (h p)).toContinuousLinearEquiv

private theorem derivative_in_chart (f : M → HypersurfaceOrientation.E3) (p x : M) (hx : x ∈ (chartAt HypersurfaceOrientation.E2 p).source) :
    inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p x =
      (surfaceDerivative f x).comp
        ((preferredChartTangentEquiv (𝓡 2) p x hx).symm : HypersurfaceOrientation.E2 →L[ℝ] HypersurfaceOrientation.E2) := by
  have hy : f x ∈ (chartAt HypersurfaceOrientation.E3 (f p)).source := Set.mem_univ _
  have h := inTangentCoordinates_eq_mfderiv_comp (I := 𝓡 2) (I' := 𝓡 3)
    (f := id) (g := f) (ϕ := mfderiv (𝓡 2) (𝓡 3) f) hx hy
  have hc : (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (f p)) (f x) : HypersurfaceOrientation.E3 →L[ℝ] HypersurfaceOrientation.E3) = ContinuousLinearMap.id ℝ HypersurfaceOrientation.E3 := by
    rw [extChartAt_model_space_eq_id]
    change (mfderiv (𝓡 3) (𝓡 3) (id : HypersurfaceOrientation.E3 → HypersurfaceOrientation.E3) (f x) : HypersurfaceOrientation.E3 →L[ℝ] HypersurfaceOrientation.E3) = _
    rw [mfderiv_id]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : HypersurfaceOrientation.E2 →L[ℝ] HypersurfaceOrientation.E3 => A v) h
  change inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p x v =
    (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (f p)) (f x) : HypersurfaceOrientation.E3 →L[ℝ] HypersurfaceOrientation.E3)
      ((surfaceDerivative f x)
        (mfderivWithin (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm (range (𝓡 2)) (extChartAt (𝓡 2) p x) v)) at hv
  rw [hc] at hv
  exact hv.trans (congrArg (surfaceDerivative f x)
    (preferredChartTangentEquiv_symm_apply (𝓡 2) p x hx v).symm)

private theorem derivative_in_chart_continuousAt (f : M → HypersurfaceOrientation.E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (p : M) :
    ContinuousAt (fun x : (chartAt HypersurfaceOrientation.E2 p).source =>
      (surfaceDerivative f x.val).comp
        ((preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm : HypersurfaceOrientation.E2 →L[ℝ] HypersurfaceOrientation.E2))
      (⟨p, mem_chart_source HypersurfaceOrientation.E2 p⟩ : (chartAt HypersurfaceOrientation.E2 p).source) := by
  have h : ContinuousAt (inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p) p :=
    (hf.contMDiffAt.mfderiv_const (m := 0) (by simp)).continuousAt
  have he : (fun x : (chartAt HypersurfaceOrientation.E2 p).source =>
      (surfaceDerivative f x.val).comp
        ((preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm : HypersurfaceOrientation.E2 →L[ℝ] HypersurfaceOrientation.E2)) =
      (fun x : (chartAt HypersurfaceOrientation.E2 p).source => inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p x.val) := by
    funext x
    exact (derivative_in_chart f p x.val x.property).symm
  rw [he]
  exact h.comp (continuous_subtype_val.continuousAt
    (x := (⟨p, mem_chart_source HypersurfaceOrientation.E2 p⟩ : (chartAt HypersurfaceOrientation.E2 p).source)))

def normalFrameInChart (f N : M → HypersurfaceOrientation.E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (p : M) (x : (chartAt HypersurfaceOrientation.E2 p).source) :
    (ℝ × HypersurfaceOrientation.E2) ≃L[ℝ] HypersurfaceOrientation.E3 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm).trans
      (hypersurfaceNormalFrameEquiv f N h x.val)

theorem normalFrameInChart_continuousAt (f N : M → HypersurfaceOrientation.E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hN : Continuous N)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (p : M) :
    ContinuousAt (fun x : (chartAt HypersurfaceOrientation.E2 p).source => (normalFrameInChart f N h p x : (ℝ × HypersurfaceOrientation.E2) →L[ℝ] HypersurfaceOrientation.E3))
      (⟨p, mem_chart_source HypersurfaceOrientation.E2 p⟩ : (chartAt HypersurfaceOrientation.E2 p).source) := by
  have he : (fun x : (chartAt HypersurfaceOrientation.E2 p).source => (normalFrameInChart f N h p x : (ℝ × HypersurfaceOrientation.E2) →L[ℝ] HypersurfaceOrientation.E3)) =
      (fun x : (chartAt HypersurfaceOrientation.E2 p).source =>
        (ContinuousLinearMap.fst ℝ ℝ HypersurfaceOrientation.E2).smulRight (N x.val) +
        ((surfaceDerivative f x.val).comp
          ((preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm : HypersurfaceOrientation.E2 →L[ℝ] HypersurfaceOrientation.E2)).comp
            (ContinuousLinearMap.snd ℝ ℝ HypersurfaceOrientation.E2)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [he]
  exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × HypersurfaceOrientation.E2) HypersurfaceOrientation.E3 (ContinuousLinearMap.fst ℝ ℝ HypersurfaceOrientation.E2)).continuous.continuousAt).comp
    (hN.comp continuous_subtype_val).continuousAt).add
    ((derivative_in_chart_continuousAt f hf p).clm_comp continuousAt_const)

def hypersurfaceOrientationField (f N : M → HypersurfaceOrientation.E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ HypersurfaceOrientation.E3 (Fin 3))
    (p : M) : Orientation ℝ HypersurfaceOrientation.E2 (Fin (Module.finrank ℝ HypersurfaceOrientation.E2)) :=
  Orientation.reindex ℝ HypersurfaceOrientation.E2 (finCongr (by simp))
    (normalFirstOrientation (hypersurfaceNormalFrameEquiv f N h p).toLinearEquiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis o)

theorem hypersurface_chart_representation (f N : M → HypersurfaceOrientation.E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ HypersurfaceOrientation.E3 (Fin 3))
    (p : M) (x : (chartAt HypersurfaceOrientation.E2 p).source) :
    Orientation.map _ (preferredChartTangentEquiv (𝓡 2) p x.val x.property).toLinearEquiv
      (hypersurfaceOrientationField f N h o x.val) =
      Orientation.reindex ℝ HypersurfaceOrientation.E2 (finCongr (by simp))
        (normalFirstOrientation (normalFrameInChart f N h p x).toLinearEquiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis o) := by
  have hchange := normalFirstOrientation_change_boundary
    (hypersurfaceNormalFrameEquiv f N h x.val).toLinearEquiv
    (preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm.toLinearEquiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis o
  have hm : ∀ (A : HypersurfaceOrientation.E2 ≃ₗ[ℝ] HypersurfaceOrientation.E2) (q : Orientation ℝ HypersurfaceOrientation.E2 (Fin 2)),
      Orientation.map (Fin (Module.finrank ℝ HypersurfaceOrientation.E2)) A (Orientation.reindex ℝ HypersurfaceOrientation.E2 (finCongr (by simp)) q) =
        Orientation.reindex ℝ HypersurfaceOrientation.E2 (finCongr (by simp)) (Orientation.map (Fin 2) A q) := by
    intro A q
    induction q using Module.Ray.ind
    rfl
  rw [hypersurfaceOrientationField, hm]
  exact congrArg (Orientation.reindex ℝ HypersurfaceOrientation.E2 (finCongr (by simp))) hchange.symm

def hypersurfaceSmoothOrientation (f N : M → HypersurfaceOrientation.E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hN : Continuous N)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ HypersurfaceOrientation.E3 (Fin 3)) :
    SmoothOrientation (𝓡 2) M := by
  apply smoothOrientationOfLocalRepresentations (𝓡 2) (hypersurfaceOrientationField f N h o)
  intro p
  let S : Opens M := ⟨(chartAt HypersurfaceOrientation.E2 p).source, (chartAt HypersurfaceOrientation.E2 p).open_source⟩
  let pS : S := ⟨p, mem_chart_source HypersurfaceOrientation.E2 p⟩
  let g : S → Orientation ℝ HypersurfaceOrientation.E2 (Fin (Module.finrank ℝ HypersurfaceOrientation.E2)) := fun x =>
    Orientation.map _ (preferredChartTangentEquiv (𝓡 2) p x.val x.property).toLinearEquiv
      (hypersurfaceOrientationField f N h o x.val)
  have hg : ∀ᶠ x in 𝓝 pS, g x = g pS := by
    have he := normalFirstOrientation_eventually_eq (normalFrameInChart f N h p) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis pS
      (normalFrameInChart_continuousAt f N hf hN h p) o
    filter_upwards [he] with x hx
    exact (hypersurface_chart_representation f N h o p x).trans
      ((congrArg (Orientation.reindex ℝ HypersurfaceOrientation.E2 (finCongr (by simp))) hx).trans
        (hypersurface_chart_representation f N h o p pS).symm)
  obtain ⟨U, hU, hp, hloc⟩ := locallyConstant_neighborhood_of_eventually_eq S pS g hg
  exact ⟨U, hU, hp, hloc⟩

theorem hypersurfaceSmoothOrientation_apply (f N : M → HypersurfaceOrientation.E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hN : Continuous N)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ HypersurfaceOrientation.E3 (Fin 3)) (p : M) :
    (hypersurfaceSmoothOrientation f N hf hN h o).val p =
      Orientation.reindex ℝ HypersurfaceOrientation.E2 (finCongr (by simp))
        (normalFirstOrientation (hypersurfaceNormalFrameEquiv f N h p).toLinearEquiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis o) := rfl
end DifferentialGeometry.Topology.Manifold
