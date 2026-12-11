module

public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.AddCircle.Real
public import DifferentialGeometry.Topology.Homotopy.CubePrismImage

@[expose] public section

noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x y : X}

def cubePathExtension (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x)
    (z : unitInterval × (Fin (n + 1) → unitInterval)) : X :=
  if cubeRadius n z.2 ≤ 1 - z.1.val / 2 then Γ (cubePrismRetract n z).2
  else p (cubePrismRetract n z).1

theorem cubePathExtension_interface (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x)
    (z : unitInterval × (Fin (n + 1) → unitInterval))
    (hz : cubeRadius n z.2 = 1 - z.1.val / 2) :
    Γ (cubePrismRetract n z).2 = p (cubePrismRetract n z).1 := by
  rw [GenLoop.boundary Γ _ (cubePrismRetract_position_boundary n z hz.ge),
    cubePrismRetract_time_zero n z hz.le, p.source]

theorem continuous_cubePathExtension_joint (n : ℕ) :
    Continuous (fun z : (Path x y × GenLoop (Fin (n + 1)) X x) ×
      (unitInterval × (Fin (n + 1) → unitInterval)) =>
        cubePathExtension n z.1.1 z.1.2 z.2) := by
  apply Continuous.if
  · intro z hz
    have heq := frontier_le_subset_eq
      ((continuous_cubeRadius n).comp (continuous_snd.comp continuous_snd))
      (continuous_const.sub
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div_const 2)) hz
    exact cubePathExtension_interface n z.1.1 z.1.2 z.2 heq
  · exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_cubePrismRetract n).snd.comp continuous_snd))
  · exact (Path.continuous_uncurry_iff.mpr continuous_id).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_cubePrismRetract n).fst.comp continuous_snd))

theorem continuous_cubePathExtension (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) : Continuous (cubePathExtension n p Γ) := by
  exact (continuous_cubePathExtension_joint (X := X) (x := x) (y := y) n).comp
    (f := fun z => ((p, Γ), z)) (continuous_const.prodMk continuous_id)

theorem cubePathExtension_zero (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x)
    (v : Fin (n + 1) → unitInterval) : cubePathExtension n p Γ (0, v) = Γ v := by
  have hc : cubeRadius n v ≤ 1 - (0 : ℝ) / 2 := by
    simpa only [zero_div, sub_zero] using cubeRadius_le_one n v
  change (if cubeRadius n v ≤ 1 - (0 : ℝ) / 2 then Γ (cubePrismRetract n (0, v)).2
    else p (cubePrismRetract n (0, v)).1) = Γ v
  rw [ite_eq_left hc, cubePrismRetract_bottom]

theorem cubePathExtension_boundary (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) (t : unitInterval)
    (v : Fin (n + 1) → unitInterval) (hv : v ∈ Cube.boundary (Fin (n + 1))) :
    cubePathExtension n p Γ (t, v) = p t := by
  unfold cubePathExtension
  rw [cubePrismRetract_side n t v hv]
  split_ifs with h
  · have hrad := (cubeRadius_eq_one_iff n v).mpr hv
    have ht : t = 0 := Subtype.ext (show t.val = (0 : ℝ) by
      have ht0 := t.property.1
      change cubeRadius n v ≤ 1 - t.val / 2 at h
      rw [hrad] at h
      linarith)
    rw [ht, p.source, GenLoop.boundary Γ v hv]
  · rfl

def genLoopTransport (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x) :
    GenLoop (Fin (n + 1)) X y :=
  ⟨⟨fun v => cubePathExtension n p Γ (1, v),
    (continuous_cubePathExtension n p Γ).comp (continuous_const.prodMk continuous_id)⟩,
    fun v hv => (cubePathExtension_boundary n p Γ 1 v hv).trans p.target⟩

end DifferentialGeometry.Topology
