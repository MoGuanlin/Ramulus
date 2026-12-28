module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryImageCircle
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Order.Circular.ZMod
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Fin.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Filter Set Topology

namespace TerminalRefinement

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ}
  {ι : Type*} {l : Filter ι} {f : ι → Fin (n + 1) → ℝ}

theorem Ordered.eventually_of_tendsto (hθ : Ordered θ) (hf : Tendsto f l (𝓝 θ)) :
    ∀ᶠ u in l, Ordered (f u) := by
  have hs : ∀ᶠ u in l, ∀ i : Fin n, f u i.castSucc < f u i.succ :=
    eventually_all.mpr fun i => (hf.apply_nhds i.castSucc).eventually_lt
      (hf.apply_nhds i.succ) (hθ.1 i.castSucc_lt_succ)
  filter_upwards [hs, (hf.apply_nhds (Fin.last n)).eventually_lt
    ((hf.apply_nhds 0).add tendsto_const_nhds) hθ.2] with u hu hlast
  exact ⟨Fin.strictMono_iff_lt_succ.mpr hu, hlast⟩

theorem tendsto_gap (hf : Tendsto f l (𝓝 θ)) :
    Tendsto (fun u => gap (f u)) l (𝓝 (gap θ)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  unfold gap
  by_cases hi : i = Fin.last n
  · simp only [ite_eq_left hi]
    exact ((hf.apply_nhds 0).add tendsto_const_nhds).sub (hf.apply_nhds i)
  · simp only [ite_eq_right hi]
    exact (hf.apply_nhds (i + 1)).sub (hf.apply_nhds i)

theorem tendsto_oppositeAngle (hf : Tendsto f l (𝓝 θ)) :
    Tendsto (fun u => oppositeAngle (f u)) l (𝓝 (oppositeAngle θ)) :=
  tendsto_pi_nhds.mpr fun i => ((tendsto_gap hf).apply_nhds i).div_const 2

end TerminalRefinement

namespace SaturatedPrice.AuxiliaryCell

open TerminalRefinement TwoPin EuclideanGeometry

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def liftAngles (c : ℂ) (p : C.Vertex → ℂ) (k : C.Vertex) : ℝ :=
  C.θ k + ((p k - c) / (C.vertex k - C.center)).arg

theorem radiusVector_ne_zero (k : C.Vertex) : C.vertex k - C.center ≠ 0 :=
  sub_ne_zero.mpr (circleMap_ne_center C.radius_pos.ne')

theorem circleMap_liftAngles {c : ℂ} {ρ : ℝ} {p : C.Vertex → ℂ} (k : C.Vertex)
    (hd : dist (p k) c = ρ) : circleMap c ρ (C.liftAngles c p k) = p k := by
  let q := (p k - c) / (C.vertex k - C.center)
  have hn : ‖q‖ = ρ / C.radius := by
    dsimp only [q]
    rw [norm_div, ← dist_eq_norm, hd, ← dist_eq_norm, C.dist_vertex_center]
  rw [← sub_left_inj (a := c), circleMap_sub_center]
  calc
    _ = circleMap 0 C.radius (C.θ k) * circleMap 0 ‖q‖ q.arg := by
      rw [circleMap_zero_mul, hn, mul_div_cancel₀ _ C.radius_pos.ne']
      rfl
    _ = p k - c := by
      rw [circleMap_zero_norm_arg, ← circleMap_sub_center C.center]
      exact mul_div_cancel₀ _ (C.radiusVector_ne_zero k)

theorem tendsto_liftAngles {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → C.Vertex → ℂ}
    (hc : Tendsto c l (𝓝 C.center)) (hp : Tendsto p l (𝓝 C.vertex)) :
    Tendsto (fun u => C.liftAngles (c u) (p u)) l (𝓝 C.θ) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  have hq := ((hp.apply_nhds k).sub hc).div_const (C.vertex k - C.center)
  rw [div_self (C.radiusVector_ne_zero k)] at hq
  have ha := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hq
  simpa only [liftAngles, Function.comp_apply, Complex.arg_one, add_zero] using
    (tendsto_const_nhds (x := C.θ k)).add ha

def imageVertex (i j : C.Vertex) (v : ℂ) : C.Vertex → ℂ :=
  move (C.vertex i) (C.vertex j) v ∘ C.vertex

def imageAngles (i j : C.Vertex) (v : ℂ) : C.Vertex → ℝ :=
  C.liftAngles (imageCenter (C.vertex i) (C.vertex j) C.center v) (C.imageVertex i j v)

variable {i j : C.Vertex} (hij : i ≠ j)
include hij

theorem imageVertex_zero : C.imageVertex i j 0 = C.vertex :=
  funext fun k => move_zero (C.vertex_injective.ne hij) (C.vertex k)

theorem tendsto_imageVertex : Tendsto (C.imageVertex i j) (𝓝 0) (𝓝 C.vertex) :=
  tendsto_pi_nhds.mpr fun k => tendsto_move (C.vertex_injective.ne hij) (C.vertex k)

theorem tendsto_imageAngles : Tendsto (C.imageAngles i j) (𝓝 0) (𝓝 C.θ) :=
  C.tendsto_liftAngles (tendsto_imageCenter (C.vertex_injective.ne hij) C.center)
    (C.tendsto_imageVertex hij)

theorem eventually_imageOrder :
    ∀ᶠ v in 𝓝 (0 : ℂ),
      let c := imageCenter (C.vertex i) (C.vertex j) C.center v
      let ρ := imageRadius (C.vertex i) (C.vertex j) C.center v
      0 < ρ ∧ Ordered (C.imageAngles i j v) ∧
        ∀ k, circleMap c ρ (C.imageAngles i j v k) = C.imageVertex i j v k := by
  filter_upwards [C.eventually_imageCircle hij,
    C.ordered.eventually_of_tendsto (C.tendsto_imageAngles hij)] with v hc ho
  exact ⟨hc.1, ho, fun k => C.circleMap_liftAngles k (hc.2.2 k)⟩

end SaturatedPrice.AuxiliaryCell

end DelaunayDirect
