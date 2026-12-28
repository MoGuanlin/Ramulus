module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryImageOrder
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Metric Set Topology TerminalRefinement

namespace TwoPin

def multiplier (α β A B : ℂ) : ℂ := (B - A) / (β - α)

def similarity (α β A B : ℂ) : ℂ →ᵃ[ℂ] ℂ :=
  AffineMap.const ℂ ℂ A + multiplier α β A B • (AffineMap.id ℂ ℂ - AffineMap.const ℂ ℂ α)

variable {α β A B : ℂ}

theorem similarity_apply (α β A B z : ℂ) :
    similarity α β A B z = A + (B - A) / (β - α) * (z - α) := rfl

theorem multiplier_ne_zero (h : α ≠ β) (h' : A ≠ B) : multiplier α β A B ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h'.symm) (sub_ne_zero.mpr h.symm)

@[simp] theorem similarity_left (α β A B : ℂ) : similarity α β A B α = A := by
  rw [similarity_apply, sub_self, mul_zero, add_zero]

theorem similarity_right (h : α ≠ β) (A B : ℂ) : similarity α β A B β = B := by
  rw [similarity_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm), add_sub_cancel]

theorem similarity_unique (h : α ≠ β) {f : ℂ →ᵃ[ℂ] ℂ} (ha : f α = A) (hb : f β = B) :
    f = similarity α β A B := by
  apply AffineMap.ext
  intro z
  have hz : AffineMap.lineMap α β ((z - α) / (β - α)) = z := by
    rw [AffineMap.lineMap_apply_ring', div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm),
      sub_add_cancel]
  rw [← hz, AffineMap.apply_lineMap, AffineMap.apply_lineMap, ha, hb,
    similarity_left, similarity_right h]

theorem similarity_self (h : α ≠ β) : similarity α β α β = AffineMap.id ℂ ℂ :=
  (similarity_unique h (f := AffineMap.id ℂ ℂ) rfl rfl).symm

theorem similarity_sub (α β A B z w : ℂ) :
    similarity α β A B z - similarity α β A B w = multiplier α β A B * (z - w) := by
  rw [similarity_apply, similarity_apply, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right]
  rfl

variable {n : ℕ} {θ : Fin (n + 1) → ℝ}

def rotatedLifts (m : ℂ) (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  m.arg + θ k

theorem similarity_circleMap (α β A B c : ℂ) (ρ t : ℝ) :
    similarity α β A B (circleMap c ρ t) =
      circleMap (similarity α β A B c) (‖multiplier α β A B‖ * ρ)
        ((multiplier α β A B).arg + t) := by
  rw [← sub_left_inj (a := similarity α β A B c), similarity_sub, circleMap_sub_center,
    circleMap_sub_center, ← circleMap_zero_mul, circleMap_zero_norm_arg]

theorem ordered_rotatedLifts (m : ℂ) (hθ : Ordered θ) : Ordered (rotatedLifts m θ) := by
  refine ⟨fun _ _ hij => add_lt_add_right (hθ.1 hij) _, ?_⟩
  rw [rotatedLifts, rotatedLifts, add_assoc]
  exact add_lt_add_right hθ.2 _

def variation (α β A B v z : ℂ) : ℂ := similarity α β A B (move α β v z)

theorem variation_left (h : α ≠ β) (A B v : ℂ) : variation α β A B v α = A := by
  rw [variation, move_left h, similarity_left]

theorem variation_right (h : α ≠ β) {v : ℂ} (hv : v ≠ -1) (A B : ℂ) :
    variation α β A B v β = B := by
  rw [variation, move_right h hv, similarity_right h]

theorem variation_self (h : α ≠ β) (v z : ℂ) : variation α β α β v z = move α β v z := by
  rw [variation, similarity_self h, AffineMap.id_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {f g p q : E → ℂ}

theorem analyticAt_similarity (α β : ℂ) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hq : AnalyticAt ℂ q x) :
    AnalyticAt ℂ (fun u => similarity α β (f u) (g u) (q u)) x := by
  simp only [similarity_apply]
  fun_prop

theorem analyticAt_variation (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hp : AnalyticAt ℂ p x) (hq : AnalyticAt ℂ q x) (hd : denom α β (p x) (q x) ≠ 0) :
    AnalyticAt ℂ (fun u => variation α β (f u) (g u) (p u) (q u)) x :=
  analyticAt_similarity α β hf hg (analyticAt_move hp hq hd)

variable {ι : Type*} {l : Filter ι} {a b z : ι → ℂ}

theorem tendsto_multiplier (h : α ≠ β) (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β)) :
    Tendsto (fun u => multiplier α β (a u) (b u)) l (𝓝 1) := by
  simpa only [multiplier, div_self (sub_ne_zero.mpr h.symm)] using (hb.sub ha).div_const (β - α)

theorem tendsto_rotatedLifts {m : ι → ℂ} {t : ι → Fin (n + 1) → ℝ}
    (hm : Tendsto m l (𝓝 1)) (ht : Tendsto t l (𝓝 θ)) :
    Tendsto (fun u => rotatedLifts (m u) (t u)) l (𝓝 θ) := by
  have hs := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hm
  refine tendsto_pi_nhds.mpr fun k => ?_
  simpa only [rotatedLifts, Function.comp_apply, Complex.arg_one, zero_add] using
    hs.add (ht.apply_nhds k)

end TwoPin

namespace AuxiliaryCell

open TwoPin EuclideanGeometry

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def variationVertex (i j : C.Vertex) (A B v : ℂ) : C.Vertex → ℂ :=
  variation (C.vertex i) (C.vertex j) A B v ∘ C.vertex

def variationCenter (i j : C.Vertex) (A B v : ℂ) : ℂ :=
  similarity (C.vertex i) (C.vertex j) A B
    (imageCenter (C.vertex i) (C.vertex j) C.center v)

def variationRadius (i j : C.Vertex) (A B v : ℂ) : ℝ :=
  ‖multiplier (C.vertex i) (C.vertex j) A B‖ * imageRadius (C.vertex i) (C.vertex j) C.center v

def variationAngles (i j : C.Vertex) (A B v : ℂ) : C.Vertex → ℝ :=
  rotatedLifts (multiplier (C.vertex i) (C.vertex j) A B) (C.imageAngles i j v)

variable {i j : C.Vertex} (hij : i ≠ j)
include hij

theorem variationVertex_pins (A B : ℂ) {v : ℂ} (hv : v ≠ -1) :
    C.variationVertex i j A B v i = A ∧ C.variationVertex i j A B v j = B :=
  ⟨variation_left (C.vertex_injective.ne hij) A B v,
    variation_right (C.vertex_injective.ne hij) hv A B⟩

theorem variationVertex_self (v : ℂ) :
    C.variationVertex i j (C.vertex i) (C.vertex j) v = C.imageVertex i j v :=
  funext fun k => variation_self (C.vertex_injective.ne hij) v (C.vertex k)

theorem analyticAt_variationVertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B v : E → ℂ} {x : E} (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x)
    (hv : AnalyticAt ℂ v x) (h0 : v x = 0) (k : C.Vertex) :
    AnalyticAt ℂ (fun u => C.variationVertex i j (A u) (B u) (v u) k) x := by
  have hd : denom (C.vertex i) (C.vertex j) (v x) (C.vertex k) ≠ 0 := by
    rw [h0, denom_zero]
    exact sub_ne_zero.mpr (C.vertex_injective.ne hij.symm)
  exact analyticAt_variation hA hB hv analyticAt_const hd

theorem eventually_variationOrder :
    ∀ᶠ v in 𝓝 (0 : ℂ), ∀ A B : ℂ, A ≠ B →
      0 < C.variationRadius i j A B v ∧ Ordered (C.variationAngles i j A B v) ∧
        ∀ k, circleMap (C.variationCenter i j A B v) (C.variationRadius i j A B v)
          (C.variationAngles i j A B v k) = C.variationVertex i j A B v k := by
  filter_upwards [C.eventually_imageOrder hij] with v hv A B hAB
  obtain ⟨hr, ho, hp⟩ := hv
  refine ⟨mul_pos (norm_pos_iff.mpr (multiplier_ne_zero (C.vertex_injective.ne hij) hAB)) hr,
    ordered_rotatedLifts _ ho, fun k => ?_⟩
  rw [variationCenter, variationRadius, variationAngles, rotatedLifts,
    ← similarity_circleMap, hp]
  rfl

variable {ι : Type*} {l : Filter ι} {A B v : ι → ℂ}
  (hA : Tendsto A l (𝓝 (C.vertex i))) (hB : Tendsto B l (𝓝 (C.vertex j)))
  (hv : Tendsto v l (𝓝 0))
include hA hB hv

theorem tendsto_variationAngles :
    Tendsto (fun u => C.variationAngles i j (A u) (B u) (v u)) l (𝓝 C.θ) :=
  tendsto_rotatedLifts (tendsto_multiplier (C.vertex_injective.ne hij) hA hB)
    ((C.tendsto_imageAngles hij).comp hv)

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice
