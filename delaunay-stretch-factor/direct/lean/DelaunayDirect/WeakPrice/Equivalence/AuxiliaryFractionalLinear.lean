module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryHinges
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Set Topology

namespace TwoPin

def denom (α β v z : ℂ) : ℂ := β - α + v * (z - α)

def move (α β v z : ℂ) : ℂ :=
  ((β - α) * z + β * v * (z - α)) / denom α β v z

variable {α β v z : ℂ}

@[simp] theorem denom_zero (α β z : ℂ) : denom α β 0 z = β - α := by
  simp [denom]

@[simp] theorem denom_left (α β v : ℂ) : denom α β v α = β - α := by
  simp [denom]

theorem denom_right (α β v : ℂ) : denom α β v β = (1 + v) * (β - α) := by
  rw [denom, add_mul, one_mul]

theorem move_zero (h : α ≠ β) (z : ℂ) : move α β 0 z = z := by
  rw [move, denom_zero, mul_zero, zero_mul, add_zero,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.symm)]

theorem move_sub (hz : denom α β v z ≠ 0) (c : ℂ) :
    move α β v z - c =
      ((β - α) * (z - c) + v * (β - c) * (z - α)) / denom α β v z := by
  rw [move, div_sub' hz]
  congr 1
  unfold denom
  ring

theorem move_sub_self (hz : denom α β v z ≠ 0) :
    move α β v z - z = v * (β - z) * (z - α) / denom α β v z := by
  rw [move_sub hz, sub_self, mul_zero, zero_add]

theorem move_sub_left (hz : denom α β v z ≠ 0) :
    move α β v z - α = (1 + v) * (β - α) * (z - α) / denom α β v z := by
  rw [move_sub hz, add_mul (1 : ℂ), one_mul, add_mul]

theorem move_sub_right (hz : denom α β v z ≠ 0) :
    move α β v z - β = (β - α) * (z - β) / denom α β v z := by
  rw [move_sub hz, sub_self, mul_zero, zero_mul, add_zero]

theorem move_eq_self_iff (hz : denom α β v z ≠ 0) :
    move α β v z = z ↔ v = 0 ∨ z = α ∨ z = β := by
  rw [← sub_eq_zero, move_sub_self hz, div_eq_zero_iff, or_iff_left hz,
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := β)]
  exact or_assoc.trans (or_congr_right or_comm)

theorem move_eq_self_iff_of_ne (hz : denom α β v z ≠ 0) (ha : z ≠ α) (hb : z ≠ β) :
    move α β v z = z ↔ v = 0 := by
  simp only [move_eq_self_iff hz, ha, hb, or_false]

theorem move_left (h : α ≠ β) (v : ℂ) : move α β v α = α :=
  (move_eq_self_iff (by simpa using sub_ne_zero.mpr h.symm)).mpr (.inr (.inl rfl))

theorem one_add_ne_zero (hv : v ≠ -1) : 1 + v ≠ 0 :=
  mt add_eq_zero_iff_neg_eq.mp hv.symm

theorem move_right (h : α ≠ β) (hv : v ≠ -1) : move α β v β = β := by
  have hd : denom α β v β ≠ 0 := by
    rw [denom_right]
    exact mul_ne_zero (one_add_ne_zero hv) (sub_ne_zero.mpr h.symm)
  exact (move_eq_self_iff hd).mpr (.inr (.inr rfl))

def invParam (v : ℂ) : ℂ := -v / (1 + v)

@[simp] theorem invParam_zero : invParam 0 = 0 := by simp [invParam]

theorem one_add_invParam (hv : v ≠ -1) : 1 + invParam v = (1 + v)⁻¹ := by
  have := one_add_ne_zero hv
  unfold invParam
  field_simp
  ring

theorem invParam_ne_neg_one (hv : v ≠ -1) : invParam v ≠ -1 := by
  rw [Ne, eq_neg_iff_add_eq_zero, add_comm, one_add_invParam hv]
  exact inv_ne_zero (one_add_ne_zero hv)

theorem invParam_invParam (hv : v ≠ -1) : invParam (invParam v) = v := by
  rw [invParam, one_add_invParam hv, div_inv_eq_mul, invParam, neg_div, neg_neg,
    div_mul_cancel₀ _ (one_add_ne_zero hv)]

theorem denom_invParam_move (hv : v ≠ -1) (hz : denom α β v z ≠ 0) :
    denom α β (invParam v) (move α β v z) = (β - α) ^ 2 / denom α β v z := by
  have := one_add_ne_zero hv
  rw [denom, move_sub_left hz, invParam]
  field_simp
  unfold denom
  ring

theorem denom_invParam_move_ne_zero (h : α ≠ β) (hv : v ≠ -1) (hz : denom α β v z ≠ 0) :
    denom α β (invParam v) (move α β v z) ≠ 0 := by
  rw [denom_invParam_move hv hz]
  exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h.symm)) hz

theorem move_invParam_move (h : α ≠ β) (hv : v ≠ -1) (hz : denom α β v z ≠ 0) :
    move α β (invParam v) (move α β v z) = z := by
  rw [← sub_left_inj (a := β), move_sub_right (denom_invParam_move_ne_zero h hv hz),
    move_sub_right hz, denom_invParam_move hv hz]
  have := sub_ne_zero.mpr h.symm
  field_simp

theorem invOn_move (h : α ≠ β) (hv : v ≠ -1) :
    InvOn (move α β (invParam v)) (move α β v)
      {z | denom α β v z ≠ 0} {z | denom α β (invParam v) z ≠ 0} := by
  refine ⟨fun _ hz => move_invParam_move h hv hz, fun z hz => ?_⟩
  simpa only [invParam_invParam hv] using move_invParam_move h (invParam_ne_neg_one hv) hz

theorem bijOn_move (h : α ≠ β) (hv : v ≠ -1) :
    BijOn (move α β v) {z | denom α β v z ≠ 0} {z | denom α β (invParam v) z ≠ 0} := by
  refine (invOn_move h hv).bijOn (fun _ hz => denom_invParam_move_ne_zero h hv hz) ?_
  intro z hz
  simpa only [mem_ofPred, invParam_invParam hv] using
    denom_invParam_move_ne_zero h (invParam_ne_neg_one hv) hz

theorem analyticAt_invParam (hv : v ≠ -1) : AnalyticAt ℂ invParam v := by
  unfold invParam
  fun_prop (disch := exact one_add_ne_zero hv)

theorem analyticAt_move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q : E → ℂ} {x : E} (hp : AnalyticAt ℂ p x) (hq : AnalyticAt ℂ q x)
    (hd : denom α β (p x) (q x) ≠ 0) :
    AnalyticAt ℂ (fun u => move α β (p u) (q u)) x := by
  unfold move denom
  fun_prop (disch := exact hd)

theorem analyticAt_move_zero (h : α ≠ β) (z : ℂ) :
    AnalyticAt ℂ (fun v => move α β v z) 0 :=
  analyticAt_move analyticAt_id analyticAt_const (by simpa using sub_ne_zero.mpr h.symm)

theorem tendsto_move (h : α ≠ β) (z : ℂ) :
    Tendsto (fun v => move α β v z) (𝓝 0) (𝓝 z) := by
  simpa only [move_zero h] using (analyticAt_move_zero h z).continuousAt.tendsto

variable {K : Set ℂ}

theorem eventually_denom_ne_zero (h : α ≠ β) (hK : IsCompact K) :
    ∀ᶠ v in 𝓝 (0 : ℂ), ∀ z ∈ K, denom α β v z ≠ 0 := by
  refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
  have hc : ContinuousAt (fun p : ℂ × ℂ => denom α β p.1 p.2) (0, z) := by
    unfold denom
    fun_prop
  exact hc.eventually_ne (by simpa using sub_ne_zero.mpr h.symm)

end TwoPin

namespace AuxiliaryCell

open TwoPin

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem eventually_twoPin {i j : C.Vertex} (hij : i ≠ j) :
    ∀ᶠ v in 𝓝 (0 : ℂ), v ≠ -1 ∧
      (∀ z ∈ Metric.sphere C.center C.radius, denom (C.vertex i) (C.vertex j) v z ≠ 0) ∧
      Function.Injective (move (C.vertex i) (C.vertex j) v ∘ C.vertex) := by
  have h := C.vertex_injective.ne hij
  filter_upwards [eventually_ne_nhds (by simp : (0 : ℂ) ≠ -1),
    eventually_denom_ne_zero h (isCompact_sphere C.center C.radius)] with v hv hd
  refine ⟨hv, hd, fun k l hkl => C.vertex_injective ((bijOn_move h hv).injOn ?_ ?_ hkl)⟩
  · exact hd _ (Metric.mem_sphere.mpr (C.dist_vertex_center k))
  · exact hd _ (Metric.mem_sphere.mpr (C.dist_vertex_center l))

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice
