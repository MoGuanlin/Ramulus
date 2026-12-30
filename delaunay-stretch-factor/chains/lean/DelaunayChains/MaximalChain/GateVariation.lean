module

public import DelaunayChains.MaximalChain.GateTriangle
public import DelaunayChains.MaximalChain.DiskLimits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side Set

variable {n : ℕ} (C : DiskChain n)

theorem gate_transversePair (j : Fin n) : TransversePair (C.disk j.castSucc) (C.disk j.succ) :=
  (isChord_of_incident C _ j (Or.inl rfl)).transversePair
    (isChord_of_incident C _ j (Or.inr rfl)) (C.centers j.castSucc_lt_succ)

theorem gatePoint_eq_pos (j : Fin n) (s : Side) :
    gatePoint (C.disk j.castSucc) (C.disk j.succ) s = C.pos (.gate j s) := by
  have he := (isChord_of_incident C _ j (Or.inl rfl)).gatePoint_eq
    (isChord_of_incident C _ j (Or.inr rfl)) (C.centers j.castSucc_lt_succ)
  cases s
  · exact he.1
  · exact he.2

variable {ι : Type*} {l : Filter ι}

structure TendstoDisk (D : ι → Disk) (l : Filter ι) (A : Disk) : Prop where
  center : Tendsto (fun t => (D t).center) l (𝓝 A.center)
  radius : Tendsto (fun t => (D t).radius) l (𝓝 A.radius)

theorem tendsto_quarterTurn {v : ι → Pt} {w : Pt} (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun t => quarterTurn (v t)) l (𝓝 (quarterTurn w)) :=
  tendsto_pt ((continuous_y.tendsto _).comp hv).neg ((continuous_x.tendsto _).comp hv)

namespace TendstoDisk

variable {D E : ι → Disk} {A B : Disk} (ha : TendstoDisk D l A) (hb : TendstoDisk E l B)
include ha

theorem eventually_axis_width (hw : |y A.center| < A.radius) :
    ∀ᶠ t in l, |y (D t).center| < (D t).radius :=
  ((continuous_abs.tendsto _).comp ((continuous_y.tendsto _).comp ha.center)).eventually_lt
    ha.radius hw

include hb

theorem eventually_transversePair (h : TransversePair A B) :
    ∀ᶠ t in l, TransversePair (D t) (E t) := by
  have hd := ha.center.dist hb.center
  have hr := (continuous_abs.tendsto _).comp (ha.radius.sub hb.radius)
  exact (hr.eventually_lt hd h.1).and (hd.eventually_lt (ha.radius.add hb.radius) h.2)

variable (hd : 0 < dist A.center B.center)
include hd

theorem tendsto_centerDir :
    Tendsto (fun t => centerDir (D t) (E t)) l (𝓝 (centerDir A B)) := by
  have hv := hb.center.sub ha.center
  rw [dist_eq_norm'] at hd
  exact (hv.norm.inv₀ hd.ne').smul hv

theorem tendsto_gateProjection :
    Tendsto (fun t => gateProjection (D t) (E t)) l (𝓝 (gateProjection A B)) := by
  have h := ha.center.dist hb.center
  exact (((h.pow 2).add (ha.radius.pow 2)).sub (hb.radius.pow 2)).div
    (h.const_mul 2) (mul_pos two_pos hd).ne'

theorem tendsto_gateMidpoint :
    Tendsto (fun t => gateMidpoint (D t) (E t)) l (𝓝 (gateMidpoint A B)) :=
  ha.center.add ((ha.tendsto_gateProjection hb hd).smul (ha.tendsto_centerDir hb hd))

theorem tendsto_gateHalfChord :
    Tendsto (fun t => gateHalfChord (D t) (E t)) l (𝓝 (gateHalfChord A B)) :=
  ((ha.radius.pow 2).sub ((ha.tendsto_gateProjection hb hd).pow 2)).sqrt

theorem tendsto_gatePoint (s : Side) :
    Tendsto (fun t => gatePoint (D t) (E t) s) l (𝓝 (gatePoint A B s)) := by
  have hm := ha.tendsto_gateMidpoint hb hd
  have hv := (ha.tendsto_gateHalfChord hb hd).smul (tendsto_quarterTurn (ha.tendsto_centerDir hb hd))
  cases s
  · exact hm.add hv
  · exact hm.sub hv

end TendstoDisk

structure HasLabeledGates (O : Fin (n + 1) → Disk) (p : Fin n → Side → Pt) : Prop where
  centers : StrictMono fun i => x (O i).center
  crossing : ∀ j, (O j.castSucc).circle ∩ (O j.succ).circle = {p j upper, p j lower}
  straddle : ∀ j, 0 < y (p j upper) ∧ y (p j lower) < 0

namespace HasLabeledGates

variable {O : Fin (n + 1) → Disk} {p : Fin n → Side → Pt} (h : HasLabeledGates O p)
include h

theorem gate_on (j : Fin n) (s : Side) :
    p j s ∈ (O j.castSucc).circle ∩ (O j.succ).circle := by
  rw [h.crossing]
  cases s <;> simp

theorem isChord (i : Fin (n + 1)) (j : Fin n) (hi : i = j.castSucc ∨ i = j.succ) :
    IsChord (O i) (p j upper) (p j lower) := by
  rcases hi with rfl | rfl
  · exact ⟨(h.gate_on j upper).1, (h.gate_on j lower).1, h.straddle j⟩
  · exact ⟨(h.gate_on j upper).2, (h.gate_on j lower).2, h.straddle j⟩

end HasLabeledGates

variable {C} {O : ι → Fin (n + 1) → Disk}
  (hO : ∀ i, TendstoDisk (fun t => O t i) l (C.disk i))
include hO

theorem tendsto_gatePoint_pos (j : Fin n) (s : Side) :
    Tendsto (fun t => gatePoint (O t j.castSucc) (O t j.succ) s) l (𝓝 (C.pos (.gate j s))) := by
  rw [← gatePoint_eq_pos C j s]
  exact (hO j.castSucc).tendsto_gatePoint (hO j.succ) (gate_transversePair C j).center_dist_pos s

theorem eventually_centers : ∀ᶠ t in l, StrictMono fun i => x (O t i).center := by
  simp only [Fin.strictMono_iff_lt_succ, eventually_all]
  intro j
  have h (i) := (continuous_x.tendsto _).comp (hO i).center
  exact (h j.castSucc).eventually_lt (h j.succ) (C.centers j.castSucc_lt_succ)

theorem eventually_disk_widths : ∀ᶠ t in l, ∀ i, |y (O t i).center| < (O t i).radius :=
  eventually_all.mpr fun i => (hO i).eventually_axis_width (axis_width C i)

theorem eventually_labeledGates :
    ∀ᶠ t in l, HasLabeledGates (O t) (fun j => gatePoint (O t j.castSucc) (O t j.succ)) := by
  have hc : ∀ᶠ t in l, ∀ j : Fin n, TransversePair (O t j.castSucc) (O t j.succ) :=
    eventually_all.mpr fun j =>
      (hO j.castSucc).eventually_transversePair (hO j.succ) (gate_transversePair C j)
  have hs : ∀ᶠ t in l, ∀ j : Fin n,
      0 < y (gatePoint (O t j.castSucc) (O t j.succ) upper) ∧
      y (gatePoint (O t j.castSucc) (O t j.succ) lower) < 0 := by
    refine eventually_all.mpr fun j => ?_
    have hy (s) := (continuous_y.tendsto _).comp (tendsto_gatePoint_pos hO j s)
    exact ((hy upper).eventually_const_lt (C.straddle j).1).and
      ((hy lower).eventually_lt_const (C.straddle j).2)
  filter_upwards [eventually_centers hO, hc, hs] with t ht hct hst
  exact ⟨ht, fun j => (hct j).crossing, hst⟩

theorem eventually_eq_gatePoint (j : Fin n) (s : Side) {p : ι → Pt}
    (hp : Tendsto p l (𝓝 (C.pos (.gate j s))))
    (hm : ∀ᶠ t in l, p t ∈ (O t j.castSucc).circle ∩ (O t j.succ).circle) :
    p =ᶠ[l] fun t => gatePoint (O t j.castSucc) (O t j.succ) s := by
  have hy := (continuous_y.tendsto _).comp hp
  have hs : ∀ᶠ t in l, 0 < s.height (p t) := by
    cases s
    · exact hy.eventually_const_lt (C.straddle j).1
    · exact hy.neg.eventually_const_lt (neg_pos.mpr (C.straddle j).2)
  filter_upwards [eventually_labeledGates hO, hm, hs] with t ht hmt hst
  rw [ht.crossing j, mem_insert_iff, mem_singleton_iff] at hmt
  cases s
  · exact hmt.resolve_right fun e => (ht.straddle j).2.not_gt (e ▸ hst)
  · exact hmt.resolve_left fun e => (ht.straddle j).1.not_gt (e ▸ neg_pos.mp hst)

theorem eventually_labeledGates_of_mem {p : ι → Fin n → Side → Pt}
    (hp : ∀ j s, Tendsto (fun t => p t j s) l (𝓝 (C.pos (.gate j s))))
    (hm : ∀ᶠ t in l, ∀ j s, p t j s ∈ (O t j.castSucc).circle ∩ (O t j.succ).circle) :
    ∀ᶠ t in l, HasLabeledGates (O t) (p t) := by
  have he : ∀ᶠ t in l, ∀ j s, p t j s = gatePoint (O t j.castSucc) (O t j.succ) s :=
    eventually_all.mpr fun j => eventually_all.mpr fun s =>
      eventually_eq_gatePoint hO j s (hp j s) (hm.mono fun _ ht => ht j s)
  filter_upwards [eventually_labeledGates hO, he] with t ht het
  rwa [show p t = fun j => gatePoint (O t j.castSucc) (O t j.succ) from
    funext fun j => funext (het j)]

end DelaunayChains.MaximalChain
