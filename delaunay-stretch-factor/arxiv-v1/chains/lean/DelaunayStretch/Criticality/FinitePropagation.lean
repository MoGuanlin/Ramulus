module

public import DelaunayStretch.Criticality.EndpointDetour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder
open scoped Topology

theorem Side.tendsto_height (s : Side) {ι : Type*} {l : Filter ι} {p : ι → Pt} {q : Pt}
    (hp : Tendsto p l (𝓝 q)) : Tendsto (fun k => s.height (p k)) l (𝓝 (s.height q)) := by
  have hy := (tendsto_pt_iff.mp hp).2
  cases s
  · exact hy
  · exact hy.neg

namespace DiskChain

variable {n : ℕ} {C : ℕ → DiskChain n} {A : AxialData n} {i : Fin (n + 1)}
  {r t : ℝ} {o q : Pt} {p : ℕ → Pt} {s : Side}

theorem tendsto_entrance_iff_exit_of_rail_zero
    (hr : Tendsto (fun k => (C k).rail i s) atTop (𝓝 0)) :
    Tendsto (fun k => (C k).pos (tag i.castSucc s)) atTop (𝓝 q) ↔
      Tendsto (fun k => (C k).pos (tag i.succ s)) atTop (𝓝 q) :=
  tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (C k).dist_le_weight (.rail i s)) hr)

namespace FiniteDiskLimit

variable (h : FiniteDiskLimit C A i r o)
include h

theorem dist_eq_radius (hp : Tendsto p atTop (𝓝 q))
    (hon : ∀ k, p k ∈ ((C k).disk i).circle) : dist q o = r :=
  tendsto_nhds_unique_of_forall (hp.dist h.tendsto_center) h.tendsto_radius fun k =>
    (((C k).disk i).mem_circle _).mp (hon k)

theorem dist_axis_eq_radius_iff (t : ℝ) :
    dist (!₂[t, 0] : Pt) o = r ↔ t = A.left i ∨ t = A.right i := by
  have he : dist (!₂[t, 0] : Pt) o ^ 2 - r ^ 2 = (t - A.left i) * (t - A.right i) := by
    rw [dist_sq_coordinates]
    change (t - x o) ^ 2 + (0 - y o) ^ 2 - r ^ 2 = _
    rw [h.centerX, AxialData.centerX, zero_sub, neg_sq, h.centerY_sq]
    ring
  rw [← sq_eq_sq₀ dist_nonneg h.radius_nonneg, ← sub_eq_zero, he, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

theorem axis_limit_cases (hp : Tendsto p atTop (𝓝 !₂[t, 0]))
    (hon : ∀ k, p k ∈ ((C k).disk i).circle) :
    t = A.left i ∨ t = A.right i :=
  (h.dist_axis_eq_radius_iff t).mp (h.dist_eq_radius hp hon)

theorem abs_y_center_lt_radius (hw : A.left i < A.right i) : |y o| < r := by
  rw [← abs_of_nonneg h.radius_nonneg, ← sq_lt_sq, h.centerY_sq]
  exact sub_lt_self _ (div_pos (sq_pos_of_pos (sub_pos.mpr hw)) (by norm_num))

theorem radius_pos (hw : A.left i < A.right i) : 0 < r :=
  (abs_nonneg _).trans_lt (h.abs_y_center_lt_radius hw)

def disk (hw : A.left i < A.right i) : Disk := ⟨o, r, h.radius_pos hw⟩

@[simp] theorem disk_center (hw : A.left i < A.right i) : (h.disk hw).center = o := rfl

@[simp] theorem disk_radius (hw : A.left i < A.right i) : (h.disk hw).radius = r := rfl

theorem tendsto_arcHalfAngle (hw : A.left i < A.right i) (s : Side) :
    Tendsto (fun k => ((C k).disk i).arcHalfAngle s) atTop (𝓝 ((h.disk hw).arcHalfAngle s)) :=
  ((s.tendsto_height h.tendsto_center).neg.div h.tendsto_radius (h.radius_pos hw).ne').arccos

theorem tendsto_arcPos (hw : A.left i < A.right i) (s : Side)
    (hp : Tendsto p atTop (𝓝 q)) (hon : q ∈ (h.disk hw).circle) (hs : 0 ≤ s.height q) :
    Tendsto (fun k => ((C k).disk i).arcPos s (p k)) atTop (𝓝 ((h.disk hw).arcPos s q)) := by
  have hc := Disk.continuousAt_arcPos (t₀ := (o, q))
    (O := fun z : Pt × Pt => { h.disk hw with center := z.1 }) (p := Prod.snd) s
    continuousAt_fst continuousAt_snd (h.abs_y_center_lt_radius hw) hon hs
  exact hc.tendsto.comp (h.tendsto_center.prodMk_nhds hp)

theorem tendsto_arcPos_right (hw : A.left i < A.right i) (s : Side)
    (hp : Tendsto p atTop (𝓝 !₂[A.right i, 0])) :
    Tendsto (fun k => ((C k).disk i).arcPos s (p k)) atTop (𝓝 ((h.disk hw).arcHalfAngle s)) := by
  have hon : (!₂[A.right i, 0] : Pt) ∈ (h.disk hw).circle :=
    ((h.disk hw).mem_circle _).mpr ((h.dist_axis_eq_radius_iff _).mpr (Or.inr rfl))
  have hx : x o < A.right i := by
    rw [h.centerX, AxialData.centerX]
    linarith only [hw]
  rw [← (h.disk hw).arcPos_right s hon rfl hx]
  exact h.tendsto_arcPos hw s hp hon ((s.height_eq_zero_iff _).mpr rfl).ge

theorem tendsto_arcPos_left (hw : A.left i < A.right i) (s : Side)
    (hp : Tendsto p atTop (𝓝 !₂[A.left i, 0])) :
    Tendsto (fun k => ((C k).disk i).arcPos s (p k)) atTop (𝓝 (-(h.disk hw).arcHalfAngle s)) := by
  have hon : (!₂[A.left i, 0] : Pt) ∈ (h.disk hw).circle :=
    ((h.disk hw).mem_circle _).mpr ((h.dist_axis_eq_radius_iff _).mpr (Or.inl rfl))
  have hx : A.left i < x o := by
    rw [h.centerX, AxialData.centerX]
    linarith only [hw]
  rw [← (h.disk hw).arcPos_left s hon rfl hx]
  exact h.tendsto_arcPos hw s hp hon ((s.height_eq_zero_iff _).mpr rfl).ge

theorem tendsto_rail_zero_of_entrance_right (hw : A.left i < A.right i)
    (hp : Tendsto (fun k => (C k).pos (tag i.castSucc s)) atTop (𝓝 !₂[A.right i, 0])) :
    Tendsto (fun k => (C k).rail i s) atTop (𝓝 0) := by
  have ha := h.tendsto_arcPos_right hw s hp
  have hb : Tendsto (fun k => ((C k).disk i).arcPos s ((C k).pos (tag i.succ s)))
      atTop (𝓝 ((h.disk hw).arcHalfAngle s)) :=
    ha.squeeze (h.tendsto_arcHalfAngle hw s) (fun k => (C k).ordered i s) fun k =>
      ((((C k).disk i).arcPos_mem_iff s ((C k).abs_y_center_lt_radius i)
        ((C k).exit_on i s)).mpr ((C k).tag_height_nonneg _ s)).2
  simpa only [rail, sub_self, mul_zero] using h.tendsto_radius.mul (hb.sub ha)

theorem tendsto_rail_zero_of_exit_left (hw : A.left i < A.right i)
    (hp : Tendsto (fun k => (C k).pos (tag i.succ s)) atTop (𝓝 !₂[A.left i, 0])) :
    Tendsto (fun k => (C k).rail i s) atTop (𝓝 0) := by
  have hb := h.tendsto_arcPos_left hw s hp
  have ha : Tendsto (fun k => ((C k).disk i).arcPos s ((C k).pos (tag i.castSucc s)))
      atTop (𝓝 (-(h.disk hw).arcHalfAngle s)) :=
    (h.tendsto_arcHalfAngle hw s).neg.squeeze hb (fun k =>
      ((((C k).disk i).arcPos_mem_iff s ((C k).abs_y_center_lt_radius i)
        ((C k).entrance_on i s)).mpr ((C k).tag_height_nonneg _ s)).1)
      (fun k => (C k).ordered i s)
  simpa only [rail, sub_self, mul_zero] using h.tendsto_radius.mul (hb.sub ha)

variable (hA : HasAxialLimit C A)
include hA

theorem propagate_right
    (hp : Tendsto (fun k => (C k).pos (tag i.castSucc s)) atTop (𝓝 !₂[t, 0]))
    (ht : A.contact i.succ < t) :
    t = A.right i ∧ A.left i < A.right i ∧ 0 < r ∧
      Tendsto (fun k => (C k).pos (tag i.succ s)) atTop (𝓝 !₂[t, 0]) := by
  obtain ⟨hl, hc, _⟩ := hA.contact_bounds i
  have hw := (hl.trans hc).trans_lt ht
  have he := (h.axis_limit_cases hp (fun k => (C k).entrance_on i s)).resolve_left hw.ne'
  subst t
  have hz := h.tendsto_rail_zero_of_entrance_right hw hp
  exact ⟨rfl, hw, h.radius_pos hw, (tendsto_entrance_iff_exit_of_rail_zero hz).mp hp⟩

theorem propagate_left
    (hp : Tendsto (fun k => (C k).pos (tag i.succ s)) atTop (𝓝 !₂[t, 0]))
    (ht : t < A.contact i.castSucc) :
    t = A.left i ∧ A.left i < A.right i ∧ 0 < r ∧
      Tendsto (fun k => (C k).pos (tag i.castSucc s)) atTop (𝓝 !₂[t, 0]) := by
  obtain ⟨_, hc, hr⟩ := hA.contact_bounds i
  have hw := ht.trans_le (hc.trans hr)
  have he := (h.axis_limit_cases hp (fun k => (C k).exit_on i s)).resolve_right hw.ne
  subst t
  have hz := h.tendsto_rail_zero_of_exit_left hw hp
  exact ⟨rfl, hw, h.radius_pos hw, (tendsto_entrance_iff_exit_of_rail_zero hz).mpr hp⟩

theorem propagate_right_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)))
    (ht : A.contact i.succ < t) :
    MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)) := by
  obtain ⟨φ, hφ, hp'⟩ := hp.tendsto_subseq
  obtain ⟨_, _, _, hq⟩ := (h.subseq hφ).propagate_right (hA.subseq hφ) hp' ht
  exact MapClusterPt.of_comp hφ.tendsto_atTop hq.mapClusterPt

theorem propagate_left_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)))
    (ht : t < A.contact i.castSucc) :
    MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)) := by
  obtain ⟨φ, hφ, hp'⟩ := hp.tendsto_subseq
  obtain ⟨_, _, _, hq⟩ := (h.subseq hφ).propagate_left (hA.subseq hφ) hp' ht
  exact MapClusterPt.of_comp hφ.tendsto_atTop hq.mapClusterPt

end FiniteDiskLimit
end DiskChain
end DelaunayStretch
