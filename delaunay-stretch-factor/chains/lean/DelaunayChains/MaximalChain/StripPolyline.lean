module

public import DelaunayChains.MaximalChain.StripWalk
import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set

variable {n : ℕ} (p q : Fin (n + 2))

def stripDisks : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => p ≤ i.castSucc ∧ i.succ ≤ q

@[simp] theorem mem_stripDisks (i : Fin (n + 1)) :
    i ∈ stripDisks p q ↔ p ≤ i.castSucc ∧ i.succ ≤ q := by
  simp [stripDisks]

def stripLength (v : Fin (n + 2) → Pt) : ℝ :=
  ∑ i ∈ stripDisks p q, dist (v i.castSucc) (v i.succ)

theorem continuous_stripLength : Continuous (stripLength p q) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i.castSucc).dist (continuous_apply i.succ)

theorem stripLength_nonneg (v : Fin (n + 2) → Pt) : 0 ≤ stripLength p q v :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

theorem stripLength_congr {v w : Fin (n + 2) → Pt} (h : EqOn v w (Icc p q)) :
    stripLength p q v = stripLength p q w := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl, hr⟩ := (mem_stripDisks p q i).mp hi
  rw [h (show i.castSucc ∈ Icc p q from ⟨hl, i.castSucc_lt_succ.le.trans hr⟩),
    h (show i.succ ∈ Icc p q from ⟨hl.trans i.castSucc_lt_succ.le, hr⟩)]

theorem stripLength_one (i : Fin (n + 1)) (v : Fin (n + 2) → Pt) :
    stripLength i.castSucc i.succ v = dist (v i.castSucc) (v i.succ) := by
  have h : stripDisks i.castSucc i.succ = {i} := by
    ext j
    rw [mem_stripDisks, Finset.mem_singleton, Fin.castSucc_le_castSucc_iff,
      Fin.succ_le_succ_iff, and_comm, le_antisymm_iff]
  rw [stripLength, h, Finset.sum_singleton]

variable {p q} {j : Fin (n + 2)}

theorem stripLength_split (hpj : p ≤ j) (hjq : j ≤ q) (v : Fin (n + 2) → Pt) :
    stripLength p q v = stripLength p j v + stripLength j q v := by
  have hu : stripDisks p q = stripDisks p j ∪ stripDisks j q := by
    ext i
    simp only [Finset.mem_union, mem_stripDisks]
    constructor
    · rintro ⟨hl, hr⟩
      exact (j.succ_le_or_le_castSucc i).imp (fun h => ⟨hl, h⟩) (fun h => ⟨h, hr⟩)
    · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
      · exact ⟨hl, hr.trans hjq⟩
      · exact ⟨hpj.trans hl, hr⟩
  have hd : Disjoint (stripDisks p j) (stripDisks j q) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    exact i.castSucc_lt_succ.not_ge
      (((mem_stripDisks p j i).mp hi).2.trans ((mem_stripDisks j q i).mp hi').1)
  rw [stripLength, hu, Finset.sum_union hd]
  rfl

variable (p q) (C : DiskChain n) (s t : Side)

def stripVisits : Set (Fin (n + 2) → Pt) :=
  {v | (∀ i, v i ∈ C.G i) ∧ v p = C.pos (tag p s) ∧ v q = C.pos (tag q t)}

theorem tag_mem_G (k : Fin (n + 2)) (r : Side) : C.pos (tag k r) ∈ C.G k := by
  cases r
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

theorem extend_stripVisits (hpq : p < q) (v : Fin (n + 2) → Pt)
    (hv : ∀ i ∈ Ioo p q, v i ∈ C.G i) :
    ∃ w ∈ stripVisits p q C s t, EqOn w v (Ioo p q) := by
  let w := fun i => if i ∈ Ioo p q then v i else if i = p then C.pos (tag p s)
    else if i = q then C.pos (tag q t) else C.contact i
  refine ⟨w, ⟨fun i => ?_, by simp [w], by simp [w, hpq.ne']⟩, ?_⟩
  · dsimp only [w]
    split
    · exact hv i ‹_›
    split
    · subst i
      exact tag_mem_G C p s
    split
    · subst i
      exact tag_mem_G C q t
    exact C.contact_mem_G i
  · intro i hi
    exact ite_eq_left hi

theorem isCompact_stripVisits : IsCompact (stripVisits p q C s t) := by
  have hc : IsCompact {v : Fin (n + 2) → Pt | ∀ i, v i ∈ C.G i} := by
    apply isCompact_pi_infinite
    intro i
    rw [DiskChain.G, ← convexHull_pair]
    exact ((finite_singleton _).insert _).isCompact_convexHull ℝ
  exact hc.inter_right ((isClosed_eq (continuous_apply p) continuous_const).inter
    (isClosed_eq (continuous_apply q) continuous_const))

def stripMin : ℝ := sInf (stripLength p q '' stripVisits p q C s t)

theorem stripMin_isLeast (hpq : p < q) :
    IsLeast (stripLength p q '' stripVisits p q C s t) (stripMin p q C s t) := by
  obtain ⟨w, hw, _⟩ := extend_stripVisits p q C s t hpq C.contact fun i _ => C.contact_mem_G i
  obtain ⟨v, hv, hmin⟩ := (isCompact_stripVisits p q C s t).exists_isMinOn
    ⟨w, hw⟩ (continuous_stripLength p q).continuousOn
  have h : IsLeast (stripLength p q '' stripVisits p q C s t) (stripLength p q v) := by
    refine ⟨mem_image_of_mem _ hv, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact isMinOn_iff.mp hmin u hu
  rw [stripMin, h.csInf_eq]
  exact h

theorem exists_stripMin (hpq : p < q) :
    ∃ v ∈ stripVisits p q C s t, stripLength p q v = stripMin p q C s t :=
  (stripMin_isLeast p q C s t hpq).1

theorem stripMin_nonneg (hpq : p < q) : 0 ≤ stripMin p q C s t := by
  obtain ⟨v, _, hv⟩ := exists_stripMin p q C s t hpq
  exact (stripLength_nonneg p q v).trans_eq hv

theorem stripMin_one (i : Fin (n + 1)) :
    stripMin i.castSucc i.succ C s t = dist (C.pos (tag i.castSucc s)) (C.pos (tag i.succ t)) := by
  obtain ⟨v, hv, he⟩ := exists_stripMin _ _ C s t i.castSucc_lt_succ
  rw [← he, stripLength_one, hv.2.1, hv.2.2]

def StripEstimate : Prop :=
  stripDist p q C s t ≤ R_n (q.val - p.val) * stripMin p q C s t

theorem stripEstimate_one (i : Fin (n + 1)) : StripEstimate i.castSucc i.succ C s t := by
  rw [StripEstimate, stripMin_one, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel_left]
  exact cutEstimate_one C i s t

variable {p q C s t} {r : Side} {v : Fin (n + 2) → Pt}

theorem stripMin_le (hpq : p < q) (hv : v ∈ stripVisits p q C s t) :
    stripMin p q C s t ≤ stripLength p q v :=
  (stripMin_isLeast p q C s t hpq).2 (mem_image_of_mem _ hv)

theorem stripMin_add_le (hpj : p < j) (hjq : j < q)
    (hv : v ∈ stripVisits p q C s t) (hcut : v j = C.pos (tag j r)) :
    stripMin p j C s r + stripMin j q C r t ≤ stripLength p q v := by
  have hl : v ∈ stripVisits p j C s r := ⟨hv.1, hv.2.1, hcut⟩
  have hr : v ∈ stripVisits j q C r t := ⟨hv.1, hcut, hv.2.2⟩
  rw [stripLength_split hpj.le hjq.le]
  exact add_le_add (stripMin_le hpj hl) (stripMin_le hjq hr)

theorem chainRatios_mono : Monotone chainRatios := by
  rintro a b hab _ ⟨m, A, hm, he⟩
  exact ⟨m, A, hm.trans hab, he⟩

theorem R_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : BddAbove (chainRatios b)) :
    R_n a ≤ R_n b := by
  apply csSup_le_csSup hb _ (chainRatios_mono hab)
  exact ⟨_, 0, DiskChain.unitDiameter, ha, rfl⟩

theorem StripEstimate.le_of_cap {k : ℕ} (h : StripEstimate p q C s t)
    (hpq : p < q) (hk : q.val - p.val ≤ k) (hb : BddAbove (chainRatios k)) :
    stripDist p q C s t ≤ R_n k * stripMin p q C s t :=
  le_trans h (mul_le_mul_of_nonneg_right (R_mono (by omega) hk hb)
    (stripMin_nonneg _ _ _ _ _ hpq))

theorem stripDist_le_endpoint (hpj : p < j) (hjq : j < q)
    (hv : v ∈ stripVisits p q C s t) (hcut : v j = C.pos (tag j r))
    (hl : StripEstimate p j C s r) (hr : StripEstimate j q C r t)
    (hb : BddAbove (chainRatios (q.val - p.val - 1))) :
    stripDist p q C s t ≤ R_n (q.val - p.val - 1) * stripLength p q v := by
  have hk : 0 ≤ R_n (q.val - p.val - 1) := by
    refine le_trans ?_ (R_mono (a := 1) le_rfl (by omega) hb)
    rw [R_one]
    exact div_nonneg Real.pi_pos.le zero_le_two
  refine (stripDist_triangle C s r t hpj.le hjq.le).trans ?_
  refine (add_le_add (hl.le_of_cap hpj (by omega) hb) (hr.le_of_cap hjq (by omega) hb)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (stripMin_add_le hpj hjq hv hcut) hk

theorem StripEstimate.of_endpoint (hpj : p < j) (hjq : j < q)
    (hv : v ∈ stripVisits p q C s t) (hmin : stripLength p q v = stripMin p q C s t)
    (hcut : v j = C.pos (tag j r)) (hl : StripEstimate p j C s r)
    (hr : StripEstimate j q C r t) (hb : BddAbove (chainRatios (q.val - p.val))) :
    StripEstimate p q C s t := by
  have hle := Nat.sub_le (q.val - p.val) 1
  have h := stripDist_le_endpoint hpj hjq hv hcut hl hr (hb.mono (chainRatios_mono hle))
  rw [hmin] at h
  exact h.trans (mul_le_mul_of_nonneg_right (R_mono (by omega) hle hb)
    (stripMin_nonneg _ _ _ _ _ (hpj.trans hjq)))

end DelaunayChains.MaximalChain
