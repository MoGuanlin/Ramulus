module

public import DelaunayChains.MaximalChain.AxisIntervals
public import DelaunayChains.MaximalChain.CutInduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set
open scoped Real

variable {n k : ℕ} {p q : Fin (n + 2)} {v : Fin (n + 2) → Pt}

theorem stripLength_axis (hy : ∀ i, y (v i) = 0) (hx : Monotone fun i => x (v i))
    (hpq : p ≤ q) : stripLength p q v = x (v q) - x (v p) := by
  induction q using Fin.induction with
  | zero =>
    obtain rfl := hpq.antisymm (Fin.zero_le _)
    simp
  | succ i ih =>
    rcases hpq.eq_or_lt with rfl | hlt
    · simp
    have hi := Fin.le_castSucc_iff.mpr hlt
    have hd : dist (v i.castSucc) (v i.succ) = x (v i.succ) - x (v i.castSucc) := by
      apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr (hx i.castSucc_lt_succ.le))).mp
      rw [dist_sq_coordinates, hy, hy]
      ring
    rw [stripLength_split hi i.castSucc_lt_succ.le, ih hi, stripLength_one, hd]
    ring

theorem stripLength_contacts (C : DiskChain n) :
    stripLength 0 (Fin.last (n + 1)) C.contact = C.L := by
  rw [stripLength_axis C.axis C.contacts.monotone (Fin.zero_le _), C.start, C.finish, C.L_eq]

private theorem gate_mem_full (j : Fin n) : j.castSucc.succ ∈ Ioo 0 (Fin.last (n + 1)) :=
  ⟨Fin.succ_pos _, j.succ.castSucc_lt_last⟩

theorem stripLength_update_contact_le (C : DiskChain n) (j : Fin n) (z : Pt) :
    stripLength 0 (Fin.last (n + 1)) (Function.update C.contact j.castSucc.succ z) ≤
      C.L + 2 * dist z (C.contact j.castSucc.succ) := by
  have h := stripLength_update_sub (gate_mem_full j) C.contact z
  rw [stripLength_contacts, incidentLength, incidentLength] at h
  linarith only [h, dist_triangle (C.contact j.castSucc.castSucc) (C.contact j.castSucc.succ) z,
    dist_triangle z (C.contact j.castSucc.succ) (C.contact j.succ.succ),
    dist_comm z (C.contact j.castSucc.succ)]

private theorem R_pos_of_bddAbove (hk : 1 ≤ k) (hb : BddAbove (chainRatios k)) : 0 < R_n k := by
  refine lt_of_lt_of_le ?_ (R_mono le_rfl hk hb)
  rw [R_one]
  exact half_pos Real.pi_pos

private theorem P_le_gateDist_of_bddAbove (C : DiskChain n) (j : Fin n) (s : Side)
    (hb : BddAbove (chainRatios n)) : C.P ≤ R_n n * (C.L + 2 * gateDist C j s) := by
  have hz : C.pos (.gate j s) ∈ C.G j.castSucc.succ := by
    simpa only [tag_gate] using tag_mem_G C j.castSucc.succ s
  have hv := update_stripVisits (full_stripVisits upper upper C.contact_mem_G) (gate_mem_full j) hz
  have he := P_le_endpoint_of_bddAbove (j := j) (a := s) hv.1 (Function.update_self ..) hb
  exact he.trans (mul_le_mul_of_nonneg_left (stripLength_update_contact_le C j _)
    (R_pos_of_bddAbove ((Nat.zero_le _).trans_lt j.isLt) hb).le)

theorem chainRatios_bddAbove (k : ℕ) : BddAbove (chainRatios k) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rintro _ ⟨n, C, hn, rfl⟩
    omega
  | succ k ih =>
    refine ⟨max (π / 2) (2 * R_n k), ?_⟩
    rintro _ ⟨n, C, hn, rfl⟩
    apply (div_le_iff₀ C.L_pos).mpr
    by_cases hz : n = 0
    · subst n
      exact C.P_one_le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) C.L_pos.le)
    have hpos := Nat.pos_of_ne_zero hz
    have hnk := Nat.le_of_succ_le_succ hn
    have hb := ih.mono (chainRatios_mono hnk)
    let j : Fin n := ⟨0, hpos⟩
    obtain ⟨s, hs⟩ := exists_gateDist_le_half C j
    calc
      C.P ≤ R_n n * (C.L + 2 * gateDist C j s) := P_le_gateDist_of_bddAbove C j s hb
      _ ≤ R_n n * (2 * C.L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hs]) (R_pos_of_bddAbove hpos hb).le
      _ = 2 * R_n n * C.L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_max_of_le_right (mul_le_mul_of_nonneg_left (R_mono hpos hnk ih) zero_le_two))
        C.L_pos.le

theorem R_pos (hk : 1 ≤ k) : 0 < R_n k :=
  R_pos_of_bddAbove hk (chainRatios_bddAbove k)

theorem R_mono_of_one_le (hn : 1 ≤ n) (hnk : n ≤ k) : R_n n ≤ R_n k :=
  R_mono hn hnk (chainRatios_bddAbove k)

theorem P_le_R_mul_L (C : DiskChain n) (hk : n + 1 ≤ k) : C.P ≤ R_n k * C.L :=
  P_le_R_mul_L_of_bddAbove C hk (chainRatios_bddAbove k)

theorem stripEstimate (C : DiskChain n) (s t : Side) (hpq : p < q) :
    StripEstimate p q C s t :=
  stripEstimate_of_bddAbove C s t (chainRatios_bddAbove _) hpq le_rfl

theorem P_le_endpoint {C : DiskChain n} {j : Fin n} {s : Side} (hv : ∀ i, v i ∈ C.G i)
    (hcut : v j.castSucc.succ = C.pos (.gate j s)) :
    C.P ≤ R_n n * stripLength 0 (Fin.last (n + 1)) v :=
  P_le_endpoint_of_bddAbove hv hcut (chainRatios_bddAbove n)

theorem P_le_gateDist (C : DiskChain n) (j : Fin n) (s : Side) :
    C.P ≤ R_n n * (C.L + 2 * gateDist C j s) :=
  P_le_gateDist_of_bddAbove C j s (chainRatios_bddAbove n)

theorem gateDist_ge_of_gap {C : DiskChain n} {ε : ℝ} (hgap : (R_n n + ε) * C.L ≤ C.P)
    (j : Fin n) (s : Side) : ε / (2 * R_n n) * C.L ≤ gateDist C j s := by
  have hn : 1 ≤ n := (Nat.zero_le _).trans_lt j.isLt
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos zero_lt_two (R_pos hn))]
  linarith only [hgap, P_le_gateDist C j s]

theorem exists_incident_gate (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ∃ j : Fin n, i = j.castSucc ∨ i = j.succ := by
  cases i using Fin.cases with
  | zero => exact ⟨⟨0, hn⟩, Or.inl rfl⟩
  | succ j => exact ⟨j, Or.inr rfl⟩

variable {C : DiskChain n} {η : ℝ} (hη : 0 < η) (hd : ∀ j s, η * C.L ≤ gateDist C j s)
include hη hd

theorem gateDist_le_of_lower (j : Fin n) (s : Side) : gateDist C j s ≤ C.L / (4 * η) := by
  have h : gateDist C j s * (η * C.L) ≤ gateDist C j upper * gateDist C j lower := by
    cases s
    · exact mul_le_mul_of_nonneg_left (hd j lower) (gateDist_pos C j upper).le
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hd j upper) (gateDist_pos C j lower).le
  apply (le_div_iff₀ (mul_pos (by norm_num) hη)).mpr
  apply (mul_le_mul_iff_left₀ C.L_pos).mp
  linarith only [h.trans (gate_product_le C j)]

theorem gate_product_ge (j : Fin n) :
    (η * C.L) ^ 2 ≤ gateDist C j upper * gateDist C j lower := by
  rw [sq]
  exact mul_le_mul (hd j upper) (hd j lower) (mul_pos hη C.L_pos).le (gateDist_pos C j upper).le

theorem gateX_bounds_of_lower (j : Fin n) :
    x (C.pos .source) + η ^ 2 * C.L ≤ gateX C j ∧
    gateX C j ≤ x (C.pos .sink) - η ^ 2 * C.L := by
  have factor {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ C.L) (hp : (η * C.L) ^ 2 ≤ a * b) :
      η ^ 2 * C.L ≤ a := by
    apply (mul_le_mul_iff_left₀ C.L_pos).mp
    rw [mul_assoc, ← sq, ← mul_pow]
    exact hp.trans (mul_le_mul_of_nonneg_left hb ha)
  have hp := gate_product_ge hη hd j
  rw [gate_product C _ j (Or.inl rfl)] at hp
  obtain ⟨hl, hr⟩ := gateX_between C _ j (Or.inl rfl)
  have hw := axis_width_le C j.castSucc
  obtain ⟨ha, -, hb⟩ := axis_bounds C j.castSucc
  constructor
  · have h := factor (sub_nonneg.mpr hl.le) (by linarith only [hw, hl]) hp
    linarith only [ha, h]
  · rw [mul_comm (gateX C j - _)] at hp
    have h := factor (sub_nonneg.mpr hr.le) (by linarith only [hw, hr]) hp
    linarith only [hb, h]

theorem axis_width_ge_of_lower (hn : 1 ≤ n) (i : Fin (n + 1)) :
    2 * η * C.L ≤ rightX C i - leftX C i := by
  obtain ⟨j, hi⟩ := exists_incident_gate hn i
  have hp := (gate_product_ge hη hd j).trans (gate_product_le_width C i j hi)
  apply (sq_le_sq₀ (mul_pos (mul_pos zero_lt_two hη) C.L_pos).le
    (sub_nonneg.mpr (axis_bounds C i).2.1.le)).mp
  linarith only [hp]

end DelaunayChains.MaximalChain
