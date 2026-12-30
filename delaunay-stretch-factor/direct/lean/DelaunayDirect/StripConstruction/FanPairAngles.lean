module

public import DelaunayDirect.StripConstruction.BalancedFanAndPair
public import DelaunayDirect.StripConstruction.SwitchRun

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real
open scoped EuclideanGeometry RealInnerProductSpace

theorem reverse_ray {A B : Pt} {D α : ℝ} (h : A - B = ray D α) :
    B - A = ray D (α - π) := by
  rw [← neg_sub A, h]
  ext i
  fin_cases i <;> simp [ray, cos_sub_pi, sin_sub_pi]

private theorem face_angles_of_rays {A B C : Pt} {D E F α β γ : ℝ}
    (hab : A - B = ray D α) (hcb : C - B = ray E β) (hca : C - A = ray F γ)
    (hD : 0 < D) (hE : 0 < E) (hF : 0 < F)
    (hγβ : γ ≤ β) (hβα : β ≤ α) (hαγ : α - γ ≤ π) :
    ∠ C A B = π - (α - γ) ∧ ∠ C B A = α - β ∧ ∠ B C A = β - γ := by
  refine ⟨?_, ?_, ?_⟩
  · change InnerProductGeometry.angle (C - A) (B - A) = _
    rw [← neg_sub A B, InnerProductGeometry.angle_neg_right, hca, hab,
      angle_ray hF hD ⟨sub_nonneg.mpr (hγβ.trans hβα), hαγ⟩]
  · change InnerProductGeometry.angle (C - B) (A - B) = _
    rw [hcb, hab, angle_ray hE hD ⟨sub_nonneg.mpr hβα, (sub_le_sub_left hγβ α).trans hαγ⟩]
  · change InnerProductGeometry.angle (B - C) (A - C) = _
    rw [← neg_sub C B, ← neg_sub C A, InnerProductGeometry.angle_neg_neg,
      InnerProductGeometry.angle_comm, hca, hcb,
      angle_ray hF hE ⟨sub_nonneg.mpr hγβ, (sub_le_sub_right hβα γ).trans hαγ⟩]

theorem PositiveFace.cycle {A B C : Pt} (h : PositiveFace A B C) :
    PositiveFace C A B := by
  rw [PositiveFace] at h ⊢
  convert h using 1
  simp only [det, x, y, PiLp.sub_apply]
  ring

theorem conjPt_conjPt (p : Pt) : conjPt (conjPt p) = p := by
  ext i
  fin_cases i <;> simp [conjPt, x, y]

theorem conjPt_angle (A B C : Pt) :
    ∠ (conjPt A) (conjPt B) (conjPt C) = ∠ A B C := by
  have hi : ⟪conjPt A - conjPt B, conjPt C - conjPt B⟫ = ⟪A - B, C - B⟫ := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, conjPt, x, y]
    ring
  change InnerProductGeometry.angle (conjPt A - conjPt B) (conjPt C - conjPt B) =
    InnerProductGeometry.angle (A - B) (C - B)
  simp only [InnerProductGeometry.angle, hi, ← dist_eq_norm, conjPt_dist]

def reflectPt (p : Pt) : Pt := -conjPt p

theorem reflectPt_angle (A B C : Pt) :
    ∠ (reflectPt A) (reflectPt B) (reflectPt C) = ∠ A B C := by
  rw [reflectPt, reflectPt, reflectPt, EuclideanGeometry.angle_neg, conjPt_angle]

theorem PositiveFace.conj_reverse {A B C : Pt} (h : PositiveFace A B C) :
    PositiveFace (conjPt C) (conjPt B) (conjPt A) := by
  rw [PositiveFace] at h ⊢
  convert h using 1
  simp [det, conjPt, x, y]
  ring

theorem PositiveFace.reflect_reverse {A B C : Pt} (h : PositiveFace A B C) :
    PositiveFace (reflectPt C) (reflectPt B) (reflectPt A) := by
  rw [PositiveFace] at h ⊢
  convert h using 1
  simp [det, reflectPt, conjPt, x, y]
  ring

namespace Fan

variable {n : ℕ} (F : Fan n)

theorem face_angles {j : ℕ} (hj : j + 1 ≤ n) :
    ∠ (F.P (j + 1)) (F.P j) base = π / 2 - (j + 1 : ℕ) * F.u ∧
    ∠ (F.P (j + 1)) base (F.P j) = F.u ∧
    ∠ base (F.P (j + 1)) (F.P j) = π / 2 + j * F.u := by
  have hu := F.angle_le hj
  have hj0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) F.u_pos.le
  push_cast at hu
  obtain ⟨ha, hb, hc⟩ := face_angles_of_rays (F.spoke j) (F.spoke (j + 1)) (F.step j)
    (F.spoke_pos (by omega)) (F.spoke_pos hj) (mul_pos (by norm_num) F.sin_pos)
    (by push_cast; linarith only [hj0, pi_pos])
    (by push_cast; linarith only [F.u_pos])
    (by linarith only [hu, F.hb.2, pi_gt_three])
  rw [ha, hb, hc]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

theorem spoke_tie {j : ℕ} (hj : j + 2 ≤ n) :
    ∠ (F.P (j + 1)) (F.P j) base + ∠ base (F.P (j + 2)) (F.P (j + 1)) = π := by
  rw [(F.face_angles (j := j) (by omega)).1, (F.face_angles (j := j + 1) hj).2.2]
  ring

theorem seam_angle : ∠ base (F.P 1) (F.P 0) = π / 2 := by
  simpa using (F.face_angles (j := 0) (le_trans (by decide) F.hn)).2.2

theorem reflect_base : reflectPt base = base := by
  ext i
  fin_cases i <;> simp [reflectPt, conjPt, x, y, base]

theorem reflect_zero : reflectPt (F.P 0) = F.P 0 := by
  rw [F.seam.1]
  ext i
  fin_cases i <;> simp [reflectPt, conjPt, x, y]

theorem seam_tie :
    ∠ base (F.P 1) (F.P 0) + ∠ (F.P 0) (reflectPt (F.P 1)) base = π := by
  have h := reflectPt_angle base (F.P 1) (F.P 0)
  rw [reflect_base, F.reflect_zero, F.seam_angle] at h
  rw [F.seam_angle, EuclideanGeometry.angle_comm (F.P 0), h]
  ring

theorem outgoing_angle : ∠ F.initial.A (F.P (n - 1)) F.initial.B = F.initial.r := by
  have hn : n - 1 + 1 = n := by have := F.hn; omega
  simpa only [hn, F.n_mul_u, initial] using (F.face_angles (j := n - 1) hn.le).1

end Fan

namespace ActiveEdge

variable (e : ActiveEdge) (q : PairControl)

theorem pair_first_angles :
    ∠ (e.pair q).B e.A e.B = q.j + q.t ∧
    ∠ (e.pair q).B e.B e.A = q.v - q.t ∧
    ∠ e.B (e.pair q).B e.A = π - q.v - q.j := by
  obtain ⟨ha, hb, hc⟩ := face_angles_of_rays e.cross (e.pair_B q)
    (reverse_ray (e.pair_diagonal q)) e.pos (mul_pos e.pos q.m_pos)
    (mul_pos e.pos q.diagonal_pos)
    (by linarith only [q.j_mem.2, q.hv]) (by linarith only [q.htv])
    (by linarith only [q.ht, q.j_mem.1])
  rw [ha, hb, hc]
  exact ⟨by ring, by ring, by ring⟩

theorem pair_second_angles :
    ∠ (e.pair q).A e.A (e.pair q).B = q.v - q.j ∧
    ∠ (e.pair q).A (e.pair q).B e.A = q.j - q.t ∧
    ∠ (e.pair q).B (e.pair q).A e.A = π - q.v + q.t := by
  have hcross : (e.pair q).A - (e.pair q).B = ray (e.pair q).D (e.r + 2 * q.t) :=
    (e.pair q).cross
  obtain ⟨ha, hb, hc⟩ := face_angles_of_rays (e.pair_diagonal q) hcross
    (reverse_ray (e.pair_A q)) (mul_pos e.pos q.diagonal_pos) (e.pair q).pos
    (mul_pos e.pos q.l_pos)
    (by linarith only [q.hv, q.ht, pi_pos]) (by linarith only [q.j_mem.1])
    (by linarith only [q.j_mem.2])
  rw [ha, hb, hc]
  exact ⟨by ring, by ring, by ring⟩

theorem pair_diagonal_tie :
    ∠ (e.pair q).B e.B e.A + ∠ (e.pair q).B (e.pair q).A e.A = π := by
  rw [(e.pair_first_angles q).2.1, (e.pair_second_angles q).2.2]
  ring

theorem pair_row_angles :
    ∠ (e.pair q).A (e.pair q).B e.A = q.j - q.t ∧
    ∠ (e.pair q).B e.A e.B = q.j + q.t :=
  ⟨(e.pair_second_angles q).2.1, (e.pair_first_angles q).1⟩

theorem pair_incoming_supplement : π - ∠ e.B (e.pair q).B e.A = q.v + q.j := by
  rw [(e.pair_first_angles q).2.2]
  ring

theorem pair_outgoing_angle : ∠ (e.pair q).A e.A (e.pair q).B = q.v - q.j :=
  (e.pair_second_angles q).1

theorem pair_join_iff (ω : ℝ) :
    ω + ∠ e.B (e.pair q).B e.A ≤ π ↔ ω ≤ q.v + q.j := by
  rw [← le_sub_iff_add_le, e.pair_incoming_supplement]

end ActiveEdge

theorem Fan.pair_join_iff {n : ℕ} (F : Fan n) (q : PairControl) :
    ∠ F.initial.A (F.P (n - 1)) F.initial.B +
      ∠ F.initial.B (F.initial.pair q).B F.initial.A ≤ π ↔
    π / 2 - F.b ≤ q.v + q.j := by
  rw [F.initial.pair_join_iff, F.outgoing_angle]
  rfl

theorem ActiveEdge.pair_pair_join_iff (e : ActiveEdge) (q p : PairControl) :
    ∠ (e.pair q).A e.A (e.pair q).B +
      ∠ (e.pair q).B ((e.pair q).pair p).B (e.pair q).A ≤ π ↔
    q.v - q.j ≤ p.v + p.j := by
  rw [(e.pair q).pair_join_iff, e.pair_outgoing_angle]

variable {m : ℕ}

theorem SwitchRun.incoming_angle (w : SwitchRun m) (e : ActiveEdge) :
    ∠ e.B (w.state e (⟨0, w.hm⟩ : Fin m).succ).B e.A = π - (w.q ⟨0, w.hm⟩).θ := by
  rw [w.state_succ]
  have h := (SwitchState.start e).incoming_angle (w.q ⟨0, w.hm⟩)
  rw [SwitchState.start_B] at h
  exact h

namespace ActiveEdge

variable (e : ActiveEdge) (w : SwitchRun m)

theorem pair_switch_join_iff (q : PairControl) :
    ∠ (e.pair q).A e.A (e.pair q).B +
      ∠ (e.pair q).B (w.state (e.pair q) (⟨0, w.hm⟩ : Fin m).succ).B (e.pair q).A ≤ π ↔
    q.v - q.j ≤ (w.q ⟨0, w.hm⟩).θ := by
  rw [e.pair_outgoing_angle, w.incoming_angle, ← le_sub_iff_add_le, sub_sub_cancel]

variable (h : e.D + (w.finish e).D ≤ w.length e) (i : Fin m)

theorem switch_outgoing_angle (hi : i.succ = Fin.last m) :
    ∠ (e.switch w h).A (conjPt (w.state e i.castSucc).B) (e.switch w h).B =
      (w.q i).θ - (w.q i).δ := by
  change ∠ (conjPt (w.finish e).B) _ (conjPt e.A) = _
  rw [conjPt_angle, SwitchRun.finish, ← hi, w.state_succ, SwitchState.outgoing_angle]

theorem switch_pair_join_iff (hi : i.succ = Fin.last m) (q : PairControl) :
    ∠ (e.switch w h).A (conjPt (w.state e i.castSucc).B) (e.switch w h).B +
      ∠ (e.switch w h).B ((e.switch w h).pair q).B (e.switch w h).A ≤ π ↔
    (w.q i).θ - (w.q i).δ ≤ q.v + q.j := by
  rw [(e.switch w h).pair_join_iff, e.switch_outgoing_angle w h i hi]

end ActiveEdge
end DelaunayDirect.StripConstruction
