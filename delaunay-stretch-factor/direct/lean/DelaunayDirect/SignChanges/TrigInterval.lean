import DelaunayDirect.SignChanges.ExitInverse
import DelaunayDirect.SignChanges.TrigPoint

namespace DelaunayDirect.SignChanges

open Real Set ExitInterval

noncomputable section

def SinCos.widenClip (p : SinCos) (r : ℝ) : SinCos :=
  ⟨(p.s.widen r).inter (sym 1), (p.c.widen r).inter (sym 1)⟩

def SinCos.centered (p : SinCos) (r : ℝ) : SinCos :=
  let d := p.widenClip r
  ⟨(p.s.add (d.c.roundedMul (sym r))).inter (sym 1),
   (p.c.add (d.s.roundedMul (sym r))).inter (sym 1)⟩

variable {p : SinCos} {I : ExitInterval} {m x r : ℝ}

theorem SinCos.Contains.widenClip (hp : p.Contains m) (hx : |x - m| ≤ r) :
    (p.widenClip r).Contains x :=
  ⟨ExitInterval.mem_inter (mem_widen hp.1 ((abs_sin_sub_sin_le x m).trans hx)) (sin_mem_Icc x),
   ExitInterval.mem_inter (mem_widen hp.2 ((abs_cos_sub_cos_le x m).trans hx)) (cos_mem_Icc x)⟩

theorem SinCos.Contains.centered (hp : p.Contains m) (hm : m ∈ I.carrier)
    (hr : I.radius m ≤ r) (hx : x ∈ I.carrier) : (p.centered r).Contains x := by
  have near {z : ℝ} (hz : z ∈ I.carrier) := (abs_sub_le_radius hz m).trans hr
  have hs := uIcc_subset_Icc hm hx
  constructor
  · obtain ⟨z, hz, he⟩ := interval_increment (g := sin) (d := cos)
      (fun v _ => (Real.hasDerivAt_sin v).hasDerivWithinAt) hs
    have hd := (hp.widenClip (near (hs hz))).2
    have hv := ExitInterval.mem_add hp.1 (mem_roundedMul hd (mem_sym (near hx)))
    rw [← he, add_sub_cancel] at hv
    exact ExitInterval.mem_inter hv (sin_mem_Icc x)
  · obtain ⟨z, hz, he⟩ := interval_increment (g := cos) (d := fun v => -sin v)
      (fun v _ => (Real.hasDerivAt_cos v).hasDerivWithinAt) hs
    have hd := (hp.widenClip (near (hs hz))).1
    have hneg : |-(x - m)| ≤ r := by rw [abs_neg]; exact near hx
    have hv := ExitInterval.mem_add hp.2 (mem_roundedMul hd (mem_sym hneg))
    rw [neg_mul, neg_mul_eq_mul_neg] at he
    rw [← he, add_sub_cancel] at hv
    exact ExitInterval.mem_inter hv (cos_mem_Icc x)

namespace ExitInterval

def sc (I : ExitInterval) (p : SinCos) : SinCos :=
  if I.lo = I.hi then p else p.centered (I.hi - I.mid)

theorem sc_point (m : ℝ) (p : SinCos) : (point m).sc p = p := ite_eq_left rfl

theorem mem_sc (hp : p.Contains I.mid) (hx : x ∈ I.carrier) :
    (I.sc p).Contains x := by
  obtain ⟨hm, hr⟩ := mid_spec (hx.1.trans hx.2)
  unfold sc
  split
  · have he : x = I.mid := by linarith [hx.1, hx.2, hm.1, hm.2]
    exact he.symm ▸ hp
  · exact hp.centered hm hr.le hx

def omc (I : ExitInterval) (p : SinCos) : ExitInterval :=
  let s₂ := (I.half.sc p).s.square
  s₂.add s₂

theorem omc_lo_nonneg (I : ExitInterval) (p : SinCos) : 0 ≤ (I.omc p).lo :=
  add_nonneg (square_lo_nonneg _) (square_lo_nonneg _)

theorem mem_omc (hp : p.Contains I.half.mid) (hx : x ∈ I.carrier) :
    1 - cos x ∈ (I.omc p).carrier := by
  have hs := mem_square (mem_sc hp (mem_half hx)).1
  have he := cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at he
  rw [he, sub_sub_cancel, two_mul]
  exact mem_add hs hs

def inverseStep (J Q E : ExitInterval) (p : SinCos) : ExitInterval :=
  let m := point J.mid
  let numerator := ((Q.sub m).sub p.s).add E
  let denominator := (point 1).add (J.sc p).c
  J.inter (m.add (numerator.divPos denominator).outward)

end ExitInterval

namespace TrigPoint

variable {small : ExitInterval → ℕ → SinCos} {l h : ℤ}

theorem SmallPointBounds.mem_sc_raw (hs : SmallPointBounds small)
    (hm : |midIndex l h| ≤ 8 * 2 ^ 44) (hx : x ∈ (raw l h).carrier) :
    ((raw l h).sc (scpt small (midIndex l h))).Contains x :=
  mem_sc (hs.mem_mid hm) hx

theorem SmallPointBounds.mem_omc_raw (hs : SmallPointBounds small)
    (hm : |midIndex (l / 2) (-(-h / 2))| ≤ 8 * 2 ^ 44) (hx : x ∈ (raw l h).carrier) :
    1 - cos x ∈ ((raw l h).omc (scpt small (midIndex (l / 2) (-(-h / 2))))).carrier := by
  refine mem_omc ?_ hx
  rw [half_raw]
  exact hs.mem_mid hm

end TrigPoint

theorem InverseSteps.step_sc {Q E start J : ExitInterval} {n : ℕ}
    (prev : InverseSteps Q E start n J) (hne : J.lo ≤ J.hi)
    (hp : p.Contains J.mid) (safe : 0 < 1 + (J.sc p).c.lo) :
    InverseSteps Q E start (n + 1) (J.inverseStep Q E p) :=
  .step prev (mid_spec hne).1 p.s (J.sc p).c hp.1 (fun _ hz => (mem_sc hp hz).2)
    safe ((outward_covers _).add_left (point J.mid))

theorem FFor.of_sc {L U angles J out : ExitInterval} (p q : SinCos) :
    let B := L.clamp U angles.mid
    let S := (B.sc p).s
    let K := (point 0).hull L
    let H := angles.hull B
    let D := (point 0).hull (angles.sub B)
    let E := D.roundedMul (H.omc q)
    p.Contains B.mid → q.Contains H.half.mid →
      InverseSteps (B.sub S) (point 0) K 6 J →
      InverseSteps (B.sub S) E ((J.add D).inter K) 2 out →
      FFor L U angles out := by
  intro B S K H D E hs hw six two
  exact ⟨angles.mid, J, S, H.omc q, E, fun _ hb => (mem_sc hs hb).1, six,
    fun _ hz => mem_omc hw hz, outward_covers _, two⟩

end

end DelaunayDirect.SignChanges
