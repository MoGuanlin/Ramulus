import DelaunayChains.LimitFigure.RunBounds
import DelaunayChains.LimitFigure.RunTemplates

namespace DelaunayChains.LimitFigure

open ODEModel Real Set Filter
open Complex (I)
open scoped ComplexConjugate Topology

noncomputable section

def J (l : ℕ) : ℂ → ℂ := (conj : ℂ → ℂ)^[l]

@[simp] theorem J_zero (z : ℂ) : J 0 z = z := rfl

theorem J_succ (l : ℕ) (z : ℂ) : J (l + 1) z = conj (J l z) :=
  Function.iterate_succ_apply' _ _ _

@[simp] theorem J_re (l : ℕ) (z : ℂ) : (J l z).re = z.re := by
  induction l with
  | zero => rfl
  | succ l ih => rw [J_succ, Complex.conj_re, ih]

@[simp] theorem norm_J (l : ℕ) (z : ℂ) : ‖J l z‖ = ‖z‖ := by
  induction l with
  | zero => rfl
  | succ l ih => rw [J_succ, Complex.norm_conj, ih]

theorem J_sub (l : ℕ) (z w : ℂ) : J l (z - w) = J l z - J l w := by
  induction l with
  | zero => rfl
  | succ l ih => rw [J_succ, ih, map_sub, J_succ, J_succ]

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

def R : ℝ := p.M.h p.g / sin p.q
def O : ℂ := p.M.A p.g - p.R * p.E
def F0 : ℝ := p.M.FA p.g

def κ : ℝ := p.U.h p.g / sin p.q
def d : ℂ := p.AU p.g - p.κ * conj p.E
def f : ℝ := p.U.FA p.g

def τ : ℂ := ⟨p.d.re / (1 - p.κ), p.d.im / (1 + p.κ)⟩
def T : ℂ := p.O + p.R * p.τ
def Linf : ℝ := p.f / (1 - p.κ)
def L : ℝ := p.F0 + p.R * p.Linf

theorem R_pos : 0 < p.R :=
  div_pos (p.isRun_M.positive _ (right_mem_Icc.mpr (p.order.1.trans p.order.2).le)) p.sin_q_pos

theorem κ_pos : 0 < p.κ :=
  div_pos (p.isRun_U.positive _ (right_mem_Icc.mpr p.order.2.le)) p.sin_q_pos

theorem κ_lt_rho : p.κ < rho_ratio fig.wfun p.q := by
  have hj := left_mem_Icc.mpr p.order.2.le
  have hg := right_mem_Icc.mpr p.order.2.le
  have hh := p.isRun_U.scalar.height_strictAntiOn (p.isRun_U.positive _ hj) hj hg p.order.2
  rw [p.U_initial.1] at hh
  exact div_lt_div_of_pos_right hh p.sin_q_pos

theorem κ_bounds : 0 < p.κ ∧ p.κ < rho_ratio fig.wfun p.q ∧ rho_ratio fig.wfun p.q < 5 / 100 :=
  ⟨p.κ_pos, p.κ_lt_rho, (fig.hstrip_rho _ p.hB).2⟩

theorem κ_lt_one : p.κ < 1 :=
  (p.κ_lt_rho.trans p.κ_bounds.2.2).trans (by norm_num)

theorem R_mul_sin : p.R * sin p.q = p.M.h p.g := div_mul_cancel₀ _ p.sin_q_pos.ne'

theorem κ_mul_sin : p.κ * sin p.q = p.U.h p.g := div_mul_cancel₀ _ p.sin_q_pos.ne'

theorem point_fixed_iff (z : ℂ) : p.d + p.κ * conj z = z ↔ z = p.τ := by
  have hm := (sub_pos.mpr p.κ_lt_one).ne'
  have hp := (add_pos one_pos p.κ_pos).ne'
  simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero,
    add_zero, τ, eq_div_iff hm, eq_div_iff hp]
  constructor <;> rintro ⟨hx, hy⟩ <;> constructor
  all_goals linarith only [hx, hy]

theorem τ_fixed : p.d + p.κ * conj p.τ = p.τ := (p.point_fixed_iff _).mpr rfl

theorem label_fixed_iff (a : ℝ) : p.f + p.κ * a = a ↔ a = p.Linf := by
  rw [Linf, eq_div_iff (sub_pos.mpr p.κ_lt_one).ne']
  constructor <;> intro h <;> linarith only [h]

theorem Linf_fixed : p.f + p.κ * p.Linf = p.Linf := (p.label_fixed_iff _).mpr rfl

private theorem scaled_chord {r h : ℝ} (hr : r * sin p.q = h) :
    2 * I * h * unitDir p.g = r * (p.E - p.Bf) := by
  rw [← hr, Complex.ofReal_mul, p.E_sub_Bf]
  ring

theorem M_end :
    p.M.A p.g = p.O + p.R * p.E ∧ p.M.Y p.g = p.O + p.R * p.Bf ∧
    p.M.FA p.g = p.F0 ∧ p.M.FY p.g = p.F0 - 2 * p.R * sin p.q := by
  refine ⟨by rw [O, sub_add_cancel], ?_, rfl, ?_⟩
  · rw [PlanarRun.Y, p.scaled_chord p.R_mul_sin, O]
    ring
  · rw [PlanarRun.FY, F0, mul_assoc, p.R_mul_sin]

theorem U_end :
    p.AU p.g = p.d + p.κ * conj p.E ∧ p.YU p.g = p.d + p.κ * conj p.Bf ∧
    p.U.FA p.g = p.f ∧ p.U.FY p.g = p.f - 2 * p.κ * sin p.q := by
  refine ⟨by rw [d, sub_add_cancel], ?_, rfl, ?_⟩
  · rw [YU, PlanarRun.Y, p.scaled_chord p.κ_mul_sin, map_sub, map_mul, Complex.conj_ofReal,
      map_sub, d, AU]
    ring
  · rw [PlanarRun.FY, f, mul_assoc, p.κ_mul_sin]

def incomingCoeff : ℝ :=
  let t := fig.tFam p.C p.g
  cos p.q - sin p.q * ell t / t

theorem M_center_end :
    p.M.center p.g - p.O = (p.R * p.incomingCoeff) • unitDir p.g :=
  p.isRun_M.end_center_sub_eq (right_mem_Icc.mpr (p.order.1.trans p.order.2).le)
    p.M_end.1 p.R_mul_sin

theorem U_center_end :
    p.U.center p.g - conj p.d = (p.κ * p.incomingCoeff) • unitDir p.g := by
  have h := congrArg (conj : ℂ → ℂ) p.U_end.1
  rw [AU, starRingEnd_self_apply, map_add, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply] at h
  exact p.isRun_U.end_center_sub_eq (right_mem_Icc.mpr p.order.2.le) h p.κ_mul_sin

def S (l : ℕ) : ℂ → ℂ := (fun z : ℂ => p.d + p.κ * conj z)^[l]
def SLabel (l : ℕ) : ℝ → ℝ := (fun a : ℝ => p.f + p.κ * a)^[l]

@[simp] theorem S_zero (z : ℂ) : p.S 0 z = z := rfl
@[simp] theorem SLabel_zero (a : ℝ) : p.SLabel 0 a = a := rfl
@[simp] theorem S_one (z : ℂ) : p.S 1 z = p.d + p.κ * conj z := rfl
@[simp] theorem SLabel_one (a : ℝ) : p.SLabel 1 a = p.f + p.κ * a := rfl

theorem S_add (l m : ℕ) (z : ℂ) : p.S (l + m) z = p.S l (p.S m z) :=
  Function.iterate_add_apply _ _ _ _

theorem SLabel_add (l m : ℕ) (a : ℝ) : p.SLabel (l + m) a = p.SLabel l (p.SLabel m a) :=
  Function.iterate_add_apply _ _ _ _

theorem S_succ (l : ℕ) (z : ℂ) : p.S (l + 1) z = p.d + p.κ * conj (p.S l z) :=
  Function.iterate_succ_apply' (fun w : ℂ => p.d + p.κ * conj w) l z

theorem SLabel_succ (l : ℕ) (a : ℝ) : p.SLabel (l + 1) a = p.f + p.κ * p.SLabel l a :=
  Function.iterate_succ_apply' (fun b : ℝ => p.f + p.κ * b) l a

@[simp] theorem S_τ (l : ℕ) : p.S l p.τ = p.τ :=
  Function.iterate_fixed (f := fun z : ℂ => p.d + p.κ * conj z) p.τ_fixed l

@[simp] theorem SLabel_Linf (l : ℕ) : p.SLabel l p.Linf = p.Linf :=
  Function.iterate_fixed (f := fun a : ℝ => p.f + p.κ * a) p.Linf_fixed l

theorem S_eq (l : ℕ) (z : ℂ) : p.S l z = p.τ + ↑(p.κ ^ l) * J l (z - p.τ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [p.S_succ, ih, map_add, map_mul, Complex.conj_ofReal, J_succ, mul_add,
      ← add_assoc, p.τ_fixed, pow_succ', Complex.ofReal_mul, mul_assoc]

theorem S_one_re (z : ℂ) :
    (p.S 1 z).re = p.τ.re - p.κ * (p.τ.re - z.re) := by
  rw [p.S_eq, pow_one, Complex.add_re, Complex.re_ofReal_mul, J_re, Complex.sub_re,
    ← neg_sub p.τ.re z.re, mul_neg, ← sub_eq_add_neg]

theorem S_one_im (z : ℂ) :
    (p.S 1 z).im = p.τ.im - p.κ * (z.im - p.τ.im) := by
  rw [p.S_eq, pow_one, J_succ 0, J_zero, Complex.add_im, Complex.im_ofReal_mul,
    Complex.conj_im, Complex.sub_im, mul_neg, ← sub_eq_add_neg]

theorem SLabel_eq (l : ℕ) (a : ℝ) : p.SLabel l a = p.Linf + p.κ ^ l * (a - p.Linf) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [p.SLabel_succ, ih, mul_add, ← add_assoc, p.Linf_fixed, pow_succ', mul_assoc]

def scale (l : ℕ) : ℝ := p.R * p.κ ^ l
def place (l : ℕ) (z : ℂ) : ℂ := p.O + p.R * p.S l z
def placeLabel (l : ℕ) (a : ℝ) : ℝ := p.F0 + p.R * p.SLabel l a
def placeSite (l : ℕ) (s : ℂ × ℝ) : ℂ × ℝ := (p.place l s.1, p.placeLabel l s.2)

theorem scale_pos (l : ℕ) : 0 < p.scale l := mul_pos p.R_pos (pow_pos p.κ_pos _)

@[simp] theorem scale_zero : p.scale 0 = p.R := by simp [scale]

theorem scale_succ (l : ℕ) : p.scale (l + 1) = p.scale l * p.κ := by
  rw [scale, pow_succ, ← mul_assoc, scale]

@[simp] theorem place_zero (z : ℂ) : p.place 0 z = p.O + p.R * z := rfl
@[simp] theorem placeLabel_zero (a : ℝ) : p.placeLabel 0 a = p.F0 + p.R * a := rfl

theorem place_eq (l : ℕ) (z : ℂ) : p.place l z = p.T + ↑(p.scale l) * J l (z - p.τ) := by
  rw [place, p.S_eq, mul_add, ← add_assoc, T, scale, Complex.ofReal_mul, mul_assoc]

theorem placeLabel_eq (l : ℕ) (a : ℝ) : p.placeLabel l a = p.L + p.scale l * (a - p.Linf) := by
  rw [placeLabel, p.SLabel_eq, mul_add, ← add_assoc, L, scale, mul_assoc]

theorem placeSite_tip (l : ℕ) : p.placeSite l (p.τ, p.Linf) = (p.T, p.L) := by
  simp only [placeSite, place, placeLabel, p.S_τ, p.SLabel_Linf, T, L]

theorem placeSite_succ (l : ℕ) (z : ℂ) (a : ℝ) :
    p.placeSite (l + 1) (z, a) = p.placeSite l (p.d + p.κ * conj z, p.f + p.κ * a) := rfl

private theorem scaled_start_label (b r : ℝ) :
    b + r * p.switchLabel (p.g - p.q) = b - 2 * r * sin p.q := by
  rw [p.switchLabel_start]
  ring

theorem M_join :
    (p.M.A p.g, p.M.FA p.g) = p.placeSite 0 (p.E, 0) ∧
    (p.M.Y p.g, p.M.FY p.g) = p.placeSite 0 (p.Bf, p.switchLabel (p.g - p.q)) := by
  obtain ⟨hA, hY, hFA, hFY⟩ := p.M_end
  simp only [hA, hY, hFA, hFY, placeSite, place_zero, placeLabel_zero, mul_zero, add_zero,
    p.scaled_start_label, and_self]

theorem U_start_join (l : ℕ) :
    p.placeSite l (p.AU p.j, p.U.FA p.j) = p.placeSite l (p.Df, p.switchLabel (p.u - p.w)) ∧
    p.placeSite l (p.YU p.j, p.U.FY p.j) = p.placeSite l (p.E, 0) := by
  obtain ⟨_, hA, hFA⟩ := p.U_initial
  obtain ⟨hY, hFY⟩ := p.U_long_initial
  rw [hA, hFA, hY, hFY, p.switchLabel_end]
  exact ⟨rfl, rfl⟩

theorem U_join (l : ℕ) :
    p.placeSite l (p.AU p.g, p.U.FA p.g) = p.placeSite (l + 1) (p.E, 0) ∧
    p.placeSite l (p.YU p.g, p.U.FY p.g) =
      p.placeSite (l + 1) (p.Bf, p.switchLabel (p.g - p.q)) := by
  obtain ⟨hA, hY, hFA, hFY⟩ := p.U_end
  rw [hA, hY, hFA, hFY, p.placeSite_succ, p.placeSite_succ, mul_zero, add_zero,
    p.scaled_start_label]
  exact ⟨rfl, rfl⟩

theorem place_sub (l : ℕ) (z w : ℂ) :
    p.place l z - p.place l w = ↑(p.scale l) * J l (z - w) := by
  rw [p.place_eq, p.place_eq, add_sub_add_left_eq_sub, ← mul_sub, ← J_sub,
    sub_sub_sub_cancel_right]

theorem place_re_sub (l : ℕ) (z w : ℂ) :
    (p.place l z).re - (p.place l w).re = p.scale l * (z.re - w.re) := by
  simpa using congrArg Complex.re (p.place_sub l z w)

theorem placeLabel_sub (l : ℕ) (a b : ℝ) :
    p.placeLabel l a - p.placeLabel l b = p.scale l * (a - b) := by
  rw [p.placeLabel_eq, p.placeLabel_eq, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right]

theorem dist_place (l : ℕ) (z w : ℂ) :
    dist (p.place l z) (p.place l w) = p.scale l * dist z w := by
  rw [dist_eq_norm, p.place_sub, norm_mul, Complex.norm_of_nonneg (p.scale_pos l).le,
    norm_J, dist_eq_norm]

theorem abs_placeLabel_sub (l : ℕ) (a b : ℝ) :
    |p.placeLabel l a - p.placeLabel l b| = p.scale l * |a - b| := by
  rw [p.placeLabel_sub, abs_mul, abs_of_pos (p.scale_pos l)]

theorem place_label_le (l : ℕ) {z w : ℂ} {a b : ℝ} (h : |a - b| ≤ dist z w) :
    |p.placeLabel l a - p.placeLabel l b| ≤ dist (p.place l z) (p.place l w) := by
  rw [p.abs_placeLabel_sub, p.dist_place]
  exact mul_le_mul_of_nonneg_left h (p.scale_pos l).le

theorem dist_placeSite (l : ℕ) (s t : ℂ × ℝ) :
    dist (p.placeSite l s) (p.placeSite l t) = p.scale l * dist s t := by
  simp only [placeSite, Prod.dist_eq, p.dist_place, Real.dist_eq, p.abs_placeLabel_sub,
    mul_max_of_nonneg _ _ (p.scale_pos l).le]

theorem tendsto_scale : Tendsto p.scale atTop (𝓝 0) := by
  unfold scale
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one p.κ_pos.le p.κ_lt_one).const_mul p.R

theorem tendsto_placeSite_of_bounded {l : ℕ → ℕ} {s : ℕ → ℂ × ℝ} {B : ℝ}
    (hl : Tendsto l atTop atTop) (hs : ∀ i, dist (s i) (p.τ, p.Linf) ≤ B) :
    Tendsto (fun i => p.placeSite (l i) (s i)) atTop (𝓝 (p.T, p.L)) := by
  have hb := (p.tendsto_scale.comp hl).mul_const B
  rw [zero_mul] at hb
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  rw [← p.placeSite_tip (l i), p.dist_placeSite]
  exact mul_le_mul_of_nonneg_left (hs i) (p.scale_pos _).le

theorem tendsto_placeSite (s : ℂ × ℝ) :
    Tendsto (fun l => p.placeSite l s) atTop (𝓝 (p.T, p.L)) :=
  p.tendsto_placeSite_of_bounded (s := fun _ => s) tendsto_id (fun _ => le_rfl)

end RunTemplates

end

end DelaunayChains.LimitFigure
