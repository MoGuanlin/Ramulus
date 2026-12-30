import DelaunayDirect.WordTransfer.MatchNewton
import DelaunayDirect.WordTransfer.MatchSystem
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace DelaunayDirect.WordTransfer.Match

open DirectModel Real Set

noncomputable section

def column (V : ℝ → ℝ → ℝ) (z : Triple) : Triple :=
  let (c, x, y) := z
  let b := π - x - y
  let G := G_of c (V c) y
  (M_of c (V c) x y, deriv (V c) x + deriv d_ratio b * G,
    deriv d_ratio b * G - d_ratio b * (c * sin y + deriv (V c) y))

def jacobian (V U : ℝ → ℝ → ℝ) (z : Triple) : Operator :=
  let (c, x, y) := z
  let b := π - x - y
  let d := d_ratio b
  let d' := deriv d_ratio b
  let d'' := deriv (deriv d_ratio) b
  let G := G_of c (V c) y
  let G' := c * sin y + deriv (V c) y
  let G'' := c * cos y + deriv (deriv (V c)) y
  let Gc := U c y - cos y
  let A := deriv (deriv (V c)) x - d'' * G
  let B := d' * G' - d'' * G
  let D := 2 * d' * G' - d'' * G - d * G''
  (row (U c x - d * Gc) (column V z).2.1 (column V z).2.2).prod
    ((row (deriv (U c) x + d' * Gc) A B).prod
      (row (d' * Gc - d * (sin y + deriv (U c) y)) B D))

def HasSensitivity (V U : ℝ → ℝ → ℝ) : Prop :=
  ∀ c ∈ boxI, ∀ r ∈ interior domR, HasFDerivWithinAt (Function.uncurry V)
    (U c r • ContinuousLinearMap.fst ℝ ℝ ℝ + deriv (V c) r • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (boxI ×ˢ domR) (c, r)

variable {V U : ℝ → ℝ → ℝ}

private theorem HasSensitivity.at_coord (h : HasSensitivity V U) (i : Row)
    (hi : MapsTo i boxE (interior domR)) {z : Triple} (hz : z ∈ boxE) :
    HasFDerivWithinAt (fun p : Triple => V p.1 (i p))
      (U z.1 (i z) • coordC + deriv (V z.1) (i z) • i) boxE z :=
  (h z.1 hz.1 (i z) (hi hz)).comp z (s := boxE) (f := fun p : Triple => (p.1, i p))
    (coordC.prod i).hasFDerivWithinAt
    (fun _ hp => ⟨hp.1, interior_subset (hi hp)⟩)

theorem differentiableAt_deriv_d_ratio {b : ℝ} (hb : b ∈ Ioc 0 1) :
    DifferentiableAt ℝ (deriv d_ratio) b := by
  have he : b ∈ Ioc 0 (106 / 100) := ⟨hb.1, hb.2.trans (by norm_num)⟩
  have ha := return_argument_mem he
  have hi : ContDiffAt ℝ 2 id b := contDiffAt_id
  have harg : ContDiffAt ℝ 2 (fun t : ℝ => t / (2 * cos (t / 2))) b :=
    hi.div (contDiffAt_const.mul (hi.div_const 2).cos) (return_den_pos he).ne'
  have harc : ContDiffAt ℝ 2 arcsin (b / (2 * cos (b / 2))) :=
    contDiffAt_arcsin ha.1.ne' ha.2.ne
  have hr : ContDiffAt ℝ 2 R_b b :=
    (harc.comp b (f := fun t : ℝ => t / (2 * cos (t / 2))) harg).sub (hi.div_const 2)
  have hd : ContDiffAt ℝ 2 d_ratio b := hr.sin.div (hi.add hr).sin (sin_T_b_pos hb).ne'
  exact (hd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

theorem hasFDerivWithinAt_column (hV : HasSensitivity V U)
    (hV' : HasSensitivity (fun c => deriv (V c)) (fun c => deriv (U c)))
    (z : Triple) (hz : z ∈ boxE) :
    HasFDerivWithinAt (column V) (jacobian V U z) boxE z := by
  have hx : MapsTo coordX boxE (interior domR) :=
    fun _ h => mem_interior_iff_mem_nhds.mpr (boxE_domR_nhds h).1
  have hy : MapsTo coordY boxE (interior domR) :=
    fun _ h => mem_interior_iff_mem_nhds.mpr (boxE_domR_nhds h).2
  have hc := coordC.hasFDerivWithinAt (s := boxE) (x := z)
  have hY := coordY.hasFDerivWithinAt (s := boxE) (x := z)
  have hG := ((hc.mul hY.cos).const_sub 1).add (hV.at_coord coordY hy hz)
  have hG' := (hc.mul hY.sin).add (hV'.at_coord coordY hy hz)
  have hb := (coordX.hasFDerivWithinAt.const_sub π).sub hY
  have hturn := boxE_b_mem hz
  have hd := (differentiableAt_d_ratio hturn).hasDerivAt.comp_hasFDerivWithinAt_of_eq z hb rfl
  have hd' := (differentiableAt_deriv_d_ratio hturn).hasDerivAt.comp_hasFDerivWithinAt_of_eq z hb rfl
  have h₁ := (hV.at_coord coordX hx hz).sub (hd.mul hG)
  have h₂ := (hV'.at_coord coordX hx hz).add (hd'.mul hG)
  have h₃ := (hd'.mul hG).sub (hd.mul hG')
  apply (h₁.prodMk (h₂.prodMk h₃)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp [jacobian, column, G_of, row_apply, coordC, coordX, coordY]
    ring

end

end DelaunayDirect.WordTransfer.Match
