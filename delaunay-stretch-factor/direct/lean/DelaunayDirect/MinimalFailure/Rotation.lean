import DelaunayDirect.MinimalFailure.FixedWidth
import DelaunayDirect.MinimalFailure.ListContinuity
import DelaunayDirect.MinimalFailure.Projection

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Filter
open scoped Topology
noncomputable section

namespace Scaled

theorem moment_cons (f : ℝ → ℝ) (d : ℝ × ℝ) (ds : List (ℝ × ℝ)) :
    moment f (d :: ds) = d.1 * f d.2 + moment f ds := by
  simp [moment]

theorem continuous_moment {f : ℝ → ℝ} (hf : Continuous f) : Continuous (moment f) := by
  apply continuous_iff_continuousAt.mpr
  intro ds
  induction ds with
  | nil =>
    rw [ContinuousAt, nhds_nil]
    exact tendsto_pure_nhds _ _
  | cons d ds ih =>
    rw [ContinuousAt, List.tendsto_cons_iff]
    simp only [moment_cons]
    have hd : Continuous fun t : ℝ × ℝ => t.1 * f t.2 :=
      continuous_fst.mul (hf.comp continuous_snd)
    exact ((hd.tendsto d).comp tendsto_fst).add (ih.tendsto.comp tendsto_snd)

end Scaled

open Scaled

namespace Rotation

def turn (θ : ℝ) (d : ℝ × ℝ) : ℝ × ℝ := (d.1, d.2 + θ)

def correction (ds : List (ℝ × ℝ)) : ℝ := arctan (moment cos ds / moment sin ds)

def restore (ds : List (ℝ × ℝ)) : List (ℝ × ℝ) := ds.map (turn (correction ds))

variable {ds : List (ℝ × ℝ)}

theorem increment (θ : ℝ) (d e : ℝ × ℝ) :
    (turn θ e).2 - (turn θ d).2 = e.2 - d.2 :=
  add_sub_add_right_eq_sub ..

theorem weights_restore (ds : List (ℝ × ℝ)) : (restore ds).map Prod.fst = ds.map Prod.fst := by
  rw [restore, List.map_map]
  rfl

theorem scale_restore (ds : List (ℝ × ℝ)) :
    moment (fun _ => 1) (restore ds) = moment (fun _ => 1) ds := by
  simp only [moment, mul_one, weights_restore]

theorem sin_turn (θ : ℝ) (ds : List (ℝ × ℝ)) :
    moment sin (ds.map (turn θ)) = moment sin ds * cos θ + moment cos ds * sin θ := by
  induction ds with
  | nil => simp [moment]
  | cons d ds ih =>
    rw [List.map_cons, moment_cons, ih, moment_cons, moment_cons]
    simp only [turn, sin_add]
    ring

theorem cos_turn (θ : ℝ) (ds : List (ℝ × ℝ)) :
    moment cos (ds.map (turn θ)) = moment cos ds * cos θ - moment sin ds * sin θ := by
  induction ds with
  | nil => simp [moment]
  | cons d ds ih =>
    rw [List.map_cons, moment_cons, ih, moment_cons, moment_cons]
    simp only [turn, cos_add]
    ring

theorem correction_trig (hx : 0 < moment sin ds) :
    cos (correction ds) = moment sin ds / √(moment sin ds ^ 2 + moment cos ds ^ 2) ∧
    sin (correction ds) = moment cos ds / √(moment sin ds ^ 2 + moment cos ds ^ 2) := by
  have h : √(1 + (moment cos ds / moment sin ds) ^ 2) =
      √(moment sin ds ^ 2 + moment cos ds ^ 2) / moment sin ds := by
    have eq : 1 + (moment cos ds / moment sin ds) ^ 2 =
        (moment sin ds ^ 2 + moment cos ds ^ 2) / moment sin ds ^ 2 := by
      rw [add_div, div_self (pow_ne_zero _ hx.ne'), div_pow]
    rw [eq, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  rw [correction, cos_arctan, sin_arctan, h, one_div_div, div_div_div_cancel_right₀ hx.ne']
  exact ⟨rfl, rfl⟩

theorem cos_restore (hx : 0 < moment sin ds) : moment cos (restore ds) = 0 := by
  rw [restore, cos_turn, (correction_trig hx).1, (correction_trig hx).2]
  ring

theorem sin_restore (hx : 0 < moment sin ds) :
    moment sin (restore ds) = √(moment sin ds ^ 2 + moment cos ds ^ 2) := by
  rw [restore, sin_turn, (correction_trig hx).1, (correction_trig hx).2]
  calc
    _ = (moment sin ds ^ 2 + moment cos ds ^ 2) /
        √(moment sin ds ^ 2 + moment cos ds ^ 2) := by ring
    _ = _ := Real.div_sqrt

theorem correction_zero (hc : moment cos ds = 0) : correction ds = 0 := by
  simp [correction, hc]

theorem restore_eq_self (hc : moment cos ds = 0) : restore ds = ds := by
  have h : turn 0 = id := by funext d; simp [turn]
  rw [restore, correction_zero hc, h, List.map_id]

theorem continuousAt_correction (hx : 0 < moment sin ds) : ContinuousAt correction ds :=
  continuous_arctan.continuousAt.comp ((continuous_moment continuous_cos).continuousAt.div
    (continuous_moment continuous_sin).continuousAt hx.ne')

theorem continuousAt_restore (hx : 0 < moment sin ds) : ContinuousAt restore ds := by
  have h : Continuous fun p : ℝ × (ℝ × ℝ) => turn p.1 p.2 :=
    continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst)
  have hr := (continuous_list_map_param (f := turn) h).continuousAt.comp
    ((continuousAt_correction hx).prodMk continuousAt_id)
  exact hr

end Rotation

namespace Coordinates

theorem continuous_directions (p : List Bool) :
    Continuous fun q : Row p => directions (start q) (moves p q) (finish q) := by
  have apex (n : ℕ) (i : Fin n) :
      Continuous fun q : Fin n → Point => ((q i).1, (q i).2.1) :=
    (continuous_apply i).fst.prodMk (continuous_apply i).snd.fst
  have suffix (k : List Bool) : Continuous fun q : Row k =>
      trialDirections (moves k q) ++ [((finish q).1, (finish q).2.φ)] := by
    induction k with
    | nil =>
      exact List.continuous_cons.comp ((apex 1 0).prodMk continuous_const)
    | cons b k ih =>
      have ct : Continuous fun q : Row (b :: k) => Fin.tail q :=
        continuous_pi fun i => continuous_apply i.succ
      have rest := ih.comp ct
      cases b with
      | true => exact rest
      | false =>
        have pair : Continuous fun q : Row (false :: k) => (q 0, Fin.tail q 0) :=
          (continuous_apply _).prodMk (continuous_apply _)
        have head := ((continuous_jump false).comp pair).prodMk (continuous_apply 0).snd.fst
        exact List.continuous_cons.comp (head.prodMk rest)
  exact List.continuous_cons.comp ((apex (p.length + 1) 0).prodMk (suffix p))

end Coordinates

open Rotation

variable {V : ℝ} {pat : List Bool} {a c : Endpoint} {l : List MoveStep}

theorem ProjectedMaximum.rotation_base (h : ProjectedMaximum V pat a l c) :
    0 < moment sin (directions a l c) ∧ moment cos (directions a l c) = 0 ∧
    correction (directions a l c) = 0 ∧ restore (directions a l c) = directions a l c := by
  obtain ⟨hw, _, hx⟩ := h.shortest.path.apex_sums h.isEntry h.isExit
  exact ⟨hx, hw.balance, correction_zero hw.balance, restore_eq_self hw.balance⟩

variable {T : Type*} {F : Filter T} {D : T → List (ℝ × ℝ)}

theorem ProjectedMaximum.rotation_limits (h : ProjectedMaximum V pat a l c)
    (hD : Tendsto D F (𝓝 (directions a l c))) :
    Tendsto (fun u => correction (D u)) F (𝓝 0) ∧
    Tendsto (fun u => restore (D u)) F (𝓝 (directions a l c)) := by
  obtain ⟨hx, _, hz, he⟩ := h.rotation_base
  have hθ := (continuousAt_correction hx).tendsto.comp hD
  have hr := (continuousAt_restore hx).tendsto.comp hD
  rw [hz] at hθ
  rw [he] at hr
  exact ⟨hθ, hr⟩

theorem ProjectedMaximum.eventually_direction_pos (h : ProjectedMaximum V pat a l c)
    (hD : Tendsto D F (𝓝 (directions a l c))) :
    ∀ᶠ u in F, ∀ d ∈ D u, 0 < d.1 ∧ d.2 ∈ Set.Ioo 0 π := by
  have ho : IsOpen {ds : List (ℝ × ℝ) | ∀ d ∈ ds, 0 < d.1 ∧ d.2 ∈ Set.Ioo 0 π} :=
    isOpen_forall_mem_list (s := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 π) (isOpen_Ioi.prod isOpen_Ioo)
  exact hD.eventually_mem (ho.mem_nhds (fun _ hd => h.direction_pos hd))

theorem ProjectedMaximum.rotation_near (h : ProjectedMaximum V pat a l c)
    (hD : Tendsto D F (𝓝 (directions a l c))) :
    ∀ᶠ u in F, 0 < moment sin (D u) ∧ moment cos (restore (D u)) = 0 ∧
      moment sin (restore (D u)) = √(moment sin (D u) ^ 2 + moment cos (D u) ^ 2) ∧
      ∀ d ∈ restore (D u), 0 < d.1 ∧ d.2 ∈ Set.Ioo 0 π := by
  have hx := ((continuous_moment continuous_sin).tendsto _).comp hD
  filter_upwards [hx.eventually_const_lt h.rotation_base.1,
    h.eventually_direction_pos (h.rotation_limits hD).2] with u hu hi
  exact ⟨hu, cos_restore hu, sin_restore hu, hi⟩

end
end DelaunayDirect.MinimalFailure
