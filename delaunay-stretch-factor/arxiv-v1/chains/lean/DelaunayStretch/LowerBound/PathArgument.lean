module

public import DelaunayStretch.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath

@[expose] public noncomputable section

namespace DelaunayStretch.PathArgument
open Set Real unitInterval

variable {a b c p q : Pt}

def direction (p q : Pt) : Circle :=
  Circle.exp (Complex.orthonormalBasisOneI.repr.symm (q - p)).arg

theorem dist_smul_direction (p q : Pt) :
    dist q p • (direction p q : ℂ) = Complex.orthonormalBasisOneI.repr.symm (q - p) := by
  rw [direction, Complex.real_smul, Circle.coe_exp, dist_eq_norm,
    ← Complex.orthonormalBasisOneI.repr.symm.norm_map (q - p),
    Complex.norm_mul_exp_arg_mul_I]

theorem coe_direction (h : q ≠ p) :
    (direction p q : ℂ) = (dist q p)⁻¹ • Complex.orthonormalBasisOneI.repr.symm (q - p) := by
  rw [← dist_smul_direction, inv_smul_smul₀ (dist_ne_zero.mpr h)]

theorem continuous_direction {X : Type*} [TopologicalSpace X] {f g : X → Pt}
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ t, g t ≠ f t) :
    Continuous fun t => direction (f t) (g t) := by
  apply (continuous_induced_rng (f := ((↑) : Circle → ℂ))).mpr
  exact (((hg.dist hf).inv₀ fun t => dist_ne_zero.mpr (hne t)).smul
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp (hg.sub hf))).congr
      fun t => (coe_direction (hne t)).symm

theorem exists_lift (γ : Path a b) (hp : p ∉ range γ) {r : ℝ}
    (hr : Circle.exp r = direction p a) :
    ∃ θ : C(I, ℝ), θ 0 = r ∧ ∀ t, Circle.exp (θ t) = direction p (γ t) := by
  let d : C(I, Circle) := ⟨fun t => direction p (γ t),
    continuous_direction continuous_const γ.continuous
      (fun t => ne_of_mem_of_not_mem (mem_range_self t) hp)⟩
  have h₀ : d 0 = Circle.exp r := by
    change direction p (γ 0) = _
    rw [γ.source, hr]
  obtain ⟨θ, hθ, hθ₀⟩ := Circle.isCoveringMap_exp.exists_path_lifts d r h₀
  exact ⟨θ, hθ₀, fun t => congrFun hθ t⟩

def lift (γ : Path a b) (hp : p ∉ range γ) : C(I, ℝ) :=
  (exists_lift γ hp (Circle.exp_arg _)).choose

theorem exp_lift (γ : Path a b) (hp : p ∉ range γ) (t : I) :
    Circle.exp (lift γ hp t) = direction p (γ t) :=
  (exists_lift γ hp (Circle.exp_arg _)).choose_spec.2 t

def change (γ : Path a b) (p : Pt) : ℝ := by
  classical
  exact if hp : p ∉ range γ then lift γ hp 1 - lift γ hp 0 else 0

theorem change_of_mem (γ : Path a b) (hp : p ∈ range γ) : change γ p = 0 := by
  rw [change, dite_eq_right (not_not.mpr hp)]

theorem change_eq_of_relative_lift (γ : Path a b) (hp : p ∉ range γ)
    {θ : I → ℝ} (hc : Continuous θ) (h₀ : θ 0 = 0)
    (he : ∀ t, Circle.exp (θ t) = direction p (γ t) / direction p a) :
    change γ p = θ 1 := by
  have h : (fun t => lift γ hp t - lift γ hp 0) = θ := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq ?_ hc ?_ 0 ?_
    · exact (lift γ hp).continuous.sub continuous_const
    · funext t
      rw [Function.comp_apply, Function.comp_apply, Circle.exp_sub, exp_lift, exp_lift,
        γ.source, he]
    · rw [sub_self, h₀]
  rw [change, dite_eq_left hp]
  exact congrFun h 1

theorem change_eq_of_lift (γ : Path a b) (hp : p ∉ range γ)
    {θ : I → ℝ} (hc : Continuous θ) (he : ∀ t, Circle.exp (θ t) = direction p (γ t)) :
    change γ p = θ 1 - θ 0 := by
  refine change_eq_of_relative_lift γ hp (θ := fun t => θ t - θ 0)
    (hc.sub continuous_const) (sub_self _) ?_
  intro t
  rw [Circle.exp_sub, he, he, γ.source]

theorem exp_change (γ : Path a b) (hp : p ∉ range γ) :
    Circle.exp (change γ p) = direction p b / direction p a := by
  rw [change, dite_eq_left hp, Circle.exp_sub, exp_lift, exp_lift, γ.source, γ.target]

theorem exists_liftPath (γ : Path a b) (hp : p ∉ range γ) {r : ℝ}
    (hr : Circle.exp r = direction p a) :
    ∃ θ : Path r (r + change γ p), ∀ t, Circle.exp (θ t) = direction p (γ t) := by
  obtain ⟨θ, h₀, he⟩ := exists_lift γ hp hr
  have h₁ : θ 1 = r + change γ p := by
    rw [change_eq_of_lift γ hp θ.continuous he, h₀, add_sub_cancel]
  exact ⟨⟨θ, h₀, h₁⟩, he⟩

@[simp] theorem change_cast {a' b' : Pt} (γ : Path a b) (ha : a' = a) (hb : b' = b) (p : Pt) :
    change (γ.cast ha hb) p = change γ p := by
  subst a' b'
  rfl

theorem change_trans (γ : Path a b) (δ : Path b c)
    (hγ : p ∉ range γ) (hδ : p ∉ range δ) :
    change (γ.trans δ) p = change γ p + change δ p := by
  have hp : p ∉ range (γ.trans δ) := by
    rw [Path.trans_range]
    exact not_or.mpr ⟨hγ, hδ⟩
  obtain ⟨θ, hθ⟩ := exists_liftPath γ hγ (Circle.exp_arg _)
  have hb : Circle.exp ((direction p a).val.arg + change γ p) = direction p b := by
    simpa only [θ.target, γ.target] using hθ 1
  obtain ⟨φ, hφ⟩ := exists_liftPath δ hδ hb
  rw [change_eq_of_lift _ hp (θ.trans φ).continuous ?_, Path.target, Path.source,
    add_assoc, add_sub_cancel_left]
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hθ _
  · exact hφ _

@[simp] theorem change_symm (γ : Path a b) (p : Pt) :
    change γ.symm p = -change γ p := by
  by_cases hp : p ∈ range γ
  · rw [change_of_mem _ (by rwa [Path.symm_range]), change_of_mem _ hp, neg_zero]
  have hp' : p ∉ range γ.symm := by rwa [Path.symm_range]
  rw [change_eq_of_lift _ hp' ((lift γ hp).continuous.comp continuous_symm)
    (fun t => exp_lift γ hp (σ t)), Function.comp_apply, Function.comp_apply, symm_one,
    symm_zero, change, dite_eq_left hp, neg_sub]

@[simp] theorem change_refl (a p : Pt) : change (Path.refl a) p = 0 :=
  CharZero.eq_neg_self_iff.mp (change_symm (Path.refl a) p)

theorem existsUnique_index (γ : Path a a) (p : Pt) :
    ∃! k : ℤ, change γ p = k * (2 * π) := by
  have he : Circle.exp (change γ p) = 1 := by
    by_cases hp : p ∈ range γ
    · rw [change_of_mem γ hp, Circle.exp_zero]
    · rw [exp_change γ hp, div_self']
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp he
  exact ⟨k, hk, fun m hm => Int.cast_injective (α := ℝ)
    (mul_right_cancel₀ two_pi_pos.ne' (hm.symm.trans hk))⟩

def index (γ : Path a a) (p : Pt) : ℤ :=
  (existsUnique_index γ p).exists.choose

theorem change_eq_index_mul_two_pi (γ : Path a a) (p : Pt) :
    change γ p = index γ p * (2 * π) :=
  (existsUnique_index γ p).exists.choose_spec

theorem index_eq_iff (γ : Path a a) (p : Pt) (k : ℤ) :
    index γ p = k ↔ change γ p = k * (2 * π) :=
  ⟨fun hk => hk ▸ change_eq_index_mul_two_pi γ p,
    (existsUnique_index γ p).unique (change_eq_index_mul_two_pi γ p)⟩

theorem coe_index (γ : Path a a) (p : Pt) :
    (index γ p : ℝ) = change γ p / (2 * π) :=
  (eq_div_iff two_pi_pos.ne').mpr (change_eq_index_mul_two_pi γ p).symm

end DelaunayStretch.PathArgument
