import DelaunayDirect.EndRegions.StoppingPrice
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set
open scoped NNReal

def stoppingDomain : Set (ℝ × ℝ × ℝ) :=
  Icc 0 π ×ˢ Icc (-1) 1 ×ˢ Ioc 0 bCap

def stoppingBox (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 π ×ˢ Icc (-1) 1 ×ˢ Icc δ bCap

variable {δ : ℝ}

lemma stoppingBox_compact (δ : ℝ) : IsCompact (stoppingBox δ) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma stoppingBox_subset (hδ : 0 < δ) : stoppingBox δ ⊆ stoppingDomain :=
  fun _ hx => ⟨hx.1, hx.2.1, Icc_subset_Ioc_left hδ hx.2.2⟩

lemma stoppingBox_sin (hδ : 0 < δ) {x : ℝ × ℝ × ℝ} (hx : x ∈ stoppingBox δ) :
    0 < sin δ ∧ sin δ ≤ sin x.2.2 := by
  have hs := hx.2.2
  exact ⟨sin_pos_on_cap ⟨hδ, hs.1.trans hs.2⟩,
    sin_le_sin_of_le_of_le_pi_div_two ((neg_nonpos.mpr pi_div_two_pos.le).trans hδ.le)
      (hs.2.trans bCap_lt_half_pi.le) hs.1⟩

lemma stoppingBox_smooth_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ × ℝ × ℝ → E} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (stoppingBox δ)) (g : E → F)
    (hg : ∀ x ∈ stoppingBox δ, ContDiffAt ℝ 1 g (u x)) :
    ∃ L, LipschitzOnWith L (g ∘ u) (stoppingBox δ) := by
  have hc := (stoppingBox_compact δ).image_of_continuousOn hu.continuousOn
  have hl : LocallyLipschitzOn (u '' stoppingBox δ) g := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨L, s, hs, hL⟩ := (hg x hx).exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hc
  exact ⟨_, hL.comp hu (mapsTo_image _ _)⟩

private lemma smooth_on_stoppingBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : ℝ × ℝ × ℝ → E) (hf : ContDiff ℝ 1 f) :
    ∃ L, LipschitzOnWith L f (stoppingBox δ) :=
  hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (stoppingBox_compact δ)

variable {M : MatchingRootBounds} (P : ProfileBounds M)

theorem w_lipschitz (hδ : 0 < δ) :
    ∃ L, LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => w P x.1 x.2.1 x.2.2) (stoppingBox δ) := by
  obtain ⟨_, hq⟩ := smooth_on_stoppingBox δ (fun x => x.2.2 + x.2.1 * sin x.2.2) (by fun_prop)
  have hj := e_lipschitz.comp hq fun _ hx =>
    j_input_mem hx.2.1 (stoppingBox_subset hδ hx).2.2
  have hφ : LipschitzOnWith 1 Prod.fst (stoppingBox δ) := LipschitzWith.prod_fst.lipschitzOnWith
  have hs : LipschitzOnWith 1 (fun x => x.2.2) (stoppingBox δ) := by
    simpa only [Function.comp_def, one_mul] using (LipschitzWith.prod_snd.comp
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ))).lipschitzOnWith (s := stoppingBox δ)
  have hr := (hφ.sub hs).add hj
  have hg := (G_lipschitz P).comp hr fun _ hx =>
    r_mem hx.1 hx.2.1 (stoppingBox_subset hδ hx).2.2
  refine stoppingBox_smooth_comp (hj.prodMk (hs.prodMk hg))
    (fun y => sin y.1 / sin y.2.1 * y.2.2) ?_
  intro x hx
  obtain ⟨hpos, hle⟩ := stoppingBox_sin hδ hx
  have hn := (hpos.trans_le hle).ne'
  fun_prop (disch := exact hn)

private lemma offset_lipschitz (M : MatchingRootBounds) (δ : ℝ) :
    ∃ L, LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => x.2.1 - M.C_circ * cos x.1) (stoppingBox δ) :=
  smooth_on_stoppingBox δ _ (by fun_prop)

private lemma max_lipschitz {f g : ℝ × ℝ × ℝ → ℝ} {L K : ℝ≥0}
    (hf : LipschitzOnWith L f (stoppingBox δ)) (hg : LipschitzOnWith K g (stoppingBox δ)) :
    ∃ C, LipschitzOnWith C (fun x => max (f x) (g x)) (stoppingBox δ) := by
  exact ⟨_, lipschitzWith_max.comp_lipschitzOnWith (hf.prodMk hg)⟩

theorem b₁_lipschitz (hδ : 0 < δ) :
    ∃ L, LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => b₁ P x.1 x.2.1 x.2.2) (stoppingBox δ) := by
  obtain ⟨_, hw⟩ := w_lipschitz P hδ
  obtain ⟨_, hoff⟩ := offset_lipschitz M δ
  have hφ : LipschitzOnWith 1 Prod.fst (stoppingBox δ) := LipschitzWith.prod_fst.lipschitzOnWith
  have hb := (B_lipschitz P).comp hφ fun _ hx =>
    ⟨(neg_nonpos.mpr (by unfold bCap; norm_num : 0 ≤ bCap)).trans hx.1.1, hx.1.2⟩
  unfold b₁ A₁
  exact max_lipschitz hw (hoff.add hb)

theorem trialReward_lipschitz (hδ : 0 < δ) :
    ∃ L, LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => trialReward P x.1 x.2.1 x.2.2)
      (stoppingBox δ) := by
  obtain ⟨_, hb⟩ := b₁_lipschitz P hδ
  obtain ⟨_, hoff⟩ := offset_lipschitz M δ
  obtain ⟨_, hr⟩ := smooth_on_stoppingBox δ (fun x => (π - x.1, -x.2.1, x.2.2)) (by fun_prop)
  have hbar := hb.comp hr fun _ hx => ⟨reflect_phi hx.1, reflect_label hx.2.1, hx.2.2⟩
  unfold trialReward
  exact max_lipschitz hb (hoff.add hbar)

end DelaunayDirect.EndRegions
