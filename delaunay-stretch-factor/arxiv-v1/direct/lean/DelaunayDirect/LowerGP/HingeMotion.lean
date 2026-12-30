module

public import DelaunayDirect.LowerGP.EmptyCircle
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.LeftRight

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Filter Topology Real

variable {α : Type*} {l : Filter α}

theorem tendsto_det₂ {u v : α → Point} {a b : Point}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun t => det₂ (u t) (v t)) l (𝓝 (det₂ a b)) := by
  have coord {f : α → Point} {x : Point} (hf : Tendsto f l (𝓝 x)) (i : Fin 2) :
      Tendsto (fun t => f t i) l (𝓝 (x i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).tendsto x).comp hf
  exact ((coord hu 0).mul (coord hv 1)).sub ((coord hu 1).mul (coord hv 0))

theorem tendsto_orient {u v w : α → Point} {a b c : Point}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hw : Tendsto w l (𝓝 c)) :
    Tendsto (fun t => orient (u t) (v t) (w t)) l (𝓝 (orient a b c)) :=
  tendsto_det₂ (hv.sub hu) (hw.sub hu)

namespace Face

structure TendstoPoints (g : α → Face Site) (l : Filter α) (G : Face Site) : Prop where
  src : Tendsto (fun t => (g t).src.point) l (𝓝 G.src.point)
  dst : Tendsto (fun t => (g t).dst.point) l (𝓝 G.dst.point)
  apex : Tendsto (fun t => (g t).apex.point) l (𝓝 G.apex.point)

theorem tendstoPoints_map {ι : Type*} (F : Face ι) {s : ι → Site} {p : α → ι → Site}
    (hp : ∀ i, Tendsto (fun t => (p t i).point) l (𝓝 (s i).point)) :
    TendstoPoints (fun t => F.map (p t)) l (F.map s) :=
  ⟨hp F.src, hp F.dst, hp F.apex⟩

theorem circumcenter_apply (G : Face Site) (i : Fin 2) :
    G.circumcenter i = G.heightPlane.contLinear (EuclideanSpace.single i 1) / 2 := by
  rw [← two_mul_inner_circumcenter, EuclideanSpace.inner_single_right]
  simp

namespace TendstoPoints

variable {g : α → Face Site} {G : Face Site} (hg : TendstoPoints g l G)
include hg

theorem area :
    Tendsto (fun t => orient (g t).src.point (g t).dst.point (g t).apex.point) l
      (𝓝 (orient G.src.point G.dst.point G.apex.point)) :=
  tendsto_orient hg.src hg.dst hg.apex

theorem eventually_clockwise (hG : G.Clockwise) : ∀ᶠ t in l, (g t).Clockwise :=
  hg.area.eventually_lt_const hG

variable (hG : G.Clockwise)
include hG

theorem cot_angle : Tendsto (fun t => cot (g t).angle) l (𝓝 (cot G.angle)) := by
  rw [hG.cot_angle]
  have hi := (hg.src.sub hg.apex).inner (𝕜 := ℝ) (hg.dst.sub hg.apex)
  refine (hi.div hg.area.neg (neg_pos.mpr hG).ne').congr' ?_
  filter_upwards [hg.eventually_clockwise hG] with t ht
  exact ht.cot_angle.symm

theorem heightPlane_contLinear (v : Point) :
    Tendsto (fun t => (g t).heightPlane.contLinear v) l (𝓝 (G.heightPlane.contLinear v)) := by
  simp_rw [Face.heightPlane_contLinear]
  exact ((hg.src.add hg.dst).inner tendsto_const_nhds).sub
    ((tendsto_det₂ (hg.dst.sub hg.src) tendsto_const_nhds).mul (hg.cot_angle hG))

theorem circumcenter :
    Tendsto (fun t => (g t).circumcenter) l (𝓝 G.circumcenter) := by
  have hc : Tendsto (fun t i => (g t).circumcenter i) l (𝓝 (fun i => G.circumcenter i)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp_rw [circumcenter_apply]
    exact (hg.heightPlane_contLinear hG _).div_const 2
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp hc

theorem circumradius :
    Tendsto (fun t => (g t).circumcircle.radius) l (𝓝 G.circumcircle.radius) :=
  hg.src.dist (hg.circumcenter hG)

end TendstoPoints

def radialApex (G : Face Site) (v : Point) (e : ℝ) : Point :=
  G.circumcenter +
    (max (dist v G.circumcenter) (G.circumcircle.radius + e) / dist v G.circumcenter) •
      (v - G.circumcenter)

variable {G : Face Site} {v : Point} {e : ℝ}

theorem dist_radialApex (hd : 0 < dist v G.circumcenter) (e : ℝ) :
    dist (G.radialApex v e) G.circumcenter =
      max (dist v G.circumcenter) (G.circumcircle.radius + e) := by
  have hm := hd.le.trans (le_max_left _ (G.circumcircle.radius + e))
  rw [radialApex, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg (div_nonneg hm hd.le),
    ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']

namespace TendstoPoints

variable {g : ℝ → Face Site} (hg : TendstoPoints g (𝓝[>] 0) G) (hG : G.Clockwise)
include hg hG

theorem eventually_dist_pos (hle : G.circumcircle.radius ≤ dist v G.circumcenter) :
    ∀ᶠ e in 𝓝[>] 0, 0 < dist v (g e).circumcenter :=
  (tendsto_const_nhds.dist (hg.circumcenter hG)).eventually_const_lt
    (hG.circumcircle_radius_pos.trans_le hle)

theorem circumradius_add :
    Tendsto (fun e => (g e).circumcircle.radius + e) (𝓝[>] 0) (𝓝 G.circumcircle.radius) := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [add_zero] using (hg.circumradius hG).add he

theorem radialApex (hle : G.circumcircle.radius ≤ dist v G.circumcenter) :
    Tendsto (fun e => (g e).radialApex v e) (𝓝[>] 0) (𝓝 v) := by
  have ho := hg.circumcenter hG
  have hv : Tendsto (fun _ : ℝ => v) (𝓝[>] 0) (𝓝 v) := tendsto_const_nhds
  have hd := hv.dist ho
  have hn := (hG.circumcircle_radius_pos.trans_le hle).ne'
  have hk := (hd.max (hg.circumradius_add hG)).div hd hn
  rw [max_eq_left hle, div_self hn] at hk
  have hm := ho.add (hk.smul (hv.sub ho))
  rw [one_smul, add_sub_cancel] at hm
  exact hm

end TendstoPoints

end Face

namespace Hinge

variable {ι : Type*} {J : Hinge ι} {s : ι → Site}

namespace Legal

variable (hJ : J.Legal s) (hb : (J.before.map s).Clockwise) (ha : (J.after.map s).Clockwise)
include hJ hb ha

theorem radius_le_dist_apex :
    (J.before.map s).circumcircle.radius ≤ dist (s J.after.apex).point
      (J.before.map s).circumcenter :=
  (hb.circumcircle_radius_le_dist_apex_iff ha (congrArg (Prod.map s s) hJ.1)).mpr hJ.2

theorem before_ne_after_apex :
    J.before.src ≠ J.after.apex ∧ J.before.dst ≠ J.after.apex ∧ J.before.apex ≠ J.after.apex := by
  have hs : J.after.src = J.before.dst := congrArg Prod.fst hJ.1
  have hd : J.after.dst = J.before.src := congrArg Prod.snd hJ.1
  refine ⟨fun h => ha.rot.src_point_ne_dst_point (congrArg (fun i => (s i).point) (hd.trans h)),
    fun h => ha.rot.rot.src_point_ne_dst_point (congrArg (fun i => (s i).point) (hs.trans h).symm),
    fun h => ?_⟩
  simp only [Face.Clockwise, Face.map, hs, hd, ← h, orient_swap_left (s J.before.src).point] at ha
  exact (not_lt.mpr (neg_nonneg.mpr (le_of_lt hb))) ha

end Legal

variable [DecidableEq ι]

def placeApex (J : Hinge ι) (s p : ι → Site) (e : ℝ) : ι → Site :=
  Function.update p J.after.apex
    ⟨(J.before.map p).radialApex (s J.after.apex).point e, (s J.after.apex).label⟩

@[simp] theorem placeApex_self (J : Hinge ι) (s p : ι → Site) (e : ℝ) :
    J.placeApex s p e J.after.apex =
      ⟨(J.before.map p).radialApex (s J.after.apex).point e, (s J.after.apex).label⟩ :=
  Function.update_self ..

@[simp] theorem placeApex_of_ne {i : ι} (hi : i ≠ J.after.apex) (s p : ι → Site) (e : ℝ) :
    J.placeApex s p e i = p i :=
  Function.update_of_ne hi _ _

namespace Legal

variable (hJ : J.Legal s) (hb : (J.before.map s).Clockwise) (ha : (J.after.map s).Clockwise)
include hJ hb ha

theorem before_placeApex (p : ι → Site) (e : ℝ) :
    J.before.map (J.placeApex s p e) = J.before.map p := by
  obtain ⟨hs, hd, hv⟩ := hJ.before_ne_after_apex hb ha
  simp only [Face.map, placeApex_of_ne hs, placeApex_of_ne hd, placeApex_of_ne hv]

variable {p : ℝ → ι → Site}

section Parent

variable (hp : Face.TendstoPoints (fun e => J.before.map (p e)) (𝓝[>] 0) (J.before.map s))
include hp

theorem tendsto_after_placeApex :
    Face.TendstoPoints (fun e => J.after.map (J.placeApex s (p e) e)) (𝓝[>] 0) (J.after.map s) := by
  obtain ⟨hs, hd, _⟩ := hJ.before_ne_after_apex hb ha
  have hu : J.after.src = J.before.dst := congrArg Prod.fst hJ.1
  have hv : J.after.dst = J.before.src := congrArg Prod.snd hJ.1
  constructor
  · simp only [Face.map, hu, placeApex_of_ne hd]
    exact hp.dst
  · simp only [Face.map, hv, placeApex_of_ne hs]
    exact hp.src
  · simp only [Face.map, placeApex_self]
    exact hp.radialApex hb (hJ.radius_le_dist_apex hb ha)

theorem eventually_dist_placeApex :
    ∀ᶠ e in 𝓝[>] 0,
      let q := J.placeApex s (p e) e
      let G := J.before.map q
      let d := dist (s J.after.apex).point G.circumcenter
      0 < d ∧ dist (q J.after.apex).point G.circumcenter = max d (G.circumcircle.radius + e) := by
  filter_upwards [hp.eventually_dist_pos hb (hJ.radius_le_dist_apex hb ha)] with e hd
  simp only [hJ.before_placeApex hb ha, placeApex_self]
  exact ⟨hd, Face.dist_radialApex hd e⟩

theorem eventually_strict_placeApex :
    ∀ᶠ e in 𝓝[>] 0,
      let q := J.placeApex s (p e) e
      (J.before.map q).Clockwise ∧ (J.after.map q).Clockwise ∧ J.Strict q := by
  have hc := hJ.tendsto_after_placeApex hb ha hp
  filter_upwards [hp.eventually_clockwise hb, hc.eventually_clockwise ha,
    hJ.eventually_dist_placeApex hb ha hp, self_mem_nhdsWithin] with e hg hf hd he
  let q := J.placeApex s (p e) e
  have hg' : (J.before.map q).Clockwise := by
    simpa only [q, hJ.before_placeApex hb ha] using hg
  refine ⟨hg', hf, hJ.1, (hg'.circumcircle_radius_lt_dist_apex_iff hf
    (congrArg (Prod.map q q) hJ.1)).mp ?_⟩
  exact (lt_add_of_pos_right _ he).trans_le ((le_max_right ..).trans_eq hd.2.symm)

end Parent

theorem tendsto_placeApex (hp : ∀ i, Tendsto (fun e => (p e i).point) (𝓝[>] 0) (𝓝 (s i).point))
    (i : ι) : Tendsto (fun e => (J.placeApex s (p e) e i).point) (𝓝[>] 0) (𝓝 (s i).point) := by
  by_cases hi : i = J.after.apex
  · rw [hi]
    exact (hJ.tendsto_after_placeApex hb ha (J.before.tendstoPoints_map hp)).apex
  · simp only [placeApex_of_ne hi]
    exact hp i

end Legal

end Hinge

end DelaunayDirect.LowerGP
