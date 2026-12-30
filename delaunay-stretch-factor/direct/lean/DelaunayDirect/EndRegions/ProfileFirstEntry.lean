import DelaunayDirect.EndRegions.ProfileRatIsolation

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileFirstEntry

open DirectModel Real Set ProfileRatInterval

variable {a : ℝ}

def A := ball 392193901054616357455315864159507516740387960673 158 573005445 186
def B := ball 860627984801871059107561479779937445656370911371 159 560378107 186
def sine := ball 540087066160442889189532407882885184129528536853 159 410370049 187

theorem trigCheck : TrigCheck (ProfileRowTime.entry 0) ProfileRoot.z sine False := by
  decide +kernel

theorem products (ha : IsCosineRoot a) :
    profileRef * cos (profileTime a 0) ∈ A.real ∧ profileRef * sin (profileTime a 0) ∈ B.real := by
  exact ProfileRowTime.entry_products ha (by decide) trigCheck (by decide +kernel) (by decide +kernel)

def left := ball (-937060042309535953534668346650173223235005467369) 156 598853889 179
def right := ball 731523062969793367873139149527192642938407958269 159 165954653 181

def splitValue : ℕ → ProfileRatInterval
  | 0 => ball (-95164688989595017670332524444854613419911172141) 157 668748765 184
  | 1 => ball (-8716256403812218565372770435800195560748815191) 157 670341023 184
  | 2 => ball 227259931457179872734712585063652084146047002569 159 855280955 184
  | 3 => ball 20002869274760292274874519691868186369400589291 157 23117845 179
  | 4 => ball 19513697787622354812817776451168447095614740953 159 700904493 184
  | 5 => ball (-8342912828200361925055098321421596801434590531) 159 81373377 181
  | 6 => ball 5407277621816002199611623977793676164818116813 159 692442835 184
  | 7 => ball (-755441193181365497002225805111235487803340217) 158 688423399 184
  | 8 => ball 968625887808645503420322701419310310971607003 158 690415775 184
  | _ => ball 105235447026501806136852278629889856150137215 158 86176909 181

def bracket : ℕ → ProfileRatInterval
  | 0 => ball 19395 15 738197505 41
  | 1 => ball 1302134699425 41 540964993 48
  | 2 => ball 5333542272260963 53 1034731521 67
  | 3 => ball 3002517373739597447200079044329 102 785070707 106
  | 4 => ball 432708356017506922727726523965221136837238779685 159 603979777 185
  | _ => ball 432708356017506922727726523965221136837238779685 159 939524097 186

def residual : ℕ → ProfileRatInterval
  | 0 => ball (-325440690920249908746780653947336194567443945) 158 344459129 183
  | 1 => ball 415105682808400472175664402037335295229557 159 177819045 182
  | 2 => ball 157054267472822737915788344142832447 159 711275919 184
  | 3 => ball 5628647186036786368673 157 208956955 182
  | _ => ball 0 0 778746033 184

def curvature : ℕ → ProfileRatInterval
  | 0 => ball 15069310189 32 912617001 35
  | 1 => ball 471469427 27 669784065 42
  | 2 => ball 64798215473755233193 64 640513897 60
  | 3 => ball 142492782745016360697345887461649 105 242985107 98
  | 4 => ball 1283460886546881448362723907718428738314390920365 158 439776583 178
  | _ => ball 1283460886546881448362723907718428738314390920365 158 356693853 178

theorem bisection : BisectionCheck ProfileRoot.v A B left right splitValue 10 (bracket 0) := by
  decide +kernel

theorem step (i : ℕ) (hi : i < 6) :
    IsProfileNewtonTest ProfileRoot.v.real A.real B.real (residual i).real (curvature i).real
      (bracket i).real.fst (bracket i).real.snd (bracket (i + 1)).real.fst
      (bracket (i + 1)).real.snd := by
  apply NewtonCheck.test
  interval_cases i <;> decide +kernel

theorem isolation (ha : IsCosineRoot a) :
    IsProfileEntryIsolation (profileTime a 0) ProfileRoot.v.real A.real B.real
      (fun i => (splitValue i).real) (fun i => (bracket i).real.fst)
      (fun i => (bracket i).real.snd) := by
  obtain ⟨hc, hs⟩ := products ha
  exact bisection.isolate (R := bracket) rfl hc hs (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_, _, step i hi⟩)

theorem initial (ha : IsCosineRoot a) :
    odeP profileRef (r0_of a) (profileRef * cos (r0_of a) - 1) ∈ (bracket 6).real := by
  have h := (isolation ha).mapsTo (ProfileRoot.initialV ha)
  rw [profileTime_zero] at h
  exact h

theorem entryWidth : (bracket 6).real.snd - (bracket 6).real.fst ≤ 0.024 := by
  have h : (bracket 6).snd - (bracket 6).fst ≤ 24 / 1000 := by decide +kernel
  rw [show (0.024 : ℝ) = 24 / 1000 by norm_num]
  simpa only [real, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

end DelaunayDirect.EndRegions.ProfileFirstEntry
