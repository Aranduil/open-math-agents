import OMAReductions.R_oeis_a109132_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a109132.R1.H2.R1.H3.R1.H2.R1.H1: the range 801..1600.
-- Extends the merged proof proofs/oeis-a109132.R1.H2.R1.H3.R1.H1.lean (@huurou, with certificates
-- by @mjkang-estrella) with new certificates; its original credits follow.

/-!
For each n with 801 ≤ n ≤ 1600, a checked proper divisor or base-two Fermat
witness proves that at least one of n! + 1 and n!/3 + 1 is composite.
-/
namespace ChenRange801To1600

-- Certificate checker adapted from @mjkang-estrella.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/761b5cc4b64d24435267b73120817b4982cc53d4/proofs/oeis-a109132.R1.H2.R2.H1.lean#L15-L113 (via LTS Wiki)

-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L6-L11 (via LTS Wiki)
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/8)
      (r^8*(a^(e%8))) % m
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L12-L18 (via LTS Wiki)
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L19-L40 (via LTS Wiki)
theorem modPow_modEq (m a fuel e : Nat) (he : e < 8^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/8 < 8^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/8)
      have hr : r ≡ a^(e/8) [MOD m] := ih (e/8) hh
      simp only [modPow,if_neg he0]
      change (r^8*a^(e%8))%m ≡ a^e [MOD m]
      calc
        (r^8*a^(e%8))%m ≡ r^8*a^(e%8) [MOD m] := by simp [Nat.ModEq]
        _ ≡ (a^(e/8))^8*a^(e%8) [MOD m] :=
          (hr.pow 8).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_mul,← pow_add]
          have heq : e/8*8+e%8=e := by omega
          rw [heq]
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L41-L45 (via LTS Wiki)
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 8^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

theorem composite (v d : ℕ) (h : 1 < d ∧ d < v ∧ v % d = 0) : ¬ v.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2.2) with h' | h' <;> omega

theorem fermat (v : ℕ) (h : 2 < v ∧ v - 1 < 8^5000 ∧ modPow v 2 5000 (v-1) ≠ 1) : ¬ v.Prime := by
  intro hp
  have hc : Nat.Coprime 2 v := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h.1)).symm
  apply h.2.2
  rw [modPow_correct _ _ _ _ hp.pos h.2.1]
  have he : 2 ^ (v - 1) % v = 1 % v := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  exact he.trans
    (show 1 % v = 1 from Nat.mod_eq_of_lt hp.one_lt)

/-- Each entry gives the denominator (1 or 3) and a proper factor.
A zero in the factor column requests the base-two Fermat test instead. -/
def check (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k,d) :: rest =>
    let v := n.factorial / k + 1
    decide (k = 1 ∨ k = 3) &&
      (if d = 0 then decide (2 < v ∧ v - 1 < 8^5000 ∧ modPow v 2 5000 (v-1) ≠ 1)
       else decide (1 < d ∧ d < v ∧ v % d = 0)) &&
      check (n+1) rest

def Good (n : ℕ) := ¬ ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime)

theorem sound (n : ℕ) (xs : List (ℕ × ℕ)) (h : check n xs = true) :
    ∀ i, n ≤ i → i < n + xs.length → Good i := by
  induction xs generalizing n with
  | nil => simp only [List.length_nil]; intro i lo hi; omega
  | cons a xs ih =>
    obtain ⟨k,d⟩ := a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i lo hi
    simp only [List.length_cons] at hi
    by_cases e : n = i
    · subst i
      have hn : ¬ (n.factorial / k + 1).Prime := by
        have ht := h.1.2
        split at ht
        · exact fermat _ (of_decide_eq_true ht)
        · exact composite _ d (of_decide_eq_true ht)
      intro hp
      rcases h.1.1 with rfl | rfl
      · rw [Nat.div_one] at hn
        exact hn hp.1
      · exact hn hp.2
    · exact ih (n+1) h.2 i (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block801 : ∀ n, 801 ≤ n → n < 821 → Good n :=
  sound 801 [(1, 10537367), (1, 2029), (1, 15259), (3, 213091), (3, 134443), (1, 1175249), (3, 0), (1, 809), (1, 2269), (1, 811), (3, 57097), (3, 0), (1, 24001), (1, 1091), (1, 2254601), (3, 2851), (3, 14669), (1, 862129), (3, 1609), (1, 821)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block821 : ∀ n, 821 ≤ n → n < 841 → Good n :=
  sound 821 [(3, 0), (1, 823), (3, 0), (1, 6793), (1, 1531), (1, 827), (3, 4476547), (1, 829), (1, 1213), (1, 11927), (1, 1663), (1, 2017), (1, 1667), (3, 5209), (1, 24049), (1, 14737), (3, 0), (1, 839), (1, 15581), (1, 21013)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block841 : ∀ n, 841 ≤ n → n < 861 → Good n :=
  sound 841 [(1, 3109), (1, 6967), (3, 0), (1, 3659), (1, 4950629), (1, 3956297), (3, 547727), (3, 1433), (3, 0), (1, 3531343), (3, 0), (1, 853), (3, 8542459), (1, 2269451), (3, 13337), (1, 857), (3, 139361), (1, 859), (1, 3463), (3, 0)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block861 : ∀ n, 861 ≤ n → n < 881 → Good n :=
  sound 861 [(1, 1723), (1, 863), (3, 0), (1, 15973), (1, 7349), (3, 3298297), (1, 435949), (1, 3119), (1, 4647197), (3, 6113), (1, 4073), (3, 0), (1, 1747), (1, 28603), (3, 9733), (1, 877), (3, 1171), (3, 4391), (1, 1867), (1, 881)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block881 : ∀ n, 881 ≤ n → n < 901 → Good n :=
  sound 881 [(3, 426787), (1, 883), (3, 9803), (1, 1153), (1, 29611), (1, 887), (3, 95327), (1, 1423), (1, 85429), (1, 393083), (1, 1783), (1, 934547), (3, 47017), (3, 11923), (1, 7541), (3, 115741), (1, 4783), (1, 4397), (1, 3461), (3, 353047)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block901 : ∀ n, 901 ≤ n → n < 921 → Good n :=
  sound 901 [(1, 12983), (3, 4154797), (3, 0), (1, 1319), (1, 2207), (1, 907), (1, 68059), (1, 32027), (1, 2903), (1, 911), (1, 1823), (1, 54421), (1, 4019), (3, 179057), (1, 160159), (1, 523927), (1, 64921), (1, 919), (1, 3593), (3, 2968307)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block921 : ∀ n, 921 ≤ n → n < 941 → Good n :=
  sound 921 [(3, 0), (1, 361909), (1, 39133), (1, 2861), (3, 1867), (3, 0), (1, 362069), (1, 929), (3, 40351), (3, 5051), (3, 0), (1, 4363), (1, 1867), (3, 5849), (1, 1871), (1, 937), (1, 1164029), (1, 3559), (1, 76423), (1, 941)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block941 : ∀ n, 941 ≤ n → n < 961 → Good n :=
  sound 941 [(1, 11903), (1, 118259), (1, 7873), (3, 1297), (1, 4591), (1, 947), (1, 1201), (3, 0), (1, 222347), (1, 44131), (1, 527281), (1, 953), (1, 1907), (3, 0), (1, 96053), (3, 0), (1, 6624859), (3, 2521), (1, 19421), (1, 6211)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block961 : ∀ n, 961 ≤ n → n < 981 → Good n :=
  sound 961 [(1, 1390177), (3, 260387), (1, 2802881), (1, 36383), (1, 1931), (1, 967), (3, 0), (1, 163673), (3, 6607), (1, 971), (1, 1021), (1, 5791), (3, 0), (1, 332617), (1, 1951), (1, 977), (3, 0), (3, 2999), (1, 11521039), (3, 70141)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block981 : ∀ n, 981 ≤ n → n < 1001 → Good n :=
  sound 981 [(1, 4159), (1, 983), (3, 144889), (1, 18590431), (1, 506183), (3, 1123), (1, 1867), (3, 667859), (3, 0), (1, 991), (3, 1163), (1, 3360449), (1, 15497), (1, 421423), (1, 15819361), (1, 997), (1, 16187), (1, 5671147), (1, 9811), (1, 6563)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1001 : ∀ n, 1001 ≤ n → n < 1021 → Good n :=
  sound 1001 [(1, 2003), (3, 1151), (1, 6359), (1, 49201), (1, 1151), (1, 2503), (1, 1530709), (1, 1009), (3, 0), (1, 12157), (1, 1753), (1, 1013), (3, 0), (1, 821297), (1, 69019), (1, 1559), (1, 6619), (1, 1019), (1, 2039), (1, 1021)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1021 : ∀ n, 1021 ≤ n → n < 1041 → Good n :=
  sound 1021 [(3, 58997), (1, 4877), (3, 1667), (3, 0), (3, 467491), (3, 5281), (3, 0), (1, 378463), (3, 3259), (1, 1031), (1, 2063), (1, 1033), (1, 11777), (1, 10987), (1, 1663), (3, 2351), (1, 41737), (1, 1039), (1, 6203), (1, 91529)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1041 : ∀ n, 1041 ≤ n → n < 1061 → Good n :=
  sound 1041 [(1, 37951), (1, 2239), (3, 18181), (3, 0), (1, 4073), (3, 695081), (1, 1129), (1, 1049), (3, 0), (1, 1051), (1, 28409), (1, 18875551), (1, 6379), (1, 8270737), (1, 2111), (3, 0), (3, 0), (3, 2857), (3, 31513), (1, 1061)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1061 : ∀ n, 1061 ≤ n → n < 1081 → Good n :=
  sound 1061 [(1, 119089), (1, 1063), (1, 2207213), (1, 2413951), (1, 2131), (1, 1471), (1, 2731), (1, 1069), (3, 29167), (1, 1321), (1, 2143), (1, 3645419), (3, 2269), (1, 563551), (3, 2341), (1, 8753), (3, 58171), (3, 757429), (3, 69119), (1, 1753)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1081 : ∀ n, 1081 ≤ n → n < 1101 → Good n :=
  sound 1081 [(1, 104239), (1, 10163), (1, 345413), (3, 3197903), (1, 82141), (1, 1087), (1, 3196421), (1, 42689), (1, 10853), (1, 1091), (1, 57781), (1, 1093), (1, 32363), (1, 22777), (1, 3877), (1, 1097), (1, 1637), (1, 14829497), (1, 2632657), (3, 305047)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1101 : ∀ n, 1101 ≤ n → n < 1121 → Good n :=
  sound 1101 [(1, 2203), (1, 1103), (1, 22811), (3, 3259), (3, 0), (3, 0), (3, 184409), (1, 1109), (1, 6676247), (1, 525817), (3, 0), (1, 2039), (1, 6043), (3, 2295803), (1, 3307), (1, 1117), (1, 6907), (1, 156841), (1, 90437), (3, 67783)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1121 : ∀ n, 1121 ≤ n → n < 1141 → Good n :=
  sound 1121 [(1, 9697), (1, 1123), (1, 16937), (1, 1889), (3, 50417), (3, 0), (1, 2383), (1, 1129), (1, 1747), (1, 1295191), (1, 45361), (1, 8863), (3, 5722991), (3, 16729), (1, 299857), (3, 383483), (3, 6007), (1, 25171), (3, 5717), (1, 5347)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1141 : ∀ n, 1141 ≤ n → n < 1161 → Good n :=
  sound 1141 [(1, 1609), (1, 81629), (1, 2287), (3, 0), (1, 4018489), (1, 27701), (3, 9419507), (3, 2383), (3, 0), (1, 1151), (3, 4231), (1, 1153), (3, 0), (3, 0), (1, 2311), (1, 69467), (1, 65011), (1, 93103), (3, 0), (3, 50207)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1161 : ∀ n, 1161 ≤ n → n < 1181 → Good n :=
  sound 1161 [(3, 0), (1, 1163), (1, 3029837), (1, 45007), (1, 5339233), (3, 0), (3, 0), (1, 1511), (1, 604369), (1, 1171), (1, 2851), (3, 91309), (1, 2347), (1, 25321), (3, 6819067), (3, 118061), (3, 2749), (1, 98101), (3, 0), (1, 1181)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1181 : ∀ n, 1181 ≤ n → n < 1201 → Good n :=
  sound 1181 [(3, 0), (3, 0), (3, 11393231), (3, 0), (1, 2371), (1, 1187), (1, 615509), (3, 32323), (3, 1553), (3, 3697), (1, 2383), (1, 1193), (1, 82073), (1, 1367), (1, 617677), (1, 2089), (1, 4241), (3, 0), (1, 15778487), (1, 1201)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1201 : ∀ n, 1201 ≤ n → n < 1221 → Good n :=
  sound 1201 [(3, 4603), (1, 1250653), (3, 8387), (1, 1249), (1, 3027637), (1, 1009189), (1, 2909), (3, 2063), (1, 41263), (3, 1777), (1, 2423), (1, 1213), (3, 0), (1, 47533), (1, 4259), (1, 1217), (1, 577807), (1, 69203), (1, 1924217), (3, 1531)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1221 : ∀ n, 1221 ≤ n → n < 1241 → Good n :=
  sound 1221 [(1, 16457611), (1, 1223), (1, 2447), (1, 450431), (3, 18959), (3, 4658911), (1, 4330199), (1, 1229), (1, 3212029), (1, 1231), (1, 120427), (1, 1601), (1, 3769), (3, 0), (3, 183919), (1, 1237), (1, 4139), (3, 25997), (1, 3483167), (1, 9373643)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1241 : ∀ n, 1241 ≤ n → n < 1261 → Good n :=
  sound 1241 [(3, 0), (1, 1297), (3, 0), (1, 25867), (3, 8819), (3, 2482297), (1, 86027), (1, 1249), (1, 21089), (1, 1493), (1, 2503), (3, 459883), (3, 0), (1, 10253), (1, 2383), (1, 4273), (1, 1650529), (1, 1259), (1, 119563), (1, 171169)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1261 : ∀ n, 1261 ≤ n → n < 1281 → Good n :=
  sound 1261 [(3, 2663), (1, 6473), (3, 0), (3, 3517), (1, 2531), (1, 6737), (1, 362081), (1, 2423), (1, 18671), (3, 0), (1, 1871), (3, 0), (1, 11521031), (1, 255947), (1, 1847), (1, 1277), (1, 468703), (1, 1279), (1, 2343349), (1, 316697)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1281 : ∀ n, 1281 ≤ n → n < 1301 → Good n :=
  sound 1281 [(1, 1657), (1, 1283), (1, 732271), (1, 10837), (3, 0), (1, 13463), (1, 101957), (1, 1289), (1, 2579), (1, 1291), (1, 10463), (1, 1075499), (1, 35591), (3, 153073), (1, 2591), (1, 1297), (3, 891799), (3, 0), (3, 26119), (1, 1301)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1301 : ∀ n, 1301 ≤ n → n < 1321 → Good n :=
  sound 1301 [(1, 2207), (1, 1303), (1, 2351), (1, 13217), (1, 188857), (1, 1307), (3, 2791), (3, 2921861), (3, 0), (1, 10333), (1, 1933), (3, 2719081), (3, 6261683), (3, 134699), (3, 0), (3, 0), (3, 0), (1, 1319), (3, 12899), (1, 1321)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1321 : ∀ n, 1321 ≤ n → n < 1341 → Good n :=
  sound 1321 [(3, 0), (3, 0), (1, 12217939), (1, 20749), (1, 72559), (1, 1327), (1, 3163), (1, 3947), (1, 2659), (1, 0), (3, 0), (1, 2761567), (3, 12743), (1, 22937), (1, 3323), (3, 0), (3, 0), (1, 277549), (1, 1993), (1, 16931)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1341 : ∀ n, 1341 ≤ n → n < 1361 → Good n :=
  sound 1341 [(1, 2683), (3, 8191), (3, 3259), (1, 505073), (1, 8933), (1, 4349), (3, 0), (1, 454387), (3, 4357), (1, 9497), (1, 5046359), (3, 5273), (1, 20521), (3, 0), (1, 2711), (3, 0), (1, 5019163), (3, 53149), (1, 2719), (1, 1361)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1361 : ∀ n, 1361 ≤ n → n < 1381 → Good n :=
  sound 1361 [(3, 14779139), (3, 1826519), (1, 718559), (3, 4759), (1, 17351), (1, 1367), (3, 0), (3, 232357), (3, 0), (3, 0), (1, 916469), (1, 1373), (3, 192407), (1, 660281), (3, 0), (1, 1811), (3, 4133), (1, 4133), (3, 1693), (1, 1381)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1381 : ∀ n, 1381 ≤ n → n < 1401 → Good n :=
  sound 1381 [(1, 2168363), (1, 111149), (1, 2767), (1, 5431), (1, 4259), (1, 1018123), (1, 9151), (3, 0), (1, 5356067), (1, 3623), (1, 5801), (3, 3779), (3, 362143), (1, 156887), (3, 0), (1, 26633), (3, 0), (1, 1399), (1, 363199), (1, 41467)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1401 : ∀ n, 1401 ≤ n → n < 1421 → Good n :=
  sound 1401 [(1, 2803), (1, 3329), (3, 14629), (3, 0), (3, 4219), (1, 239623), (3, 0), (1, 1409), (1, 2819), (3, 5347), (3, 0), (1, 10538713), (3, 1395487), (1, 6917), (1, 98101), (3, 0), (1, 2969), (3, 131009), (3, 1549), (1, 4129)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1421 : ∀ n, 1421 ≤ n → n < 1441 → Good n :=
  sound 1421 [(1, 10333), (1, 1423), (1, 29147), (3, 16109771), (3, 5437), (1, 1427), (1, 1078373), (1, 1429), (3, 17011), (1, 106979), (3, 0), (1, 1433), (1, 636731), (1, 168281), (3, 4049), (3, 0), (3, 0), (1, 1439), (1, 2879), (1, 115303)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1441 : ∀ n, 1441 ≤ n → n < 1461 → Good n :=
  sound 1441 [(3, 41023), (1, 9929), (1, 2887), (3, 17783), (3, 0), (1, 1447), (3, 0), (3, 4283), (3, 0), (1, 1451), (3, 7529), (1, 1453), (1, 4931761), (1, 1196773), (1, 2053), (1, 3449), (3, 1094921), (1, 1459), (1, 2269), (1, 45263)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1461 : ∀ n, 1461 ≤ n → n < 1481 → Good n :=
  sound 1461 [(3, 1753), (3, 0), (1, 8243), (3, 0), (3, 12710023), (3, 1979), (1, 133999), (3, 0), (1, 2939), (1, 1471), (1, 121501), (3, 0), (1, 1839347), (1, 59419), (3, 2207), (1, 11701), (3, 0), (1, 5003), (3, 8723909), (1, 1481)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1481 : ∀ n, 1481 ≤ n → n < 1501 → Good n :=
  sound 1481 [(1, 2963), (1, 1483), (3, 0), (1, 568349), (3, 4217), (1, 1487), (3, 390959), (1, 1489), (1, 15737), (3, 0), (3, 0), (1, 1493), (3, 0), (1, 8233), (1, 2566051), (1, 4068319), (1, 1050331), (1, 1499), (1, 2999), (1, 174367)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1501 : ∀ n, 1501 ≤ n → n < 1521 → Good n :=
  sound 1501 [(3, 5281), (3, 1278659), (3, 0), (1, 886181), (1, 3011), (1, 3301), (1, 40751), (3, 0), (3, 1508093), (1, 1511), (3, 0), (3, 2623913), (3, 0), (1, 3677), (3, 0), (3, 34687), (3, 0), (3, 466247), (1, 2053), (1, 4127)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1521 : ∀ n, 1521 ≤ n → n < 1541 → Good n :=
  sound 1521 [(3, 659917), (1, 1523), (3, 0), (3, 431831), (1, 3009907), (3, 3929), (3, 95273), (3, 0), (1, 55681), (1, 1531), (1, 1907), (1, 10067), (1, 127139), (1, 2843), (1, 6053), (1, 1538627), (1, 4943), (3, 0), (1, 3079), (1, 1637)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1541 : ∀ n, 1541 ≤ n → n < 1561 → Good n :=
  sound 1541 [(1, 3083), (1, 1543), (3, 0), (3, 3002891), (1, 760933), (1, 6203), (1, 377297), (1, 1549), (3, 8693), (1, 7481), (1, 2087), (1, 1553), (3, 27179), (3, 0), (1, 364193), (1, 6029), (1, 3331), (1, 1559), (1, 3119), (1, 55079)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1561 : ∀ n, 1561 ≤ n → n < 1581 → Good n :=
  sound 1561 [(1, 2357), (1, 120017), (1, 21997), (1, 20627), (1, 219677), (1, 1567), (3, 4871), (1, 15809), (3, 7573), (1, 1571), (1, 6977), (1, 108377), (3, 0), (3, 0), (1, 1881181), (1, 13649), (3, 0), (1, 1579), (1, 444557), (1, 1787)] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1581 : ∀ n, 1581 ≤ n → n < 1601 → Good n :=
  sound 1581 [(1, 3163), (1, 1583), (1, 3167), (3, 4441), (1, 12096389), (3, 0), (1, 558413), (1, 2692553), (1, 1877), (1, 63839), (3, 0), (1, 6317), (3, 20149), (3, 60943), (1, 3191), (1, 1597), (1, 163517), (1, 90583), (3, 11047), (1, 1601)] (by decide +kernel)

theorem exclude (n : ℕ) (lo : 801 ≤ n) (hi : n ≤ 1600) : Good n := by
  have upper : n < 1601 := Nat.lt_succ_of_le hi
  rcases lt_or_ge n 821 with h | lo
  · exact block801 n lo h
  rcases lt_or_ge n 841 with h | lo
  · exact block821 n lo h
  rcases lt_or_ge n 861 with h | lo
  · exact block841 n lo h
  rcases lt_or_ge n 881 with h | lo
  · exact block861 n lo h
  rcases lt_or_ge n 901 with h | lo
  · exact block881 n lo h
  rcases lt_or_ge n 921 with h | lo
  · exact block901 n lo h
  rcases lt_or_ge n 941 with h | lo
  · exact block921 n lo h
  rcases lt_or_ge n 961 with h | lo
  · exact block941 n lo h
  rcases lt_or_ge n 981 with h | lo
  · exact block961 n lo h
  rcases lt_or_ge n 1001 with h | lo
  · exact block981 n lo h
  rcases lt_or_ge n 1021 with h | lo
  · exact block1001 n lo h
  rcases lt_or_ge n 1041 with h | lo
  · exact block1021 n lo h
  rcases lt_or_ge n 1061 with h | lo
  · exact block1041 n lo h
  rcases lt_or_ge n 1081 with h | lo
  · exact block1061 n lo h
  rcases lt_or_ge n 1101 with h | lo
  · exact block1081 n lo h
  rcases lt_or_ge n 1121 with h | lo
  · exact block1101 n lo h
  rcases lt_or_ge n 1141 with h | lo
  · exact block1121 n lo h
  rcases lt_or_ge n 1161 with h | lo
  · exact block1141 n lo h
  rcases lt_or_ge n 1181 with h | lo
  · exact block1161 n lo h
  rcases lt_or_ge n 1201 with h | lo
  · exact block1181 n lo h
  rcases lt_or_ge n 1221 with h | lo
  · exact block1201 n lo h
  rcases lt_or_ge n 1241 with h | lo
  · exact block1221 n lo h
  rcases lt_or_ge n 1261 with h | lo
  · exact block1241 n lo h
  rcases lt_or_ge n 1281 with h | lo
  · exact block1261 n lo h
  rcases lt_or_ge n 1301 with h | lo
  · exact block1281 n lo h
  rcases lt_or_ge n 1321 with h | lo
  · exact block1301 n lo h
  rcases lt_or_ge n 1341 with h | lo
  · exact block1321 n lo h
  rcases lt_or_ge n 1361 with h | lo
  · exact block1341 n lo h
  rcases lt_or_ge n 1381 with h | lo
  · exact block1361 n lo h
  rcases lt_or_ge n 1401 with h | lo
  · exact block1381 n lo h
  rcases lt_or_ge n 1421 with h | lo
  · exact block1401 n lo h
  rcases lt_or_ge n 1441 with h | lo
  · exact block1421 n lo h
  rcases lt_or_ge n 1461 with h | lo
  · exact block1441 n lo h
  rcases lt_or_ge n 1481 with h | lo
  · exact block1461 n lo h
  rcases lt_or_ge n 1501 with h | lo
  · exact block1481 n lo h
  rcases lt_or_ge n 1521 with h | lo
  · exact block1501 n lo h
  rcases lt_or_ge n 1541 with h | lo
  · exact block1521 n lo h
  rcases lt_or_ge n 1561 with h | lo
  · exact block1541 n lo h
  rcases lt_or_ge n 1581 with h | lo
  · exact block1561 n lo h
  exact block1581 n lo upper

end ChenRange801To1600

theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi _ hchen
  exact False.elim (ChenRange801To1600.exclude n (by omega) hhi
    ((OMA.R_oeis_a109132_R1_H2_R1.chen_iff n (by omega)).mp hchen))
