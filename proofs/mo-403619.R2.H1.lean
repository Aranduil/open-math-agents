import OMAReductions.R_mo_403619_R2
/-!
Credit: qtyan0721, AI-assisted.
A finite certificate up to 3^14. Repeatedly peel off the radical of n.
Every next radical divides the previous one. Check every resulting chain.
Only 102 odd entries are needed. The even condition is a one-sided test
using four residue masks. Soundness of both tables and the separation of
every coprime odd pair are independently checked by kernel reduction.
-/
namespace MO403619Finite
open OMA.S_mo_403619

theorem rad_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ rad n := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hd : n.minFac ∣ rad n :=
    Finset.dvd_prod_of_mem (fun p => p) (hp.mem_primeFactors (Nat.minFac_dvd n) (by omega))
  have hr : 0 < rad n :=
    Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  exact hp.two_le.trans (Nat.le_of_dvd hr hd)

theorem rad_down {n m : ℕ} (hn : 0 < n) (hd : m ∣ n) : rad m ∣ rad n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn.ne')

def branch (test : ℕ → Bool) (B low : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, u, prev =>
    (decide (u < low) || test u) &&
      (List.range (prev+1)).all (fun d =>
        if 2 ≤ d ∧ prev % d = 0 ∧ u*d ≤ B then branch test B low fuel (u*d) d
        else true)

theorem branch_sound {test : ℕ → Bool} {B low fuel u prev m : ℕ}
    (ok : branch test B low fuel u prev = true) (small : m < 2^fuel)
    (hu : 0 < u) (hp : 0 < prev) (hd : rad m ∣ prev)
    (hm : 0 < m) (hl : low ≤ u*m) (hb : u*m ≤ B) : test (u*m) = true := by
  induction fuel generalizing u prev m with
  | zero => simp at small; omega
  | succ fuel ih =>
    rw [branch, Bool.and_eq_true, List.all_eq_true] at ok
    by_cases h : m=1
    · subst m
      simp only [mul_one] at hl ⊢
      simpa [not_lt.mpr hl] using ok.1
    let d := rad m
    have hd2 : 2 ≤ d := rad_two (by omega)
    have hd0 : 0 < d := by omega
    have hdle : d ≤ prev := Nat.le_of_dvd hp hd
    obtain ⟨t,ht⟩ : d ∣ m := Nat.prod_primeFactors_dvd m
    have ht0 : 0 < t := by by_contra! hh; simp [show t=0 by omega] at ht; omega
    have hdiv : rad t ∣ d := rad_down hm (by rw [ht]; exact dvd_mul_left _ _)
    have hsmall : t < 2^fuel := by
      by_contra! hh
      have hgt := Nat.mul_le_mul hd2 hh
      rw [pow_succ',ht] at small
      omega
    have hud : u*d ≤ B := by
      have h1 : u*d ≤ u*m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
      exact h1.trans hb
    have sub := ok.2 d (List.mem_range.mpr (by omega))
    rw [if_pos ⟨hd2,Nat.mod_eq_zero_of_dvd hd,hud⟩] at sub
    have eq : u*m = u*d*t := by rw [ht, mul_assoc]
    rw [eq] at hl hb ⊢
    exact ih sub hsmall (Nat.mul_pos hu hd0) hd0 hdiv ht0 hl hb

def covers (test : ℕ → Bool) (B T fuel : ℕ) : Bool :=
  (List.range (T+1)).all fun r =>
    if 2 ≤ r then branch test B (r^4) fuel r r else true

theorem cover_sound {test : ℕ → Bool} {B T fuel n : ℕ}
    (ok : covers test B T fuel = true) (hB : B < (T+1)^4) (hf : B < 2^fuel)
    (hn : 2 ≤ n) (hb : n ≤ B) (h : rad n ^ 4 ≤ n) : test n = true := by
  have hrt : rad n < T+1 := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    ((h.trans hb).trans_lt hB)
  have hr := rad_two hn
  unfold covers at ok
  have sub := List.all_eq_true.mp ok (rad n) (List.mem_range.mpr hrt)
  rw [if_pos hr] at sub
  obtain ⟨m,hm⟩ : rad n ∣ n := Nat.prod_primeFactors_dvd n
  have hmn : m ∣ n := Dvd.intro_left _ hm.symm
  have hp : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
  have ht := (Nat.le_of_dvd (show 0 < n by omega) hmn).trans_lt (hb.trans_lt hf)
  have hh := rad_down (show 0 < n by omega) hmn
  exact hm.symm ▸ branch_sound sub ht (by omega) (by omega) hh hp (hm ▸ h) (hm ▸ hb)

def oddTable : List ℕ := [81, 243, 625, 729, 2187, 2401, 3125, 6561, 14641, 15625, 16807, 19683, 28561, 50625, 54675, 59049, 78125, 83521, 84375, 91125, 98415, 117649, 130321, 140625, 151875, 161051, 164025, 177147, 194481, 234375, 250047, 253125, 273375, 279841, 295245, 321489, 352947, 371293, 390625, 413343, 421875, 453789, 455625, 492075, 531441, 583443, 703125, 707281, 750141, 759375, 820125, 823543, 885735, 923521, 964467, 1058841, 1171875, 1185921, 1240029, 1265625, 1361367, 1366875, 1419857, 1449459, 1476225, 1500625, 1594323, 1750329, 1771561, 1874161, 1948617, 1953125, 2100875, 2109375, 2250423, 2278125, 2313441, 2381643, 2460375, 2470629, 2476099, 2657205, 2734375, 2825761, 2893401, 2910897, 2941225, 3176523, 3326427, 3341637, 3418801, 3515625, 3557763, 3720087, 3796875, 3828125, 4084101, 4100625, 4117715, 4348377, 4428675, 4782969]
def maybeEven (n : ℕ) : Bool :=
  (((0x10000008100000020104102000800200000030440100810800201000020000102080000004000020008044028840022008820010000002180000004000100000000821000040041040014110010000000000000d04004090802020000080000020400402470010010009000044000000200a4000100000000000048001080c0400000100000304a10850010000800100900100800100098009000001080000080000000000000000008200108100308000684080002110308100000002040040020000000180000080002001a04404080100000001000d8000000080010100000000402500467080040010084001410000000001010080009000001449020412840080300000000481010404010040000a20080a008000004100400182010101080200184100000012084000001000020b04101008000008040000020103100010521040000004100101000010002000000000004104000000100310000080000300040000a2010001010000010088083028020008110000110004006103c00040800010210800000000000010101000010002080080003440000a00014084c4a0024110040000000920004100000102020141100100040000400102090a084041000000000401000000c8000182a00802000100900000184102008101008900002100088100000104004980010100100100120901104104114905d248 : ℕ) >>> (n % 4093)) &&& 1 == 1) &&
  (((0x400010000002000000000010000000000080000010000400000090000000000000000004000000000002810000402000000000000041400010082000000080410010000000000000400010001600011001000000080100010088402000000002100080000010000400001080000000020062010040002000000491010000000000080000002000400054000400010000400010000002004040012000000026810004002031000020010100000000080000200000402010204802100080000000080000000080010000090c000100002020000010020000000000300800020100004000100084000080004020100604000100050000100814030170000000100000000100000000100800000000000088000004020000000262101000024100000020101001060000404020000010001300800000000204600000944000000000020182884000100002204000880080040004000100000020102010000000000004000804000001008001100004060100800030108002080101867000101800000110100080000804000110004000110880221001014010001a001a00040040205000100204018040001010002001109004005000040011000040b0010805100000805020140010461010104820101008424110004108100804021040d00030181291120110225020100812201101501130101014721111b15577e : ℕ) >>> (n % 4095)) &&& 1 == 1) &&
  (((0x1fbaaa36222039a0202130202a82201120002008281020007320302030612c08200080002002020022000840202000403a20610029002000280024082380020020000203200441002c000020201014003020041006008020201428500010900023206000a00800002208000020000c002200004020800000212a0000022024003140000000200029200000808100800022a4000101010080000001010080400108000000100029020001000000000010001008800000000000004b801800008000082010040000020220004000000002002400000000000100000001000010001200140000009000004200102000000004410200008000000020005810a000401d01801400500001400000043410020800000000000200021004000001002400000040a04800011810090804000301100400000000080008000200000400000812000000400404000000444020010020008010080040000101001000000410010000080002020000000004000100001000080010020b00000a400002008301021441830120008800008400001000000000202005000080410c000000000000200000208c000800400000020804100000410001000000000000010040020100041a0442000880200000004012480000004000c040000009002000000000020040908080000021200000120004000000001000204001008a0010020001118090000 : ℕ) >>> (n % 4097)) &&& 1 == 1) &&
  (((0x124920920920820801924800c00800840002920820840000b000108000209120408000108208008008008021001001808a080000020080000000080083030a100000801000000000804800800001804058800000d10001021080824004020010848004810030000000081000800200440801000004000000840a000a000102001410044080000280000000000400000480081081400081014001004a810020002280800001002000a20200000002002000008100800924000000000810000008822010000020800620004a808001001000000090020c01008200000800002800108001008002000000201000001000008068808980000018000000020148000012610400052020008010008010188210201008000400510400200000000004408401000002008042300024049002080310084100001000c08002400008500000180a8000800000000000420440520000810804000000000100040048000110000010000090200040800100800800400000000000001001a00204c0000000160890490c000300100101000850800000080800080220888000d0200102000003000008000100018302042800000082004080081002004000400000018408a00018120800104403010000000000100400040000084000000000000002020004800010002800800000800102000000001280110010000400000014020800100010000 : ℕ) >>> (n % 4099)) &&& 1 == 1)

def test (n : ℕ) : Bool := if n%2 = 1 then oddTable.contains n else maybeEven n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem inclusion : covers test 4782969 46 23 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem separate : (oddTable.all fun x => oddTable.all fun y =>
    if x < y ∧ Nat.gcd x y = 1 then !maybeEven (y-x) && !maybeEven (y+x)
    else true) = true := by decide +kernel

theorem tested {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 4782969) (ht : rad n ^ 4 ≤ n) :
    test n = true :=
  cover_sound inclusion (by decide) (by decide) hn hb ht

theorem oddIn {n : ℕ} (ht : test n = true) (ho : n%2 = 1) : n ∈ oddTable := by
  simpa [test, ho, List.contains_iff_mem] using ht

theorem evenIn {n : ℕ} (ht : test n = true) (ho : n%2 = 0) : maybeEven n = true := by
  simpa [test,ho] using ht

theorem ruleOut {x y : ℕ} (hx : test x = true) (hy : test y = true)
    (ox : x%2=1) (oy : y%2=1) (lt : x<y) (hc : x.Coprime y) :
    maybeEven (y-x) = false ∧ maybeEven (y+x) = false := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp separate x (oddIn hx ox)) y (oddIn hy oy)
  rw [if_pos ⟨lt,hc.gcd_eq_one⟩] at t
  simpa using t

theorem no_small {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (he : a+b=c)
    (hg : Nat.Coprime a b) (hc : c ≤ 4782969)
    (h : rad a ^ 4 ≤ a ∧ rad b ^ 4 ≤ b ∧ rad c ^ 4 ≤ c) : False := by
  have ta := tested ha (by omega) h.1
  have tb := tested hb (by omega) h.2.1
  have tc := tested (by omega) hc h.2.2
  have ne : a ≠ b := by
    rintro rfl
    have := hg.eq_one_of_dvd dvd_rfl
    omega
  by_cases ac : a%2=0
  · have bo : b%2=1 := by
      by_contra hh
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (by omega) (by omega) hg
    have bc : b.Coprime c := by rw [← he,Nat.coprime_add_self_right]; exact hg.symm
    have h0 := (ruleOut tb tc bo (by omega) (by omega) bc).1
    rw [show c-b=a by omega, evenIn ta ac] at h0
    contradiction
  have ao : a%2=1 := by omega
  by_cases be : b%2=0
  · have cpa : a.Coprime c := by rw [← he,Nat.coprime_self_add_right]; exact hg
    have h0 := (ruleOut ta tc ao (by omega) (by omega) cpa).1
    rw [show c-a=b by omega, evenIn tb be] at h0
    contradiction
  have bo : b%2=1 := by omega
  have h1 := evenIn tc (by omega)
  rcases lt_or_gt_of_ne ne with l|l
  · have h0 := (ruleOut ta tb ao bo l hg).2
    rw [Nat.add_comm,he,h1] at h0
    contradiction
  · have h0 := (ruleOut tb ta bo ao l hg.symm).2
    rw [he,h1] at h0
    contradiction

end MO403619Finite

theorem OMA.solution : OMA.R_mo_403619_R2.H1 := by
  intro a b c ha hb he hg hc
  exact MO403619Finite.no_small ha hb he hg hc
