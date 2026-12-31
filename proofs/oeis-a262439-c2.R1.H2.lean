import OMAReductions.R_oeis_a262439_c2_R1
import Mathlib
open OMA.S_oeis_a262439_c2 Real

namespace J262

def X (n : ℕ) := 1 + n * (n+1) / 2

lemma X_step (n : ℕ) : X (n+1) = X n + (n+1) := by
  unfold X
  rw [show (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) by ring]
  omega

-- Prefix discrepancy for residues coprime to 210, stored as base-128 digits.
-- The finite check below proves both the transition rule and its uniform bound.
def F (r : ℕ) := (13578065615783128565881681253616863306161201479968367186516519418525852817288910647257997456537134513833168872085025493616339088006261328491343345427841427034181035601185929775329500134065519413686271902921636525562615417108983211098882010536245613917917482783206452611142057190030635737734335460785453111240594661599946411460880299155366778494348717779516660363128110294103330348390568177589056757495704919598696103232700160598832963866600493 : ℕ) / 128 ^ r % 128

set_option maxRecDepth 4000 in
lemma tab : ∀ r : Fin 210, F r.val ≤ 98 ∧
    F r.val + (if ((r.val + 1)%210).Coprime 210 then 35 else 0) ≤
    8 + F ((r.val+1)%210) := by decide +kernel


lemma prime_res (m : ℕ) (hm : 8 ≤ m) (h : m.Prime) : (m%210).Coprime 210 := by
  have hc : m.Coprime 210 := by
    rw [h.coprime_iff_not_dvd, show 210 = 2 * 3 * 5 * 7 by decide, h.dvd_mul,
      h.dvd_mul, h.dvd_mul]
    exact fun hd => hd.elim (fun hd' => hd'.elim (fun hd'' =>
      hd''.elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

lemma pc_step (m : ℕ) :
    (m+1).primeCounting = m.primeCounting + if (m+1).Prime then 1 else 0 := by
  exact Nat.count_succ Nat.Prime (m+1)

lemma wheel (m : ℕ) (hm : 8 ≤ m) :
    35*(m+1).primeCounting + F (m%210) ≤
      35*m.primeCounting + 8 + F ((m+1)%210) := by
  have ht := (tab ⟨m%210, Nat.mod_lt _ (by decide)⟩).2
  change F (m%210) + (if ((m%210 + 1)%210).Coprime 210 then 35 else 0) ≤
    8 + F ((m%210+1)%210) at ht
  rw [show (m%210+1)%210 = (m+1)%210 by omega] at ht
  rw [pc_step]
  split_ifs with hp
  · rw [if_pos (prime_res _ (by omega) hp)] at ht
    omega
  · split at ht <;> omega

lemma gap (x y : ℕ) (hx : 8 ≤ x) (hy : x ≤ y) :
    35*y.primeCounting + 8*x ≤ 35*x.primeCounting + 8*y + 98 := by
  have h : 35*y.primeCounting + 8*x + F (x%210) ≤
      35*x.primeCounting + 8*y + F (y%210) := by
    induction y, hy using Nat.le_induction with
    | base => exact le_rfl
    | succ y h ih =>
      have := wheel y (by omega)
      omega
  have ht : F (y%210) ≤ 98 := (tab ⟨y%210, Nat.mod_lt _ (by decide)⟩).1
  omega


-- Beyond 132 and up to 17000, a single gcd with 132! tests primality.
def C : ℕ := 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000000

def seg (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => seg x k + if Nat.gcd (x+k+1) C = 1 then 1 else 0

-- Base-4096 digits encode a n through n = 181. We verify the initial
-- counts and each increment, so no prime-count table is assumed.
def small (n : ℕ) := (1311698583346922795932719263851471332769262315342835767251700995266143876186134418259012490062198966702299760465505552442629537784796297887775352080096817535402255481779770535447994087085434533928077573394543352696884988418168829489139716708139806449626081486594652466918439481713071728083254662464593547172322006536505408839826129651884336275679760121993144271081130282354041422124933017797999484579369200653057901011451691628561396914491464684518718271474067480067991913505183659316023545919785439417856704894831350899509585106789544274011080132307118776031524289580851872747369584471657597763883947077823274090133118384677018702589227985308254554902499328 : ℕ) / 4096 ^ n % 4096


set_option maxRecDepth 8000 in
lemma step_cert : ∀ i : Fin 165,
    small (i.val + 16 + 1) = small (i.val + 16) + seg (X (i.val + 16)) (i.val + 16 + 1) := by
  decide +kernel

set_option maxRecDepth 8000 in
lemma start_cert : ∀ i : Fin 14, small (i.val+3) = a (i.val+3) := by decide +kernel

set_option maxRecDepth 8000 in
lemma pow_cert : ∀ i : Fin 178,
    small (i.val+4) ^ (i.val+3) < small (i.val+3) ^ (i.val+4) ∧ 0 < small (i.val+4) := by
  decide +kernel

lemma sieve (m : ℕ) (hm : 132 < m) (hu : m ≤ 17000) :
    m.Prime ↔ Nat.gcd m C = 1 := by
  have hC : C = Nat.factorial 132 := by decide +kernel
  rw [hC]
  constructor
  · intro hp
    rw [← Nat.coprime_iff_gcd_eq_one, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  · intro hg
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hn
    have hs : m.minFac ≤ 132 := by
      by_contra! h
      have := Nat.mul_le_mul h h
      rw [sq] at hsq
      omega
    have hprime := Nat.minFac_prime (by omega : m ≠ 1)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (Nat.dvd_factorial hprime.pos hs)
    rw [hg, Nat.dvd_one] at hd
    exact hprime.ne_one hd

lemma seg_eq (x k : ℕ) (hx : 132 ≤ x) (hu : x+k ≤ 17000) :
    (x+k).primeCounting = x.primeCounting + seg x k := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    rw [← Nat.add_assoc, pc_step, ih (by omega), seg, Nat.add_assoc]
    simp only [sieve (x+k+1) (by omega) (by omega)]

lemma eq_small (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ 181) : a n = small n := by
  by_cases h : n ≤ 16
  · have ht := start_cert ⟨n-3, by omega⟩
    change small (n-3+3) = a (n-3+3) at ht
    rw [Nat.sub_add_cancel hn] at ht
    exact ht.symm
  · have hl : 16 ≤ n := by omega
    clear hn h
    induction n, hl using Nat.le_induction with
    | base => exact (start_cert ⟨13, by decide⟩).symm
    | succ n h ih =>
      have ht := step_cert ⟨n-16, by omega⟩
      change small (n-16+16+1) = small (n-16+16) + seg (X (n-16+16)) (n-16+16+1) at ht
      rw [Nat.sub_add_cancel h] at ht
      have hb : 16*17 ≤ n*(n+1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
      have ha : (n+1)*(n+1+1) ≤ 181*182 := Nat.mul_le_mul hu (Nat.succ_le_succ hu)
      have hx : 132 ≤ X n := by unfold X; omega
      have hy : X n + (n+1) ≤ 17000 := by rw [← X_step]; unfold X; omega
      change (X (n+1)).primeCounting = _
      rw [X_step, seg_eq _ _ hx hy, ht, ← ih (by omega)]
      rfl


lemma lower (x : ℕ) (hx : 16384 ≤ x) :
    (0.48848 : ℝ)*x ≤ x.primeCounting * log x.primeCounting := by
  have hxr : (16384 : ℝ) ≤ x := by exact_mod_cast hx
  have xp : (0 : ℝ) < x := by linarith
  have hlo := log_two_gt_d9
  have hhi := log_two_lt_d9
  have L : 9.66 ≤ log x := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 2^14)
      (show (2:ℝ)^14 ≤ x by norm_num; exact hx)
    rw [log_pow] at ht
    norm_num at ht
    linarith
  have ht : log ((x:ℝ)+1) ≤ 0.002*x := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < (x+1:ℝ)/2^10 by positivity)
    rw [log_div (by positivity) (by positivity), log_pow] at hh
    norm_num at hh
    linarith
  have hp : (0.688:ℝ)*x ≤ x.primeCounting * log x := by
    have hb := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log x)
    linarith [mul_le_mul_of_nonneg_left (show 0.69 ≤ log 2 by linarith) xp.le]
  have lp : 0 < log x := by linarith
  have pp : (0:ℝ) < x.primeCounting := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn lp.le]
  have hla : 0.71 * log x ≤ log x.primeCounting := by
    have ha : (x:ℝ) ≤ x.primeCounting * (log x * (125/86)) := by linarith
    have hb := log_le_log xp ha
    rw [log_mul pp.ne' (by positivity)] at hb
    have hh := log_le_sub_one_of_pos (show 0 < log x * (125/86) / 2^4 by positivity)
    rw [log_div (by positivity) (by positivity), log_pow] at hh
    norm_num at hb hh
    linarith
  linarith [mul_le_mul_of_nonneg_left hla pp.le]


lemma a_pos (n : ℕ) (hn : 3 ≤ n) : (0:ℝ) < a n := by
  have hm : a 3 ≤ a n := Nat.monotone_primeCounting
    (show X 3 ≤ X n by
      have : 3*4 ≤ n*(n+1) := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
      unfold X
      omega)
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < a 3) hm


lemma growth (n : ℕ) (hn : 181 ≤ n) :
    (n:ℝ) * ((a (n+1):ℝ) - a n) < a n * log (a n) := by
  have hs : 181*182 ≤ n*(n+1) := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
  have hx : 16384 ≤ X n := by unfold X; omega
  have ha : 0.48848 * (X n:ℝ) ≤ a n * log (a n) := lower _ hx
  have geo : n*(n+1) ≤ 2*X n := by unfold X; omega
  have gg : (n:ℝ)*(n+1) ≤ 2*X n := by exact_mod_cast geo
  have g := gap (X n) (X (n+1)) (by omega) (by rw [X_step]; omega)
  change 35*a (n+1) + 8*X n ≤ 35*a n + 8*X (n+1) + 98 at g
  rw [X_step] at g
  have gd : 35*a (n+1) ≤ 35*a n + 8*(n+1) + 98 := by omega
  have gr : (35:ℝ)*a (n+1) ≤ 35*a n + 8*(n+1:ℝ) + 98 := by exact_mod_cast gd
  have nr : (181:ℝ) ≤ n := by exact_mod_cast hn
  have gh : (a (n+1):ℝ) - a n < 0.24424*(n+1:ℝ) := by linarith
  linarith [mul_lt_mul_of_pos_left gh (show (0:ℝ) < n by linarith)]

lemma root_log (n : ℕ) (hn : 3 ≤ n) :
    (n:ℝ) * log (a (n+1)) < (n+1:ℝ) * log (a n) := by
  by_cases h : n < 181
  · have hp := (pow_cert ⟨n-3, by omega⟩).1
    change small (n-3+4) ^ (n-3+3) < small (n-3+3) ^ (n-3+4) at hp
    rw [Nat.sub_add_cancel hn, show n-3+4 = n+1 by omega,
      ← eq_small (n+1) (by omega) (by omega), ← eq_small n hn (by omega)] at hp
    have hpr : (a (n+1):ℝ)^n < (a n:ℝ)^(n+1) := by exact_mod_cast hp
    have hb := a_pos (n+1) (by omega)
    have hh := log_lt_log (by positivity) hpr
    rw [log_pow, log_pow, Nat.cast_add, Nat.cast_one] at hh
    exact hh
  · have gg := growth n (by omega)
    have hp := a_pos n hn
    have hb := a_pos (n+1) (by omega)
    have dl := log_le_sub_one_of_pos (div_pos hb hp)
    rw [log_div hb.ne' hp.ne'] at dl
    have hi := (le_div_iff₀ hp).mp (show log (a (n+1)) - log (a n) + 1 ≤
        (a (n+1):ℝ) / a n by linarith)
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith [mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ n by positivity)]


end J262

theorem OMA.solution : OMA.R_oeis_a262439_c2_R1.H2 := by
  intro n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha := J262.a_pos n hn
  have hb := J262.a_pos (n+1) (by omega)
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hb, log_rpow ha]
  field_simp
  linarith [J262.root_log n hn]
