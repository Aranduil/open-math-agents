import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R3_H2_R1
open Bool (and_eq_true)
open Nat (factorial modEq_iff_dvd' sub_le)

-- Credit: @mjkang-estrella
-- Erdős problem 11, https://www.erdosproblems.com/11 and Formal Conjectures
-- Granville and Soundararajan, A binary additive problem of Erdős and the
-- order of 2 mod p², for the context of Wieferich primes.
-- https://lefttosolve.com/p/Erdos11.erdos_11.variants.all_odd.R3.H2.R1.H1
--
-- Retain exact ceiling terms for p ≤ 1024, 1093 and 3511. Between there
-- and 2^20, certify ordinary lifting and dyadic order lower bounds by
-- products of Mersenne numbers. Above 2^20, sum over quadratic scales:
-- a short period d costs at most d/20 distinct primes, and for the
-- longer periods the trivial interval cardinality suffices. These give
-- costs 326/1000, 26/10000, and 31/10240, respectively, per exponent.

namespace Regular11

-- Two radix-64 steps keep the intermediate powers small.
private def modPower (m k : ℕ) : ℕ :=
  let a := 2^(k/64/64) % m
  let b := (a^64 * 2^(k/64%64)) % m
  (b^64 * 2^(k%64)) % m

private def firstProduct : ℕ → ℕ
  | 0 => 1
  | i+1 => firstProduct i * (2^(i+1)-1)

private def cut (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    let d := 2^(i+1)
    if firstProduct (d-1) % p != 0 then d else cut p i

private def charge (p : ℕ) : ℕ :=
  if p == 1 || Nat.gcd p (factorial 1024) != 1 then 0
  else if p == 1093 || p == 3511 then 0
  else if modPower (p*p) (p-1) == 1 then 1000000000
  else 1 + 20000000000 / (p * cut p 10)

private def run : ℕ → ℕ → ℕ
  | 0, i => charge (2*i+1)
  | k+1, i => run k (2*i) + run k (2*i+1)
open Finset
open OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H2_R1
open scoped Classical

private noncomputable def per (m : ℕ) := orderOf (2 : ZMod m)

private lemma period (m i : ℕ) : per m ∣ i ↔ 1 ≡ 2^i [MOD m] := by
  rw [per, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

private lemma rep {p : ℕ} (h : p.Prime) (ho : p ≠ 2) : Nat.Coprime 2 p :=
  (Nat.coprime_primes Nat.prime_two h).2 ho.symm

private lemma period_info {m : ℕ} (hm : 0 < m) (hc : Nat.Coprime 2 m) :
    0 < per m ∧ per m ∣ m.totient := by
  have : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime 2 hc
  have eq : per m = orderOf u := by
    rw [per, ← orderOf_units]
    simp [u, ZMod.coe_unitOfCoprime]
  rw [eq]
  exact ⟨orderOf_pos _, orderOf_dvd_iff_pow_eq_one.2 (ZMod.pow_totient _)⟩

private lemma per_pos {p : ℕ} (h : p.Prime) (ho : p ≠ 2) : 0 < per p :=
  (period_info h.pos (rep h ho)).1

private lemma per_square {p : ℕ} (h : p.Prime) (ho : p ≠ 2) : 0 < per (p*p) :=
  (period_info (Nat.mul_pos h.pos h.pos) ((rep h ho).mul_right (rep h ho))).1

private lemma per_div {m : ℕ} : m ∣ 2^(per m)-1 := by
  rw [← modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))), ← period]

private lemma ordinary {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (h : ¬ p*p ∣ 2^(p-1)-1) : p * per p ≤ per (p*p) := by
  have ht := (period_info (Nat.mul_pos hp.pos hp.pos) ((rep hp ho).mul_right (rep hp ho))).2
  rw [← pow_two, Nat.totient_prime_pow hp (by decide : 0 < 2), show 2-1=1 by decide, pow_one] at ht
  rw [pow_two] at ht
  have hl : per p ∣ p-1 := by
    rw [← Nat.totient_prime hp]
    exact (period_info hp.pos (rep hp ho)).2
  have hr : p ∣ per (p*p) := by
    by_contra hnd
    have hq := (hp.coprime_iff_not_dvd.2 hnd).symm.dvd_of_dvd_mul_left ht
    exact h ((modEq_iff_dvd' (by exact one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))).1
      ((period _ _).1 hq))
  have hs : per p ∣ per (p*p) := by
    exact (period _ _).2 (((period (p*p) _).1 (dvd_refl _)).of_dvd (dvd_mul_right _ _))
  have hc : Nat.Coprime p (p-1) := (Nat.coprime_self_sub_right hp.one_lt.le).2 (by simp)
  exact Nat.le_of_dvd (per_square hp ho) ((hc.of_dvd_right hl).mul_dvd_of_dvd_of_dvd hr hs)

private noncomputable def countHits (n L p : ℕ) : ℕ :=
  ((Icc 1 L).filter fun i => p^2 ∣ n - 2^i).card

private lemma gap {n L p : ℕ} (fits : 2^L < n) (hp : p.Prime) (ho : p ≠ 2)
    (many : 2 ≤ countHits n L p) :
    (countHits n L p - 1) * per (p*p) < L := by
  let : NeZero (p*p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  have co := (rep hp ho).mul_right (rep hp ho)
  let A := (range L).filter fun j => 2^(j+1) ≡ n [MOD p*p]
  have sub : countHits n L p ≤ A.card := by
    apply card_le_card_of_injOn (fun l => l-1)
    · intro l hl
      obtain ⟨hi, hd⟩ := mem_filter.1 hl
      obtain ⟨lo, up⟩ := mem_Icc.1 hi
      have le := (Nat.pow_le_pow_right (by decide : 0 < 2) up).trans fits.le
      apply mem_filter.2
      refine ⟨mem_range.2 (by dsimp; omega), ?_⟩
      rw [Nat.sub_add_cancel lo, modEq_iff_dvd' le, ← pow_two]
      exact hd
    · intro i hi j hj eq
      have h1 := (mem_Icc.1 (mem_filter.1 hi).1).1
      have h2 := (mem_Icc.1 (mem_filter.1 hj).1).1
      dsimp at eq
      omega
  have h := one_class_bound (p*p) n 1 L co
  dsimp only at h
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at h
  let d := per (p*p)
  have hq : countHits n L p ≤ L/d + if L%d = 0 then 0 else 1 := sub.trans h
  have hd : 0 < d := per_square hp ho
  change (countHits n L p - 1) * d < L
  split at hq
  · have ht : countHits n L p - 1 < L/d := by omega
    exact (Nat.mul_lt_mul_of_pos_right ht hd).trans_le (Nat.div_mul_le_self L _)
  · have hle : countHits n L p - 1 ≤ L/d := by omega
    have hmul := Nat.mul_le_mul_right d hle
    have hr := Nat.div_add_mod L d
    rw [Nat.mul_comm] at hr
    omega

private lemma double_bound {n L p : ℕ} (fits : 2^L < n) (hp : p.Prime) (ho : p ≠ 2)
    (many : 2 ≤ countHits n L p) :
    countHits n L p * per (p*p) ≤ 2*L := by
  have h := gap fits hp ho many
  have h' := Nat.mul_le_mul_right (per (p*p)) (show countHits n L p ≤ 2*(countHits n L p - 1) by omega)
  rw [mul_assoc] at h'
  omega

private lemma residue (m k : ℕ) : modPower m k = 2^k % m := by
  have step : ∀ t z : ℕ, z ≡ 2^(t/64) [MOD m] →
      (z^64 * 2^(t%64)) % m ≡ 2^t [MOD m] := by
    intro t z h
    refine (Nat.mod_modEq _ _).trans (((h.pow 64).mul_right (2^(t%64))).trans ?_)
    rw [← pow_mul, ← pow_add, Nat.div_add_mod' t 64]
  have h := step (k/64) _ (Nat.mod_modEq _ m)
  have hn := step k _ h
  unfold modPower
  simpa only [Nat.ModEq, Nat.mod_mod] using hn

private lemma ordinary_test {p : ℕ} (hp : 2 < p) (hx : modPower (p*p) (p-1) ≠ 1) :
    ¬ p*p ∣ 2^(p-1)-1 := by
  intro h
  apply hx
  have e : 1 ≡ 2^(p-1) [MOD p*p] :=
    (modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))).2 h
  rw [residue]
  exact (show 2^(p-1) % (p*p) = 1 % (p*p) from e.symm).trans (Nat.mod_eq_of_lt (by nlinarith))

private lemma first_dvd {i k : ℕ} (hi : 0 < i) (hle : i ≤ k) :
    2^i-1 ∣ firstProduct k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [firstProduct]
    rcases eq_or_lt_of_le hle with h|h
    · subst i; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

private lemma cut_le {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (i : ℕ) : cut p i ≤ per p := by
  induction i with
  | zero => exact per_pos hp ho
  | succ i ih =>
    rw [cut]
    split
    · rename_i h
      by_contra! e
      have hd := (per_div (m:=p)).trans (first_dvd (per_pos hp ho) (k:=2^(i+1)-1) (by omega))
      simp [Nat.mod_eq_zero_of_dvd hd] at h
    · exact ih

private lemma mid_charge {p n L : ℕ} (fits : 2^L < n) (hp : p.Prime) (hl : 1024 < p)
    (ha : p ≠ 1093) (hb : p ≠ 3511) (many : 2 ≤ countHits n L p)
    (cap : charge p ≤ 26000000) :
    10000000000 * countHits n L p ≤ charge p * L := by
  have ho : p ≠ 2 := by omega
  have hc : p.gcd (factorial 1024) = 1 := hp.coprime_iff_not_dvd.2
    (by rw [hp.dvd_factorial]; omega)
  have he : charge p = if modPower (p*p) (p-1) = 1 then 1000000000
      else 1 + 20000000000 / (p * cut p 10) := by
    simp [charge,hc,ha,hb,show p ≠ 1 by omega]
  have hm : modPower (p*p) (p-1) ≠ 1 := by
    intro eq
    rw [he, if_pos eq] at cap
    omega
  have hd := ordinary hp ho (ordinary_test (by omega) hm)
  have he' : 20000000000 ≤ charge p * per (p*p) := by
    have hc' : 0 < cut p 10 := by
      suffices ∀ i, 0 < cut p i from this 10
      intro i
      induction i with
      | zero => simp [cut]
      | succ i ih =>
        rw [cut]
        split
        · positivity
        · exact ih
    have hh := Nat.lt_mul_div_succ 20000000000 (Nat.mul_pos hp.pos hc')
    rw [mul_comm, add_comm (20000000000 / _)] at hh
    rw [he, if_neg hm]
    exact hh.le.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left p (cut_le hp ho 10)).trans hd))
  apply Nat.le_of_mul_le_mul_right _ (per_square hp ho)
  calc
    _ = 10000000000 * (countHits n L p * per (p*p)) := by ring
    _ ≤ 10000000000 * (2*L) := Nat.mul_le_mul_left _ (double_bound fits hp ho many)
    _ = 20000000000 * L := by ring
    _ ≤ charge p * per (p*p) * L := Nat.mul_le_mul_right _ he'
    _ = _ := by ring

private lemma run_eq (k i : ℕ) :
    run k i = ∑ j ∈ Ico (i*2^k) ((i+1)*2^k), charge (2*j+1) := by
  induction k generalizing i with
  | zero => simp [run]
  | succ k ih =>
    rw [run, ih, ih, sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), show 2*i*2^k=i*2^(k+1) by ring,
      show (2*i+1+1)*2^k=(i+1)*2^(k+1) by ring]

private lemma mid_bound (hc : run 19 0 ≤ 26000000) {n L : ℕ} (fits : 2^L < n)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 1024 < p ∧ p ≤ 1048576 ∧
      p ≠ 1093 ∧ p ≠ 3511 ∧ 2 ≤ countHits n L p) :
    10000000000 * (∑ p ∈ s, countHits n L p) ≤ 26000000 * L := by
  have hodd (p : ℕ) (h : p ∈ s) : 2*(p/2)+1 = p := by
    have hd := Nat.odd_iff.1 ((hs p h).1.odd_of_ne_two (by have := (hs p h).2.1; omega))
    omega
  have ht : (∑ p ∈ s, charge p) ≤ 26000000 := by
    rw [run_eq] at hc
    let f (p : ℕ) := p/2
    have hi : Set.InjOn f ↑s := by
      intro a ha b hb he
      dsimp [f] at he
      have := hodd a ha; have := hodd b hb
      omega
    calc
      _ = ∑ i ∈ s.image f, charge (2*i+1) := by
        rw [sum_image hi]
        exact sum_congr rfl fun p hp => by dsimp [f]; rw [hodd p hp]
      _ ≤ ∑ j ∈ Ico (0*2^19) ((0+1)*2^19), charge (2*j+1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.1 hi
        have := (hs p hp).2.2.1
        have := hodd p hp
        simp only [mem_Ico,f]; omega
      _ ≤ _ := hc
  rw [mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_right L ht)
  rw [sum_mul]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hp,hl,_,ha,hb,many⟩ := hs p h
  exact mid_charge fits hp hl ha hb many
    ((single_le_sum (f:=charge) (fun _ _ => Nat.zero_le _) h).trans ht)

-- Exact spacing lower bounds for the first primes and two exceptions.
private abbrev Data11 := List (ℕ × ℕ)

private def spaced (m d : ℕ) : Bool :=
  firstProduct (d-1) % m != 0

private def good (p r : ℕ) : Bool :=
  decide (0 < r) &&
    (if p == 1093 || p == 3511 then spaced (p*p) r
     else modPower (p*p) (p-1) != 1 && decide (r ≤ p * (r/p)) && spaced p (r/p))

private lemma spaced_le {m d : ℕ} (hp : 0 < per m) (h : spaced m d = true) :
    d ≤ per m := by
  by_contra! he
  have hd := (per_div (m:=m)).trans (first_dvd hp (k:=d-1) (by omega))
  simp [spaced, Nat.mod_eq_zero_of_dvd hd] at h

private lemma good_le {p r : ℕ} (hp : p.Prime) (ho : p ≠ 2) (h : good p r = true) :
    0 < r ∧ r ≤ per (p*p) := by
  rw [good,and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h0,h⟩ := h
  refine ⟨h0,?_⟩
  have hp2 : 2 < p := by have := hp.two_le; omega
  split at h
  · exact spaced_le (per_square hp ho) h
  · simp only [and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    exact h.1.2.trans ((Nat.mul_le_mul_left p (spaced_le (per_pos hp ho) h.2)).trans
      (ordinary hp ho (ordinary_test hp2 h.1.1)))

private def load (L r : ℕ) := if r < L then (L-1)/r + 1 else 0

private lemma load_le {n L p r : ℕ} (fits : 2^L < n) (hp : p.Prime) (ho : p ≠ 2)
    (many : 2 ≤ countHits n L p) (h : good p r = true) : countHits n L p ≤ load L r := by
  obtain ⟨hr,hr'⟩ := good_le hp ho h
  have hh := (Nat.mul_le_mul_left (countHits n L p-1) hr').trans_lt (gap fits hp ho many)
  have hrl : r < L := lt_of_le_of_lt (by
    simpa using Nat.mul_le_mul_right r (show 1 ≤ countHits n L p-1 by omega)) hh
  have hl : countHits n L p - 1 ≤ (L-1)/r := (Nat.le_div_iff_mul_le hr).2 (by omega)
  rw [load, if_pos hrl]
  omega

private def totalLoad (L : ℕ) (t : Data11) : ℕ := (t.map fun x => load L x.2).sum
private def slope (t : Data11) : ℕ := (t.map fun x => 1 + 1000000000 / x.2).sum

private lemma monoLoad {L H : ℕ} (h : L ≤ H) (t : Data11) : totalLoad L t ≤ totalLoad H t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [totalLoad, List.map_cons, List.sum_cons] at *
    refine Nat.add_le_add ?_ ih
    unfold load
    split
    · rw [if_pos (by omega)]
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
    · omega

private lemma linearLoad (L : ℕ) (t : Data11) :
    1000000000 * totalLoad L t ≤ slope t * L + 1000000000 * t.length := by
  induction t with
  | nil => simp [totalLoad,slope]
  | cons a t ih =>
    have step : 1000000000 * load L a.2 ≤ (1 + 1000000000 / a.2)*L + 1000000000 := by
      by_cases hx : a.2 = 0
      · simp [load,hx]; split <;> omega
      unfold load
      split
      · have hp := Nat.lt_mul_div_succ 1000000000 (show 0 < a.2 by omega)
        have ht := Nat.mul_le_mul_left ((L-1)/a.2) hp.le
        rw [← mul_assoc, add_comm (1000000000 / _)] at ht
        have hz := ht.trans (Nat.mul_le_mul_right _
          ((Nat.div_mul_le_self (L-1) a.2).trans (sub_le L 1)))
        nlinarith only [hz]
      · omega
    simp only [totalLoad,slope,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith only [ih,step]

-- On each closed range use the load at the right endpoint and the budget
-- at the left. On the last half-line use the linear envelope.
private def test (t : Data11) : ℕ → List ℕ → Bool
  | a, [] => decide (1000 * (slope t * a + 1000000000 * t.length) ≤ 326 * 1000000000 * a)
  | a, b::xs => decide (1000 * totalLoad b t ≤ 326*a) && test t (b+1) xs

private lemma test_sound {t : Data11} (xs : List ℕ) (a L : ℕ)
    (h : test t a xs = true) (h0 : 0 < a) (hL : a ≤ L) : 1000 * totalLoad L t ≤ 326 * L := by
  induction xs generalizing a with
  | nil =>
    rw [test,decide_eq_true_eq] at h
    have h1 := Nat.mul_le_mul_right L h
    have h2 := Nat.mul_le_mul_right (1000000000*t.length) hL
    have h3 := Nat.mul_le_mul_right a (linearLoad L t)
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0 < 1000000000 by decide) h0)
    nlinarith only [h1,h2,h3]
  | cons b xs ih =>
    simp only [test,and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt L b with hh|hh
    · exact (Nat.mul_le_mul_left _ (monoLoad hh t)).trans (h.1.trans (by omega))
    · exact ih _ h.2 (by omega) hh

private def covered (t : Data11) : Bool :=
  let keys := t.map Prod.fst
  (t.all fun x => good x.1 x.2) &&
  ((List.range 1025).all fun p =>
    (if p ≤ 32 then decide (p ≤ 2 ∨ ¬ p.Prime) else Nat.gcd p (factorial 32) != 1) ||
    keys.any (· == p)) &&
  decide (1093 ∈ keys ∧ 3511 ∈ keys)

private lemma cover_bound {n L : ℕ} (fits : 2^L < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 2 ≤ countHits n L p)
    (t : Data11) (val : ∀ x ∈ t, good x.1 x.2 = true)
    (sub : ∀ p ∈ s, p ∈ t.map Prod.fst) :
    (∑ p ∈ s, countHits n L p) ≤ totalLoad L t := by
  induction t generalizing s with
  | nil =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => by simpa using sub p hp
    simp [he]
  | cons x t ih =>
    have h : (∑ p ∈ s.erase x.1, countHits n L p) ≤ totalLoad L t := by
      refine ih (s.erase x.1) (fun p hp => hs p (mem_of_mem_erase hp))
        (fun y hy => val y (List.mem_cons_of_mem _ hy)) ?_
      intro p hp
      obtain ⟨hne,hp⟩ := mem_erase.1 hp
      exact (List.mem_cons.1 (sub p hp)).resolve_left hne
    change _ ≤ load L x.2 + totalLoad L t
    by_cases hx : x.1 ∈ s
    · rw [← add_sum_erase s _ hx]
      obtain ⟨hp,ho,hm⟩ := hs _ hx
      exact Nat.add_le_add (load_le fits hp ho hm (val x (by simp))) h
    · rw [erase_eq_of_notMem hx] at h
      omega

private lemma small_bound {n L : ℕ} (fits : 2^L < n) (hL : 50 ≤ L) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 2 ≤ countHits n L p ∧ (p ≤ 1024 ∨ p = 1093 ∨ p = 3511))
    (t : Data11) (xs : List ℕ) (ok : (covered t && test t 50 xs) = true) :
    1000 * (∑ p ∈ s, countHits n L p) ≤ 326 * L := by
  obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.1 ok
  simp only [covered,and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  refine le_trans (Nat.mul_le_mul_left _ (cover_bound fits s (fun p hp =>
    ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.1⟩) t hc.1.1 ?_)) (test_sound xs 50 L ht (by decide) hL)
  intro p hp
  obtain ⟨hpr,hne,_,hh⟩ := hs p hp
  rcases hh with hh|rfl|rfl
  · have := hpr.two_le
    have hb := hc.1.2 p (by omega)
    have hzero : (if p ≤ 32 then decide (p ≤ 2 ∨ ¬ p.Prime)
                 else Nat.gcd p (factorial 32) != 1) = false := by
      split
      · simp [show ¬ p ≤ 2 by omega,hpr]
      · have hg : p.gcd (factorial 32) = 1 := hpr.coprime_iff_not_dvd.2
          (by rw [hpr.dvd_factorial]; omega)
        simp [hg]
    rw [hzero, Bool.false_or,List.any_eq_true] at hb
    obtain ⟨x,hx,he⟩ := hb
    rwa [← (beq_iff_eq.mp he)]
  · exact hc.2.1
  · exact hc.2.2

set_option maxRecDepth 10000 in
private def table : Data11 := [(3, 6), (5, 20), (7, 21), (11, 110), (13, 156), (17, 136), (19, 342), (23, 253), (29, 812), (31, 155), (37, 1332), (41, 820), (43, 602), (47, 1081), (53, 2756), (59, 3422), (61, 3660), (67, 4422), (71, 2485), (73, 657), (79, 3081), (83, 6806), (89, 979), (97, 4656), (101, 10100), (103, 5253), (107, 11342), (109, 3924), (113, 3164), (127, 889), (131, 17030), (137, 9316), (139, 19182), (149, 22052), (151, 2265), (157, 8164), (163, 26406), (167, 13861), (173, 29756), (179, 31862), (181, 32580), (191, 18145), (193, 18528), (197, 38612), (199, 19701), (211, 44310), (223, 8251), (227, 51302), (229, 17404), (233, 6757), (239, 28441), (241, 5784), (251, 12550), (257, 4112), (263, 34453), (269, 72092), (271, 36585), (277, 25484), (281, 19670), (283, 26602), (293, 85556), (307, 31314), (311, 48205), (313, 48828), (317, 100172), (331, 9930), (337, 7077), (347, 120062), (349, 121452), (353, 31064), (359, 64261), (367, 67161), (373, 138756), (379, 143262), (383, 73153), (389, 150932), (397, 17468), (401, 80200), (409, 83436), (419, 175142), (421, 176820), (431, 18533), (433, 31176), (439, 32047), (443, 195806), (449, 100576), (457, 34732), (461, 212060), (463, 106953), (467, 217622), (479, 114481), (487, 118341), (491, 240590), (499, 82834), (503, 126253), (509, 258572), (521, 135460), (523, 273006), (541, 292140), (547, 298662), (557, 309692), (563, 316406), (569, 161596), (571, 65094), (577, 83088), (587, 343982), (593, 87764), (599, 179101), (601, 15025), (607, 183921), (613, 375156), (617, 95018), (619, 382542), (631, 28395), (641, 41024), (643, 137602), (647, 208981), (653, 425756), (659, 433622), (661, 436260), (673, 32304), (677, 457652), (683, 15026), (691, 158930), (701, 490700), (709, 501972), (719, 258121), (727, 87967), (733, 178852), (739, 181794), (743, 275653), (751, 281625), (757, 572292), (761, 289180), (769, 295296), (773, 596756), (787, 618582), (797, 634412), (809, 326836), (811, 218970), (821, 673220), (823, 338253), (827, 683102), (829, 686412), (839, 351541), (853, 726756), (857, 366796), (859, 737022), (863, 371953), (877, 768252), (881, 48455), (883, 778806), (887, 392941), (907, 821742), (911, 82901), (919, 140607), (929, 431056), (937, 109629), (941, 884540), (947, 895862), (953, 64804), (967, 467061), (971, 188374), (977, 476776), (983, 482653), (991, 490545), (997, 331004), (1009, 508536), (1013, 93196), (1019, 1037342), (1021, 347140), (1093, 364), (3511, 1755)]

set_option maxRecDepth 10000 in
private def stops : List ℕ := [60, 66, 78, 90, 105, 120, 136, 147, 156, 160, 162, 168, 174, 180, 189, 198, 210, 220, 234, 252, 264, 276, 294, 312, 330, 342, 354, 364, 372, 380, 396, 408, 420, 440, 460, 480, 500, 522, 546, 570, 600, 624, 651, 672, 693, 720, 750, 775, 798, 819, 840, 861, 882, 900, 924, 945, 966, 987, 1008, 1026, 1050, 1080, 1092, 1104, 1120, 1140, 1160, 1188, 1218, 1242, 1266, 1300, 1332, 1360, 1386, 1416, 1446, 1480, 1518, 1554, 1596, 1638, 1680, 1722, 1764, 1806, 1848, 1890, 1938, 1986, 2034, 2082, 2142, 2196, 2260, 2320, 2382, 2442, 2499, 2560, 2625, 2688, 2751, 2814, 2880, 2952, 3024, 3096, 3164, 3240, 3300, 3378, 3444, 3520, 3591, 3660, 3738, 3816, 3900, 3980, 4060, 4134, 4214, 4301, 4386, 4473, 4557, 4644, 4734, 4824, 4914, 5010, 5112, 5220, 5320, 5420, 5520, 5622, 5736, 5844, 5958, 6078, 6200, 6328, 6468, 6600, 6738, 6860, 6993, 7128, 7266, 7400, 7540, 7686, 7840, 8000, 8160, 8310, 8466, 8631, 8802, 8976, 9145, 9318, 9492, 9678, 9860, 10044, 10230, 10434, 10626, 10830, 11028, 11244, 11460, 11680, 11907, 12144, 12380, 12624, 12870, 13122, 13380, 13650, 13914, 14180, 14454, 14736, 15026, 15318, 15624, 15924, 16236, 16548, 16872, 17202, 17520, 17844, 18180, 18528, 18864, 19212, 19566, 19908, 20268, 20616, 20999, 21378, 21762, 22155, 22560, 22962, 23388, 23820, 24276, 24738, 25200, 25662, 26154, 26640, 27138, 27640, 28152, 28668, 29200]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem small_verified : (covered table && test table 50 stops) = true := by decide +kernel
private noncomputable def wt (p : ℕ) : ℝ := 1 / (p * (per p : ℝ))

-- Every prime of period d divides 2^d-1. Taking the product bounds each
-- fiber by d/20 beyond 2^20, without any prime number theorem.
private lemma sparse {d : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2^20 ≤ p ∧ per p = d) : 20*s.card ≤ d := by
  have hprod : ∏ p ∈ s, p ∣ 2^d - 1 := by
    refine prod_primes_dvd _ (fun p hp => (hs p hp).1.prime) ?_
    intro p hp
    rw [← (hs p hp).2.2]
    exact per_div
  have h2 : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have h : (2:ℕ)^(20*s.card) ≤ 2^d := by
    rw [pow_mul, ← prod_const]
    exact (prod_le_prod' (fun p hp => (hs p hp).2.1)).trans
      ((Nat.le_of_dvd (by omega) hprod).trans (sub_le _ _))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).1 h

private lemma slow {N : ℕ} (hN : 1024 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ N*N < p ∧ per p ≤ 8*N) :
    ∑ p ∈ s, wt p ≤ 2 / (5*(N:ℝ)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hf (p : ℕ) (hp : p ∈ s) : per p ∈ Icc 1 (8*N) :=
    mem_Icc.2 ⟨per_pos (hs p hp).1 (by have := (hs p hp).2.1; nlinarith), (hs p hp).2.2⟩
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans (sum_le_card_nsmul _ _ (1/(20*(N:ℝ)*N)) ?_) ?_
  · intro d hd
    have hd' := (mem_Icc.1 hd).1
    have hdr : (0:ℝ) < d := by exact_mod_cast hd'
    let F := s.filter fun p => per p = d
    have hc : 20 * F.card ≤ d := by
      refine sparse hd' F ?_
      intro p hp
      obtain ⟨hp,e⟩ := mem_filter.1 hp
      exact ⟨(hs p hp).1,by have := (hs p hp).2.1; nlinarith,e⟩
    have hc' : 20 * (F.card:ℝ) ≤ d := by exact_mod_cast hc
    refine le_trans (sum_le_card_nsmul F wt (1/((N:ℝ)*N*d)) ?_) ?_
    · intro p hp
      obtain ⟨hp,e⟩ := mem_filter.1 hp
      have hnp : (N:ℝ)*N ≤ p := by exact_mod_cast (hs p hp).2.1.le
      unfold wt
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hnp hdr.le)
    · rw [nsmul_eq_mul]
      field_simp
      nlinarith
  · rw [nsmul_eq_mul, Nat.card_Icc]
    simp
    field_simp
    norm_num

private lemma fast {N : ℕ} (hN : 1024 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, N*N < p ∧ p ≤ 4*(N*N) ∧ 8*N < per p) :
    ∑ p ∈ s, wt p ≤ 3 / (8*(N:ℝ)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : s.card ≤ 3*(N*N) := by
    have hsub : s ⊆ Ioc (N*N) (4*(N*N)) := fun p hp => mem_Ioc.2 ⟨(hs p hp).1,(hs p hp).2.1⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
  have hc' : (s.card:ℝ) ≤ 3*((N:ℝ)*N) := by exact_mod_cast hc
  refine le_trans (sum_le_card_nsmul s wt (1/((N:ℝ)*N*(8*N))) ?_) ?_
  · intro p hp
    have hp' : (N:ℝ)*N ≤ p := by exact_mod_cast (hs p hp).1.le
    have hd' : 8*(N:ℝ) ≤ per p := by exact_mod_cast (hs p hp).2.2.le
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hp' hd' (by positivity) (by positivity))
  · rw [nsmul_eq_mul]
    field_simp
    nlinarith

private lemma band {N : ℕ} (hN : 1024 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ N*N < p ∧ p ≤ 4*(N*N)) :
    ∑ p ∈ s, wt p ≤ 31 / (40*(N:ℝ)) := by
  rw [← sum_filter_add_sum_filter_not s (fun p => per p ≤ 8*N)]
  have a := slow hN (s.filter fun p => per p ≤ 8*N) (by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.1 hp
    exact ⟨(hs p hp).1,(hs p hp).2.1,h⟩)
  have b := fast hN (s.filter fun p => ¬ per p ≤ 8*N) (by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.1 hp
    exact ⟨(hs p hp).2.1,(hs p hp).2.2,lt_of_not_ge h⟩)
  refine (add_le_add a b).trans ?_
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  field_simp
  norm_num

private lemma by_scales (k N : ℕ) (hN : 1024 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ N*N < p ∧ p ≤ 4^k*(N*N)) :
    ∑ p ∈ s, wt p ≤ 31 / (20*(N:ℝ)) := by
  induction k generalizing N s with
  | zero =>
    have : s = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro p hp
      have := hs p hp
      rw [pow_zero,one_mul] at this
      omega
    rw [this,sum_empty]
    positivity
  | succ k ih =>
    rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ 4*(N*N))]
    have a := band hN (s.filter fun p => p ≤ 4*(N*N)) (by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.1 hp
      exact ⟨(hs p hp).1,(hs p hp).2.1,h⟩)
    have b := ih (2*N) (by omega) (s.filter fun p => ¬ p ≤ 4*(N*N)) (by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.1 hp
      refine ⟨(hs p hp).1,by nlinarith,?_⟩
      exact (hs p hp).2.2.trans (by rw [pow_succ]; exact le_of_eq (by ring)))
    refine (add_le_add a b).trans ?_
    push_cast
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    field_simp
    norm_num

private lemma tail_bound {n L : ℕ} (fits : 2^L < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 1048576 < p ∧ p ≤ n ∧ ¬ p*p ∣ 2^(p-1)-1 ∧ 2 ≤ countHits n L p) :
    10240 * (∑ p ∈ s, countHits n L p) ≤ 31 * L := by
  have hw := by_scales n 1024 le_rfl s (by
    intro p hp
    obtain ⟨h,hl,hu,_⟩ := hs p hp
    exact ⟨h,hl,hu.trans ((Nat.lt_two_pow_self).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) n).trans (Nat.le_mul_of_pos_right _ (by decide))))⟩)
  have hh : (∑ p ∈ s, (countHits n L p : ℝ)) ≤ 2*(L:ℝ) * (∑ p ∈ s, wt p) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h,hl,_,hr,hm⟩ := hs p hp
    have ho : p ≠ 2 := by omega
    have hi := (Nat.mul_le_mul_left (countHits n L p) (ordinary h ho hr)).trans
      (double_bound fits h ho hm)
    have hpos : 0 < (p:ℝ)*per p := by exact_mod_cast Nat.mul_pos h.pos (per_pos h ho)
    rw [wt,← mul_div_assoc,mul_one,le_div_iff₀ hpos]
    exact_mod_cast hi
  have hz := hh.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  norm_num at hz
  have : (10240:ℝ) * (∑ p ∈ s, (countHits n L p:ℝ)) ≤ 31 * L := by linarith
  exact_mod_cast this

theorem ckd1 (ν1 ν2 : _) (h : run 15 ν1 = ν2 := by decide +kernel) :
    run 15 ν1 = ν2 := h

set_option maxHeartbeats 50000000 in
section
set_option maxRecDepth 50000 in
section
private def block0 := ckd1 0 21319238

private def block1 := ckd1 1 1288622

private def block2 := ckd1 2 697034

private def block3 := ckd1 3 467055

private def block4 := ckd1 4 360933

private def block5 := ckd1 5 283232

private def block6 := ckd1 6 234717

private def block7 := ckd1 7 205542

private def block8 := ckd1 8 177248

private def block9 := ckd1 9 158570

private def block10 := ckd1 10 141509

private def block11 := ckd1 11 128671

private def block12 := ckd1 12 117704

private def block13 := ckd1 13 108428

private def block14 := ckd1 14 100149

private def block15 := ckd1 15 93623
end
end


private theorem combine (k i : ℕ) {x y : ℕ}
    (hx : run k (2*i) = x) (hy : run k (2*i+1) = y) : run (k+1) i = x+y := by
  rw [run,hx,hy]

private theorem medium_verified : run 19 0 ≤ 26000000 :=
  le_trans (combine 18 0 (combine 17 0 (combine 16 0 (combine 15 0 block0 block1) (combine 15 1 block2 block3)) (combine 16 1 (combine 15 2 block4 block5) (combine 15 3 block6 block7))) (combine 17 1 (combine 16 2 (combine 15 4 block8 block9) (combine 15 5 block10 block11)) (combine 16 3 (combine 15 6 block12 block13) (combine 15 7 block14 block15)))).le (by decide)

end Regular11

open Regular11 Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H2_R1.H1 := by
  intro n L fits hL hits regular S
  let small (p : ℕ) := p ≤ 1024 ∨ p = 1093 ∨ p = 3511
  let A := S.filter small
  let R := S.filter (fun p => ¬ small p)
  let B := R.filter (fun p => p ≤ 1048576)
  let C := R.filter (fun p => ¬p ≤ 1048576)
  have a : 1000 * (∑ p ∈ A, countHits n L p) ≤ 326 * L := by
    refine small_bound fits hL A ?_ table stops small_verified
    intro p hp
    obtain ⟨hp,hs⟩ := mem_filter.1 hp
    obtain ⟨_,hpr,ho,_,hc⟩ := mem_filter.1 hp
    exact ⟨hpr,ho,hc,hs⟩
  have b : 10000000000 * (∑ p ∈ B, countHits n L p) ≤ 26000000 * L := by
    refine mid_bound medium_verified fits B ?_
    intro p hp
    obtain ⟨hp,hhi⟩ := mem_filter.1 hp
    obtain ⟨hp,hs⟩ := mem_filter.1 hp
    obtain ⟨_,hpr,_,_,hc⟩ := mem_filter.1 hp
    unfold small at hs
    exact ⟨hpr,by omega,hhi,by omega,by omega,hc⟩
  have c : 10240 * (∑ p ∈ C, countHits n L p) ≤ 31 * L := by
    refine tail_bound fits C ?_
    intro p hp
    obtain ⟨hp,hhi⟩ := mem_filter.1 hp
    obtain ⟨hp,_⟩ := mem_filter.1 hp
    obtain ⟨hr,hpr,_,hreg,hc⟩ := mem_filter.1 hp
    exact ⟨hpr,lt_of_not_ge hhi,Nat.le_of_lt_succ (mem_range.1 hr),hreg.resolve_left hhi,hc⟩
  have ub : (S.biUnion hits).card ≤ (∑ p ∈ S, countHits n L p) := card_biUnion_le
  rw [← sum_filter_add_sum_filter_not S small,
    ← sum_filter_add_sum_filter_not R (fun p => p ≤ 1048576)] at ub
  change _ ≤ (∑ p ∈ A, countHits n L p) +
    ((∑ p ∈ B, countHits n L p) + (∑ p ∈ C, countHits n L p)) at ub
  omega
