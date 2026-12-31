import OMAReductions.R_oeis_a163511_R1_H4_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
A163511. A certificate for the binary walk, without a bound on the base.
The phase of the word is common to all the witness primes. The Fermat
test includes a separate nonzero check, so it does not require the gcd
restriction. The same certificate works at every multiple of the exponent.

The orbit method occurs in the H4 reduction and the 301–600 proof in this
repository. The latter is the source of the bounded `every` and `power`
helpers. The Lucas test follows the H4 reduction. The witness primes are
from the Cunningham Project, Table 2−, November 2026. Falcury's board note
3192170 reports a numerical screen up to 300. Note 657493 (NOELOO6),
ordinarybob's note 662615 and the other H4 reduction cover some individual
exponents. Here all 33 entries, including the seven needed below 151,
are checked directly.
-/

namespace BinaryWalk
open Relation

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8dd8d891b0e413c8ddbc53b97b78416f8ea4b8cf/proofs/oeis-a163511.R1.H4.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8dd8d891b0e413c8ddbc53b97b78416f8ea4b8cf/reductions/oeis-a163511.R1.H4.R1.lean

private def every (P : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun j rest => P j && rest) n

private lemma every_iff (P : ℕ → Bool) (n : ℕ) :
    every P n = true ↔ ∀ i < n, P i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (P n && every P n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun h i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun he => he.symm ▸ h.1) (h.2 i), fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

/-- Modular powers with a bounded number of halvings. -/
private def power (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 1)
    (fun _ prev a e =>
      if e = 0 then 1
      else
        let y := prev (a*a%p) (e/2)
        if e%2 = 0 then y else a*y%p)

private lemma power_ok {p : ℕ} (hp : 1 < p) (l a e : ℕ) (he : e < 2^l) :
    power p l a e = a^e % p := by
  induction l generalizing a e with
  | zero =>
    have : e=0 := by simpa using he
    subst e
    exact (show (1:ℕ) = a^0 % p by rw [pow_zero, Nat.mod_eq_of_lt hp])
  | succ l ih =>
    rw [pow_succ] at he
    change (if e=0 then 1 else
      let y := power p l (a*a%p) (e/2)
      if e%2=0 then y else a*y%p) = _
    by_cases hz : e=0
    · simp [hz,Nat.mod_eq_of_lt hp]
    rw [if_neg hz]
    dsimp only
    rw [ih _ _ (by omega), ← Nat.pow_mod, ← sq, ← pow_mul]
    split
    · rw [show 2*(e/2)=e by omega]
    · rw [Nat.mul_mod_mod, ← pow_succ', show 2*(e/2)+1=e by omega]


private def wheel : ℕ := 69720375229712477164533808935312303556800

private theorem wheel_ok : every (fun j => Nat.beq (wheel % (j+1)) 0) 100 = true := by
  decide +kernel

private theorem small (n : ℕ) (hl : 100 < n) (hu : n ≤ 10000)
    (h : n.gcd wheel = 1) : n.Prime := by
  by_contra hn
  have hr := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hv : n.minFac ≤ 100 := by
    by_contra! hgt
    nlinarith [Nat.mul_self_lt_mul_self hgt]
  have h2 := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have v := (every_iff _ _).mp wheel_ok (n.minFac-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n.minFac)] at v
  have hdiv : n.minFac ∣ wheel := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true v)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd n) hdiv
  rw [h] at bad
  exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one bad


private lemma power_one {q a e : ℕ} (hq : 1 < q) (he : e < 2^256) :
    power q 256 a e = 1 ↔ (a : ZMod q)^e = 1 := by
  rw [power_ok hq _ _ _ he, ← Nat.cast_pow]
  have h : ((a^e : ℕ) : ZMod q) = 1 ↔ a^e ≡ 1 [MOD q] := by
    simpa using (ZMod.natCast_eq_natCast_iff (a^e) 1 q)
  rw [h]
  change a^e % q = 1 ↔ a^e % q = 1%q
  rw [Nat.mod_eq_of_lt hq]

private theorem lucas (q a : ℕ) (fs : List ℕ) (hq : 1 < q) (hu : q < 2^256)
    (hf : fs.prod = q-1) (hfs : ∀ d ∈ fs, Nat.Prime d)
    (h : power q 256 a (q-1) = 1)
    (hs : fs.all (fun d => !(Nat.beq (power q 256 a ((q-1)/d)) 1)) = true) :
    Nat.Prime q := by
  apply lucas_primality q (a : ZMod q) ((power_one hq (by omega)).mp h)
  intro d hd hdiv
  have div : d ∣ (fs : Multiset ℕ).prod := by simpa [hf] using hdiv
  obtain ⟨r, hr, hdr⟩ := hd.prime.exists_mem_multiset_dvd div
  have hm : r ∈ fs := hr
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hd (hfs r hm)).mp hdr
  have ht := List.all_eq_true.mp hs _ hm
  intro he
  have he' : power q 256 a ((q-1)/d) = 1 :=
    (power_one hq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).mpr he
  simp [he'] at ht

/-- An obstruction with no side conditions on the base. -/
def Excludes (p : ℕ) : Prop :=
  ∀ k m : ℕ, 0 < k → p ∣ k →
    ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^k*a) (2^(k-1)) (m^k)

private def value (i : ℕ) := 3 * 2^i - 1

private theorem common_phase {k p x : ℕ} (hk : 0 < k) (hp : 0 < p) (hpk : p ∣ k)
    (h : ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^k*a) (2^(k-1)) x) :
    ∃ i < p, ∀ q : ℕ, (2 : ZMod q)^p = 1 → (x : ZMod q) = (value i : ℕ) := by
  have root (q : ℕ) (hr : (2 : ZMod q)^p = 1) : (2 : ZMod q)^k = 1 := by
    obtain ⟨t, ht⟩ := hpk
    rw [ht, pow_mul, hr, one_pow]
  have step : ∃ j : ℕ, ∀ q : ℕ, (2 : ZMod q)^p = 1 →
      (x : ZMod q) + 1 = 3 * 2^j := by
    induction h with
    | refl =>
      refine ⟨k-1, fun q hq => ?_⟩
      push_cast
      have e : (2 : ZMod q) * 2^(k-1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hk, root q hq]
      linear_combination -e
    | @tail a b _ hstep ih =>
      obtain ⟨j, hj⟩ := ih
      rcases hstep with rfl | rfl
      · refine ⟨j+1, fun q hq => ?_⟩
        push_cast
        rw [pow_succ]
        linear_combination 2 * hj q hq
      · refine ⟨j, fun q hq => ?_⟩
        push_cast
        rw [root q hq, one_mul, hj q hq]
  obtain ⟨j, hj⟩ := step
  refine ⟨j%p, Nat.mod_lt _ hp, fun q hq => ?_⟩
  have periodic : (2 : ZMod q)^j = 2^(j%p) := calc
    _ = (2 : ZMod q)^(j%p + p*(j/p)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, hq, one_pow, mul_one]
  apply add_right_cancel (b := (1 : ZMod q))
  rw [hj q hq, periodic]
  unfold value
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < 3 * (2:ℕ)^(j%p)))]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]

private def usable (p q : ℕ) : Prop :=
  Nat.Prime q ∧ q < 2^256 ∧ 2^p % q = 1 ∧ p * ((q-1)/p) = q-1

private def rejects (p i q : ℕ) : Bool :=
  !(Nat.beq (value i % q) 0) && !(Nat.beq (power q 256 (value i) ((q-1)/p)) 1)

private theorem certify (p : ℕ) (qs : List ℕ) (hp : 0 < p)
    (hq : ∀ q ∈ qs, usable p q)
    (hc : every (fun i => qs.any (rejects p i)) p = true) : Excludes p := by
  intro k m hk hpk h
  obtain ⟨i, hi, orbit⟩ := common_phase hk hp hpk h
  obtain ⟨q, hmem, hr⟩ := List.any_eq_true.mp ((every_iff _ _).mp hc i hi)
  obtain ⟨prime, small, root, expo⟩ := hq q hmem
  let : Fact q.Prime := ⟨prime⟩
  have hpow : (2 : ZMod q)^p = 1 := by
    have hme : (2:ℕ)^p ≡ 1 [MOD q] := by
      change 2^p % q = 1 % q
      rw [root, Nat.mod_eq_of_lt prime.one_lt]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hme
  have hv := orbit q hpow
  obtain ⟨t, rfl⟩ := hpk
  rw [Nat.cast_pow, mul_comm p t, pow_mul] at hv
  have nz : (value i : ZMod q) ≠ 0 := by
    intro hz
    have h0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    simp [rejects, h0] at hr
  have nonzero : (m : ZMod q)^t ≠ 0 := by
    intro hz
    rw [← hv, hz, zero_pow hp.ne'] at nz
    exact nz rfl
  have h1 : (value i : ZMod q)^((q-1)/p) = 1 := by
    rw [← hv, ← pow_mul, expo]
    exact ZMod.pow_card_sub_one_eq_one nonzero
  have he : (q-1)/p < 2^256 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have eq := (power_one prime.one_lt he).mpr h1
  simp [rejects, eq] at hr


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime44029 : Nat.Prime 44029 := by
  apply lucas 44029 6 [2, 2, 3, 3, 1223] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1223 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime278557 : Nat.Prime 278557 := by
  apply lucas 278557 2 [2, 2, 3, 139, 167] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 139 (by decide) (by decide) (by decide +kernel)
    · exact small 167 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime7432339208719 : Nat.Prime 7432339208719 := by
  apply lucas 7432339208719 3 [2, 3, 101, 44029, 278557] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 101 (by decide) (by decide) (by decide +kernel)
    · exact prime44029
    · exact prime278557
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime79241 : Nat.Prime 79241 := by
  apply lucas 79241 3 [2, 2, 2, 5, 7, 283] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 283 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime195241 : Nat.Prime 195241 := by
  apply lucas 195241 11 [2, 2, 2, 3, 5, 1627] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1627 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime295985357 : Nat.Prime 295985357 := by
  apply lucas 295985357 2 [2, 2, 379, 195241] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 379 (by decide) (by decide) (by decide +kernel)
    · exact prime195241
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime341117531003194129 : Nat.Prime 341117531003194129 := by
  apply lucas 341117531003194129 13 [2, 2, 2, 2, 3, 3, 101, 79241, 295985357] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 101 (by decide) (by decide) (by decide +kernel)
    · exact prime79241
    · exact prime295985357
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime71429 : Nat.Prime 71429 := by
  apply lucas 71429 2 [2, 2, 7, 2551] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 2551 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime5409427 : Nat.Prime 5409427 := by
  apply lucas 5409427 3 [2, 3, 11, 11, 7451] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 7451 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime32456563 : Nat.Prime 32456563 := by
  apply lucas 32456563 3 [2, 3, 5409427] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime5409427
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime3976656429941438590393 : Nat.Prime 3976656429941438590393 := by
  apply lucas 3976656429941438590393 5 [2, 2, 2, 3, 103, 149, 4657, 71429, 32456563] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 103 (by decide) (by decide) (by decide +kernel)
    · exact small 149 (by decide) (by decide) (by decide +kernel)
    · exact small 4657 (by decide) (by decide) (by decide +kernel)
    · exact prime71429
    · exact prime32456563
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime31981 : Nat.Prime 31981 := by
  apply lucas 31981 6 [2, 2, 3, 5, 13, 41] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime745988807 : Nat.Prime 745988807 := by
  apply lucas 745988807 5 [2, 107, 109, 31981] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact small 107 (by decide) (by decide) (by decide +kernel)
    · exact small 109 (by decide) (by decide) (by decide +kernel)
    · exact prime31981
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1238789 : Nat.Prime 1238789 := by
  apply lucas 1238789 2 [2, 2, 61, 5077] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 5077 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime227489 : Nat.Prime 227489 := by
  apply lucas 227489 3 [2, 2, 2, 2, 2, 7109] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 7109 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime114282372716711 : Nat.Prime 114282372716711 := by
  apply lucas 114282372716711 11 [2, 5, 11, 23, 29, 41, 167, 227489] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 167 (by decide) (by decide) (by decide +kernel)
    · exact prime227489
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime4114641232003272535381657 : Nat.Prime 4114641232003272535381657 := by
  apply lucas 4114641232003272535381657 10 [2, 2, 2, 3, 7, 173, 1238789, 114282372716711] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 173 (by decide) (by decide) (by decide +kernel)
    · exact prime1238789
    · exact prime114282372716711
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime12329 : Nat.Prime 12329 := by
  apply lucas 12329 3 [2, 2, 2, 23, 67] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime64875199 : Nat.Prime 64875199 := by
  apply lucas 64875199 3 [2, 3, 877, 12329] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 877 (by decide) (by decide) (by decide +kernel)
    · exact prime12329
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime10350794431055162386718619237468234569 : Nat.Prime 10350794431055162386718619237468234569 := by
  apply lucas 10350794431055162386718619237468234569 3 [2, 2, 2, 37, 131, 64875199, 4114641232003272535381657] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 131 (by decide) (by decide) (by decide +kernel)
    · exact prime64875199
    · exact prime4114641232003272535381657
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime59497 : Nat.Prime 59497 := by
  apply lucas 59497 15 [2, 2, 2, 3, 37, 67] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime6994333 : Nat.Prime 6994333 := by
  apply lucas 6994333 6 [2, 2, 3, 3, 37, 59, 89] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime27977333 : Nat.Prime 27977333 := by
  apply lucas 27977333 2 [2, 2, 6994333] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime6994333
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime32032215596496435569 : Nat.Prime 32032215596496435569 := by
  apply lucas 32032215596496435569 3 [2, 2, 2, 2, 137, 8779, 59497, 27977333] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 137 (by decide) (by decide) (by decide +kernel)
    · exact small 8779 (by decide) (by decide) (by decide +kernel)
    · exact prime59497
    · exact prime27977333
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime5625767248687 : Nat.Prime 5625767248687 := by
  apply lucas 5625767248687 3 [2, 3, 3, 13, 37, 53, 139, 193, 457] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 139 (by decide) (by decide) (by decide +kernel)
    · exact small 193 (by decide) (by decide) (by decide +kernel)
    · exact small 457 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime344263 : Nat.Prime 344263 := by
  apply lucas 344263 6 [2, 3, 181, 317] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 181 (by decide) (by decide) (by decide +kernel)
    · exact small 317 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime7175817973 : Nat.Prime 7175817973 := by
  apply lucas 7175817973 2 [2, 2, 3, 3, 3, 193, 344263] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 193 (by decide) (by decide) (by decide +kernel)
    · exact prime344263
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime37888318897441 : Nat.Prime 37888318897441 := by
  apply lucas 37888318897441 14 [2, 2, 2, 2, 2, 3, 5, 11, 7175817973] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime7175817973
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime86656268566282183151 : Nat.Prime 86656268566282183151 := by
  apply lucas 86656268566282183151 11 [2, 5, 5, 149, 307, 37888318897441] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 149 (by decide) (by decide) (by decide +kernel)
    · exact small 307 (by decide) (by decide) (by decide +kernel)
    · exact prime37888318897441
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime21487 : Nat.Prime 21487 := by
  apply lucas 21487 3 [2, 3, 3581] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3581 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime174775259 : Nat.Prime 174775259 := by
  apply lucas 174775259 2 [2, 7, 7, 83, 21487] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime21487
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime3145954663 : Nat.Prime 3145954663 := by
  apply lucas 3145954663 3 [2, 3, 3, 174775259] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime174775259
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime572381836983566689 : Nat.Prime 572381836983566689 := by
  apply lucas 572381836983566689 11 [2, 2, 2, 2, 2, 3, 13, 19, 7673, 3145954663] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 7673 (by decide) (by decide) (by decide +kernel)
    · exact prime3145954663
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime8235109336690846723986161 : Nat.Prime 8235109336690846723986161 := by
  apply lucas 8235109336690846723986161 15 [2, 2, 2, 2, 5, 17, 71, 149, 572381836983566689] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 149 (by decide) (by decide) (by decide +kernel)
    · exact prime572381836983566689
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime11953 : Nat.Prime 11953 := by
  apply lucas 11953 5 [2, 2, 2, 2, 3, 3, 83] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime158138191 : Nat.Prime 158138191 := by
  apply lucas 158138191 6 [2, 3, 3, 3, 5, 7, 7, 11953] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime11953
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime2134387368610417 : Nat.Prime 2134387368610417 := by
  apply lucas 2134387368610417 11 [2, 2, 2, 2, 3, 3, 3, 157, 199, 158138191] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 157 (by decide) (by decide) (by decide +kernel)
    · exact small 199 (by decide) (by decide) (by decide +kernel)
    · exact prime158138191
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime150287 : Nat.Prime 150287 := by
  apply lucas 150287 5 [2, 163, 461] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact small 163 (by decide) (by decide) (by decide +kernel)
    · exact small 461 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime2349023 : Nat.Prime 2349023 := by
  apply lucas 2349023 5 [2, 13, 167, 541] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 167 (by decide) (by decide) (by decide +kernel)
    · exact small 541 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime11491 : Nat.Prime 11491 := by
  apply lucas 11491 3 [2, 3, 5, 383] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 383 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime71593 : Nat.Prime 71593 := by
  apply lucas 71593 5 [2, 2, 2, 3, 19, 157] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 157 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime147449 : Nat.Prime 147449 := by
  apply lucas 147449 3 [2, 2, 2, 7, 2633] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 2633 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime25707142489064167 : Nat.Prime 25707142489064167 := by
  apply lucas 25707142489064167 5 [2, 3, 3, 3, 13, 3469, 71593, 147449] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3469 (by decide) (by decide) (by decide +kernel)
    · exact prime71593
    · exact prime147449
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime432589 : Nat.Prime 432589 := by
  apply lucas 432589 2 [2, 2, 3, 13, 47, 59] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1730357 : Nat.Prime 1730357 := by
  apply lucas 1730357 2 [2, 2, 432589] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime432589
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime172768293618482115228229856003 : Nat.Prime 172768293618482115228229856003 := by
  apply lucas 172768293618482115228229856003 2 [2, 13, 13, 11491, 1730357, 25707142489064167] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime11491
    · exact prime1730357
    · exact prime25707142489064167
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime17661023 : Nat.Prime 17661023 := by
  apply lucas 17661023 5 [2, 1171, 7541] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact small 1171 (by decide) (by decide) (by decide +kernel)
    · exact small 7541 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime211932277 : Nat.Prime 211932277 := by
  apply lucas 211932277 5 [2, 2, 3, 17661023] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime17661023
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime79638304766856507377778616296087448490695649 : Nat.Prime 79638304766856507377778616296087448490695649 := by
  apply lucas 79638304766856507377778616296087448490695649 3 [2, 2, 2, 2, 2, 11, 37, 167, 211932277, 172768293618482115228229856003] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 167 (by decide) (by decide) (by decide +kernel)
    · exact prime211932277
    · exact prime172768293618482115228229856003
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1505447 : Nat.Prime 1505447 := by
  apply lucas 1505447 5 [2, 19, 173, 229] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 173 (by decide) (by decide) (by decide +kernel)
    · exact small 229 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime43441 : Nat.Prime 43441 := by
  apply lucas 43441 11 [2, 2, 2, 2, 3, 5, 181] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 181 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime7068569257 : Nat.Prime 7068569257 := by
  apply lucas 7068569257 5 [2, 2, 2, 3, 3, 7, 97, 191, 757] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 191 (by decide) (by decide) (by decide +kernel)
    · exact small 757 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime13821503 : Nat.Prime 13821503 := by
  apply lucas 13821503 5 [2, 61, 193, 587] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 193 (by decide) (by decide) (by decide +kernel)
    · exact small 587 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1394711 : Nat.Prime 1394711 := by
  apply lucas 1394711 26 [2, 5, 211, 661] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 211 (by decide) (by decide) (by decide +kernel)
    · exact small 661 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime101089 : Nat.Prime 101089 := by
  apply lucas 101089 31 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1817825866271 : Nat.Prime 1817825866271 := by
  apply lucas 1817825866271 7 [2, 5, 17, 139, 761, 101089] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 139 (by decide) (by decide) (by decide +kernel)
    · exact small 761 (by decide) (by decide) (by decide +kernel)
    · exact prime101089
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime61654440233248340616559 : Nat.Prime 61654440233248340616559 := by
  apply lucas 61654440233248340616559 7 [2, 3, 3, 7, 193, 1394711, 1817825866271] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 193 (by decide) (by decide) (by decide +kernel)
    · exact prime1394711
    · exact prime1817825866271
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime67187 : Nat.Prime 67187 := by
  apply lucas 67187 2 [2, 7, 4799] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 4799 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1468976569 : Nat.Prime 1468976569 := by
  apply lucas 1468976569 13 [2, 2, 2, 3, 911, 67187] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 911 (by decide) (by decide) (by decide +kernel)
    · exact prime67187
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime5875906277 : Nat.Prime 5875906277 := by
  apply lucas 5875906277 2 [2, 2, 1468976569] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime1468976569
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime756209897 : Nat.Prime 756209897 := by
  apply lucas 756209897 3 [2, 2, 2, 13, 1289, 5641] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1289 (by decide) (by decide) (by decide +kernel)
    · exact small 5641 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime11783 : Nat.Prime 11783 := by
  apply lucas 11783 5 [2, 43, 137] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 137 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime164963 : Nat.Prime 164963 := by
  apply lucas 164963 2 [2, 7, 11783] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime11783
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime314953 : Nat.Prime 314953 := by
  apply lucas 314953 13 [2, 2, 2, 3, 11, 1193] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1193 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime203459639 : Nat.Prime 203459639 := by
  apply lucas 203459639 11 [2, 17, 19, 314953] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime314953
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1006899372850711 : Nat.Prime 1006899372850711 := by
  apply lucas 1006899372850711 7 [2, 3, 5, 164963, 203459639] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime164963
    · exact prime203459639
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime5272122424631112473919174709 : Nat.Prime 5272122424631112473919174709 := by
  apply lucas 5272122424631112473919174709 6 [2, 2, 3, 577, 756209897, 1006899372850711] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 577 (by decide) (by decide) (by decide +kernel)
    · exact prime756209897
    · exact prime1006899372850711
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime443986517867884505878629378943727 : Nat.Prime 443986517867884505878629378943727 := by
  apply lucas 443986517867884505878629378943727 7 [2, 13, 41, 79, 5272122424631112473919174709] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime5272122424631112473919174709
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime26828803997912886929710867041891989490486893845712448833 : Nat.Prime 26828803997912886929710867041891989490486893845712448833 := by
  apply lucas 26828803997912886929710867041891989490486893845712448833 3 [2, 2, 2, 2, 2, 2, 197, 433, 1193, 1579, 5875906277, 443986517867884505878629378943727] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 197 (by decide) (by decide) (by decide +kernel)
    · exact small 433 (by decide) (by decide) (by decide +kernel)
    · exact small 1193 (by decide) (by decide) (by decide +kernel)
    · exact small 1579 (by decide) (by decide) (by decide +kernel)
    · exact prime5875906277
    · exact prime443986517867884505878629378943727
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime3690437 : Nat.Prime 3690437 := by
  apply lucas 3690437 2 [2, 2, 173, 5333] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 173 (by decide) (by decide) (by decide +kernel)
    · exact small 5333 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime164504919713 : Nat.Prime 164504919713 := by
  apply lucas 164504919713 3 [2, 2, 2, 2, 2, 7, 199, 3690437] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 199 (by decide) (by decide) (by decide +kernel)
    · exact prime3690437
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime63691 : Nat.Prime 63691 := by
  apply lucas 63691 15 [2, 3, 5, 11, 193] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 193 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime66863 : Nat.Prime 66863 := by
  apply lucas 66863 5 [2, 101, 331] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact small 101 (by decide) (by decide) (by decide +kernel)
    · exact small 331 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime86743 : Nat.Prime 86743 := by
  apply lucas 86743 3 [2, 3, 3, 61, 79] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime4684123 : Nat.Prime 4684123 := by
  apply lucas 4684123 3 [2, 3, 3, 3, 86743] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime86743
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime12011 : Nat.Prime 12011 := by
  apply lucas 12011 2 [2, 5, 1201] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1201 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime112522002707 : Nat.Prime 112522002707 := by
  apply lucas 112522002707 2 [2, 12011, 4684123] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact prime12011
    · exact prime4684123
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime544746695517252923 : Nat.Prime 544746695517252923 := by
  apply lucas 544746695517252923 2 [2, 887, 2729, 112522002707] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact small 887 (by decide) (by decide) (by decide +kernel)
    · exact small 2729 (by decide) (by decide) (by decide +kernel)
    · exact prime112522002707
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime10894933910345058461 : Nat.Prime 10894933910345058461 := by
  apply lucas 10894933910345058461 3 [2, 2, 5, 544746695517252923] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime544746695517252923
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime21789867820690116923 : Nat.Prime 21789867820690116923 := by
  apply lucas 21789867820690116923 2 [2, 10894933910345058461] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact by decide +kernel
    · exact prime10894933910345058461
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime20407993 : Nat.Prime 20407993 := by
  apply lucas 20407993 5 [2, 2, 2, 3, 11, 23, 3361] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3361 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime950730248890788022133396044477987 : Nat.Prime 950730248890788022133396044477987 := by
  apply lucas 950730248890788022133396044477987 2 [2, 3, 349, 1021, 20407993, 21789867820690116923] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 349 (by decide) (by decide) (by decide +kernel)
    · exact small 1021 (by decide) (by decide) (by decide +kernel)
    · exact prime20407993
    · exact prime21789867820690116923
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime4884164093883941177660049098586324302977543600799 : Nat.Prime 4884164093883941177660049098586324302977543600799 := by
  apply lucas 4884164093883941177660049098586324302977543600799 7 [2, 7, 199, 433, 63691, 66863, 950730248890788022133396044477987] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 199 (by decide) (by decide) (by decide +kernel)
    · exact small 433 (by decide) (by decide) (by decide +kernel)
    · exact prime63691
    · exact prime66863
    · exact prime950730248890788022133396044477987
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime15193 : Nat.Prime 15193 := by
  apply lucas 15193 5 [2, 2, 2, 3, 3, 211] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 211 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime18287 : Nat.Prime 18287 := by
  apply lucas 18287 5 [2, 41, 223] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 223 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime7812551 : Nat.Prime 7812551 := by
  apply lucas 7812551 13 [2, 5, 5, 37, 41, 103] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 103 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1218757957 : Nat.Prime 1218757957 := by
  apply lucas 1218757957 5 [2, 2, 3, 13, 7812551] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime7812551
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime26986333437777017 : Nat.Prime 26986333437777017 := by
  apply lucas 26986333437777017 3 [2, 2, 2, 89, 137, 227, 1218757957] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 137 (by decide) (by decide) (by decide +kernel)
    · exact small 227 (by decide) (by decide) (by decide +kernel)
    · exact prime1218757957
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime20492753 : Nat.Prime 20492753 := by
  apply lucas 20492753 3 [2, 2, 2, 2, 7, 17, 47, 229] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 229 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime176383 : Nat.Prime 176383 := by
  apply lucas 176383 3 [2, 3, 3, 41, 239] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 239 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime54631 : Nat.Prime 54631 := by
  apply lucas 54631 6 [2, 3, 3, 5, 607] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 607 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime195593 : Nat.Prime 195593 := by
  apply lucas 195593 3 [2, 2, 2, 23, 1063] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1063 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime156941 : Nat.Prime 156941 := by
  apply lucas 156941 2 [2, 2, 5, 7, 19, 59] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime37038077 : Nat.Prime 37038077 := by
  apply lucas 37038077 2 [2, 2, 59, 156941] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime156941
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime6042277 : Nat.Prime 6042277 := by
  apply lucas 6042277 2 [2, 2, 3, 3, 3, 3, 17, 1097] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1097 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime24169109 : Nat.Prime 24169109 := by
  apply lucas 24169109 2 [2, 2, 6042277] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime6042277
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime34487 : Nat.Prime 34487 := by
  apply lucas 34487 5 [2, 43, 401] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 401 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime603681734184069586580090396931991 : Nat.Prime 603681734184069586580090396931991 := by
  apply lucas 603681734184069586580090396931991 21 [2, 3, 5, 61, 34487, 54631, 195593, 24169109, 37038077] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime34487
    · exact prime54631
    · exact prime195593
    · exact prime24169109
    · exact prime37038077
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime21221 : Nat.Prime 21221 := by
  apply lucas 21221 2 [2, 2, 5, 1061] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1061 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime93630827 : Nat.Prime 93630827 := by
  apply lucas 93630827 2 [2, 6737, 6949] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact small 6737 (by decide) (by decide) (by decide +kernel)
    · exact small 6949 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime540437 : Nat.Prime 540437 := by
  apply lucas 540437 2 [2, 2, 13, 19, 547] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 547 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime3242623 : Nat.Prime 3242623 := by
  apply lucas 3242623 3 [2, 3, 540437] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime540437
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime8223291929 : Nat.Prime 8223291929 := by
  apply lucas 8223291929 3 [2, 2, 2, 317, 3242623] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 317 (by decide) (by decide) (by decide +kernel)
    · exact prime3242623
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1874910559813 : Nat.Prime 1874910559813 := by
  apply lucas 1874910559813 2 [2, 2, 3, 19, 8223291929] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime8223291929
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime11249463358879 : Nat.Prime 11249463358879 := by
  apply lucas 11249463358879 6 [2, 3, 1874910559813] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime1874910559813
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime26012211786441160350193369 : Nat.Prime 26012211786441160350193369 := by
  apply lucas 26012211786441160350193369 19 [2, 2, 2, 3, 3, 7, 7, 7, 93630827, 11249463358879] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime93630827
    · exact prime11249463358879
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime160619474372352289412737508720216839225805656328990879953332340439 : Nat.Prime 160619474372352289412737508720216839225805656328990879953332340439 := by
  apply lucas 160619474372352289412737508720216839225805656328990879953332340439 7 [2, 241, 21221, 26012211786441160350193369, 603681734184069586580090396931991] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact small 241 (by decide) (by decide) (by decide +kernel)
    · exact prime21221
    · exact prime26012211786441160350193369
    · exact prime603681734184069586580090396931991
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime54217 : Nat.Prime 54217 := by
  apply lucas 54217 5 [2, 2, 2, 3, 3, 3, 251] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 251 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime2328563701 : Nat.Prime 2328563701 := by
  apply lucas 2328563701 2 [2, 2, 3, 3, 3, 3, 5, 5, 23, 29, 431] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 431 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime535006138814359 : Nat.Prime 535006138814359 := by
  apply lucas 535006138814359 3 [2, 3, 149, 257, 2328563701] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 149 (by decide) (by decide) (by decide +kernel)
    · exact small 257 (by decide) (by decide) (by decide +kernel)
    · exact prime2328563701
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime23671 : Nat.Prime 23671 := by
  apply lucas 23671 3 [2, 3, 3, 5, 263] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 263 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime13822297 : Nat.Prime 13822297 := by
  apply lucas 13822297 5 [2, 2, 2, 3, 269, 2141] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 269 (by decide) (by decide) (by decide +kernel)
    · exact small 2141 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime23173 : Nat.Prime 23173 := by
  apply lucas 23173 5 [2, 2, 3, 1931] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1931 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime68821 : Nat.Prime 68821 := by
  apply lucas 68821 14 [2, 2, 3, 5, 31, 37] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1514063 : Nat.Prime 1514063 := by
  apply lucas 1514063 10 [2, 11, 68821] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime68821
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime48221 : Nat.Prime 48221 := by
  apply lucas 48221 2 [2, 2, 5, 2411] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 2411 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime261936473 : Nat.Prime 261936473 := by
  apply lucas 261936473 3 [2, 2, 2, 7, 97, 48221] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime48221
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime690425252357051 : Nat.Prime 690425252357051 := by
  apply lucas 690425252357051 2 [2, 5, 5, 7, 17, 443, 261936473] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 443 (by decide) (by decide) (by decide +kernel)
    · exact prime261936473
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime1425581775963810620189 : Nat.Prime 1425581775963810620189 := by
  apply lucas 1425581775963810620189 2 [2, 2, 11, 167, 281, 690425252357051] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 167 (by decide) (by decide) (by decide +kernel)
    · exact small 281 (by decide) (by decide) (by decide +kernel)
    · exact prime690425252357051
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime2851163551927621240379 : Nat.Prime 2851163551927621240379 := by
  apply lucas 2851163551927621240379 2 [2, 1425581775963810620189] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact by decide +kernel
    · exact prime1425581775963810620189
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime21647 : Nat.Prime 21647 := by
  apply lucas 21647 5 [2, 79, 137] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 137 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime628152647 : Nat.Prime 628152647 := by
  apply lucas 628152647 5 [2, 11, 1319, 21647] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1319 (by decide) (by decide) (by decide +kernel)
    · exact prime21647
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime307451 : Nat.Prime 307451 := by
  apply lucas 307451 7 [2, 5, 5, 11, 13, 43] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime285054211381848373 : Nat.Prime 285054211381848373 := by
  apply lucas 285054211381848373 2 [2, 2, 3, 3, 41, 307451, 628152647] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime307451
    · exact prime628152647
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime5325712219 : Nat.Prime 5325712219 := by
  apply lucas 5325712219 2 [2, 3, 3, 317, 601, 1553] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 317 (by decide) (by decide) (by decide +kernel)
    · exact small 601 (by decide) (by decide) (by decide +kernel)
    · exact small 1553 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime770331882906061372919508154795663 : Nat.Prime 770331882906061372919508154795663 := by
  apply lucas 770331882906061372919508154795663 12 [2, 3, 23, 3677, 5325712219, 285054211381848373] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3677 (by decide) (by decide) (by decide +kernel)
    · exact prime5325712219
    · exact prime285054211381848373
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime68625988504811774259364670661552948915363901845035416371912463477873783063 : Nat.Prime 68625988504811774259364670661552948915363901845035416371912463477873783063 := by
  apply lucas 68625988504811774259364670661552948915363901845035416371912463477873783063 3 [2, 3, 11, 103, 269, 487, 23173, 1514063, 2851163551927621240379, 770331882906061372919508154795663] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 103 (by decide) (by decide) (by decide +kernel)
    · exact small 269 (by decide) (by decide) (by decide +kernel)
    · exact small 487 (by decide) (by decide) (by decide +kernel)
    · exact prime23173
    · exact prime1514063
    · exact prime2851163551927621240379
    · exact prime770331882906061372919508154795663
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime22109 : Nat.Prime 22109 := by
  apply lucas 22109 2 [2, 2, 5527] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 5527 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime15242475217 : Nat.Prime 15242475217 := by
  apply lucas 15242475217 11 [2, 2, 2, 2, 3, 53, 271, 22109] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 271 (by decide) (by decide) (by decide +kernel)
    · exact prime22109
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime436097 : Nat.Prime 436097 := by
  apply lucas 436097 3 [2, 2, 2, 2, 2, 2, 2, 3407] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3407 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime214499 : Nat.Prime 214499 := by
  apply lucas 214499 2 [2, 23, 4663] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 4663 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime75913 : Nat.Prime 75913 := by
  apply lucas 75913 5 [2, 2, 2, 3, 3163] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3163 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime18023719939 : Nat.Prime 18023719939 := by
  apply lucas 18023719939 2 [2, 3, 7, 5653, 75913] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 5653 (by decide) (by decide) (by decide +kernel)
    · exact prime75913
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime38174238830803 : Nat.Prime 38174238830803 := by
  apply lucas 38174238830803 3 [2, 3, 353, 18023719939] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 353 (by decide) (by decide) (by decide +kernel)
    · exact prime18023719939
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime13229 : Nat.Prime 13229 := by
  apply lucas 13229 2 [2, 2, 3307] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3307 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime70431197 : Nat.Prime 70431197 := by
  apply lucas 70431197 2 [2, 2, 11, 11, 11, 13229] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime13229
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime326562679 : Nat.Prime 326562679 := by
  apply lucas 326562679 3 [2, 3, 3, 3, 3, 13, 29, 5347] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 5347 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime146953205551 : Nat.Prime 146953205551 := by
  apply lucas 146953205551 3 [2, 3, 3, 5, 5, 326562679] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime326562679
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime790213628135575388966168143142483 : Nat.Prime 790213628135575388966168143142483 := by
  apply lucas 790213628135575388966168143142483 2 [2, 70431197, 146953205551, 38174238830803] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact prime70431197
    · exact prime146953205551
    · exact prime38174238830803
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime29401 : Nat.Prime 29401 := by
  apply lucas 29401 13 [2, 2, 2, 3, 5, 5, 7, 7] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime804259 : Nat.Prime 804259 := by
  apply lucas 804259 2 [2, 3, 3, 7, 13, 491] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 491 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime106451721241 : Nat.Prime 106451721241 := by
  apply lucas 106451721241 7 [2, 2, 2, 3, 5, 1103, 804259] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1103 (by decide) (by decide) (by decide +kernel)
    · exact prime804259
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime450122470065779747569067591270642666322821996987747 : Nat.Prime 450122470065779747569067591270642666322821996987747 := by
  apply lucas 450122470065779747569067591270642666322821996987747 2 [2, 7, 13, 29401, 106451721241, 790213628135575388966168143142483] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime29401
    · exact prime106451721241
    · exact prime790213628135575388966168143142483
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime727183 : Nat.Prime 727183 := by
  apply lucas 727183 3 [2, 3, 3, 71, 569] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 569 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime248927757868131890277330541567820045256364273970773286542188386932989391 : Nat.Prime 248927757868131890277330541567820045256364273970773286542188386932989391 := by
  apply lucas 248927757868131890277330541567820045256364273970773286542188386932989391 7 [2, 3, 5, 271, 214499, 436097, 727183, 450122470065779747569067591270642666322821996987747] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 271 (by decide) (by decide) (by decide +kernel)
    · exact prime214499
    · exact prime436097
    · exact prime727183
    · exact prime450122470065779747569067591270642666322821996987747
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime104147 : Nat.Prime 104147 := by
  apply lucas 104147 2 [2, 7, 43, 173] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 173 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime10457 : Nat.Prime 10457 := by
  apply lucas 10457 3 [2, 2, 2, 1307] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1307 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime33532316861411 : Nat.Prime 33532316861411 := by
  apply lucas 33532316861411 6 [2, 5, 3079, 10457, 104147] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 3079 (by decide) (by decide) (by decide +kernel)
    · exact prime10457
    · exact prime104147
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime8047756046738641 : Nat.Prime 8047756046738641 := by
  apply lucas 8047756046738641 22 [2, 2, 2, 2, 3, 5, 33532316861411] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime33532316861411
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime12953 : Nat.Prime 12953 := by
  apply lucas 12953 3 [2, 2, 2, 1619] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1619 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime351856975891 : Nat.Prime 351856975891 := by
  apply lucas 351856975891 10 [2, 3, 5, 7, 7, 17, 1087, 12953] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 1087 (by decide) (by decide) (by decide +kernel)
    · exact prime12953
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime31133636305610209482201109050392404721 : Nat.Prime 31133636305610209482201109050392404721 := by
  apply lucas 31133636305610209482201109050392404721 3 [2, 2, 2, 2, 5, 167, 277, 2971, 351856975891, 8047756046738641] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 167 (by decide) (by decide) (by decide +kernel)
    · exact small 277 (by decide) (by decide) (by decide +kernel)
    · exact small 2971 (by decide) (by decide) (by decide +kernel)
    · exact prime351856975891
    · exact prime8047756046738641
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime80929 : Nat.Prime 80929 := by
  apply lucas 80929 19 [2, 2, 2, 2, 2, 3, 3, 281] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 281 (by decide) (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime13267 : Nat.Prime 13267 := by
  apply lucas 13267 3 [2, 3, 3, 11, 67] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime56377 : Nat.Prime 56377 := by
  apply lucas 56377 5 [2, 2, 2, 3, 3, 3, 3, 3, 29] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime493649414941 : Nat.Prime 493649414941 := by
  apply lucas 493649414941 6 [2, 2, 3, 5, 11, 13267, 56377] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact prime13267
    · exact prime56377
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem prime40122362455616221971122353 : Nat.Prime 40122362455616221971122353 := by
  apply lucas 40122362455616221971122353 13 [2, 2, 2, 2, 3, 7, 127, 293, 1193, 5449, 493649414941] (by decide) (by decide) (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact by decide +kernel
    · exact small 127 (by decide) (by decide) (by decide +kernel)
    · exact small 293 (by decide) (by decide) (by decide +kernel)
    · exact small 1193 (by decide) (by decide) (by decide +kernel)
    · exact small 5449 (by decide) (by decide) (by decide +kernel)
    · exact prime493649414941
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude101 : Excludes 101 := by
  apply certify 101 [7432339208719, 341117531003194129] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨prime7432339208719, by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime341117531003194129, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude103 : Excludes 103 := by
  apply certify 103 [3976656429941438590393] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime3976656429941438590393, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude109 : Excludes 109 := by
  apply certify 109 [745988807] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime745988807, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude131 : Excludes 131 := by
  apply certify 131 [10350794431055162386718619237468234569] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime10350794431055162386718619237468234569, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude137 : Excludes 137 := by
  apply certify 137 [32032215596496435569] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime32032215596496435569, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude139 : Excludes 139 := by
  apply certify 139 [5625767248687] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime5625767248687, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude149 : Excludes 149 := by
  apply certify 149 [86656268566282183151, 8235109336690846723986161] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨prime86656268566282183151, by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime8235109336690846723986161, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude157 : Excludes 157 := by
  apply certify 157 [2134387368610417] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime2134387368610417, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude163 : Excludes 163 := by
  apply certify 163 [150287] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime150287, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude167 : Excludes 167 := by
  apply certify 167 [2349023, 79638304766856507377778616296087448490695649] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨prime2349023, by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime79638304766856507377778616296087448490695649, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude173 : Excludes 173 := by
  apply certify 173 [1505447] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime1505447, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude179 : Excludes 179 := by
  apply certify 179 [359, 1433] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨small 359 (by decide) (by decide) (by decide +kernel), by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨small 1433 (by decide) (by decide) (by decide +kernel), by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude181 : Excludes 181 := by
  apply certify 181 [43441] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime43441, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude191 : Excludes 191 := by
  apply certify 191 [383, 7068569257] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨small 383 (by decide) (by decide) (by decide +kernel), by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime7068569257, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude193 : Excludes 193 := by
  apply certify 193 [13821503, 61654440233248340616559] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨prime13821503, by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime61654440233248340616559, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude197 : Excludes 197 := by
  apply certify 197 [26828803997912886929710867041891989490486893845712448833] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime26828803997912886929710867041891989490486893845712448833, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude199 : Excludes 199 := by
  apply certify 199 [164504919713, 4884164093883941177660049098586324302977543600799] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨prime164504919713, by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime4884164093883941177660049098586324302977543600799, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude211 : Excludes 211 := by
  apply certify 211 [15193] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime15193, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude223 : Excludes 223 := by
  apply certify 223 [18287] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime18287, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude227 : Excludes 227 := by
  apply certify 227 [26986333437777017] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime26986333437777017, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude229 : Excludes 229 := by
  apply certify 229 [20492753] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime20492753, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude233 : Excludes 233 := by
  apply certify 233 [1399] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨small 1399 (by decide) (by decide) (by decide +kernel), by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude239 : Excludes 239 := by
  apply certify 239 [176383] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime176383, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude241 : Excludes 241 := by
  apply certify 241 [160619474372352289412737508720216839225805656328990879953332340439] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime160619474372352289412737508720216839225805656328990879953332340439, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude251 : Excludes 251 := by
  apply certify 251 [503, 54217] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨small 503 (by decide) (by decide) (by decide +kernel), by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime54217, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude257 : Excludes 257 := by
  apply certify 257 [535006138814359] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime535006138814359, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude263 : Excludes 263 := by
  apply certify 263 [23671] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime23671, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude269 : Excludes 269 := by
  apply certify 269 [13822297, 68625988504811774259364670661552948915363901845035416371912463477873783063] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨prime13822297, by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime68625988504811774259364670661552948915363901845035416371912463477873783063, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude271 : Excludes 271 := by
  apply certify 271 [15242475217, 248927757868131890277330541567820045256364273970773286542188386932989391] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨prime15242475217, by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨prime248927757868131890277330541567820045256364273970773286542188386932989391, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude277 : Excludes 277 := by
  apply certify 277 [31133636305610209482201109050392404721] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime31133636305610209482201109050392404721, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude281 : Excludes 281 := by
  apply certify 281 [80929] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime80929, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude283 : Excludes 283 := by
  apply certify 283 [9623] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨small 9623 (by decide) (by decide) (by decide +kernel), by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem exclude293 : Excludes 293 := by
  apply certify 293 [40122362455616221971122353] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact ⟨prime40122362455616221971122353, by decide, by decide +kernel, by decide +kernel⟩
  · decide +kernel

def verified : List ℕ :=
  [101, 103, 109, 131, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

/-- The walk of any positive multiple of a verified exponent avoids powers. -/
theorem multiples {p : ℕ} (h : p ∈ verified) : Excludes p := by
  simp only [verified, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude101
  · exact exclude103
  · exact exclude109
  · exact exclude131
  · exact exclude137
  · exact exclude139
  · exact exclude149
  · exact exclude157
  · exact exclude163
  · exact exclude167
  · exact exclude173
  · exact exclude179
  · exact exclude181
  · exact exclude191
  · exact exclude193
  · exact exclude197
  · exact exclude199
  · exact exclude211
  · exact exclude223
  · exact exclude227
  · exact exclude229
  · exact exclude233
  · exact exclude239
  · exact exclude241
  · exact exclude251
  · exact exclude257
  · exact exclude263
  · exact exclude269
  · exact exclude271
  · exact exclude277
  · exact exclude281
  · exact exclude283
  · exact exclude293

def exceptions : List ℕ := [13, 17, 31, 61, 89, 107, 127]

private def prior : List ℕ :=
  [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151]

set_option maxRecDepth 8192 in
private theorem split_primes (p : ℕ) (hl : 7 ≤ p) (hu : p ≤ 300) (hp : p.Prime)
    (hn : p ∉ prior) : p ∈ verified ∨ p ∈ exceptions := by
  let f := fun d : ℕ => decide (7 ≤ d → d.Prime → d ∉ prior → d ∈ verified ∨ d ∈ exceptions)
  have check : every f 301 = true := by decide +kernel
  exact (of_decide_eq_true ((every_iff f 301).mp check p (by omega))) hl hp hn

private theorem upper (p m : ℕ) (lo : 150 < p) (hi : p ≤ 300) (hp : p.Prime)
    (hn : p ∉ prior) :
    ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p) := by
  rcases split_primes p (by omega) hi hp hn with h | h
  · exact multiples h p m hp.pos dvd_rfl
  · simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at h
    omega

/-- It now suffices to handle seven exponents for the entire coprime branch through 300. -/
theorem suffices_seven
    (rest : ∀ p m : ℕ, p ∈ exceptions → p.Prime → Odd m →
      Nat.gcd (m^p) (2^p-1) = 1 →
      ((m : ZMod (2^p-1))^p+1)^p = 3^p →
      ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p)) :
    OMA.R_oeis_a163511_R1_H4_R1_H1_R1.H1 := by
  intro p m hi hp lo hn hm hg he
  rcases split_primes p lo hi hp hn with h | h
  · exact multiples h p m hp.pos dvd_rfl
  · exact rest p m h hp hm hg he

end BinaryWalk

theorem OMA.solution : OMA.R_oeis_a163511_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro p m lo hi hp _ hn _ _ _
  exact BinaryWalk.upper p m lo hi hp hn
