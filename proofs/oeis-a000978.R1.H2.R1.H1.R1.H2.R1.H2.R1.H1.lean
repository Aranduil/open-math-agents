import OMAReductions.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
The Vrba–Reix recurrence is checked once for each exponent 301+4i,
0 ≤ i < 75. The only possible return at time p-1 is at 313.
There the Wagstaff number itself is prime, by four Lucas certificates.
In particular this rules out the composite case independently of its
least factor. The same argument handles both possible residue classes.
-/

open OMA.S_oeis_a000978

private def grid : ℕ := 0x74098762958673e10b3222da2e2b0e12a5fc908558d741fc31697c1bd63109f4e9457a556528777ecb3ed6988aa7b6f74a7ffe673a08714f29d038ac3e0e48d12128b0b88cbc6748b1a503c4e4c23a81cb8adb77b3f0b8d42ecf5f5fc09d19263fdffd8bd556177c02523b58416f4f504fa036ad382d32e50782542301284baa4ed53d351b4e698572b28c7b89a485c2f6d78599c5b438bb126a5a8ed68af80ff5aa08575bcd7d3db3155b5f422305d146b8ea3fa66dacfc00
private def grid32 : ℕ := 0x835592797aa0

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

private lemma test_grid {n G L : ℕ} (ht : 1 < n) (hu : n ≤ L*L)
    (hG : every (fun j => Nat.beq (Nat.mod G (j+1)) 0) L = true)
    (h : n.gcd G = 1) : n.Prime := by
  by_contra hn
  have hr := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hv : n.minFac ≤ L := by
    by_contra! hgt
    nlinarith [Nat.mul_self_lt_mul_self hgt]
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have h2 := hm.two_le
  have v := (every_iff _ _).mp hG (n.minFac-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n.minFac)] at v
  have hdiv : n.minFac ∣ G := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true v)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd n) hdiv
  rw [h] at bad
  have := Nat.le_of_dvd (by decide : 0<1) bad
  omega

set_option maxRecDepth 9000 in
private lemma okGrid : every (fun j => Nat.beq (Nat.mod grid (j+1)) 0) 1024 = true :=
  by decide +kernel

private lemma okGrid32 : every (fun j => Nat.beq (Nat.mod grid32 (j+1)) 0) 32 = true :=
  by decide +kernel

private def tiny (n : ℕ) : Bool :=
  if n ≤ 32 then decide (Nat.Prime n)
  else if n ≤ 1024 then Nat.beq (n.gcd grid32) 1
  else decide (n ≤ 1048576) && Nat.beq (n.gcd grid) 1

private lemma tiny_ok {n : ℕ} (h : tiny n = true) : n.Prime := by
  unfold tiny at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · exact test_grid (by omega) (by omega) okGrid32 (Nat.eq_of_beq_eq_true h)
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  exact test_grid (by omega) h.1 okGrid (Nat.eq_of_beq_eq_true h.2)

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

/- Each row contains a prime, a base, and the factors of p-1 encoded in
   21-bit fields. Large factors refer only to lower-numbered rows. -/
private def recordP (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight 0x80001c0000a00002d17910ed0c81554403ffe00c3100555801934009c200139000788002740009e00035000088000340001a000070000280000c000040e0000000000000000000000000000000000000000015555555555555555555555555555555555555555555555555555555555555555555555555555560000000000000000000000000000000085e042c5b20035b001508006940020200061000088000340000e000050000180000c0000400002000010000094c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043fbc043fbc03fbc043fbc0440000000000000000000000000000000000000000000000000000000000000000000000000060a48000340000a00003000010000080000400002000010880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000933a9b0800000000000000000000000000000000000000000000000000000000000000000000000000000000000002aac0001a000070000280000c000060000203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001554aab (971*i)) (2^971)

private def stored (i : ℕ) : ℕ := (recordP i) % 2^480

private def decode (q : ℕ) : ℕ :=
  if q ≤ 1048576 then q else stored (q-1048577)

private def known (i q : ℕ) : Bool :=
  if q ≤ 1048576 then tiny q else decide (q-1048577 < i)

private lemma known_ok {i q : ℕ} (h : known i q = true)
    (prev : ∀ j < i, (stored j).Prime) : (decode q).Prime := by
  unfold known at h
  unfold decode
  split at h <;> rename_i e
  · rw [if_pos e]
    exact tiny_ok h
  · rw [if_neg e]
    exact prev _ (of_decide_eq_true h)

private def allFactors (p a i : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun n _ => Nat.beq n 1)
    (fun _ prev n z =>
       if n=1 then true else
       let tag := z%2097152
       let t := decode tag
       known i tag && (Nat.beq (n%t) 0 &&
         (!(Nat.beq (power p 480 a ((p-1)/t)) 1) && prev (n/t) (z/2097152))))

private lemma modulus_pow {p e a : ℕ} (hp : 1 < p) (he : e < 2^480) :
    power p 480 a e = 1 ↔ (a : ZMod p)^e = 1 := by
  rw [power_ok hp _ _ _ he, ← Nat.cast_pow]
  have h : ((a^e : ℕ) : ZMod p) = 1 ↔ a^e ≡ 1 [MOD p] := by
    simpa using (ZMod.natCast_eq_natCast_iff (a^e) 1 p)
  rw [h]
  change a^e % p = 1 ↔ a^e % p = 1%p
  rw [Nat.mod_eq_of_lt hp]

private lemma factors_ok {p a i : ℕ} (hp : 1<p) (hu : p<2^480)
    (prev : ∀ j < i, (stored j).Prime) (fuel z n : ℕ)
    (h : allFactors p a i fuel n z = true) :
    ∀ q : ℕ, q.Prime → q ∣ n → (a : ZMod p)^((p-1)/q) ≠ 1 := by
  induction fuel generalizing n z with
  | zero =>
    have hn : n=1 := Nat.eq_of_beq_eq_true h
    intro q hq hd
    subst n
    exact (hq.not_dvd_one hd).elim
  | succ fuel ih =>
    intro q hq hd
    by_cases hn : n=1
    · subst n
      exact (hq.not_dvd_one hd).elim
    let tag := z%2097152
    let t := decode tag
    change (if n = 1 then true else
      known i tag && (Nat.beq (n%t) 0 &&
      (!(Nat.beq (power p 480 a ((p-1)/t)) 1) &&
        allFactors p a i fuel (n/t) (z/2097152)))) = true at h
    rw [if_neg hn, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    have ht : t.Prime := known_ok h.1 prev
    have div : t ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.2.1)
    have splitq : q ∣ t*(n/t) := (Nat.mul_div_cancel' div).symm ▸ hd
    rcases hq.dvd_mul.mp splitq with hqt | hqn
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ht).mp hqt
      rw [eq]
      intro bad
      have bound : (p-1)/t < 2^480 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hn1 := (modulus_pow hp bound).mpr bad
      have ne := h.2.2.1
      simp [hn1] at ne
    · exact ih _ _ h.2.2.2 q hq hqn

private def correctP (i : ℕ) : Bool :=
  let p := stored i
  let a := recordP i / 2^480 % 256
  decide (1 < p) && (Nat.beq (power p 480 a (p-1)) 1 &&
    allFactors p a i 23 (p-1) (recordP i / 2^488))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private lemma allP : every correctP 4 = true := by decide +kernel

private lemma certified : ∀ i < 4, (stored i).Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    let p := stored i
    let a := recordP i / 2^480 % 256
    let z := recordP i / 2^488
    have hu : p < 2^480 := Nat.mod_lt _ (by decide)
    have ok := (every_iff _ _).mp allP i hi
    change (decide (1 < p) && (Nat.beq (power p 480 a (p-1)) 1 &&
      allFactors p a i 23 (p-1) z)) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    have prev : ∀ j < i, (stored j).Prime := fun j hj => ih j hj (hj.trans hi)
    refine lucas_primality p (a : ZMod p) ?_ (factors_ok ok.1 hu prev _ _ _ ok.2.2)
    exact (modulus_pow ok.1 (by omega)).mp (Nat.eq_of_beq_eq_true ok.2.1)

private def stepAt (m i : ℕ) : ℕ :=
  Nat.rec ((m+3)/2) (fun _ r => (r*r + m - 2) % m) i

private lemma cast_start (m : ℕ) (ho : m % 2 = 1) :
    (((m+3)/2 : ℕ) : ZMod m) = (3 : ZMod m) * 2⁻¹ := by
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)
  have hu : (2 : ZMod m) * 2⁻¹ = 1 := by
    simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 hc
  have h : (((m+3)/2 : ℕ) : ZMod m) * 2 = 3 := by
    have he : (m+3)/2 * 2 = m+3 := by omega
    have hh := congrArg (fun x : ℕ => (x : ZMod m)) he
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self, zero_add] using hh
  rw [← h, mul_assoc, hu, mul_one]

private lemma cast_step (m : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (i : ℕ) :
    (stepAt m i : ZMod m) = S m i := by
  induction i with
  | zero =>
    rw [S]
    exact cast_start m ho
  | succ i ih =>
    change ((((stepAt m i * stepAt m i + m - 2) % m : ℕ) : ZMod m)) = _
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, Nat.cast_ofNat, add_zero, ih, S, sq]

private def testReturn (p : ℕ) : Bool :=
  let m := W p
  decide (p = 313 ∨ (2 ≤ m ∧ m % 2 = 1 ∧
    stepAt m (p-1) % m ≠ stepAt m 0 % m))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private lemma allReturns : every (fun i => testReturn (301+4*i)) 75 = true := by
  decide +kernel

private lemma force313 (p : ℕ) (lo : 300 < p) (hi : p ≤ 600) (hp : p%4=1)
    (hit : S (W p) (p-1) = S (W p) 0) : p = 313 := by
  have check := (every_iff _ _).mp allReturns ((p-301)/4) (by omega)
  rw [show 301+4*((p-301)/4) = p by omega] at check
  unfold testReturn at check
  dsimp only at check
  rw [decide_eq_true_eq] at check
  rcases check with ok|⟨hsize,hOdd,hne⟩
  · exact ok
  rw [← cast_step _ hsize hOdd, ← cast_step _ hsize hOdd] at hit
  have equal := congrArg (fun x : ZMod (W p) => x.val) hit
  simp only [ZMod.val_natCast] at equal
  exact (hne equal).elim

private lemma prime313 : (W 313).Prime := by
  have h : W 313 = stored 3 := by decide +kernel
  exact h.symm ▸ certified 3 (by decide)

theorem OMA.solution : OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _ hp hit composite
  have h := force313 p lo hi hp hit
  subst p
  exact (composite prime313).elim
