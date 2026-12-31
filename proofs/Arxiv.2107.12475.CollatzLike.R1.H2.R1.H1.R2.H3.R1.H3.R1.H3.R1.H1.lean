import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H1.

We verify all exponents n in (86093442, 258280326] in the fourteen residue classes
modulo 162 using a Hensel lifting tree modulo 3 ^ 50. Lifting each of the 14
classes one level to 28 surviving classes mod 486 (2 * 3 ^ 5), then six levels
to 1792 surviving classes mod 354294 (2 * 3 ^ 11), and descending six further
levels (each subtree having at most 64 leaves) covers every n < 258280326
(2 * 3 ^ 17). Since 258280326 % 162 = 0 is outside the fourteen classes, no
endpoint case is needed.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

private def K : ℕ := 50
private def M : ℕ := 717897987691852588770249

private theorem M_eq : (3 : ℕ) ^ K = M := by
  unfold K M; decide +kernel

private def powTwoMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powTwoMod m fuel (n / 2)
    (t * t * (if n % 2 = 0 then 1 else 2)) % m

private theorem powTwoMod_eq (m fuel n : ℕ) (h : n < 2 ^ fuel) :
    powTwoMod m fuel n = 2 ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powTwoMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powTwoMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else 2) = (2 : ℕ) ^ (n % 2) := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh <;> simp [hh]
    rw [hbit]
    calc
      _ = (2 ^ (n / 2) * 2 ^ (n / 2) * 2 ^ (n % 2)) % m :=
        ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)
      _ = 2 ^ n % m := by rw [← pow_add, ← pow_add]; congr 2; omega

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private theorem pow2_period_exists (k : ℕ) : ∃ c, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * c := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3, ?_⟩
    have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    rw [hpow, hc, show 2 * k + 1 = k + (k + 1) by omega, pow_add 3 k (k + 1)]
    simp only [pow_succ]
    ring

private theorem pow2_mod_period (k n : ℕ) :
    2 ^ n % 3 ^ (k + 1) = 2 ^ (n % (2 * 3 ^ k)) % 3 ^ (k + 1) := by
  obtain ⟨c, hc⟩ := pow2_period_exists k
  have h1 : 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
    change 2 ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 % 3 ^ (k + 1)
    rw [hc, Nat.add_mul_mod_self_left]
  have hq : 2 ^ (2 * 3 ^ k * (n / (2 * 3 ^ k))) ≡ 1 [MOD 3 ^ (k + 1)] := by
    rw [pow_mul]
    simpa only [one_pow] using h1.pow (n / (2 * 3 ^ k))
  have hfull : 2 ^ n ≡ 2 ^ (n % (2 * 3 ^ k)) [MOD 3 ^ (k + 1)] := by
    conv_lhs => rw [← Nat.div_add_mod n (2 * 3 ^ k), pow_add]
    simpa only [one_mul] using hq.mul (Nat.ModEq.refl (2 ^ (n % (2 * 3 ^ k))))
  exact hfull

private def stepPow : ℕ → ℕ
  | 0 => 4 % M
  | j + 1 => let t := stepPow j; ((t * t) % M * t) % M

private theorem stepPow_eq (j : ℕ) : stepPow j = 2 ^ (2 * 3 ^ j) % M := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stepPow, ih]
    have hpow : 2 ^ (2 * 3 ^ (j + 1)) = 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
    rw [hpow]
    change ((2 ^ (2 * 3 ^ j) % M * (2 ^ (2 * 3 ^ j) % M)) % M * (2 ^ (2 * 3 ^ j) % M)) % M = _
    have h1 : (2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M) ≡
        2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
      (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    have h2 : ((2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M)) % M ≡
        2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
      (Nat.mod_modEq _ _).trans h1
    exact h2.mul (Nat.mod_modEq _ _)

private theorem mul_step_eq (k r x s : ℕ) (hx : x = 2 ^ r % M)
    (hs : s = 2 ^ (2 * 3 ^ (k - 1)) % M) :
    (x * s) % M = 2 ^ (r + 2 * 3 ^ (k - 1)) % M := by
  rw [hx, hs, pow_add]
  exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))

private theorem digit_from_period (k r x n : ℕ) (hk : k < K) (hx : x = 2 ^ r % M)
    (hmod : n % (2 * 3 ^ k) = r) (hdig : x / 3 ^ k % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  apply digitTwo (i := k)
  rw [digitModPow (2 ^ n) (k + 1) k (by omega), pow2_mod_period k n, hmod,
    ← digitModPow (2 ^ r) (k + 1) k (by omega), digitModPow (2 ^ r) K k hk,
    M_eq, ← hx]
  exact hdig

private def treeOk (leaf : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, r, x => leaf r x
  | d + 1, p, stepExp, s, r, x =>
    let x1 := (x * s) % M
    let x2 := (x1 * s) % M
    let s' := ((s * s) % M * s) % M
    let p' := 3 * p
    let stepExp' := 3 * stepExp
    ((x / p % 3 == 2) || treeOk leaf d p' stepExp' s' r x) &&
    ((x1 / p % 3 == 2) || treeOk leaf d p' stepExp' s' (r + stepExp) x1) &&
    ((x2 / p % 3 == 2) || treeOk leaf d p' stepExp' s' (r + 2 * stepExp) x2)

private theorem treeOk_sound (leaf : ℕ → ℕ → Bool) (P : ℕ → Prop) :
    ∀ (d k p stepExp s r x n : ℕ),
      1 ≤ k → k + d ≤ K →
      p = 3 ^ k →
      stepExp = 2 * 3 ^ (k - 1) →
      s = 2 ^ (2 * 3 ^ (k - 1)) % M →
      x = 2 ^ r % M →
      n % (2 * 3 ^ (k - 1)) = r →
      treeOk leaf d p stepExp s r x = true →
      (∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + d - 1)) = r' →
        leaf r' x' = true → P n) →
      2 ∈ Nat.digits 3 (2 ^ n) ∨ P n
  | 0, k, p, stepExp, s, r, x, n, hk1, hkd, hp, hse, hs, hx, hmod, hok, hleaf => by
    simp only [treeOk] at hok
    exact Or.inr (hleaf r x hx (by simpa using hmod) hok)
  | d + 1, k, p, stepExp, s, r, x, n, hk1, hkd, hp, hse, hs, hx, hmod, hok, hleaf => by
    simp only [treeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨h0, h1⟩, h2⟩
    have hperiod_eq : 2 * 3 ^ k = 3 * (2 * 3 ^ (k - 1)) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hdiv_mod : n % (2 * 3 ^ k) =
        r + (n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1))) * (2 * 3 ^ (k - 1)) := by
      have hdvd : 2 * 3 ^ (k - 1) ∣ 2 * 3 ^ k := ⟨3, by rw [hperiod_eq]; ring⟩
      have hm : (n % (2 * 3 ^ k)) % (2 * 3 ^ (k - 1)) = r := by
        rw [Nat.mod_mod_of_dvd n hdvd]; exact hmod
      have hda := Nat.div_add_mod (n % (2 * 3 ^ k)) (2 * 3 ^ (k - 1))
      rw [hm, mul_comm] at hda
      omega
    have ht_lt : n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1)) < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc
        n % (2 * 3 ^ k) < 2 * 3 ^ k := Nat.mod_lt _ (by positivity)
        _ = 3 * (2 * 3 ^ (k - 1)) := hperiod_eq
    have hp' : 3 * p = 3 ^ (k + 1) := by rw [hp, pow_succ]; ring
    have hse' : 3 * stepExp = 2 * 3 ^ k := by rw [hse, hperiod_eq]
    have hs' : ((s * s) % M * s) % M = 2 ^ (2 * 3 ^ k) % M := by
      have hpow : 2 ^ (2 * 3 ^ k) =
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; rw [hperiod_eq]; ring
      rw [hs, hpow]
      have ha : (2 ^ (2 * 3 ^ (k - 1)) % M) * (2 ^ (2 * 3 ^ (k - 1)) % M) ≡
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) [MOD M] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have hb : ((2 ^ (2 * 3 ^ (k - 1)) % M) * (2 ^ (2 * 3 ^ (k - 1)) % M)) % M ≡
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) [MOD M] :=
        (Nat.mod_modEq _ _).trans ha
      exact hb.mul (Nat.mod_modEq _ _)
    have hx1 : (x * s) % M = 2 ^ (r + stepExp) % M := by
      rw [hse]; exact mul_step_eq k r x s hx hs
    have hx2 : (((x * s) % M) * s) % M = 2 ^ (r + 2 * stepExp) % M := by
      have hr2 : r + 2 * stepExp = (r + stepExp) + 2 * 3 ^ (k - 1) := by rw [hse]; omega
      rw [hr2]
      exact mul_step_eq k (r + stepExp) ((x * s) % M) s hx1 hs
    have hleaf' : ∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + 1 + d - 1)) = r' →
        leaf r' x' = true → P n := by
      intro r' x' hx' hm' hl'
      apply hleaf r' x' hx'
      · have hexp : k + (d + 1) - 1 = k + 1 + d - 1 := by omega
        rw [hexp]
        exact hm'
      · exact hl'
    have hk_lt : k < K := by omega
    set t := n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1))
    interval_cases t
    · have hm0 : n % (2 * 3 ^ k) = r := by simpa using hdiv_mod
      rcases h0 with hd | hsub
      · exact Or.inl (digit_from_period k r x n hk_lt hx hm0 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          r x n (by omega) (by omega) hp' hse' hs' hx hm0 hsub hleaf'
    · have hm1 : n % (2 * 3 ^ k) = r + stepExp := by rw [hse]; simpa using hdiv_mod
      rcases h1 with hd | hsub
      · exact Or.inl (digit_from_period k (r + stepExp) ((x * s) % M) n hk_lt hx1 hm1 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          (r + stepExp) ((x * s) % M) n (by omega) (by omega) hp' hse' hs' hx1 hm1 hsub hleaf'
    · have hm2 : n % (2 * 3 ^ k) = r + 2 * stepExp := by rw [hse]; exact hdiv_mod
      rcases h2 with hd | hsub
      · exact Or.inl (digit_from_period k (r + 2 * stepExp) (((x * s) % M * s) % M) n
          hk_lt hx2 hm2 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          (r + 2 * stepExp) (((x * s) % M * s) % M) n (by omega) (by omega)
          hp' hse' hs' hx2 hm2 hsub hleaf'

private def leafSmall (r x : ℕ) : Bool :=
  decide (r ≤ 86093442) || hasTwo 32 (x / 387420489)

private def s5 : ℕ := 229137022032925920400711
private def s6 : ℕ := 538057349190384192194284
private def s12 : ℕ := 510361490616755575594285

private theorem s5_eq : s5 = 2 ^ (2 * 3 ^ 4) % M := by
  rw [← stepPow_eq 4]; unfold s5; decide +kernel

private theorem s6_eq : s6 = 2 ^ (2 * 3 ^ 5) % M := by
  rw [← stepPow_eq 5]; unfold s6; decide +kernel

private theorem s12_eq : s12 = 2 ^ (2 * 3 ^ 11) % M := by
  rw [← stepPow_eq 11]; unfold s12; decide +kernel

private def sub12 (r : ℕ) : Prop :=
  treeOk leafSmall 6 531441 354294 s12 r (powTwoMod M 19 r) = true

private theorem sub12_sound (r n : ℕ) (hr : r < 354294) (hmod : n % 354294 = r)
    (hlo : 86093442 < n) (hhi : n < 258280326) (hok : sub12 r) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 19 r = 2 ^ r % M := powTwoMod_eq M 19 r (by omega)
  have hs : s12 = 2 ^ (2 * 3 ^ (12 - 1)) % M := by
    rw [show 12 - 1 = 11 from rfl]; exact s12_eq
  have hm : n % (2 * 3 ^ (12 - 1)) = r := by
    rw [show 2 * 3 ^ (12 - 1) = 354294 by norm_num]; exact hmod
  have hres := treeOk_sound leafSmall (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    6 12 531441 354294 s12 r (powTwoMod M 19 r) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hok (by
      intro r' x' hx' hm' hlf
      have heq : n = r' := by
        have hlt : n < 2 * 3 ^ (12 + 6 - 1) := by
          have : 2 * 3 ^ (12 + 6 - 1) = 258280326 := by norm_num
          omega
        rw [Nat.mod_eq_of_lt hlt] at hm'
        exact hm'
      rw [heq] at hlo ⊢
      simp only [leafSmall, Bool.or_eq_true, decide_eq_true_eq] at hlf
      have hht : hasTwo 32 (x' / 387420489) = true := hlf.resolve_left (by omega)
      obtain ⟨i, hi, hdig⟩ := hasTwoSound 32 _ hht
      apply digitTwo (i := 18 + i)
      rw [digitModPow (2 ^ r') K (18 + i) (by unfold K; omega),
        M_eq, ← hx', pow_add, ← Nat.div_div_eq_div_mul,
        show (3 : ℕ) ^ 18 = 387420489 by norm_num]
      exact hdig)
  rcases hres with h | h <;> exact h

private theorem row486_sound (c : ℕ) (hc : c < 2 ^ 9) (roots : List ℕ)
    (hlift : treeOk (fun r _ => decide (r ∈ roots)) 6 729 486 s6 c (powTwoMod M 9 c) = true)
    (hall : ∀ r ∈ roots, sub12 r)
    (n : ℕ) (hmod : n % 486 = c) (hlo : 86093442 < n) (hhi : n < 258280326) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 9 c = 2 ^ c % M := powTwoMod_eq M 9 c hc
  have hs : s6 = 2 ^ (2 * 3 ^ (6 - 1)) % M := by
    rw [show 6 - 1 = 5 from rfl]; exact s6_eq
  have hm : n % (2 * 3 ^ (6 - 1)) = c := by
    rw [show 2 * 3 ^ (6 - 1) = 486 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r ∈ roots)) (fun m => m % 354294 ∈ roots)
    6 6 729 486 s6 c (powTwoMod M 9 c) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h354 : 2 * 3 ^ (6 + 6 - 1) = 354294 := by norm_num
      rw [h354] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · exact sub12_sound (n % 354294) n (Nat.mod_lt _ (by decide)) rfl hlo hhi (hall _ hmem)

private theorem row162_sound (c : ℕ) (hc : c < 2 ^ 8) (r1 r2 : ℕ)
    (hlift : treeOk (fun r _ => decide (r = r1 ∨ r = r2)) 1 243 162 s5 c (powTwoMod M 8 c) = true)
    (n : ℕ) (hmod : n % 162 = c)
    (h1 : n % 486 = r1 → 2 ∈ Nat.digits 3 (2 ^ n))
    (h2 : n % 486 = r2 → 2 ∈ Nat.digits 3 (2 ^ n)) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 c = 2 ^ c % M := powTwoMod_eq M 8 c hc
  have hs : s5 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact s5_eq
  have hm : n % (2 * 3 ^ (5 - 1)) = c := by
    rw [show 2 * 3 ^ (5 - 1) = 162 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r = r1 ∨ r = r2))
    (fun m => m % 486 = r1 ∨ m % 486 = r2)
    1 5 243 162 s5 c (powTwoMod M 8 c) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h486 : 2 * 3 ^ (5 + 1 - 1) = 486 := by norm_num
      rw [h486] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | (hm1 | hm2)
  · exact h
  · exact h1 hm1
  · exact h2 hm2

private theorem mem_cons_ok {a : ℕ} {l : List ℕ} (ha : sub12 a) (hl : ∀ r ∈ l, sub12 r) :
    ∀ r ∈ a :: l, sub12 r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ha
  · exact hl r hr

private theorem mem_nil_ok : ∀ r ∈ ([] : List ℕ), sub12 r := by
  intro r hr; cases hr

private theorem t_2 : sub12 2 := by unfold sub12; decide +kernel
private theorem t_118100 : sub12 118100 := by unfold sub12; decide +kernel
private theorem t_39368 : sub12 39368 := by unfold sub12; decide +kernel
private theorem t_157466 : sub12 157466 := by unfold sub12; decide +kernel
private theorem t_13124 : sub12 13124 := by unfold sub12; decide +kernel
private theorem t_249320 : sub12 249320 := by unfold sub12; decide +kernel
private theorem t_52490 : sub12 52490 := by unfold sub12; decide +kernel
private theorem t_288686 : sub12 288686 := by unfold sub12; decide +kernel
private theorem t_122474 : sub12 122474 := by unfold sub12; decide +kernel
private theorem t_240572 : sub12 240572 := by unfold sub12; decide +kernel
private theorem t_83108 : sub12 83108 := by unfold sub12; decide +kernel
private theorem t_201206 : sub12 201206 := by unfold sub12; decide +kernel
private theorem t_17498 : sub12 17498 := by unfold sub12; decide +kernel
private theorem t_135596 : sub12 135596 := by unfold sub12; decide +kernel
private theorem t_96230 : sub12 96230 := by unfold sub12; decide +kernel
private theorem t_332426 : sub12 332426 := by unfold sub12; decide +kernel
private theorem t_40826 : sub12 40826 := by unfold sub12; decide +kernel
private theorem t_158924 : sub12 158924 := by unfold sub12; decide +kernel
private theorem t_80192 : sub12 80192 := by unfold sub12; decide +kernel
private theorem t_198290 : sub12 198290 := by unfold sub12; decide +kernel
private theorem t_145802 : sub12 145802 := by unfold sub12; decide +kernel
private theorem t_263900 : sub12 263900 := by unfold sub12; decide +kernel
private theorem t_185168 : sub12 185168 := by unfold sub12; decide +kernel
private theorem t_303266 : sub12 303266 := by unfold sub12; decide +kernel
private theorem t_123932 : sub12 123932 := by unfold sub12; decide +kernel
private theorem t_242030 : sub12 242030 := by unfold sub12; decide +kernel
private theorem t_163298 : sub12 163298 := by unfold sub12; decide +kernel
private theorem t_281396 : sub12 281396 := by unfold sub12; decide +kernel
private theorem t_32078 : sub12 32078 := by unfold sub12; decide +kernel
private theorem t_268274 : sub12 268274 := by unfold sub12; decide +kernel
private theorem t_228908 : sub12 228908 := by unfold sub12; decide +kernel
private theorem t_347006 : sub12 347006 := by unfold sub12; decide +kernel
private theorem t_13610 : sub12 13610 := by unfold sub12; decide +kernel
private theorem t_131708 : sub12 131708 := by unfold sub12; decide +kernel
private theorem t_52976 : sub12 52976 := by unfold sub12; decide +kernel
private theorem t_171074 : sub12 171074 := by unfold sub12; decide +kernel
private theorem t_26732 : sub12 26732 := by unfold sub12; decide +kernel
private theorem t_262928 : sub12 262928 := by unfold sub12; decide +kernel
private theorem t_66098 : sub12 66098 := by unfold sub12; decide +kernel
private theorem t_302294 : sub12 302294 := by unfold sub12; decide +kernel
private theorem t_48602 : sub12 48602 := by unfold sub12; decide +kernel
private theorem t_284798 : sub12 284798 := by unfold sub12; decide +kernel
private theorem t_87968 : sub12 87968 := by unfold sub12; decide +kernel
private theorem t_324164 : sub12 324164 := by unfold sub12; decide +kernel
private theorem t_179822 : sub12 179822 := by unfold sub12; decide +kernel
private theorem t_297920 : sub12 297920 := by unfold sub12; decide +kernel
private theorem t_219188 : sub12 219188 := by unfold sub12; decide +kernel
private theorem t_337286 : sub12 337286 := by unfold sub12; decide +kernel
private theorem t_159410 : sub12 159410 := by unfold sub12; decide +kernel
private theorem t_277508 : sub12 277508 := by unfold sub12; decide +kernel
private theorem t_198776 : sub12 198776 := by unfold sub12; decide +kernel
private theorem t_316874 : sub12 316874 := by unfold sub12; decide +kernel
private theorem t_54434 : sub12 54434 := by unfold sub12; decide +kernel
private theorem t_172532 : sub12 172532 := by unfold sub12; decide +kernel
private theorem t_93800 : sub12 93800 := by unfold sub12; decide +kernel
private theorem t_211898 : sub12 211898 := by unfold sub12; decide +kernel
private theorem t_10694 : sub12 10694 := by unfold sub12; decide +kernel
private theorem t_128792 : sub12 128792 := by unfold sub12; decide +kernel
private theorem t_89426 : sub12 89426 := by unfold sub12; decide +kernel
private theorem t_325622 : sub12 325622 := by unfold sub12; decide +kernel
private theorem t_76304 : sub12 76304 := by unfold sub12; decide +kernel
private theorem t_194402 : sub12 194402 := by unfold sub12; decide +kernel
private theorem t_115670 : sub12 115670 := by unfold sub12; decide +kernel
private theorem t_233768 : sub12 233768 := by unfold sub12; decide +kernel
private def R_2 : List ℕ := [2, 118100, 39368, 157466, 13124, 249320, 52490, 288686, 122474, 240572, 83108, 201206, 17498, 135596, 96230, 332426, 40826, 158924, 80192, 198290, 145802, 263900, 185168, 303266, 123932, 242030, 163298, 281396, 32078, 268274, 228908, 347006, 13610, 131708, 52976, 171074, 26732, 262928, 66098, 302294, 48602, 284798, 87968, 324164, 179822, 297920, 219188, 337286, 159410, 277508, 198776, 316874, 54434, 172532, 93800, 211898, 10694, 128792, 89426, 325622, 76304, 194402, 115670, 233768]
private theorem lift_2 : treeOk (fun r _ => decide (r ∈ R_2)) 6 729 486 s6 2 (powTwoMod M 9 2) = true := by unfold R_2; decide +kernel
private theorem all_2 : ∀ r ∈ R_2, sub12 r := (mem_cons_ok t_2 (mem_cons_ok t_118100 (mem_cons_ok t_39368 (mem_cons_ok t_157466 (mem_cons_ok t_13124 (mem_cons_ok t_249320 (mem_cons_ok t_52490 (mem_cons_ok t_288686 (mem_cons_ok t_122474 (mem_cons_ok t_240572 (mem_cons_ok t_83108 (mem_cons_ok t_201206 (mem_cons_ok t_17498 (mem_cons_ok t_135596 (mem_cons_ok t_96230 (mem_cons_ok t_332426 (mem_cons_ok t_40826 (mem_cons_ok t_158924 (mem_cons_ok t_80192 (mem_cons_ok t_198290 (mem_cons_ok t_145802 (mem_cons_ok t_263900 (mem_cons_ok t_185168 (mem_cons_ok t_303266 (mem_cons_ok t_123932 (mem_cons_ok t_242030 (mem_cons_ok t_163298 (mem_cons_ok t_281396 (mem_cons_ok t_32078 (mem_cons_ok t_268274 (mem_cons_ok t_228908 (mem_cons_ok t_347006 (mem_cons_ok t_13610 (mem_cons_ok t_131708 (mem_cons_ok t_52976 (mem_cons_ok t_171074 (mem_cons_ok t_26732 (mem_cons_ok t_262928 (mem_cons_ok t_66098 (mem_cons_ok t_302294 (mem_cons_ok t_48602 (mem_cons_ok t_284798 (mem_cons_ok t_87968 (mem_cons_ok t_324164 (mem_cons_ok t_179822 (mem_cons_ok t_297920 (mem_cons_ok t_219188 (mem_cons_ok t_337286 (mem_cons_ok t_159410 (mem_cons_ok t_277508 (mem_cons_ok t_198776 (mem_cons_ok t_316874 (mem_cons_ok t_54434 (mem_cons_ok t_172532 (mem_cons_ok t_93800 (mem_cons_ok t_211898 (mem_cons_ok t_10694 (mem_cons_ok t_128792 (mem_cons_ok t_89426 (mem_cons_ok t_325622 (mem_cons_ok t_76304 (mem_cons_ok t_194402 (mem_cons_ok t_115670 (mem_cons_ok t_233768 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_43904 : sub12 43904 := by unfold sub12; decide +kernel
private theorem t_162002 : sub12 162002 := by unfold sub12; decide +kernel
private theorem t_83270 : sub12 83270 := by unfold sub12; decide +kernel
private theorem t_201368 : sub12 201368 := by unfold sub12; decide +kernel
private theorem t_57026 : sub12 57026 := by unfold sub12; decide +kernel
private theorem t_293222 : sub12 293222 := by unfold sub12; decide +kernel
private theorem t_96392 : sub12 96392 := by unfold sub12; decide +kernel
private theorem t_332588 : sub12 332588 := by unfold sub12; decide +kernel
private theorem t_127010 : sub12 127010 := by unfold sub12; decide +kernel
private theorem t_245108 : sub12 245108 := by unfold sub12; decide +kernel
private theorem t_166376 : sub12 166376 := by unfold sub12; decide +kernel
private theorem t_284474 : sub12 284474 := by unfold sub12; decide +kernel
private theorem t_22034 : sub12 22034 := by unfold sub12; decide +kernel
private theorem t_140132 : sub12 140132 := by unfold sub12; decide +kernel
private theorem t_61400 : sub12 61400 := by unfold sub12; decide +kernel
private theorem t_179498 : sub12 179498 := by unfold sub12; decide +kernel
private theorem t_16202 : sub12 16202 := by unfold sub12; decide +kernel
private theorem t_252398 : sub12 252398 := by unfold sub12; decide +kernel
private theorem t_55568 : sub12 55568 := by unfold sub12; decide +kernel
private theorem t_291764 : sub12 291764 := by unfold sub12; decide +kernel
private theorem t_147422 : sub12 147422 := by unfold sub12; decide +kernel
private theorem t_265520 : sub12 265520 := by unfold sub12; decide +kernel
private theorem t_186788 : sub12 186788 := by unfold sub12; decide +kernel
private theorem t_304886 : sub12 304886 := by unfold sub12; decide +kernel
private theorem t_20576 : sub12 20576 := by unfold sub12; decide +kernel
private theorem t_138674 : sub12 138674 := by unfold sub12; decide +kernel
private theorem t_99308 : sub12 99308 := by unfold sub12; decide +kernel
private theorem t_335504 : sub12 335504 := by unfold sub12; decide +kernel
private theorem t_33698 : sub12 33698 := by unfold sub12; decide +kernel
private theorem t_269894 : sub12 269894 := by unfold sub12; decide +kernel
private theorem t_230528 : sub12 230528 := by unfold sub12; decide +kernel
private theorem t_348626 : sub12 348626 := by unfold sub12; decide +kernel
private theorem t_13772 : sub12 13772 := by unfold sub12; decide +kernel
private theorem t_249968 : sub12 249968 := by unfold sub12; decide +kernel
private theorem t_210602 : sub12 210602 := by unfold sub12; decide +kernel
private theorem t_328700 : sub12 328700 := by unfold sub12; decide +kernel
private theorem t_144992 : sub12 144992 := by unfold sub12; decide +kernel
private theorem t_263090 : sub12 263090 := by unfold sub12; decide +kernel
private theorem t_105626 : sub12 105626 := by unfold sub12; decide +kernel
private theorem t_223724 : sub12 223724 := by unfold sub12; decide +kernel
private theorem t_57512 : sub12 57512 := by unfold sub12; decide +kernel
private theorem t_293708 : sub12 293708 := by unfold sub12; decide +kernel
private theorem t_96878 : sub12 96878 := by unfold sub12; decide +kernel
private theorem t_333074 : sub12 333074 := by unfold sub12; decide +kernel
private theorem t_188732 : sub12 188732 := by unfold sub12; decide +kernel
private theorem t_306830 : sub12 306830 := by unfold sub12; decide +kernel
private theorem t_228098 : sub12 228098 := by unfold sub12; decide +kernel
private theorem t_346196 : sub12 346196 := by unfold sub12; decide +kernel
private theorem t_42932 : sub12 42932 := by unfold sub12; decide +kernel
private theorem t_161030 : sub12 161030 := by unfold sub12; decide +kernel
private theorem t_82298 : sub12 82298 := by unfold sub12; decide +kernel
private theorem t_200396 : sub12 200396 := by unfold sub12; decide +kernel
private theorem t_147908 : sub12 147908 := by unfold sub12; decide +kernel
private theorem t_266006 : sub12 266006 := by unfold sub12; decide +kernel
private theorem t_187274 : sub12 187274 := by unfold sub12; decide +kernel
private theorem t_305372 : sub12 305372 := by unfold sub12; decide +kernel
private theorem t_64802 : sub12 64802 := by unfold sub12; decide +kernel
private theorem t_182900 : sub12 182900 := by unfold sub12; decide +kernel
private theorem t_104168 : sub12 104168 := by unfold sub12; decide +kernel
private theorem t_222266 : sub12 222266 := by unfold sub12; decide +kernel
private theorem t_77924 : sub12 77924 := by unfold sub12; decide +kernel
private theorem t_314120 : sub12 314120 := by unfold sub12; decide +kernel
private theorem t_117290 : sub12 117290 := by unfold sub12; decide +kernel
private theorem t_353486 : sub12 353486 := by unfold sub12; decide +kernel
private def R_164 : List ℕ := [43904, 162002, 83270, 201368, 57026, 293222, 96392, 332588, 127010, 245108, 166376, 284474, 22034, 140132, 61400, 179498, 16202, 252398, 55568, 291764, 147422, 265520, 186788, 304886, 20576, 138674, 99308, 335504, 33698, 269894, 230528, 348626, 13772, 249968, 210602, 328700, 144992, 263090, 105626, 223724, 57512, 293708, 96878, 333074, 188732, 306830, 228098, 346196, 42932, 161030, 82298, 200396, 147908, 266006, 187274, 305372, 64802, 182900, 104168, 222266, 77924, 314120, 117290, 353486]
private theorem lift_164 : treeOk (fun r _ => decide (r ∈ R_164)) 6 729 486 s6 164 (powTwoMod M 9 164) = true := by unfold R_164; decide +kernel
private theorem all_164 : ∀ r ∈ R_164, sub12 r := (mem_cons_ok t_43904 (mem_cons_ok t_162002 (mem_cons_ok t_83270 (mem_cons_ok t_201368 (mem_cons_ok t_57026 (mem_cons_ok t_293222 (mem_cons_ok t_96392 (mem_cons_ok t_332588 (mem_cons_ok t_127010 (mem_cons_ok t_245108 (mem_cons_ok t_166376 (mem_cons_ok t_284474 (mem_cons_ok t_22034 (mem_cons_ok t_140132 (mem_cons_ok t_61400 (mem_cons_ok t_179498 (mem_cons_ok t_16202 (mem_cons_ok t_252398 (mem_cons_ok t_55568 (mem_cons_ok t_291764 (mem_cons_ok t_147422 (mem_cons_ok t_265520 (mem_cons_ok t_186788 (mem_cons_ok t_304886 (mem_cons_ok t_20576 (mem_cons_ok t_138674 (mem_cons_ok t_99308 (mem_cons_ok t_335504 (mem_cons_ok t_33698 (mem_cons_ok t_269894 (mem_cons_ok t_230528 (mem_cons_ok t_348626 (mem_cons_ok t_13772 (mem_cons_ok t_249968 (mem_cons_ok t_210602 (mem_cons_ok t_328700 (mem_cons_ok t_144992 (mem_cons_ok t_263090 (mem_cons_ok t_105626 (mem_cons_ok t_223724 (mem_cons_ok t_57512 (mem_cons_ok t_293708 (mem_cons_ok t_96878 (mem_cons_ok t_333074 (mem_cons_ok t_188732 (mem_cons_ok t_306830 (mem_cons_ok t_228098 (mem_cons_ok t_346196 (mem_cons_ok t_42932 (mem_cons_ok t_161030 (mem_cons_ok t_82298 (mem_cons_ok t_200396 (mem_cons_ok t_147908 (mem_cons_ok t_266006 (mem_cons_ok t_187274 (mem_cons_ok t_305372 (mem_cons_ok t_64802 (mem_cons_ok t_182900 (mem_cons_ok t_104168 (mem_cons_ok t_222266 (mem_cons_ok t_77924 (mem_cons_ok t_314120 (mem_cons_ok t_117290 (mem_cons_ok t_353486 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_8 : sub12 8 := by unfold sub12; decide +kernel
private theorem t_118106 : sub12 118106 := by unfold sub12; decide +kernel
private theorem t_39374 : sub12 39374 := by unfold sub12; decide +kernel
private theorem t_157472 : sub12 157472 := by unfold sub12; decide +kernel
private theorem t_131228 : sub12 131228 := by unfold sub12; decide +kernel
private theorem t_249326 : sub12 249326 := by unfold sub12; decide +kernel
private theorem t_170594 : sub12 170594 := by unfold sub12; decide +kernel
private theorem t_288692 : sub12 288692 := by unfold sub12; decide +kernel
private theorem t_161846 : sub12 161846 := by unfold sub12; decide +kernel
private theorem t_279944 : sub12 279944 := by unfold sub12; decide +kernel
private theorem t_201212 : sub12 201212 := by unfold sub12; decide +kernel
private theorem t_319310 : sub12 319310 := by unfold sub12; decide +kernel
private theorem t_56870 : sub12 56870 := by unfold sub12; decide +kernel
private theorem t_293066 : sub12 293066 := by unfold sub12; decide +kernel
private theorem t_96236 : sub12 96236 := by unfold sub12; decide +kernel
private theorem t_332432 : sub12 332432 := by unfold sub12; decide +kernel
private theorem t_53954 : sub12 53954 := by unfold sub12; decide +kernel
private theorem t_290150 : sub12 290150 := by unfold sub12; decide +kernel
private theorem t_93320 : sub12 93320 := by unfold sub12; decide +kernel
private theorem t_329516 : sub12 329516 := by unfold sub12; decide +kernel
private theorem t_67076 : sub12 67076 := by unfold sub12; decide +kernel
private theorem t_185174 : sub12 185174 := by unfold sub12; decide +kernel
private theorem t_106442 : sub12 106442 := by unfold sub12; decide +kernel
private theorem t_224540 : sub12 224540 := by unfold sub12; decide +kernel
private theorem t_137060 : sub12 137060 := by unfold sub12; decide +kernel
private theorem t_255158 : sub12 255158 := by unfold sub12; decide +kernel
private theorem t_97694 : sub12 97694 := by unfold sub12; decide +kernel
private theorem t_215792 : sub12 215792 := by unfold sub12; decide +kernel
private theorem t_32084 : sub12 32084 := by unfold sub12; decide +kernel
private theorem t_268280 : sub12 268280 := by unfold sub12; decide +kernel
private theorem t_228914 : sub12 228914 := by unfold sub12; decide +kernel
private theorem t_347012 : sub12 347012 := by unfold sub12; decide +kernel
private theorem t_17990 : sub12 17990 := by unfold sub12; decide +kernel
private theorem t_254186 : sub12 254186 := by unfold sub12; decide +kernel
private theorem t_214820 : sub12 214820 := by unfold sub12; decide +kernel
private theorem t_332918 : sub12 332918 := by unfold sub12; decide +kernel
private theorem t_31112 : sub12 31112 := by unfold sub12; decide +kernel
private theorem t_149210 : sub12 149210 := by unfold sub12; decide +kernel
private theorem t_109844 : sub12 109844 := by unfold sub12; decide +kernel
private theorem t_346040 : sub12 346040 := by unfold sub12; decide +kernel
private theorem t_22364 : sub12 22364 := by unfold sub12; decide +kernel
private theorem t_140462 : sub12 140462 := by unfold sub12; decide +kernel
private theorem t_61730 : sub12 61730 := by unfold sub12; decide +kernel
private theorem t_179828 : sub12 179828 := by unfold sub12; decide +kernel
private theorem t_153584 : sub12 153584 := by unfold sub12; decide +kernel
private theorem t_271682 : sub12 271682 := by unfold sub12; decide +kernel
private theorem t_192950 : sub12 192950 := by unfold sub12; decide +kernel
private theorem t_311048 : sub12 311048 := by unfold sub12; decide +kernel
private theorem t_45692 : sub12 45692 := by unfold sub12; decide +kernel
private theorem t_281888 : sub12 281888 := by unfold sub12; decide +kernel
private theorem t_85058 : sub12 85058 := by unfold sub12; decide +kernel
private theorem t_321254 : sub12 321254 := by unfold sub12; decide +kernel
private theorem t_150668 : sub12 150668 := by unfold sub12; decide +kernel
private theorem t_268766 : sub12 268766 := by unfold sub12; decide +kernel
private theorem t_190034 : sub12 190034 := by unfold sub12; decide +kernel
private theorem t_308132 : sub12 308132 := by unfold sub12; decide +kernel
private theorem t_128798 : sub12 128798 := by unfold sub12; decide +kernel
private theorem t_246896 : sub12 246896 := by unfold sub12; decide +kernel
private theorem t_89432 : sub12 89432 := by unfold sub12; decide +kernel
private theorem t_207530 : sub12 207530 := by unfold sub12; decide +kernel
private theorem t_76310 : sub12 76310 := by unfold sub12; decide +kernel
private theorem t_312506 : sub12 312506 := by unfold sub12; decide +kernel
private theorem t_115676 : sub12 115676 := by unfold sub12; decide +kernel
private theorem t_351872 : sub12 351872 := by unfold sub12; decide +kernel
private def R_8 : List ℕ := [8, 118106, 39374, 157472, 131228, 249326, 170594, 288692, 161846, 279944, 201212, 319310, 56870, 293066, 96236, 332432, 53954, 290150, 93320, 329516, 67076, 185174, 106442, 224540, 137060, 255158, 97694, 215792, 32084, 268280, 228914, 347012, 17990, 254186, 214820, 332918, 31112, 149210, 109844, 346040, 22364, 140462, 61730, 179828, 153584, 271682, 192950, 311048, 45692, 281888, 85058, 321254, 150668, 268766, 190034, 308132, 128798, 246896, 89432, 207530, 76310, 312506, 115676, 351872]
private theorem lift_8 : treeOk (fun r _ => decide (r ∈ R_8)) 6 729 486 s6 8 (powTwoMod M 9 8) = true := by unfold R_8; decide +kernel
private theorem all_8 : ∀ r ∈ R_8, sub12 r := (mem_cons_ok t_8 (mem_cons_ok t_118106 (mem_cons_ok t_39374 (mem_cons_ok t_157472 (mem_cons_ok t_131228 (mem_cons_ok t_249326 (mem_cons_ok t_170594 (mem_cons_ok t_288692 (mem_cons_ok t_161846 (mem_cons_ok t_279944 (mem_cons_ok t_201212 (mem_cons_ok t_319310 (mem_cons_ok t_56870 (mem_cons_ok t_293066 (mem_cons_ok t_96236 (mem_cons_ok t_332432 (mem_cons_ok t_53954 (mem_cons_ok t_290150 (mem_cons_ok t_93320 (mem_cons_ok t_329516 (mem_cons_ok t_67076 (mem_cons_ok t_185174 (mem_cons_ok t_106442 (mem_cons_ok t_224540 (mem_cons_ok t_137060 (mem_cons_ok t_255158 (mem_cons_ok t_97694 (mem_cons_ok t_215792 (mem_cons_ok t_32084 (mem_cons_ok t_268280 (mem_cons_ok t_228914 (mem_cons_ok t_347012 (mem_cons_ok t_17990 (mem_cons_ok t_254186 (mem_cons_ok t_214820 (mem_cons_ok t_332918 (mem_cons_ok t_31112 (mem_cons_ok t_149210 (mem_cons_ok t_109844 (mem_cons_ok t_346040 (mem_cons_ok t_22364 (mem_cons_ok t_140462 (mem_cons_ok t_61730 (mem_cons_ok t_179828 (mem_cons_ok t_153584 (mem_cons_ok t_271682 (mem_cons_ok t_192950 (mem_cons_ok t_311048 (mem_cons_ok t_45692 (mem_cons_ok t_281888 (mem_cons_ok t_85058 (mem_cons_ok t_321254 (mem_cons_ok t_150668 (mem_cons_ok t_268766 (mem_cons_ok t_190034 (mem_cons_ok t_308132 (mem_cons_ok t_128798 (mem_cons_ok t_246896 (mem_cons_ok t_89432 (mem_cons_ok t_207530 (mem_cons_ok t_76310 (mem_cons_ok t_312506 (mem_cons_ok t_115676 (mem_cons_ok t_351872 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_332 : sub12 332 := by unfold sub12; decide +kernel
private theorem t_118430 : sub12 118430 := by unfold sub12; decide +kernel
private theorem t_39698 : sub12 39698 := by unfold sub12; decide +kernel
private theorem t_157796 : sub12 157796 := by unfold sub12; decide +kernel
private theorem t_131552 : sub12 131552 := by unfold sub12; decide +kernel
private theorem t_249650 : sub12 249650 := by unfold sub12; decide +kernel
private theorem t_170918 : sub12 170918 := by unfold sub12; decide +kernel
private theorem t_289016 : sub12 289016 := by unfold sub12; decide +kernel
private theorem t_162170 : sub12 162170 := by unfold sub12; decide +kernel
private theorem t_280268 : sub12 280268 := by unfold sub12; decide +kernel
private theorem t_201536 : sub12 201536 := by unfold sub12; decide +kernel
private theorem t_319634 : sub12 319634 := by unfold sub12; decide +kernel
private theorem t_57194 : sub12 57194 := by unfold sub12; decide +kernel
private theorem t_293390 : sub12 293390 := by unfold sub12; decide +kernel
private theorem t_96560 : sub12 96560 := by unfold sub12; decide +kernel
private theorem t_332756 : sub12 332756 := by unfold sub12; decide +kernel
private theorem t_3248 : sub12 3248 := by unfold sub12; decide +kernel
private theorem t_121346 : sub12 121346 := by unfold sub12; decide +kernel
private theorem t_42614 : sub12 42614 := by unfold sub12; decide +kernel
private theorem t_160712 : sub12 160712 := by unfold sub12; decide +kernel
private theorem t_29492 : sub12 29492 := by unfold sub12; decide +kernel
private theorem t_265688 : sub12 265688 := by unfold sub12; decide +kernel
private theorem t_226322 : sub12 226322 := by unfold sub12; decide +kernel
private theorem t_344420 : sub12 344420 := by unfold sub12; decide +kernel
private theorem t_64484 : sub12 64484 := by unfold sub12; decide +kernel
private theorem t_182582 : sub12 182582 := by unfold sub12; decide +kernel
private theorem t_103850 : sub12 103850 := by unfold sub12; decide +kernel
private theorem t_221948 : sub12 221948 := by unfold sub12; decide +kernel
private theorem t_195704 : sub12 195704 := by unfold sub12; decide +kernel
private theorem t_313802 : sub12 313802 := by unfold sub12; decide +kernel
private theorem t_235070 : sub12 235070 := by unfold sub12; decide +kernel
private theorem t_353168 : sub12 353168 := by unfold sub12; decide +kernel
private theorem t_125234 : sub12 125234 := by unfold sub12; decide +kernel
private theorem t_243332 : sub12 243332 := by unfold sub12; decide +kernel
private theorem t_85868 : sub12 85868 := by unfold sub12; decide +kernel
private theorem t_203966 : sub12 203966 := by unfold sub12; decide +kernel
private theorem t_20258 : sub12 20258 := by unfold sub12; decide +kernel
private theorem t_256454 : sub12 256454 := by unfold sub12; decide +kernel
private theorem t_217088 : sub12 217088 := by unfold sub12; decide +kernel
private theorem t_335186 : sub12 335186 := by unfold sub12; decide +kernel
private theorem t_11510 : sub12 11510 := by unfold sub12; decide +kernel
private theorem t_247706 : sub12 247706 := by unfold sub12; decide +kernel
private theorem t_50876 : sub12 50876 := by unfold sub12; decide +kernel
private theorem t_287072 : sub12 287072 := by unfold sub12; decide +kernel
private theorem t_24632 : sub12 24632 := by unfold sub12; decide +kernel
private theorem t_142730 : sub12 142730 := by unfold sub12; decide +kernel
private theorem t_63998 : sub12 63998 := by unfold sub12; decide +kernel
private theorem t_182096 : sub12 182096 := by unfold sub12; decide +kernel
private theorem t_21716 : sub12 21716 := by unfold sub12; decide +kernel
private theorem t_139814 : sub12 139814 := by unfold sub12; decide +kernel
private theorem t_61082 : sub12 61082 := by unfold sub12; decide +kernel
private theorem t_179180 : sub12 179180 := by unfold sub12; decide +kernel
private theorem t_152936 : sub12 152936 := by unfold sub12; decide +kernel
private theorem t_271034 : sub12 271034 := by unfold sub12; decide +kernel
private theorem t_192302 : sub12 192302 := by unfold sub12; decide +kernel
private theorem t_310400 : sub12 310400 := by unfold sub12; decide +kernel
private theorem t_183554 : sub12 183554 := by unfold sub12; decide +kernel
private theorem t_301652 : sub12 301652 := by unfold sub12; decide +kernel
private theorem t_222920 : sub12 222920 := by unfold sub12; decide +kernel
private theorem t_341018 : sub12 341018 := by unfold sub12; decide +kernel
private theorem t_78578 : sub12 78578 := by unfold sub12; decide +kernel
private theorem t_314774 : sub12 314774 := by unfold sub12; decide +kernel
private theorem t_117944 : sub12 117944 := by unfold sub12; decide +kernel
private theorem t_354140 : sub12 354140 := by unfold sub12; decide +kernel
private def R_332 : List ℕ := [332, 118430, 39698, 157796, 131552, 249650, 170918, 289016, 162170, 280268, 201536, 319634, 57194, 293390, 96560, 332756, 3248, 121346, 42614, 160712, 29492, 265688, 226322, 344420, 64484, 182582, 103850, 221948, 195704, 313802, 235070, 353168, 125234, 243332, 85868, 203966, 20258, 256454, 217088, 335186, 11510, 247706, 50876, 287072, 24632, 142730, 63998, 182096, 21716, 139814, 61082, 179180, 152936, 271034, 192302, 310400, 183554, 301652, 222920, 341018, 78578, 314774, 117944, 354140]
private theorem lift_332 : treeOk (fun r _ => decide (r ∈ R_332)) 6 729 486 s6 332 (powTwoMod M 9 332) = true := by unfold R_332; decide +kernel
private theorem all_332 : ∀ r ∈ R_332, sub12 r := (mem_cons_ok t_332 (mem_cons_ok t_118430 (mem_cons_ok t_39698 (mem_cons_ok t_157796 (mem_cons_ok t_131552 (mem_cons_ok t_249650 (mem_cons_ok t_170918 (mem_cons_ok t_289016 (mem_cons_ok t_162170 (mem_cons_ok t_280268 (mem_cons_ok t_201536 (mem_cons_ok t_319634 (mem_cons_ok t_57194 (mem_cons_ok t_293390 (mem_cons_ok t_96560 (mem_cons_ok t_332756 (mem_cons_ok t_3248 (mem_cons_ok t_121346 (mem_cons_ok t_42614 (mem_cons_ok t_160712 (mem_cons_ok t_29492 (mem_cons_ok t_265688 (mem_cons_ok t_226322 (mem_cons_ok t_344420 (mem_cons_ok t_64484 (mem_cons_ok t_182582 (mem_cons_ok t_103850 (mem_cons_ok t_221948 (mem_cons_ok t_195704 (mem_cons_ok t_313802 (mem_cons_ok t_235070 (mem_cons_ok t_353168 (mem_cons_ok t_125234 (mem_cons_ok t_243332 (mem_cons_ok t_85868 (mem_cons_ok t_203966 (mem_cons_ok t_20258 (mem_cons_ok t_256454 (mem_cons_ok t_217088 (mem_cons_ok t_335186 (mem_cons_ok t_11510 (mem_cons_ok t_247706 (mem_cons_ok t_50876 (mem_cons_ok t_287072 (mem_cons_ok t_24632 (mem_cons_ok t_142730 (mem_cons_ok t_63998 (mem_cons_ok t_182096 (mem_cons_ok t_21716 (mem_cons_ok t_139814 (mem_cons_ok t_61082 (mem_cons_ok t_179180 (mem_cons_ok t_152936 (mem_cons_ok t_271034 (mem_cons_ok t_192302 (mem_cons_ok t_310400 (mem_cons_ok t_183554 (mem_cons_ok t_301652 (mem_cons_ok t_222920 (mem_cons_ok t_341018 (mem_cons_ok t_78578 (mem_cons_ok t_314774 (mem_cons_ok t_117944 (mem_cons_ok t_354140 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_119576 : sub12 119576 := by unfold sub12; decide +kernel
private theorem t_237674 : sub12 237674 := by unfold sub12; decide +kernel
private theorem t_158942 : sub12 158942 := by unfold sub12; decide +kernel
private theorem t_277040 : sub12 277040 := by unfold sub12; decide +kernel
private theorem t_14600 : sub12 14600 := by unfold sub12; decide +kernel
private theorem t_132698 : sub12 132698 := by unfold sub12; decide +kernel
private theorem t_53966 : sub12 53966 := by unfold sub12; decide +kernel
private theorem t_172064 : sub12 172064 := by unfold sub12; decide +kernel
private theorem t_49592 : sub12 49592 := by unfold sub12; decide +kernel
private theorem t_167690 : sub12 167690 := by unfold sub12; decide +kernel
private theorem t_88958 : sub12 88958 := by unfold sub12; decide +kernel
private theorem t_207056 : sub12 207056 := by unfold sub12; decide +kernel
private theorem t_154568 : sub12 154568 := by unfold sub12; decide +kernel
private theorem t_272666 : sub12 272666 := by unfold sub12; decide +kernel
private theorem t_193934 : sub12 193934 := by unfold sub12; decide +kernel
private theorem t_312032 : sub12 312032 := by unfold sub12; decide +kernel
private theorem t_2936 : sub12 2936 := by unfold sub12; decide +kernel
private theorem t_239132 : sub12 239132 := by unfold sub12; decide +kernel
private theorem t_42302 : sub12 42302 := by unfold sub12; decide +kernel
private theorem t_278498 : sub12 278498 := by unfold sub12; decide +kernel
private theorem t_29180 : sub12 29180 := by unfold sub12; decide +kernel
private theorem t_147278 : sub12 147278 := by unfold sub12; decide +kernel
private theorem t_107912 : sub12 107912 := by unfold sub12; decide +kernel
private theorem t_344108 : sub12 344108 := by unfold sub12; decide +kernel
private theorem t_24806 : sub12 24806 := by unfold sub12; decide +kernel
private theorem t_142904 : sub12 142904 := by unfold sub12; decide +kernel
private theorem t_64172 : sub12 64172 := by unfold sub12; decide +kernel
private theorem t_182270 : sub12 182270 := by unfold sub12; decide +kernel
private theorem t_37928 : sub12 37928 := by unfold sub12; decide +kernel
private theorem t_274124 : sub12 274124 := by unfold sub12; decide +kernel
private theorem t_77294 : sub12 77294 := by unfold sub12; decide +kernel
private theorem t_313490 : sub12 313490 := by unfold sub12; decide +kernel
private theorem t_992 : sub12 992 := by unfold sub12; decide +kernel
private theorem t_119090 : sub12 119090 := by unfold sub12; decide +kernel
private theorem t_79724 : sub12 79724 := by unfold sub12; decide +kernel
private theorem t_315920 : sub12 315920 := by unfold sub12; decide +kernel
private theorem t_14114 : sub12 14114 := by unfold sub12; decide +kernel
private theorem t_250310 : sub12 250310 := by unfold sub12; decide +kernel
private theorem t_210944 : sub12 210944 := by unfold sub12; decide +kernel
private theorem t_329042 : sub12 329042 := by unfold sub12; decide +kernel
private theorem t_44732 : sub12 44732 := by unfold sub12; decide +kernel
private theorem t_280928 : sub12 280928 := by unfold sub12; decide +kernel
private theorem t_84098 : sub12 84098 := by unfold sub12; decide +kernel
private theorem t_320294 : sub12 320294 := by unfold sub12; decide +kernel
private theorem t_175952 : sub12 175952 := by unfold sub12; decide +kernel
private theorem t_294050 : sub12 294050 := by unfold sub12; decide +kernel
private theorem t_215318 : sub12 215318 := by unfold sub12; decide +kernel
private theorem t_333416 : sub12 333416 := by unfold sub12; decide +kernel
private theorem t_120548 : sub12 120548 := by unfold sub12; decide +kernel
private theorem t_238646 : sub12 238646 := by unfold sub12; decide +kernel
private theorem t_81182 : sub12 81182 := by unfold sub12; decide +kernel
private theorem t_199280 : sub12 199280 := by unfold sub12; decide +kernel
private theorem t_186158 : sub12 186158 := by unfold sub12; decide +kernel
private theorem t_304256 : sub12 304256 := by unfold sub12; decide +kernel
private theorem t_225524 : sub12 225524 := by unfold sub12; decide +kernel
private theorem t_343622 : sub12 343622 := by unfold sub12; decide +kernel
private theorem t_46190 : sub12 46190 := by unfold sub12; decide +kernel
private theorem t_164288 : sub12 164288 := by unfold sub12; decide +kernel
private theorem t_85556 : sub12 85556 := by unfold sub12; decide +kernel
private theorem t_203654 : sub12 203654 := by unfold sub12; decide +kernel
private theorem t_151166 : sub12 151166 := by unfold sub12; decide +kernel
private theorem t_269264 : sub12 269264 := by unfold sub12; decide +kernel
private theorem t_190532 : sub12 190532 := by unfold sub12; decide +kernel
private theorem t_308630 : sub12 308630 := by unfold sub12; decide +kernel
private def R_20 : List ℕ := [119576, 237674, 158942, 277040, 14600, 132698, 53966, 172064, 49592, 167690, 88958, 207056, 154568, 272666, 193934, 312032, 2936, 239132, 42302, 278498, 29180, 147278, 107912, 344108, 24806, 142904, 64172, 182270, 37928, 274124, 77294, 313490, 992, 119090, 79724, 315920, 14114, 250310, 210944, 329042, 44732, 280928, 84098, 320294, 175952, 294050, 215318, 333416, 120548, 238646, 81182, 199280, 186158, 304256, 225524, 343622, 46190, 164288, 85556, 203654, 151166, 269264, 190532, 308630]
private theorem lift_20 : treeOk (fun r _ => decide (r ∈ R_20)) 6 729 486 s6 20 (powTwoMod M 9 20) = true := by unfold R_20; decide +kernel
private theorem all_20 : ∀ r ∈ R_20, sub12 r := (mem_cons_ok t_119576 (mem_cons_ok t_237674 (mem_cons_ok t_158942 (mem_cons_ok t_277040 (mem_cons_ok t_14600 (mem_cons_ok t_132698 (mem_cons_ok t_53966 (mem_cons_ok t_172064 (mem_cons_ok t_49592 (mem_cons_ok t_167690 (mem_cons_ok t_88958 (mem_cons_ok t_207056 (mem_cons_ok t_154568 (mem_cons_ok t_272666 (mem_cons_ok t_193934 (mem_cons_ok t_312032 (mem_cons_ok t_2936 (mem_cons_ok t_239132 (mem_cons_ok t_42302 (mem_cons_ok t_278498 (mem_cons_ok t_29180 (mem_cons_ok t_147278 (mem_cons_ok t_107912 (mem_cons_ok t_344108 (mem_cons_ok t_24806 (mem_cons_ok t_142904 (mem_cons_ok t_64172 (mem_cons_ok t_182270 (mem_cons_ok t_37928 (mem_cons_ok t_274124 (mem_cons_ok t_77294 (mem_cons_ok t_313490 (mem_cons_ok t_992 (mem_cons_ok t_119090 (mem_cons_ok t_79724 (mem_cons_ok t_315920 (mem_cons_ok t_14114 (mem_cons_ok t_250310 (mem_cons_ok t_210944 (mem_cons_ok t_329042 (mem_cons_ok t_44732 (mem_cons_ok t_280928 (mem_cons_ok t_84098 (mem_cons_ok t_320294 (mem_cons_ok t_175952 (mem_cons_ok t_294050 (mem_cons_ok t_215318 (mem_cons_ok t_333416 (mem_cons_ok t_120548 (mem_cons_ok t_238646 (mem_cons_ok t_81182 (mem_cons_ok t_199280 (mem_cons_ok t_186158 (mem_cons_ok t_304256 (mem_cons_ok t_225524 (mem_cons_ok t_343622 (mem_cons_ok t_46190 (mem_cons_ok t_164288 (mem_cons_ok t_85556 (mem_cons_ok t_203654 (mem_cons_ok t_151166 (mem_cons_ok t_269264 (mem_cons_ok t_190532 (mem_cons_ok t_308630 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_54776 : sub12 54776 := by unfold sub12; decide +kernel
private theorem t_172874 : sub12 172874 := by unfold sub12; decide +kernel
private theorem t_94142 : sub12 94142 := by unfold sub12; decide +kernel
private theorem t_212240 : sub12 212240 := by unfold sub12; decide +kernel
private theorem t_67898 : sub12 67898 := by unfold sub12; decide +kernel
private theorem t_304094 : sub12 304094 := by unfold sub12; decide +kernel
private theorem t_107264 : sub12 107264 := by unfold sub12; decide +kernel
private theorem t_343460 : sub12 343460 := by unfold sub12; decide +kernel
private theorem t_19784 : sub12 19784 := by unfold sub12; decide +kernel
private theorem t_137882 : sub12 137882 := by unfold sub12; decide +kernel
private theorem t_59150 : sub12 59150 := by unfold sub12; decide +kernel
private theorem t_177248 : sub12 177248 := by unfold sub12; decide +kernel
private theorem t_32906 : sub12 32906 := by unfold sub12; decide +kernel
private theorem t_269102 : sub12 269102 := by unfold sub12; decide +kernel
private theorem t_72272 : sub12 72272 := by unfold sub12; decide +kernel
private theorem t_308468 : sub12 308468 := by unfold sub12; decide +kernel
private theorem t_43112 : sub12 43112 := by unfold sub12; decide +kernel
private theorem t_279308 : sub12 279308 := by unfold sub12; decide +kernel
private theorem t_82478 : sub12 82478 := by unfold sub12; decide +kernel
private theorem t_318674 : sub12 318674 := by unfold sub12; decide +kernel
private theorem t_174332 : sub12 174332 := by unfold sub12; decide +kernel
private theorem t_292430 : sub12 292430 := by unfold sub12; decide +kernel
private theorem t_213698 : sub12 213698 := by unfold sub12; decide +kernel
private theorem t_331796 : sub12 331796 := by unfold sub12; decide +kernel
private theorem t_8120 : sub12 8120 := by unfold sub12; decide +kernel
private theorem t_244316 : sub12 244316 := by unfold sub12; decide +kernel
private theorem t_47486 : sub12 47486 := by unfold sub12; decide +kernel
private theorem t_283682 : sub12 283682 := by unfold sub12; decide +kernel
private theorem t_139340 : sub12 139340 := by unfold sub12; decide +kernel
private theorem t_257438 : sub12 257438 := by unfold sub12; decide +kernel
private theorem t_178706 : sub12 178706 := by unfold sub12; decide +kernel
private theorem t_296804 : sub12 296804 := by unfold sub12; decide +kernel
private theorem t_15896 : sub12 15896 := by unfold sub12; decide +kernel
private theorem t_133994 : sub12 133994 := by unfold sub12; decide +kernel
private theorem t_94628 : sub12 94628 := by unfold sub12; decide +kernel
private theorem t_330824 : sub12 330824 := by unfold sub12; decide +kernel
private theorem t_29018 : sub12 29018 := by unfold sub12; decide +kernel
private theorem t_265214 : sub12 265214 := by unfold sub12; decide +kernel
private theorem t_225848 : sub12 225848 := by unfold sub12; decide +kernel
private theorem t_343946 : sub12 343946 := by unfold sub12; decide +kernel
private theorem t_11522 : sub12 11522 := by unfold sub12; decide +kernel
private theorem t_129620 : sub12 129620 := by unfold sub12; decide +kernel
private theorem t_50888 : sub12 50888 := by unfold sub12; decide +kernel
private theorem t_168986 : sub12 168986 := by unfold sub12; decide +kernel
private theorem t_24644 : sub12 24644 := by unfold sub12; decide +kernel
private theorem t_260840 : sub12 260840 := by unfold sub12; decide +kernel
private theorem t_64010 : sub12 64010 := by unfold sub12; decide +kernel
private theorem t_300206 : sub12 300206 := by unfold sub12; decide +kernel
private theorem t_4232 : sub12 4232 := by unfold sub12; decide +kernel
private theorem t_240428 : sub12 240428 := by unfold sub12; decide +kernel
private theorem t_201062 : sub12 201062 := by unfold sub12; decide +kernel
private theorem t_319160 : sub12 319160 := by unfold sub12; decide +kernel
private theorem t_135452 : sub12 135452 := by unfold sub12; decide +kernel
private theorem t_253550 : sub12 253550 := by unfold sub12; decide +kernel
private theorem t_96086 : sub12 96086 := by unfold sub12; decide +kernel
private theorem t_214184 : sub12 214184 := by unfold sub12; decide +kernel
private theorem t_131078 : sub12 131078 := by unfold sub12; decide +kernel
private theorem t_249176 : sub12 249176 := by unfold sub12; decide +kernel
private theorem t_170444 : sub12 170444 := by unfold sub12; decide +kernel
private theorem t_288542 : sub12 288542 := by unfold sub12; decide +kernel
private theorem t_39224 : sub12 39224 := by unfold sub12; decide +kernel
private theorem t_275420 : sub12 275420 := by unfold sub12; decide +kernel
private theorem t_236054 : sub12 236054 := by unfold sub12; decide +kernel
private theorem t_354152 : sub12 354152 := by unfold sub12; decide +kernel
private def R_344 : List ℕ := [54776, 172874, 94142, 212240, 67898, 304094, 107264, 343460, 19784, 137882, 59150, 177248, 32906, 269102, 72272, 308468, 43112, 279308, 82478, 318674, 174332, 292430, 213698, 331796, 8120, 244316, 47486, 283682, 139340, 257438, 178706, 296804, 15896, 133994, 94628, 330824, 29018, 265214, 225848, 343946, 11522, 129620, 50888, 168986, 24644, 260840, 64010, 300206, 4232, 240428, 201062, 319160, 135452, 253550, 96086, 214184, 131078, 249176, 170444, 288542, 39224, 275420, 236054, 354152]
private theorem lift_344 : treeOk (fun r _ => decide (r ∈ R_344)) 6 729 486 s6 344 (powTwoMod M 9 344) = true := by unfold R_344; decide +kernel
private theorem all_344 : ∀ r ∈ R_344, sub12 r := (mem_cons_ok t_54776 (mem_cons_ok t_172874 (mem_cons_ok t_94142 (mem_cons_ok t_212240 (mem_cons_ok t_67898 (mem_cons_ok t_304094 (mem_cons_ok t_107264 (mem_cons_ok t_343460 (mem_cons_ok t_19784 (mem_cons_ok t_137882 (mem_cons_ok t_59150 (mem_cons_ok t_177248 (mem_cons_ok t_32906 (mem_cons_ok t_269102 (mem_cons_ok t_72272 (mem_cons_ok t_308468 (mem_cons_ok t_43112 (mem_cons_ok t_279308 (mem_cons_ok t_82478 (mem_cons_ok t_318674 (mem_cons_ok t_174332 (mem_cons_ok t_292430 (mem_cons_ok t_213698 (mem_cons_ok t_331796 (mem_cons_ok t_8120 (mem_cons_ok t_244316 (mem_cons_ok t_47486 (mem_cons_ok t_283682 (mem_cons_ok t_139340 (mem_cons_ok t_257438 (mem_cons_ok t_178706 (mem_cons_ok t_296804 (mem_cons_ok t_15896 (mem_cons_ok t_133994 (mem_cons_ok t_94628 (mem_cons_ok t_330824 (mem_cons_ok t_29018 (mem_cons_ok t_265214 (mem_cons_ok t_225848 (mem_cons_ok t_343946 (mem_cons_ok t_11522 (mem_cons_ok t_129620 (mem_cons_ok t_50888 (mem_cons_ok t_168986 (mem_cons_ok t_24644 (mem_cons_ok t_260840 (mem_cons_ok t_64010 (mem_cons_ok t_300206 (mem_cons_ok t_4232 (mem_cons_ok t_240428 (mem_cons_ok t_201062 (mem_cons_ok t_319160 (mem_cons_ok t_135452 (mem_cons_ok t_253550 (mem_cons_ok t_96086 (mem_cons_ok t_214184 (mem_cons_ok t_131078 (mem_cons_ok t_249176 (mem_cons_ok t_170444 (mem_cons_ok t_288542 (mem_cons_ok t_39224 (mem_cons_ok t_275420 (mem_cons_ok t_236054 (mem_cons_ok t_354152 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39390 : sub12 39390 := by unfold sub12; decide +kernel
private theorem t_275586 : sub12 275586 := by unfold sub12; decide +kernel
private theorem t_78756 : sub12 78756 := by unfold sub12; decide +kernel
private theorem t_196854 : sub12 196854 := by unfold sub12; decide +kernel
private theorem t_13146 : sub12 13146 := by unfold sub12; decide +kernel
private theorem t_249342 : sub12 249342 := by unfold sub12; decide +kernel
private theorem t_91878 : sub12 91878 := by unfold sub12; decide +kernel
private theorem t_209976 : sub12 209976 := by unfold sub12; decide +kernel
private theorem t_21894 : sub12 21894 := by unfold sub12; decide +kernel
private theorem t_258090 : sub12 258090 := by unfold sub12; decide +kernel
private theorem t_100626 : sub12 100626 := by unfold sub12; decide +kernel
private theorem t_218724 : sub12 218724 := by unfold sub12; decide +kernel
private theorem t_35016 : sub12 35016 := by unfold sub12; decide +kernel
private theorem t_271212 : sub12 271212 := by unfold sub12; decide +kernel
private theorem t_74382 : sub12 74382 := by unfold sub12; decide +kernel
private theorem t_192480 : sub12 192480 := by unfold sub12; decide +kernel
private theorem t_158946 : sub12 158946 := by unfold sub12; decide +kernel
private theorem t_277044 : sub12 277044 := by unfold sub12; decide +kernel
private theorem t_80214 : sub12 80214 := by unfold sub12; decide +kernel
private theorem t_316410 : sub12 316410 := by unfold sub12; decide +kernel
private theorem t_132702 : sub12 132702 := by unfold sub12; decide +kernel
private theorem t_250800 : sub12 250800 := by unfold sub12; decide +kernel
private theorem t_93336 : sub12 93336 := by unfold sub12; decide +kernel
private theorem t_329532 : sub12 329532 := by unfold sub12; decide +kernel
private theorem t_137076 : sub12 137076 := by unfold sub12; decide +kernel
private theorem t_255174 : sub12 255174 := by unfold sub12; decide +kernel
private theorem t_97710 : sub12 97710 := by unfold sub12; decide +kernel
private theorem t_333906 : sub12 333906 := by unfold sub12; decide +kernel
private theorem t_150198 : sub12 150198 := by unfold sub12; decide +kernel
private theorem t_268296 : sub12 268296 := by unfold sub12; decide +kernel
private theorem t_71466 : sub12 71466 := by unfold sub12; decide +kernel
private theorem t_307662 : sub12 307662 := by unfold sub12; decide +kernel
private theorem t_2454 : sub12 2454 := by unfold sub12; decide +kernel
private theorem t_120552 : sub12 120552 := by unfold sub12; decide +kernel
private theorem t_199284 : sub12 199284 := by unfold sub12; decide +kernel
private theorem t_317382 : sub12 317382 := by unfold sub12; decide +kernel
private theorem t_15576 : sub12 15576 := by unfold sub12; decide +kernel
private theorem t_133674 : sub12 133674 := by unfold sub12; decide +kernel
private theorem t_173040 : sub12 173040 := by unfold sub12; decide +kernel
private theorem t_291138 : sub12 291138 := by unfold sub12; decide +kernel
private theorem t_19950 : sub12 19950 := by unfold sub12; decide +kernel
private theorem t_138048 : sub12 138048 := by unfold sub12; decide +kernel
private theorem t_177414 : sub12 177414 := by unfold sub12; decide +kernel
private theorem t_295512 : sub12 295512 := by unfold sub12; decide +kernel
private theorem t_190536 : sub12 190536 := by unfold sub12; decide +kernel
private theorem t_308634 : sub12 308634 := by unfold sub12; decide +kernel
private theorem t_111804 : sub12 111804 := by unfold sub12; decide +kernel
private theorem t_348000 : sub12 348000 := by unfold sub12; decide +kernel
private theorem t_21408 : sub12 21408 := by unfold sub12; decide +kernel
private theorem t_257604 : sub12 257604 := by unfold sub12; decide +kernel
private theorem t_60774 : sub12 60774 := by unfold sub12; decide +kernel
private theorem t_178872 : sub12 178872 := by unfold sub12; decide +kernel
private theorem t_73896 : sub12 73896 := by unfold sub12; decide +kernel
private theorem t_191994 : sub12 191994 := by unfold sub12; decide +kernel
private theorem t_231360 : sub12 231360 := by unfold sub12; decide +kernel
private theorem t_349458 : sub12 349458 := by unfold sub12; decide +kernel
private theorem t_12660 : sub12 12660 := by unfold sub12; decide +kernel
private theorem t_248856 : sub12 248856 := by unfold sub12; decide +kernel
private theorem t_52026 : sub12 52026 := by unfold sub12; decide +kernel
private theorem t_170124 : sub12 170124 := by unfold sub12; decide +kernel
private theorem t_78270 : sub12 78270 := by unfold sub12; decide +kernel
private theorem t_196368 : sub12 196368 := by unfold sub12; decide +kernel
private theorem t_235734 : sub12 235734 := by unfold sub12; decide +kernel
private theorem t_353832 : sub12 353832 := by unfold sub12; decide +kernel
private def R_24 : List ℕ := [39390, 275586, 78756, 196854, 13146, 249342, 91878, 209976, 21894, 258090, 100626, 218724, 35016, 271212, 74382, 192480, 158946, 277044, 80214, 316410, 132702, 250800, 93336, 329532, 137076, 255174, 97710, 333906, 150198, 268296, 71466, 307662, 2454, 120552, 199284, 317382, 15576, 133674, 173040, 291138, 19950, 138048, 177414, 295512, 190536, 308634, 111804, 348000, 21408, 257604, 60774, 178872, 73896, 191994, 231360, 349458, 12660, 248856, 52026, 170124, 78270, 196368, 235734, 353832]
private theorem lift_24 : treeOk (fun r _ => decide (r ∈ R_24)) 6 729 486 s6 24 (powTwoMod M 9 24) = true := by unfold R_24; decide +kernel
private theorem all_24 : ∀ r ∈ R_24, sub12 r := (mem_cons_ok t_39390 (mem_cons_ok t_275586 (mem_cons_ok t_78756 (mem_cons_ok t_196854 (mem_cons_ok t_13146 (mem_cons_ok t_249342 (mem_cons_ok t_91878 (mem_cons_ok t_209976 (mem_cons_ok t_21894 (mem_cons_ok t_258090 (mem_cons_ok t_100626 (mem_cons_ok t_218724 (mem_cons_ok t_35016 (mem_cons_ok t_271212 (mem_cons_ok t_74382 (mem_cons_ok t_192480 (mem_cons_ok t_158946 (mem_cons_ok t_277044 (mem_cons_ok t_80214 (mem_cons_ok t_316410 (mem_cons_ok t_132702 (mem_cons_ok t_250800 (mem_cons_ok t_93336 (mem_cons_ok t_329532 (mem_cons_ok t_137076 (mem_cons_ok t_255174 (mem_cons_ok t_97710 (mem_cons_ok t_333906 (mem_cons_ok t_150198 (mem_cons_ok t_268296 (mem_cons_ok t_71466 (mem_cons_ok t_307662 (mem_cons_ok t_2454 (mem_cons_ok t_120552 (mem_cons_ok t_199284 (mem_cons_ok t_317382 (mem_cons_ok t_15576 (mem_cons_ok t_133674 (mem_cons_ok t_173040 (mem_cons_ok t_291138 (mem_cons_ok t_19950 (mem_cons_ok t_138048 (mem_cons_ok t_177414 (mem_cons_ok t_295512 (mem_cons_ok t_190536 (mem_cons_ok t_308634 (mem_cons_ok t_111804 (mem_cons_ok t_348000 (mem_cons_ok t_21408 (mem_cons_ok t_257604 (mem_cons_ok t_60774 (mem_cons_ok t_178872 (mem_cons_ok t_73896 (mem_cons_ok t_191994 (mem_cons_ok t_231360 (mem_cons_ok t_349458 (mem_cons_ok t_12660 (mem_cons_ok t_248856 (mem_cons_ok t_52026 (mem_cons_ok t_170124 (mem_cons_ok t_78270 (mem_cons_ok t_196368 (mem_cons_ok t_235734 (mem_cons_ok t_353832 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_186 : sub12 186 := by unfold sub12; decide +kernel
private theorem t_118284 : sub12 118284 := by unfold sub12; decide +kernel
private theorem t_197016 : sub12 197016 := by unfold sub12; decide +kernel
private theorem t_315114 : sub12 315114 := by unfold sub12; decide +kernel
private theorem t_26430 : sub12 26430 := by unfold sub12; decide +kernel
private theorem t_144528 : sub12 144528 := by unfold sub12; decide +kernel
private theorem t_183894 : sub12 183894 := by unfold sub12; decide +kernel
private theorem t_301992 : sub12 301992 := by unfold sub12; decide +kernel
private theorem t_8934 : sub12 8934 := by unfold sub12; decide +kernel
private theorem t_127032 : sub12 127032 := by unfold sub12; decide +kernel
private theorem t_205764 : sub12 205764 := by unfold sub12; decide +kernel
private theorem t_323862 : sub12 323862 := by unfold sub12; decide +kernel
private theorem t_22056 : sub12 22056 := by unfold sub12; decide +kernel
private theorem t_140154 : sub12 140154 := by unfold sub12; decide +kernel
private theorem t_179520 : sub12 179520 := by unfold sub12; decide +kernel
private theorem t_297618 : sub12 297618 := by unfold sub12; decide +kernel
private theorem t_1644 : sub12 1644 := by unfold sub12; decide +kernel
private theorem t_237840 : sub12 237840 := by unfold sub12; decide +kernel
private theorem t_80376 : sub12 80376 := by unfold sub12; decide +kernel
private theorem t_198474 : sub12 198474 := by unfold sub12; decide +kernel
private theorem t_27888 : sub12 27888 := by unfold sub12; decide +kernel
private theorem t_264084 : sub12 264084 := by unfold sub12; decide +kernel
private theorem t_67254 : sub12 67254 := by unfold sub12; decide +kernel
private theorem t_185352 : sub12 185352 := by unfold sub12; decide +kernel
private theorem t_6018 : sub12 6018 := by unfold sub12; decide +kernel
private theorem t_242214 : sub12 242214 := by unfold sub12; decide +kernel
private theorem t_84750 : sub12 84750 := by unfold sub12; decide +kernel
private theorem t_202848 : sub12 202848 := by unfold sub12; decide +kernel
private theorem t_19140 : sub12 19140 := by unfold sub12; decide +kernel
private theorem t_255336 : sub12 255336 := by unfold sub12; decide +kernel
private theorem t_58506 : sub12 58506 := by unfold sub12; decide +kernel
private theorem t_176604 : sub12 176604 := by unfold sub12; decide +kernel
private theorem t_159594 : sub12 159594 := by unfold sub12; decide +kernel
private theorem t_277692 : sub12 277692 := by unfold sub12; decide +kernel
private theorem t_80862 : sub12 80862 := by unfold sub12; decide +kernel
private theorem t_317058 : sub12 317058 := by unfold sub12; decide +kernel
private theorem t_146472 : sub12 146472 := by unfold sub12; decide +kernel
private theorem t_264570 : sub12 264570 := by unfold sub12; decide +kernel
private theorem t_107106 : sub12 107106 := by unfold sub12; decide +kernel
private theorem t_343302 : sub12 343302 := by unfold sub12; decide +kernel
private theorem t_163968 : sub12 163968 := by unfold sub12; decide +kernel
private theorem t_282066 : sub12 282066 := by unfold sub12; decide +kernel
private theorem t_85236 : sub12 85236 := by unfold sub12; decide +kernel
private theorem t_321432 : sub12 321432 := by unfold sub12; decide +kernel
private theorem t_137724 : sub12 137724 := by unfold sub12; decide +kernel
private theorem t_255822 : sub12 255822 := by unfold sub12; decide +kernel
private theorem t_98358 : sub12 98358 := by unfold sub12; decide +kernel
private theorem t_334554 : sub12 334554 := by unfold sub12; decide +kernel
private theorem t_47328 : sub12 47328 := by unfold sub12; decide +kernel
private theorem t_165426 : sub12 165426 := by unfold sub12; decide +kernel
private theorem t_204792 : sub12 204792 := by unfold sub12; decide +kernel
private theorem t_322890 : sub12 322890 := by unfold sub12; decide +kernel
private theorem t_21084 : sub12 21084 := by unfold sub12; decide +kernel
private theorem t_139182 : sub12 139182 := by unfold sub12; decide +kernel
private theorem t_217914 : sub12 217914 := by unfold sub12; decide +kernel
private theorem t_336012 : sub12 336012 := by unfold sub12; decide +kernel
private theorem t_25458 : sub12 25458 := by unfold sub12; decide +kernel
private theorem t_143556 : sub12 143556 := by unfold sub12; decide +kernel
private theorem t_222288 : sub12 222288 := by unfold sub12; decide +kernel
private theorem t_340386 : sub12 340386 := by unfold sub12; decide +kernel
private theorem t_38580 : sub12 38580 := by unfold sub12; decide +kernel
private theorem t_156678 : sub12 156678 := by unfold sub12; decide +kernel
private theorem t_196044 : sub12 196044 := by unfold sub12; decide +kernel
private theorem t_314142 : sub12 314142 := by unfold sub12; decide +kernel
private def R_186 : List ℕ := [186, 118284, 197016, 315114, 26430, 144528, 183894, 301992, 8934, 127032, 205764, 323862, 22056, 140154, 179520, 297618, 1644, 237840, 80376, 198474, 27888, 264084, 67254, 185352, 6018, 242214, 84750, 202848, 19140, 255336, 58506, 176604, 159594, 277692, 80862, 317058, 146472, 264570, 107106, 343302, 163968, 282066, 85236, 321432, 137724, 255822, 98358, 334554, 47328, 165426, 204792, 322890, 21084, 139182, 217914, 336012, 25458, 143556, 222288, 340386, 38580, 156678, 196044, 314142]
private theorem lift_186 : treeOk (fun r _ => decide (r ∈ R_186)) 6 729 486 s6 186 (powTwoMod M 9 186) = true := by unfold R_186; decide +kernel
private theorem all_186 : ∀ r ∈ R_186, sub12 r := (mem_cons_ok t_186 (mem_cons_ok t_118284 (mem_cons_ok t_197016 (mem_cons_ok t_315114 (mem_cons_ok t_26430 (mem_cons_ok t_144528 (mem_cons_ok t_183894 (mem_cons_ok t_301992 (mem_cons_ok t_8934 (mem_cons_ok t_127032 (mem_cons_ok t_205764 (mem_cons_ok t_323862 (mem_cons_ok t_22056 (mem_cons_ok t_140154 (mem_cons_ok t_179520 (mem_cons_ok t_297618 (mem_cons_ok t_1644 (mem_cons_ok t_237840 (mem_cons_ok t_80376 (mem_cons_ok t_198474 (mem_cons_ok t_27888 (mem_cons_ok t_264084 (mem_cons_ok t_67254 (mem_cons_ok t_185352 (mem_cons_ok t_6018 (mem_cons_ok t_242214 (mem_cons_ok t_84750 (mem_cons_ok t_202848 (mem_cons_ok t_19140 (mem_cons_ok t_255336 (mem_cons_ok t_58506 (mem_cons_ok t_176604 (mem_cons_ok t_159594 (mem_cons_ok t_277692 (mem_cons_ok t_80862 (mem_cons_ok t_317058 (mem_cons_ok t_146472 (mem_cons_ok t_264570 (mem_cons_ok t_107106 (mem_cons_ok t_343302 (mem_cons_ok t_163968 (mem_cons_ok t_282066 (mem_cons_ok t_85236 (mem_cons_ok t_321432 (mem_cons_ok t_137724 (mem_cons_ok t_255822 (mem_cons_ok t_98358 (mem_cons_ok t_334554 (mem_cons_ok t_47328 (mem_cons_ok t_165426 (mem_cons_ok t_204792 (mem_cons_ok t_322890 (mem_cons_ok t_21084 (mem_cons_ok t_139182 (mem_cons_ok t_217914 (mem_cons_ok t_336012 (mem_cons_ok t_25458 (mem_cons_ok t_143556 (mem_cons_ok t_222288 (mem_cons_ok t_340386 (mem_cons_ok t_38580 (mem_cons_ok t_156678 (mem_cons_ok t_196044 (mem_cons_ok t_314142 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39392 : sub12 39392 := by unfold sub12; decide +kernel
private theorem t_275588 : sub12 275588 := by unfold sub12; decide +kernel
private theorem t_78758 : sub12 78758 := by unfold sub12; decide +kernel
private theorem t_314954 : sub12 314954 := by unfold sub12; decide +kernel
private theorem t_144368 : sub12 144368 := by unfold sub12; decide +kernel
private theorem t_262466 : sub12 262466 := by unfold sub12; decide +kernel
private theorem t_183734 : sub12 183734 := by unfold sub12; decide +kernel
private theorem t_301832 : sub12 301832 := by unfold sub12; decide +kernel
private theorem t_139994 : sub12 139994 := by unfold sub12; decide +kernel
private theorem t_258092 : sub12 258092 := by unfold sub12; decide +kernel
private theorem t_100628 : sub12 100628 := by unfold sub12; decide +kernel
private theorem t_218726 : sub12 218726 := by unfold sub12; decide +kernel
private theorem t_35018 : sub12 35018 := by unfold sub12; decide +kernel
private theorem t_271214 : sub12 271214 := by unfold sub12; decide +kernel
private theorem t_231848 : sub12 231848 := by unfold sub12; decide +kernel
private theorem t_349946 : sub12 349946 := by unfold sub12; decide +kernel
private theorem t_125414 : sub12 125414 := by unfold sub12; decide +kernel
private theorem t_243512 : sub12 243512 := by unfold sub12; decide +kernel
private theorem t_86048 : sub12 86048 := by unfold sub12; decide +kernel
private theorem t_204146 : sub12 204146 := by unfold sub12; decide +kernel
private theorem t_20438 : sub12 20438 := by unfold sub12; decide +kernel
private theorem t_256634 : sub12 256634 := by unfold sub12; decide +kernel
private theorem t_217268 : sub12 217268 := by unfold sub12; decide +kernel
private theorem t_335366 : sub12 335366 := by unfold sub12; decide +kernel
private theorem t_129788 : sub12 129788 := by unfold sub12; decide +kernel
private theorem t_247886 : sub12 247886 := by unfold sub12; decide +kernel
private theorem t_169154 : sub12 169154 := by unfold sub12; decide +kernel
private theorem t_287252 : sub12 287252 := by unfold sub12; decide +kernel
private theorem t_24812 : sub12 24812 := by unfold sub12; decide +kernel
private theorem t_261008 : sub12 261008 := by unfold sub12; decide +kernel
private theorem t_64178 : sub12 64178 := by unfold sub12; decide +kernel
private theorem t_300374 : sub12 300374 := by unfold sub12; decide +kernel
private theorem t_2456 : sub12 2456 := by unfold sub12; decide +kernel
private theorem t_238652 : sub12 238652 := by unfold sub12; decide +kernel
private theorem t_199286 : sub12 199286 := by unfold sub12; decide +kernel
private theorem t_317384 : sub12 317384 := by unfold sub12; decide +kernel
private theorem t_15578 : sub12 15578 := by unfold sub12; decide +kernel
private theorem t_133676 : sub12 133676 := by unfold sub12; decide +kernel
private theorem t_94310 : sub12 94310 := by unfold sub12; decide +kernel
private theorem t_330506 : sub12 330506 := by unfold sub12; decide +kernel
private theorem t_6830 : sub12 6830 := by unfold sub12; decide +kernel
private theorem t_243026 : sub12 243026 := by unfold sub12; decide +kernel
private theorem t_46196 : sub12 46196 := by unfold sub12; decide +kernel
private theorem t_282392 : sub12 282392 := by unfold sub12; decide +kernel
private theorem t_19952 : sub12 19952 := by unfold sub12; decide +kernel
private theorem t_138050 : sub12 138050 := by unfold sub12; decide +kernel
private theorem t_59318 : sub12 59318 := by unfold sub12; decide +kernel
private theorem t_177416 : sub12 177416 := by unfold sub12; decide +kernel
private theorem t_17036 : sub12 17036 := by unfold sub12; decide +kernel
private theorem t_253232 : sub12 253232 := by unfold sub12; decide +kernel
private theorem t_213866 : sub12 213866 := by unfold sub12; decide +kernel
private theorem t_331964 : sub12 331964 := by unfold sub12; decide +kernel
private theorem t_30158 : sub12 30158 := by unfold sub12; decide +kernel
private theorem t_148256 : sub12 148256 := by unfold sub12; decide +kernel
private theorem t_108890 : sub12 108890 := by unfold sub12; decide +kernel
private theorem t_345086 : sub12 345086 := by unfold sub12; decide +kernel
private theorem t_21410 : sub12 21410 := by unfold sub12; decide +kernel
private theorem t_257606 : sub12 257606 := by unfold sub12; decide +kernel
private theorem t_60776 : sub12 60776 := by unfold sub12; decide +kernel
private theorem t_296972 : sub12 296972 := by unfold sub12; decide +kernel
private theorem t_34532 : sub12 34532 := by unfold sub12; decide +kernel
private theorem t_152630 : sub12 152630 := by unfold sub12; decide +kernel
private theorem t_73898 : sub12 73898 := by unfold sub12; decide +kernel
private theorem t_191996 : sub12 191996 := by unfold sub12; decide +kernel
private def R_26 : List ℕ := [39392, 275588, 78758, 314954, 144368, 262466, 183734, 301832, 139994, 258092, 100628, 218726, 35018, 271214, 231848, 349946, 125414, 243512, 86048, 204146, 20438, 256634, 217268, 335366, 129788, 247886, 169154, 287252, 24812, 261008, 64178, 300374, 2456, 238652, 199286, 317384, 15578, 133676, 94310, 330506, 6830, 243026, 46196, 282392, 19952, 138050, 59318, 177416, 17036, 253232, 213866, 331964, 30158, 148256, 108890, 345086, 21410, 257606, 60776, 296972, 34532, 152630, 73898, 191996]
private theorem lift_26 : treeOk (fun r _ => decide (r ∈ R_26)) 6 729 486 s6 26 (powTwoMod M 9 26) = true := by unfold R_26; decide +kernel
private theorem all_26 : ∀ r ∈ R_26, sub12 r := (mem_cons_ok t_39392 (mem_cons_ok t_275588 (mem_cons_ok t_78758 (mem_cons_ok t_314954 (mem_cons_ok t_144368 (mem_cons_ok t_262466 (mem_cons_ok t_183734 (mem_cons_ok t_301832 (mem_cons_ok t_139994 (mem_cons_ok t_258092 (mem_cons_ok t_100628 (mem_cons_ok t_218726 (mem_cons_ok t_35018 (mem_cons_ok t_271214 (mem_cons_ok t_231848 (mem_cons_ok t_349946 (mem_cons_ok t_125414 (mem_cons_ok t_243512 (mem_cons_ok t_86048 (mem_cons_ok t_204146 (mem_cons_ok t_20438 (mem_cons_ok t_256634 (mem_cons_ok t_217268 (mem_cons_ok t_335366 (mem_cons_ok t_129788 (mem_cons_ok t_247886 (mem_cons_ok t_169154 (mem_cons_ok t_287252 (mem_cons_ok t_24812 (mem_cons_ok t_261008 (mem_cons_ok t_64178 (mem_cons_ok t_300374 (mem_cons_ok t_2456 (mem_cons_ok t_238652 (mem_cons_ok t_199286 (mem_cons_ok t_317384 (mem_cons_ok t_15578 (mem_cons_ok t_133676 (mem_cons_ok t_94310 (mem_cons_ok t_330506 (mem_cons_ok t_6830 (mem_cons_ok t_243026 (mem_cons_ok t_46196 (mem_cons_ok t_282392 (mem_cons_ok t_19952 (mem_cons_ok t_138050 (mem_cons_ok t_59318 (mem_cons_ok t_177416 (mem_cons_ok t_17036 (mem_cons_ok t_253232 (mem_cons_ok t_213866 (mem_cons_ok t_331964 (mem_cons_ok t_30158 (mem_cons_ok t_148256 (mem_cons_ok t_108890 (mem_cons_ok t_345086 (mem_cons_ok t_21410 (mem_cons_ok t_257606 (mem_cons_ok t_60776 (mem_cons_ok t_296972 (mem_cons_ok t_34532 (mem_cons_ok t_152630 (mem_cons_ok t_73898 (mem_cons_ok t_191996 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13310 : sub12 13310 := by unfold sub12; decide +kernel
private theorem t_249506 : sub12 249506 := by unfold sub12; decide +kernel
private theorem t_52676 : sub12 52676 := by unfold sub12; decide +kernel
private theorem t_288872 : sub12 288872 := by unfold sub12; decide +kernel
private theorem t_26432 : sub12 26432 := by unfold sub12; decide +kernel
private theorem t_144530 : sub12 144530 := by unfold sub12; decide +kernel
private theorem t_65798 : sub12 65798 := by unfold sub12; decide +kernel
private theorem t_183896 : sub12 183896 := by unfold sub12; decide +kernel
private theorem t_8936 : sub12 8936 := by unfold sub12; decide +kernel
private theorem t_245132 : sub12 245132 := by unfold sub12; decide +kernel
private theorem t_205766 : sub12 205766 := by unfold sub12; decide +kernel
private theorem t_323864 : sub12 323864 := by unfold sub12; decide +kernel
private theorem t_22058 : sub12 22058 := by unfold sub12; decide +kernel
private theorem t_140156 : sub12 140156 := by unfold sub12; decide +kernel
private theorem t_100790 : sub12 100790 := by unfold sub12; decide +kernel
private theorem t_336986 : sub12 336986 := by unfold sub12; decide +kernel
private theorem t_41012 : sub12 41012 := by unfold sub12; decide +kernel
private theorem t_159110 : sub12 159110 := by unfold sub12; decide +kernel
private theorem t_80378 : sub12 80378 := by unfold sub12; decide +kernel
private theorem t_198476 : sub12 198476 := by unfold sub12; decide +kernel
private theorem t_27890 : sub12 27890 := by unfold sub12; decide +kernel
private theorem t_264086 : sub12 264086 := by unfold sub12; decide +kernel
private theorem t_67256 : sub12 67256 := by unfold sub12; decide +kernel
private theorem t_303452 : sub12 303452 := by unfold sub12; decide +kernel
private theorem t_23516 : sub12 23516 := by unfold sub12; decide +kernel
private theorem t_259712 : sub12 259712 := by unfold sub12; decide +kernel
private theorem t_220346 : sub12 220346 := by unfold sub12; decide +kernel
private theorem t_338444 : sub12 338444 := by unfold sub12; decide +kernel
private theorem t_36638 : sub12 36638 := by unfold sub12; decide +kernel
private theorem t_154736 : sub12 154736 := by unfold sub12; decide +kernel
private theorem t_115370 : sub12 115370 := by unfold sub12; decide +kernel
private theorem t_351566 : sub12 351566 := by unfold sub12; decide +kernel
private theorem t_136754 : sub12 136754 := by unfold sub12; decide +kernel
private theorem t_254852 : sub12 254852 := by unfold sub12; decide +kernel
private theorem t_97388 : sub12 97388 := by unfold sub12; decide +kernel
private theorem t_215486 : sub12 215486 := by unfold sub12; decide +kernel
private theorem t_31778 : sub12 31778 := by unfold sub12; decide +kernel
private theorem t_267974 : sub12 267974 := by unfold sub12; decide +kernel
private theorem t_228608 : sub12 228608 := by unfold sub12; decide +kernel
private theorem t_346706 : sub12 346706 := by unfold sub12; decide +kernel
private theorem t_141128 : sub12 141128 := by unfold sub12; decide +kernel
private theorem t_259226 : sub12 259226 := by unfold sub12; decide +kernel
private theorem t_180494 : sub12 180494 := by unfold sub12; decide +kernel
private theorem t_298592 : sub12 298592 := by unfold sub12; decide +kernel
private theorem t_36152 : sub12 36152 := by unfold sub12; decide +kernel
private theorem t_272348 : sub12 272348 := by unfold sub12; decide +kernel
private theorem t_75518 : sub12 75518 := by unfold sub12; decide +kernel
private theorem t_311714 : sub12 311714 := by unfold sub12; decide +kernel
private theorem t_122174 : sub12 122174 := by unfold sub12; decide +kernel
private theorem t_240272 : sub12 240272 := by unfold sub12; decide +kernel
private theorem t_82808 : sub12 82808 := by unfold sub12; decide +kernel
private theorem t_200906 : sub12 200906 := by unfold sub12; decide +kernel
private theorem t_17198 : sub12 17198 := by unfold sub12; decide +kernel
private theorem t_253394 : sub12 253394 := by unfold sub12; decide +kernel
private theorem t_214028 : sub12 214028 := by unfold sub12; decide +kernel
private theorem t_332126 : sub12 332126 := by unfold sub12; decide +kernel
private theorem t_126548 : sub12 126548 := by unfold sub12; decide +kernel
private theorem t_244646 : sub12 244646 := by unfold sub12; decide +kernel
private theorem t_165914 : sub12 165914 := by unfold sub12; decide +kernel
private theorem t_284012 : sub12 284012 := by unfold sub12; decide +kernel
private theorem t_21572 : sub12 21572 := by unfold sub12; decide +kernel
private theorem t_257768 : sub12 257768 := by unfold sub12; decide +kernel
private theorem t_60938 : sub12 60938 := by unfold sub12; decide +kernel
private theorem t_297134 : sub12 297134 := by unfold sub12; decide +kernel
private def R_188 : List ℕ := [13310, 249506, 52676, 288872, 26432, 144530, 65798, 183896, 8936, 245132, 205766, 323864, 22058, 140156, 100790, 336986, 41012, 159110, 80378, 198476, 27890, 264086, 67256, 303452, 23516, 259712, 220346, 338444, 36638, 154736, 115370, 351566, 136754, 254852, 97388, 215486, 31778, 267974, 228608, 346706, 141128, 259226, 180494, 298592, 36152, 272348, 75518, 311714, 122174, 240272, 82808, 200906, 17198, 253394, 214028, 332126, 126548, 244646, 165914, 284012, 21572, 257768, 60938, 297134]
private theorem lift_188 : treeOk (fun r _ => decide (r ∈ R_188)) 6 729 486 s6 188 (powTwoMod M 9 188) = true := by unfold R_188; decide +kernel
private theorem all_188 : ∀ r ∈ R_188, sub12 r := (mem_cons_ok t_13310 (mem_cons_ok t_249506 (mem_cons_ok t_52676 (mem_cons_ok t_288872 (mem_cons_ok t_26432 (mem_cons_ok t_144530 (mem_cons_ok t_65798 (mem_cons_ok t_183896 (mem_cons_ok t_8936 (mem_cons_ok t_245132 (mem_cons_ok t_205766 (mem_cons_ok t_323864 (mem_cons_ok t_22058 (mem_cons_ok t_140156 (mem_cons_ok t_100790 (mem_cons_ok t_336986 (mem_cons_ok t_41012 (mem_cons_ok t_159110 (mem_cons_ok t_80378 (mem_cons_ok t_198476 (mem_cons_ok t_27890 (mem_cons_ok t_264086 (mem_cons_ok t_67256 (mem_cons_ok t_303452 (mem_cons_ok t_23516 (mem_cons_ok t_259712 (mem_cons_ok t_220346 (mem_cons_ok t_338444 (mem_cons_ok t_36638 (mem_cons_ok t_154736 (mem_cons_ok t_115370 (mem_cons_ok t_351566 (mem_cons_ok t_136754 (mem_cons_ok t_254852 (mem_cons_ok t_97388 (mem_cons_ok t_215486 (mem_cons_ok t_31778 (mem_cons_ok t_267974 (mem_cons_ok t_228608 (mem_cons_ok t_346706 (mem_cons_ok t_141128 (mem_cons_ok t_259226 (mem_cons_ok t_180494 (mem_cons_ok t_298592 (mem_cons_ok t_36152 (mem_cons_ok t_272348 (mem_cons_ok t_75518 (mem_cons_ok t_311714 (mem_cons_ok t_122174 (mem_cons_ok t_240272 (mem_cons_ok t_82808 (mem_cons_ok t_200906 (mem_cons_ok t_17198 (mem_cons_ok t_253394 (mem_cons_ok t_214028 (mem_cons_ok t_332126 (mem_cons_ok t_126548 (mem_cons_ok t_244646 (mem_cons_ok t_165914 (mem_cons_ok t_284012 (mem_cons_ok t_21572 (mem_cons_ok t_257768 (mem_cons_ok t_60938 (mem_cons_ok t_297134 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_123986 : sub12 123986 := by unfold sub12; decide +kernel
private theorem t_242084 : sub12 242084 := by unfold sub12; decide +kernel
private theorem t_84620 : sub12 84620 := by unfold sub12; decide +kernel
private theorem t_202718 : sub12 202718 := by unfold sub12; decide +kernel
private theorem t_19010 : sub12 19010 := by unfold sub12; decide +kernel
private theorem t_137108 : sub12 137108 := by unfold sub12; decide +kernel
private theorem t_97742 : sub12 97742 := by unfold sub12; decide +kernel
private theorem t_333938 : sub12 333938 := by unfold sub12; decide +kernel
private theorem t_167726 : sub12 167726 := by unfold sub12; decide +kernel
private theorem t_285824 : sub12 285824 := by unfold sub12; decide +kernel
private theorem t_207092 : sub12 207092 := by unfold sub12; decide +kernel
private theorem t_325190 : sub12 325190 := by unfold sub12; decide +kernel
private theorem t_62750 : sub12 62750 := by unfold sub12; decide +kernel
private theorem t_180848 : sub12 180848 := by unfold sub12; decide +kernel
private theorem t_102116 : sub12 102116 := by unfold sub12; decide +kernel
private theorem t_220214 : sub12 220214 := by unfold sub12; decide +kernel
private theorem t_7346 : sub12 7346 := by unfold sub12; decide +kernel
private theorem t_125444 : sub12 125444 := by unfold sub12; decide +kernel
private theorem t_46712 : sub12 46712 := by unfold sub12; decide +kernel
private theorem t_164810 : sub12 164810 := by unfold sub12; decide +kernel
private theorem t_151688 : sub12 151688 := by unfold sub12; decide +kernel
private theorem t_269786 : sub12 269786 := by unfold sub12; decide +kernel
private theorem t_112322 : sub12 112322 := by unfold sub12; decide +kernel
private theorem t_230420 : sub12 230420 := by unfold sub12; decide +kernel
private theorem t_129818 : sub12 129818 := by unfold sub12; decide +kernel
private theorem t_247916 : sub12 247916 := by unfold sub12; decide +kernel
private theorem t_90452 : sub12 90452 := by unfold sub12; decide +kernel
private theorem t_208550 : sub12 208550 := by unfold sub12; decide +kernel
private theorem t_195428 : sub12 195428 := by unfold sub12; decide +kernel
private theorem t_313526 : sub12 313526 := by unfold sub12; decide +kernel
private theorem t_234794 : sub12 234794 := by unfold sub12; decide +kernel
private theorem t_352892 : sub12 352892 := by unfold sub12; decide +kernel
private theorem t_158492 : sub12 158492 := by unfold sub12; decide +kernel
private theorem t_276590 : sub12 276590 := by unfold sub12; decide +kernel
private theorem t_197858 : sub12 197858 := by unfold sub12; decide +kernel
private theorem t_315956 : sub12 315956 := by unfold sub12; decide +kernel
private theorem t_53516 : sub12 53516 := by unfold sub12; decide +kernel
private theorem t_171614 : sub12 171614 := by unfold sub12; decide +kernel
private theorem t_92882 : sub12 92882 := by unfold sub12; decide +kernel
private theorem t_210980 : sub12 210980 := by unfold sub12; decide +kernel
private theorem t_9776 : sub12 9776 := by unfold sub12; decide +kernel
private theorem t_127874 : sub12 127874 := by unfold sub12; decide +kernel
private theorem t_88508 : sub12 88508 := by unfold sub12; decide +kernel
private theorem t_324704 : sub12 324704 := by unfold sub12; decide +kernel
private theorem t_75386 : sub12 75386 := by unfold sub12; decide +kernel
private theorem t_193484 : sub12 193484 := by unfold sub12; decide +kernel
private theorem t_114752 : sub12 114752 := by unfold sub12; decide +kernel
private theorem t_232850 : sub12 232850 := by unfold sub12; decide +kernel
private theorem t_120584 : sub12 120584 := by unfold sub12; decide +kernel
private theorem t_238682 : sub12 238682 := by unfold sub12; decide +kernel
private theorem t_81218 : sub12 81218 := by unfold sub12; decide +kernel
private theorem t_199316 : sub12 199316 := by unfold sub12; decide +kernel
private theorem t_186194 : sub12 186194 := by unfold sub12; decide +kernel
private theorem t_304292 : sub12 304292 := by unfold sub12; decide +kernel
private theorem t_225560 : sub12 225560 := by unfold sub12; decide +kernel
private theorem t_343658 : sub12 343658 := by unfold sub12; decide +kernel
private theorem t_142454 : sub12 142454 := by unfold sub12; decide +kernel
private theorem t_260552 : sub12 260552 := by unfold sub12; decide +kernel
private theorem t_103088 : sub12 103088 := by unfold sub12; decide +kernel
private theorem t_221186 : sub12 221186 := by unfold sub12; decide +kernel
private theorem t_37478 : sub12 37478 := by unfold sub12; decide +kernel
private theorem t_155576 : sub12 155576 := by unfold sub12; decide +kernel
private theorem t_116210 : sub12 116210 := by unfold sub12; decide +kernel
private theorem t_352406 : sub12 352406 := by unfold sub12; decide +kernel
private def R_56 : List ℕ := [123986, 242084, 84620, 202718, 19010, 137108, 97742, 333938, 167726, 285824, 207092, 325190, 62750, 180848, 102116, 220214, 7346, 125444, 46712, 164810, 151688, 269786, 112322, 230420, 129818, 247916, 90452, 208550, 195428, 313526, 234794, 352892, 158492, 276590, 197858, 315956, 53516, 171614, 92882, 210980, 9776, 127874, 88508, 324704, 75386, 193484, 114752, 232850, 120584, 238682, 81218, 199316, 186194, 304292, 225560, 343658, 142454, 260552, 103088, 221186, 37478, 155576, 116210, 352406]
private theorem lift_56 : treeOk (fun r _ => decide (r ∈ R_56)) 6 729 486 s6 56 (powTwoMod M 9 56) = true := by unfold R_56; decide +kernel
private theorem all_56 : ∀ r ∈ R_56, sub12 r := (mem_cons_ok t_123986 (mem_cons_ok t_242084 (mem_cons_ok t_84620 (mem_cons_ok t_202718 (mem_cons_ok t_19010 (mem_cons_ok t_137108 (mem_cons_ok t_97742 (mem_cons_ok t_333938 (mem_cons_ok t_167726 (mem_cons_ok t_285824 (mem_cons_ok t_207092 (mem_cons_ok t_325190 (mem_cons_ok t_62750 (mem_cons_ok t_180848 (mem_cons_ok t_102116 (mem_cons_ok t_220214 (mem_cons_ok t_7346 (mem_cons_ok t_125444 (mem_cons_ok t_46712 (mem_cons_ok t_164810 (mem_cons_ok t_151688 (mem_cons_ok t_269786 (mem_cons_ok t_112322 (mem_cons_ok t_230420 (mem_cons_ok t_129818 (mem_cons_ok t_247916 (mem_cons_ok t_90452 (mem_cons_ok t_208550 (mem_cons_ok t_195428 (mem_cons_ok t_313526 (mem_cons_ok t_234794 (mem_cons_ok t_352892 (mem_cons_ok t_158492 (mem_cons_ok t_276590 (mem_cons_ok t_197858 (mem_cons_ok t_315956 (mem_cons_ok t_53516 (mem_cons_ok t_171614 (mem_cons_ok t_92882 (mem_cons_ok t_210980 (mem_cons_ok t_9776 (mem_cons_ok t_127874 (mem_cons_ok t_88508 (mem_cons_ok t_324704 (mem_cons_ok t_75386 (mem_cons_ok t_193484 (mem_cons_ok t_114752 (mem_cons_ok t_232850 (mem_cons_ok t_120584 (mem_cons_ok t_238682 (mem_cons_ok t_81218 (mem_cons_ok t_199316 (mem_cons_ok t_186194 (mem_cons_ok t_304292 (mem_cons_ok t_225560 (mem_cons_ok t_343658 (mem_cons_ok t_142454 (mem_cons_ok t_260552 (mem_cons_ok t_103088 (mem_cons_ok t_221186 (mem_cons_ok t_37478 (mem_cons_ok t_155576 (mem_cons_ok t_116210 (mem_cons_ok t_352406 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13340 : sub12 13340 := by unfold sub12; decide +kernel
private theorem t_131438 : sub12 131438 := by unfold sub12; decide +kernel
private theorem t_92072 : sub12 92072 := by unfold sub12; decide +kernel
private theorem t_328268 : sub12 328268 := by unfold sub12; decide +kernel
private theorem t_26462 : sub12 26462 := by unfold sub12; decide +kernel
private theorem t_262658 : sub12 262658 := by unfold sub12; decide +kernel
private theorem t_223292 : sub12 223292 := by unfold sub12; decide +kernel
private theorem t_341390 : sub12 341390 := by unfold sub12; decide +kernel
private theorem t_8966 : sub12 8966 := by unfold sub12; decide +kernel
private theorem t_245162 : sub12 245162 := by unfold sub12; decide +kernel
private theorem t_48332 : sub12 48332 := by unfold sub12; decide +kernel
private theorem t_284528 : sub12 284528 := by unfold sub12; decide +kernel
private theorem t_140186 : sub12 140186 := by unfold sub12; decide +kernel
private theorem t_258284 : sub12 258284 := by unfold sub12; decide +kernel
private theorem t_179552 : sub12 179552 := by unfold sub12; decide +kernel
private theorem t_297650 : sub12 297650 := by unfold sub12; decide +kernel
private theorem t_1676 : sub12 1676 := by unfold sub12; decide +kernel
private theorem t_119774 : sub12 119774 := by unfold sub12; decide +kernel
private theorem t_41042 : sub12 41042 := by unfold sub12; decide +kernel
private theorem t_159140 : sub12 159140 := by unfold sub12; decide +kernel
private theorem t_14798 : sub12 14798 := by unfold sub12; decide +kernel
private theorem t_250994 : sub12 250994 := by unfold sub12; decide +kernel
private theorem t_54164 : sub12 54164 := by unfold sub12; decide +kernel
private theorem t_290360 : sub12 290360 := by unfold sub12; decide +kernel
private theorem t_167888 : sub12 167888 := by unfold sub12; decide +kernel
private theorem t_285986 : sub12 285986 := by unfold sub12; decide +kernel
private theorem t_207254 : sub12 207254 := by unfold sub12; decide +kernel
private theorem t_325352 : sub12 325352 := by unfold sub12; decide +kernel
private theorem t_36668 : sub12 36668 := by unfold sub12; decide +kernel
private theorem t_272864 : sub12 272864 := by unfold sub12; decide +kernel
private theorem t_76034 : sub12 76034 := by unfold sub12; decide +kernel
private theorem t_312230 : sub12 312230 := by unfold sub12; decide +kernel
private theorem t_40556 : sub12 40556 := by unfold sub12; decide +kernel
private theorem t_276752 : sub12 276752 := by unfold sub12; decide +kernel
private theorem t_79922 : sub12 79922 := by unfold sub12; decide +kernel
private theorem t_316118 : sub12 316118 := by unfold sub12; decide +kernel
private theorem t_27434 : sub12 27434 := by unfold sub12; decide +kernel
private theorem t_145532 : sub12 145532 := by unfold sub12; decide +kernel
private theorem t_66800 : sub12 66800 := by unfold sub12; decide +kernel
private theorem t_184898 : sub12 184898 := by unfold sub12; decide +kernel
private theorem t_5564 : sub12 5564 := by unfold sub12; decide +kernel
private theorem t_123662 : sub12 123662 := by unfold sub12; decide +kernel
private theorem t_44930 : sub12 44930 := by unfold sub12; decide +kernel
private theorem t_163028 : sub12 163028 := by unfold sub12; decide +kernel
private theorem t_149906 : sub12 149906 := by unfold sub12; decide +kernel
private theorem t_268004 : sub12 268004 := by unfold sub12; decide +kernel
private theorem t_110540 : sub12 110540 := by unfold sub12; decide +kernel
private theorem t_228638 : sub12 228638 := by unfold sub12; decide +kernel
private theorem t_122204 : sub12 122204 := by unfold sub12; decide +kernel
private theorem t_240302 : sub12 240302 := by unfold sub12; decide +kernel
private theorem t_82838 : sub12 82838 := by unfold sub12; decide +kernel
private theorem t_200936 : sub12 200936 := by unfold sub12; decide +kernel
private theorem t_17228 : sub12 17228 := by unfold sub12; decide +kernel
private theorem t_135326 : sub12 135326 := by unfold sub12; decide +kernel
private theorem t_95960 : sub12 95960 := by unfold sub12; decide +kernel
private theorem t_332156 : sub12 332156 := by unfold sub12; decide +kernel
private theorem t_12854 : sub12 12854 := by unfold sub12; decide +kernel
private theorem t_249050 : sub12 249050 := by unfold sub12; decide +kernel
private theorem t_52220 : sub12 52220 := by unfold sub12; decide +kernel
private theorem t_288416 : sub12 288416 := by unfold sub12; decide +kernel
private theorem t_39098 : sub12 39098 := by unfold sub12; decide +kernel
private theorem t_157196 : sub12 157196 := by unfold sub12; decide +kernel
private theorem t_117830 : sub12 117830 := by unfold sub12; decide +kernel
private theorem t_354026 : sub12 354026 := by unfold sub12; decide +kernel
private def R_218 : List ℕ := [13340, 131438, 92072, 328268, 26462, 262658, 223292, 341390, 8966, 245162, 48332, 284528, 140186, 258284, 179552, 297650, 1676, 119774, 41042, 159140, 14798, 250994, 54164, 290360, 167888, 285986, 207254, 325352, 36668, 272864, 76034, 312230, 40556, 276752, 79922, 316118, 27434, 145532, 66800, 184898, 5564, 123662, 44930, 163028, 149906, 268004, 110540, 228638, 122204, 240302, 82838, 200936, 17228, 135326, 95960, 332156, 12854, 249050, 52220, 288416, 39098, 157196, 117830, 354026]
private theorem lift_218 : treeOk (fun r _ => decide (r ∈ R_218)) 6 729 486 s6 218 (powTwoMod M 9 218) = true := by unfold R_218; decide +kernel
private theorem all_218 : ∀ r ∈ R_218, sub12 r := (mem_cons_ok t_13340 (mem_cons_ok t_131438 (mem_cons_ok t_92072 (mem_cons_ok t_328268 (mem_cons_ok t_26462 (mem_cons_ok t_262658 (mem_cons_ok t_223292 (mem_cons_ok t_341390 (mem_cons_ok t_8966 (mem_cons_ok t_245162 (mem_cons_ok t_48332 (mem_cons_ok t_284528 (mem_cons_ok t_140186 (mem_cons_ok t_258284 (mem_cons_ok t_179552 (mem_cons_ok t_297650 (mem_cons_ok t_1676 (mem_cons_ok t_119774 (mem_cons_ok t_41042 (mem_cons_ok t_159140 (mem_cons_ok t_14798 (mem_cons_ok t_250994 (mem_cons_ok t_54164 (mem_cons_ok t_290360 (mem_cons_ok t_167888 (mem_cons_ok t_285986 (mem_cons_ok t_207254 (mem_cons_ok t_325352 (mem_cons_ok t_36668 (mem_cons_ok t_272864 (mem_cons_ok t_76034 (mem_cons_ok t_312230 (mem_cons_ok t_40556 (mem_cons_ok t_276752 (mem_cons_ok t_79922 (mem_cons_ok t_316118 (mem_cons_ok t_27434 (mem_cons_ok t_145532 (mem_cons_ok t_66800 (mem_cons_ok t_184898 (mem_cons_ok t_5564 (mem_cons_ok t_123662 (mem_cons_ok t_44930 (mem_cons_ok t_163028 (mem_cons_ok t_149906 (mem_cons_ok t_268004 (mem_cons_ok t_110540 (mem_cons_ok t_228638 (mem_cons_ok t_122204 (mem_cons_ok t_240302 (mem_cons_ok t_82838 (mem_cons_ok t_200936 (mem_cons_ok t_17228 (mem_cons_ok t_135326 (mem_cons_ok t_95960 (mem_cons_ok t_332156 (mem_cons_ok t_12854 (mem_cons_ok t_249050 (mem_cons_ok t_52220 (mem_cons_ok t_288416 (mem_cons_ok t_39098 (mem_cons_ok t_157196 (mem_cons_ok t_117830 (mem_cons_ok t_354026 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_41372 : sub12 41372 := by unfold sub12; decide +kernel
private theorem t_277568 : sub12 277568 := by unfold sub12; decide +kernel
private theorem t_80738 : sub12 80738 := by unfold sub12; decide +kernel
private theorem t_316934 : sub12 316934 := by unfold sub12; decide +kernel
private theorem t_146348 : sub12 146348 := by unfold sub12; decide +kernel
private theorem t_264446 : sub12 264446 := by unfold sub12; decide +kernel
private theorem t_185714 : sub12 185714 := by unfold sub12; decide +kernel
private theorem t_303812 : sub12 303812 := by unfold sub12; decide +kernel
private theorem t_124478 : sub12 124478 := by unfold sub12; decide +kernel
private theorem t_242576 : sub12 242576 := by unfold sub12; decide +kernel
private theorem t_85112 : sub12 85112 := by unfold sub12; decide +kernel
private theorem t_203210 : sub12 203210 := by unfold sub12; decide +kernel
private theorem t_71990 : sub12 71990 := by unfold sub12; decide +kernel
private theorem t_308186 : sub12 308186 := by unfold sub12; decide +kernel
private theorem t_111356 : sub12 111356 := by unfold sub12; decide +kernel
private theorem t_347552 : sub12 347552 := by unfold sub12; decide +kernel
private theorem t_3464 : sub12 3464 := by unfold sub12; decide +kernel
private theorem t_121562 : sub12 121562 := by unfold sub12; decide +kernel
private theorem t_82196 : sub12 82196 := by unfold sub12; decide +kernel
private theorem t_318392 : sub12 318392 := by unfold sub12; decide +kernel
private theorem t_134684 : sub12 134684 := by unfold sub12; decide +kernel
private theorem t_252782 : sub12 252782 := by unfold sub12; decide +kernel
private theorem t_95318 : sub12 95318 := by unfold sub12; decide +kernel
private theorem t_213416 : sub12 213416 := by unfold sub12; decide +kernel
private theorem t_125936 : sub12 125936 := by unfold sub12; decide +kernel
private theorem t_244034 : sub12 244034 := by unfold sub12; decide +kernel
private theorem t_165302 : sub12 165302 := by unfold sub12; decide +kernel
private theorem t_283400 : sub12 283400 := by unfold sub12; decide +kernel
private theorem t_20960 : sub12 20960 := by unfold sub12; decide +kernel
private theorem t_257156 : sub12 257156 := by unfold sub12; decide +kernel
private theorem t_60326 : sub12 60326 := by unfold sub12; decide +kernel
private theorem t_296522 : sub12 296522 := by unfold sub12; decide +kernel
private theorem t_124964 : sub12 124964 := by unfold sub12; decide +kernel
private theorem t_243062 : sub12 243062 := by unfold sub12; decide +kernel
private theorem t_85598 : sub12 85598 := by unfold sub12; decide +kernel
private theorem t_203696 : sub12 203696 := by unfold sub12; decide +kernel
private theorem t_19988 : sub12 19988 := by unfold sub12; decide +kernel
private theorem t_256184 : sub12 256184 := by unfold sub12; decide +kernel
private theorem t_216818 : sub12 216818 := by unfold sub12; decide +kernel
private theorem t_334916 : sub12 334916 := by unfold sub12; decide +kernel
private theorem t_11240 : sub12 11240 := by unfold sub12; decide +kernel
private theorem t_247436 : sub12 247436 := by unfold sub12; decide +kernel
private theorem t_50606 : sub12 50606 := by unfold sub12; decide +kernel
private theorem t_286802 : sub12 286802 := by unfold sub12; decide +kernel
private theorem t_24362 : sub12 24362 := by unfold sub12; decide +kernel
private theorem t_142460 : sub12 142460 := by unfold sub12; decide +kernel
private theorem t_63728 : sub12 63728 := by unfold sub12; decide +kernel
private theorem t_181826 : sub12 181826 := by unfold sub12; decide +kernel
private theorem t_21446 : sub12 21446 := by unfold sub12; decide +kernel
private theorem t_257642 : sub12 257642 := by unfold sub12; decide +kernel
private theorem t_60812 : sub12 60812 := by unfold sub12; decide +kernel
private theorem t_297008 : sub12 297008 := by unfold sub12; decide +kernel
private theorem t_34568 : sub12 34568 := by unfold sub12; decide +kernel
private theorem t_152666 : sub12 152666 := by unfold sub12; decide +kernel
private theorem t_73934 : sub12 73934 := by unfold sub12; decide +kernel
private theorem t_192032 : sub12 192032 := by unfold sub12; decide +kernel
private theorem t_65186 : sub12 65186 := by unfold sub12; decide +kernel
private theorem t_183284 : sub12 183284 := by unfold sub12; decide +kernel
private theorem t_104552 : sub12 104552 := by unfold sub12; decide +kernel
private theorem t_222650 : sub12 222650 := by unfold sub12; decide +kernel
private theorem t_196406 : sub12 196406 := by unfold sub12; decide +kernel
private theorem t_314504 : sub12 314504 := by unfold sub12; decide +kernel
private theorem t_235772 : sub12 235772 := by unfold sub12; decide +kernel
private theorem t_353870 : sub12 353870 := by unfold sub12; decide +kernel
private def R_62 : List ℕ := [41372, 277568, 80738, 316934, 146348, 264446, 185714, 303812, 124478, 242576, 85112, 203210, 71990, 308186, 111356, 347552, 3464, 121562, 82196, 318392, 134684, 252782, 95318, 213416, 125936, 244034, 165302, 283400, 20960, 257156, 60326, 296522, 124964, 243062, 85598, 203696, 19988, 256184, 216818, 334916, 11240, 247436, 50606, 286802, 24362, 142460, 63728, 181826, 21446, 257642, 60812, 297008, 34568, 152666, 73934, 192032, 65186, 183284, 104552, 222650, 196406, 314504, 235772, 353870]
private theorem lift_62 : treeOk (fun r _ => decide (r ∈ R_62)) 6 729 486 s6 62 (powTwoMod M 9 62) = true := by unfold R_62; decide +kernel
private theorem all_62 : ∀ r ∈ R_62, sub12 r := (mem_cons_ok t_41372 (mem_cons_ok t_277568 (mem_cons_ok t_80738 (mem_cons_ok t_316934 (mem_cons_ok t_146348 (mem_cons_ok t_264446 (mem_cons_ok t_185714 (mem_cons_ok t_303812 (mem_cons_ok t_124478 (mem_cons_ok t_242576 (mem_cons_ok t_85112 (mem_cons_ok t_203210 (mem_cons_ok t_71990 (mem_cons_ok t_308186 (mem_cons_ok t_111356 (mem_cons_ok t_347552 (mem_cons_ok t_3464 (mem_cons_ok t_121562 (mem_cons_ok t_82196 (mem_cons_ok t_318392 (mem_cons_ok t_134684 (mem_cons_ok t_252782 (mem_cons_ok t_95318 (mem_cons_ok t_213416 (mem_cons_ok t_125936 (mem_cons_ok t_244034 (mem_cons_ok t_165302 (mem_cons_ok t_283400 (mem_cons_ok t_20960 (mem_cons_ok t_257156 (mem_cons_ok t_60326 (mem_cons_ok t_296522 (mem_cons_ok t_124964 (mem_cons_ok t_243062 (mem_cons_ok t_85598 (mem_cons_ok t_203696 (mem_cons_ok t_19988 (mem_cons_ok t_256184 (mem_cons_ok t_216818 (mem_cons_ok t_334916 (mem_cons_ok t_11240 (mem_cons_ok t_247436 (mem_cons_ok t_50606 (mem_cons_ok t_286802 (mem_cons_ok t_24362 (mem_cons_ok t_142460 (mem_cons_ok t_63728 (mem_cons_ok t_181826 (mem_cons_ok t_21446 (mem_cons_ok t_257642 (mem_cons_ok t_60812 (mem_cons_ok t_297008 (mem_cons_ok t_34568 (mem_cons_ok t_152666 (mem_cons_ok t_73934 (mem_cons_ok t_192032 (mem_cons_ok t_65186 (mem_cons_ok t_183284 (mem_cons_ok t_104552 (mem_cons_ok t_222650 (mem_cons_ok t_196406 (mem_cons_ok t_314504 (mem_cons_ok t_235772 (mem_cons_ok t_353870 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_131606 : sub12 131606 := by unfold sub12; decide +kernel
private theorem t_249704 : sub12 249704 := by unfold sub12; decide +kernel
private theorem t_170972 : sub12 170972 := by unfold sub12; decide +kernel
private theorem t_289070 : sub12 289070 := by unfold sub12; decide +kernel
private theorem t_26630 : sub12 26630 := by unfold sub12; decide +kernel
private theorem t_262826 : sub12 262826 := by unfold sub12; decide +kernel
private theorem t_65996 : sub12 65996 := by unfold sub12; decide +kernel
private theorem t_302192 : sub12 302192 := by unfold sub12; decide +kernel
private theorem t_9134 : sub12 9134 := by unfold sub12; decide +kernel
private theorem t_127232 : sub12 127232 := by unfold sub12; decide +kernel
private theorem t_87866 : sub12 87866 := by unfold sub12; decide +kernel
private theorem t_324062 : sub12 324062 := by unfold sub12; decide +kernel
private theorem t_140354 : sub12 140354 := by unfold sub12; decide +kernel
private theorem t_258452 : sub12 258452 := by unfold sub12; decide +kernel
private theorem t_100988 : sub12 100988 := by unfold sub12; decide +kernel
private theorem t_219086 : sub12 219086 := by unfold sub12; decide +kernel
private theorem t_119942 : sub12 119942 := by unfold sub12; decide +kernel
private theorem t_238040 : sub12 238040 := by unfold sub12; decide +kernel
private theorem t_80576 : sub12 80576 := by unfold sub12; decide +kernel
private theorem t_198674 : sub12 198674 := by unfold sub12; decide +kernel
private theorem t_67454 : sub12 67454 := by unfold sub12; decide +kernel
private theorem t_303650 : sub12 303650 := by unfold sub12; decide +kernel
private theorem t_106820 : sub12 106820 := by unfold sub12; decide +kernel
private theorem t_343016 : sub12 343016 := by unfold sub12; decide +kernel
private theorem t_141812 : sub12 141812 := by unfold sub12; decide +kernel
private theorem t_259910 : sub12 259910 := by unfold sub12; decide +kernel
private theorem t_181178 : sub12 181178 := by unfold sub12; decide +kernel
private theorem t_299276 : sub12 299276 := by unfold sub12; decide +kernel
private theorem t_36836 : sub12 36836 := by unfold sub12; decide +kernel
private theorem t_273032 : sub12 273032 := by unfold sub12; decide +kernel
private theorem t_76202 : sub12 76202 := by unfold sub12; decide +kernel
private theorem t_312398 : sub12 312398 := by unfold sub12; decide +kernel
private theorem t_158336 : sub12 158336 := by unfold sub12; decide +kernel
private theorem t_276434 : sub12 276434 := by unfold sub12; decide +kernel
private theorem t_197702 : sub12 197702 := by unfold sub12; decide +kernel
private theorem t_315800 : sub12 315800 := by unfold sub12; decide +kernel
private theorem t_27116 : sub12 27116 := by unfold sub12; decide +kernel
private theorem t_145214 : sub12 145214 := by unfold sub12; decide +kernel
private theorem t_66482 : sub12 66482 := by unfold sub12; decide +kernel
private theorem t_184580 : sub12 184580 := by unfold sub12; decide +kernel
private theorem t_5246 : sub12 5246 := by unfold sub12; decide +kernel
private theorem t_123344 : sub12 123344 := by unfold sub12; decide +kernel
private theorem t_83978 : sub12 83978 := by unfold sub12; decide +kernel
private theorem t_320174 : sub12 320174 := by unfold sub12; decide +kernel
private theorem t_188954 : sub12 188954 := by unfold sub12; decide +kernel
private theorem t_307052 : sub12 307052 := by unfold sub12; decide +kernel
private theorem t_228320 : sub12 228320 := by unfold sub12; decide +kernel
private theorem t_346418 : sub12 346418 := by unfold sub12; decide +kernel
private theorem t_2330 : sub12 2330 := by unfold sub12; decide +kernel
private theorem t_238526 : sub12 238526 := by unfold sub12; decide +kernel
private theorem t_199160 : sub12 199160 := by unfold sub12; decide +kernel
private theorem t_317258 : sub12 317258 := by unfold sub12; decide +kernel
private theorem t_15452 : sub12 15452 := by unfold sub12; decide +kernel
private theorem t_133550 : sub12 133550 := by unfold sub12; decide +kernel
private theorem t_94184 : sub12 94184 := by unfold sub12; decide +kernel
private theorem t_330380 : sub12 330380 := by unfold sub12; decide +kernel
private theorem t_6704 : sub12 6704 := by unfold sub12; decide +kernel
private theorem t_124802 : sub12 124802 := by unfold sub12; decide +kernel
private theorem t_46070 : sub12 46070 := by unfold sub12; decide +kernel
private theorem t_164168 : sub12 164168 := by unfold sub12; decide +kernel
private theorem t_137924 : sub12 137924 := by unfold sub12; decide +kernel
private theorem t_256022 : sub12 256022 := by unfold sub12; decide +kernel
private theorem t_177290 : sub12 177290 := by unfold sub12; decide +kernel
private theorem t_295388 : sub12 295388 := by unfold sub12; decide +kernel
private def R_386 : List ℕ := [131606, 249704, 170972, 289070, 26630, 262826, 65996, 302192, 9134, 127232, 87866, 324062, 140354, 258452, 100988, 219086, 119942, 238040, 80576, 198674, 67454, 303650, 106820, 343016, 141812, 259910, 181178, 299276, 36836, 273032, 76202, 312398, 158336, 276434, 197702, 315800, 27116, 145214, 66482, 184580, 5246, 123344, 83978, 320174, 188954, 307052, 228320, 346418, 2330, 238526, 199160, 317258, 15452, 133550, 94184, 330380, 6704, 124802, 46070, 164168, 137924, 256022, 177290, 295388]
private theorem lift_386 : treeOk (fun r _ => decide (r ∈ R_386)) 6 729 486 s6 386 (powTwoMod M 9 386) = true := by unfold R_386; decide +kernel
private theorem all_386 : ∀ r ∈ R_386, sub12 r := (mem_cons_ok t_131606 (mem_cons_ok t_249704 (mem_cons_ok t_170972 (mem_cons_ok t_289070 (mem_cons_ok t_26630 (mem_cons_ok t_262826 (mem_cons_ok t_65996 (mem_cons_ok t_302192 (mem_cons_ok t_9134 (mem_cons_ok t_127232 (mem_cons_ok t_87866 (mem_cons_ok t_324062 (mem_cons_ok t_140354 (mem_cons_ok t_258452 (mem_cons_ok t_100988 (mem_cons_ok t_219086 (mem_cons_ok t_119942 (mem_cons_ok t_238040 (mem_cons_ok t_80576 (mem_cons_ok t_198674 (mem_cons_ok t_67454 (mem_cons_ok t_303650 (mem_cons_ok t_106820 (mem_cons_ok t_343016 (mem_cons_ok t_141812 (mem_cons_ok t_259910 (mem_cons_ok t_181178 (mem_cons_ok t_299276 (mem_cons_ok t_36836 (mem_cons_ok t_273032 (mem_cons_ok t_76202 (mem_cons_ok t_312398 (mem_cons_ok t_158336 (mem_cons_ok t_276434 (mem_cons_ok t_197702 (mem_cons_ok t_315800 (mem_cons_ok t_27116 (mem_cons_ok t_145214 (mem_cons_ok t_66482 (mem_cons_ok t_184580 (mem_cons_ok t_5246 (mem_cons_ok t_123344 (mem_cons_ok t_83978 (mem_cons_ok t_320174 (mem_cons_ok t_188954 (mem_cons_ok t_307052 (mem_cons_ok t_228320 (mem_cons_ok t_346418 (mem_cons_ok t_2330 (mem_cons_ok t_238526 (mem_cons_ok t_199160 (mem_cons_ok t_317258 (mem_cons_ok t_15452 (mem_cons_ok t_133550 (mem_cons_ok t_94184 (mem_cons_ok t_330380 (mem_cons_ok t_6704 (mem_cons_ok t_124802 (mem_cons_ok t_46070 (mem_cons_ok t_164168 (mem_cons_ok t_137924 (mem_cons_ok t_256022 (mem_cons_ok t_177290 (mem_cons_ok t_295388 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_118170 : sub12 118170 := by unfold sub12; decide +kernel
private theorem t_236268 : sub12 236268 := by unfold sub12; decide +kernel
private theorem t_78804 : sub12 78804 := by unfold sub12; decide +kernel
private theorem t_315000 : sub12 315000 := by unfold sub12; decide +kernel
private theorem t_13194 : sub12 13194 := by unfold sub12; decide +kernel
private theorem t_249390 : sub12 249390 := by unfold sub12; decide +kernel
private theorem t_52560 : sub12 52560 := by unfold sub12; decide +kernel
private theorem t_170658 : sub12 170658 := by unfold sub12; decide +kernel
private theorem t_175032 : sub12 175032 := by unfold sub12; decide +kernel
private theorem t_293130 : sub12 293130 := by unfold sub12; decide +kernel
private theorem t_96300 : sub12 96300 := by unfold sub12; decide +kernel
private theorem t_332496 : sub12 332496 := by unfold sub12; decide +kernel
private theorem t_30690 : sub12 30690 := by unfold sub12; decide +kernel
private theorem t_266886 : sub12 266886 := by unfold sub12; decide +kernel
private theorem t_109422 : sub12 109422 := by unfold sub12; decide +kernel
private theorem t_227520 : sub12 227520 := by unfold sub12; decide +kernel
private theorem t_7362 : sub12 7362 := by unfold sub12; decide +kernel
private theorem t_243558 : sub12 243558 := by unfold sub12; decide +kernel
private theorem t_46728 : sub12 46728 := by unfold sub12; decide +kernel
private theorem t_164826 : sub12 164826 := by unfold sub12; decide +kernel
private theorem t_177948 : sub12 177948 := by unfold sub12; decide +kernel
private theorem t_296046 : sub12 296046 := by unfold sub12; decide +kernel
private theorem t_99216 : sub12 99216 := by unfold sub12; decide +kernel
private theorem t_335412 : sub12 335412 := by unfold sub12; decide +kernel
private theorem t_24858 : sub12 24858 := by unfold sub12; decide +kernel
private theorem t_261054 : sub12 261054 := by unfold sub12; decide +kernel
private theorem t_103590 : sub12 103590 := by unfold sub12; decide +kernel
private theorem t_221688 : sub12 221688 := by unfold sub12; decide +kernel
private theorem t_37980 : sub12 37980 := by unfold sub12; decide +kernel
private theorem t_156078 : sub12 156078 := by unfold sub12; decide +kernel
private theorem t_195444 : sub12 195444 := by unfold sub12; decide +kernel
private theorem t_313542 : sub12 313542 := by unfold sub12; decide +kernel
private theorem t_1044 : sub12 1044 := by unfold sub12; decide +kernel
private theorem t_237240 : sub12 237240 := by unfold sub12; decide +kernel
private theorem t_79776 : sub12 79776 := by unfold sub12; decide +kernel
private theorem t_197874 : sub12 197874 := by unfold sub12; decide +kernel
private theorem t_14166 : sub12 14166 := by unfold sub12; decide +kernel
private theorem t_132264 : sub12 132264 := by unfold sub12; decide +kernel
private theorem t_171630 : sub12 171630 := by unfold sub12; decide +kernel
private theorem t_289728 : sub12 289728 := by unfold sub12; decide +kernel
private theorem t_22914 : sub12 22914 := by unfold sub12; decide +kernel
private theorem t_141012 : sub12 141012 := by unfold sub12; decide +kernel
private theorem t_219744 : sub12 219744 := by unfold sub12; decide +kernel
private theorem t_337842 : sub12 337842 := by unfold sub12; decide +kernel
private theorem t_154134 : sub12 154134 := by unfold sub12; decide +kernel
private theorem t_272232 : sub12 272232 := by unfold sub12; decide +kernel
private theorem t_75402 : sub12 75402 := by unfold sub12; decide +kernel
private theorem t_311598 : sub12 311598 := by unfold sub12; decide +kernel
private theorem t_54990 : sub12 54990 := by unfold sub12; decide +kernel
private theorem t_291186 : sub12 291186 := by unfold sub12; decide +kernel
private theorem t_94356 : sub12 94356 := by unfold sub12; decide +kernel
private theorem t_212454 : sub12 212454 := by unfold sub12; decide +kernel
private theorem t_28746 : sub12 28746 := by unfold sub12; decide +kernel
private theorem t_146844 : sub12 146844 := by unfold sub12; decide +kernel
private theorem t_225576 : sub12 225576 := by unfold sub12; decide +kernel
private theorem t_343674 : sub12 343674 := by unfold sub12; decide +kernel
private theorem t_6876 : sub12 6876 := by unfold sub12; decide +kernel
private theorem t_243072 : sub12 243072 := by unfold sub12; decide +kernel
private theorem t_85608 : sub12 85608 := by unfold sub12; decide +kernel
private theorem t_203706 : sub12 203706 := by unfold sub12; decide +kernel
private theorem t_151218 : sub12 151218 := by unfold sub12; decide +kernel
private theorem t_269316 : sub12 269316 := by unfold sub12; decide +kernel
private theorem t_72486 : sub12 72486 := by unfold sub12; decide +kernel
private theorem t_308682 : sub12 308682 := by unfold sub12; decide +kernel
private def R_72 : List ℕ := [118170, 236268, 78804, 315000, 13194, 249390, 52560, 170658, 175032, 293130, 96300, 332496, 30690, 266886, 109422, 227520, 7362, 243558, 46728, 164826, 177948, 296046, 99216, 335412, 24858, 261054, 103590, 221688, 37980, 156078, 195444, 313542, 1044, 237240, 79776, 197874, 14166, 132264, 171630, 289728, 22914, 141012, 219744, 337842, 154134, 272232, 75402, 311598, 54990, 291186, 94356, 212454, 28746, 146844, 225576, 343674, 6876, 243072, 85608, 203706, 151218, 269316, 72486, 308682]
private theorem lift_72 : treeOk (fun r _ => decide (r ∈ R_72)) 6 729 486 s6 72 (powTwoMod M 9 72) = true := by unfold R_72; decide +kernel
private theorem all_72 : ∀ r ∈ R_72, sub12 r := (mem_cons_ok t_118170 (mem_cons_ok t_236268 (mem_cons_ok t_78804 (mem_cons_ok t_315000 (mem_cons_ok t_13194 (mem_cons_ok t_249390 (mem_cons_ok t_52560 (mem_cons_ok t_170658 (mem_cons_ok t_175032 (mem_cons_ok t_293130 (mem_cons_ok t_96300 (mem_cons_ok t_332496 (mem_cons_ok t_30690 (mem_cons_ok t_266886 (mem_cons_ok t_109422 (mem_cons_ok t_227520 (mem_cons_ok t_7362 (mem_cons_ok t_243558 (mem_cons_ok t_46728 (mem_cons_ok t_164826 (mem_cons_ok t_177948 (mem_cons_ok t_296046 (mem_cons_ok t_99216 (mem_cons_ok t_335412 (mem_cons_ok t_24858 (mem_cons_ok t_261054 (mem_cons_ok t_103590 (mem_cons_ok t_221688 (mem_cons_ok t_37980 (mem_cons_ok t_156078 (mem_cons_ok t_195444 (mem_cons_ok t_313542 (mem_cons_ok t_1044 (mem_cons_ok t_237240 (mem_cons_ok t_79776 (mem_cons_ok t_197874 (mem_cons_ok t_14166 (mem_cons_ok t_132264 (mem_cons_ok t_171630 (mem_cons_ok t_289728 (mem_cons_ok t_22914 (mem_cons_ok t_141012 (mem_cons_ok t_219744 (mem_cons_ok t_337842 (mem_cons_ok t_154134 (mem_cons_ok t_272232 (mem_cons_ok t_75402 (mem_cons_ok t_311598 (mem_cons_ok t_54990 (mem_cons_ok t_291186 (mem_cons_ok t_94356 (mem_cons_ok t_212454 (mem_cons_ok t_28746 (mem_cons_ok t_146844 (mem_cons_ok t_225576 (mem_cons_ok t_343674 (mem_cons_ok t_6876 (mem_cons_ok t_243072 (mem_cons_ok t_85608 (mem_cons_ok t_203706 (mem_cons_ok t_151218 (mem_cons_ok t_269316 (mem_cons_ok t_72486 (mem_cons_ok t_308682 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_14976 : sub12 14976 := by unfold sub12; decide +kernel
private theorem t_133074 : sub12 133074 := by unfold sub12; decide +kernel
private theorem t_172440 : sub12 172440 := by unfold sub12; decide +kernel
private theorem t_290538 : sub12 290538 := by unfold sub12; decide +kernel
private theorem t_67464 : sub12 67464 := by unfold sub12; decide +kernel
private theorem t_303660 : sub12 303660 := by unfold sub12; decide +kernel
private theorem t_106830 : sub12 106830 := by unfold sub12; decide +kernel
private theorem t_224928 : sub12 224928 := by unfold sub12; decide +kernel
private theorem t_163692 : sub12 163692 := by unfold sub12; decide +kernel
private theorem t_281790 : sub12 281790 := by unfold sub12; decide +kernel
private theorem t_84960 : sub12 84960 := by unfold sub12; decide +kernel
private theorem t_321156 : sub12 321156 := by unfold sub12; decide +kernel
private theorem t_32472 : sub12 32472 := by unfold sub12; decide +kernel
private theorem t_150570 : sub12 150570 := by unfold sub12; decide +kernel
private theorem t_229302 : sub12 229302 := by unfold sub12; decide +kernel
private theorem t_347400 : sub12 347400 := by unfold sub12; decide +kernel
private theorem t_7686 : sub12 7686 := by unfold sub12; decide +kernel
private theorem t_243882 : sub12 243882 := by unfold sub12; decide +kernel
private theorem t_86418 : sub12 86418 := by unfold sub12; decide +kernel
private theorem t_204516 : sub12 204516 := by unfold sub12; decide +kernel
private theorem t_20808 : sub12 20808 := by unfold sub12; decide +kernel
private theorem t_138906 : sub12 138906 := by unfold sub12; decide +kernel
private theorem t_178272 : sub12 178272 := by unfold sub12; decide +kernel
private theorem t_296370 : sub12 296370 := by unfold sub12; decide +kernel
private theorem t_64548 : sub12 64548 := by unfold sub12; decide +kernel
private theorem t_300744 : sub12 300744 := by unfold sub12; decide +kernel
private theorem t_103914 : sub12 103914 := by unfold sub12; decide +kernel
private theorem t_222012 : sub12 222012 := by unfold sub12; decide +kernel
private theorem t_38304 : sub12 38304 := by unfold sub12; decide +kernel
private theorem t_156402 : sub12 156402 := by unfold sub12; decide +kernel
private theorem t_235134 : sub12 235134 := by unfold sub12; decide +kernel
private theorem t_353232 : sub12 353232 := by unfold sub12; decide +kernel
private theorem t_162720 : sub12 162720 := by unfold sub12; decide +kernel
private theorem t_280818 : sub12 280818 := by unfold sub12; decide +kernel
private theorem t_83988 : sub12 83988 := by unfold sub12; decide +kernel
private theorem t_320184 : sub12 320184 := by unfold sub12; decide +kernel
private theorem t_31500 : sub12 31500 := by unfold sub12; decide +kernel
private theorem t_149598 : sub12 149598 := by unfold sub12; decide +kernel
private theorem t_228330 : sub12 228330 := by unfold sub12; decide +kernel
private theorem t_346428 : sub12 346428 := by unfold sub12; decide +kernel
private theorem t_9630 : sub12 9630 := by unfold sub12; decide +kernel
private theorem t_245826 : sub12 245826 := by unfold sub12; decide +kernel
private theorem t_88362 : sub12 88362 := by unfold sub12; decide +kernel
private theorem t_206460 : sub12 206460 := by unfold sub12; decide +kernel
private theorem t_22752 : sub12 22752 := by unfold sub12; decide +kernel
private theorem t_140850 : sub12 140850 := by unfold sub12; decide +kernel
private theorem t_180216 : sub12 180216 := by unfold sub12; decide +kernel
private theorem t_298314 : sub12 298314 := by unfold sub12; decide +kernel
private theorem t_16920 : sub12 16920 := by unfold sub12; decide +kernel
private theorem t_135018 : sub12 135018 := by unfold sub12; decide +kernel
private theorem t_174384 : sub12 174384 := by unfold sub12; decide +kernel
private theorem t_292482 : sub12 292482 := by unfold sub12; decide +kernel
private theorem t_69408 : sub12 69408 := by unfold sub12; decide +kernel
private theorem t_305604 : sub12 305604 := by unfold sub12; decide +kernel
private theorem t_108774 : sub12 108774 := by unfold sub12; decide +kernel
private theorem t_226872 : sub12 226872 := by unfold sub12; decide +kernel
private theorem t_12546 : sub12 12546 := by unfold sub12; decide +kernel
private theorem t_248742 : sub12 248742 := by unfold sub12; decide +kernel
private theorem t_91278 : sub12 91278 := by unfold sub12; decide +kernel
private theorem t_209376 : sub12 209376 := by unfold sub12; decide +kernel
private theorem t_156888 : sub12 156888 := by unfold sub12; decide +kernel
private theorem t_274986 : sub12 274986 := by unfold sub12; decide +kernel
private theorem t_78156 : sub12 78156 := by unfold sub12; decide +kernel
private theorem t_314352 : sub12 314352 := by unfold sub12; decide +kernel
private def R_396 : List ℕ := [14976, 133074, 172440, 290538, 67464, 303660, 106830, 224928, 163692, 281790, 84960, 321156, 32472, 150570, 229302, 347400, 7686, 243882, 86418, 204516, 20808, 138906, 178272, 296370, 64548, 300744, 103914, 222012, 38304, 156402, 235134, 353232, 162720, 280818, 83988, 320184, 31500, 149598, 228330, 346428, 9630, 245826, 88362, 206460, 22752, 140850, 180216, 298314, 16920, 135018, 174384, 292482, 69408, 305604, 108774, 226872, 12546, 248742, 91278, 209376, 156888, 274986, 78156, 314352]
private theorem lift_396 : treeOk (fun r _ => decide (r ∈ R_396)) 6 729 486 s6 396 (powTwoMod M 9 396) = true := by unfold R_396; decide +kernel
private theorem all_396 : ∀ r ∈ R_396, sub12 r := (mem_cons_ok t_14976 (mem_cons_ok t_133074 (mem_cons_ok t_172440 (mem_cons_ok t_290538 (mem_cons_ok t_67464 (mem_cons_ok t_303660 (mem_cons_ok t_106830 (mem_cons_ok t_224928 (mem_cons_ok t_163692 (mem_cons_ok t_281790 (mem_cons_ok t_84960 (mem_cons_ok t_321156 (mem_cons_ok t_32472 (mem_cons_ok t_150570 (mem_cons_ok t_229302 (mem_cons_ok t_347400 (mem_cons_ok t_7686 (mem_cons_ok t_243882 (mem_cons_ok t_86418 (mem_cons_ok t_204516 (mem_cons_ok t_20808 (mem_cons_ok t_138906 (mem_cons_ok t_178272 (mem_cons_ok t_296370 (mem_cons_ok t_64548 (mem_cons_ok t_300744 (mem_cons_ok t_103914 (mem_cons_ok t_222012 (mem_cons_ok t_38304 (mem_cons_ok t_156402 (mem_cons_ok t_235134 (mem_cons_ok t_353232 (mem_cons_ok t_162720 (mem_cons_ok t_280818 (mem_cons_ok t_83988 (mem_cons_ok t_320184 (mem_cons_ok t_31500 (mem_cons_ok t_149598 (mem_cons_ok t_228330 (mem_cons_ok t_346428 (mem_cons_ok t_9630 (mem_cons_ok t_245826 (mem_cons_ok t_88362 (mem_cons_ok t_206460 (mem_cons_ok t_22752 (mem_cons_ok t_140850 (mem_cons_ok t_180216 (mem_cons_ok t_298314 (mem_cons_ok t_16920 (mem_cons_ok t_135018 (mem_cons_ok t_174384 (mem_cons_ok t_292482 (mem_cons_ok t_69408 (mem_cons_ok t_305604 (mem_cons_ok t_108774 (mem_cons_ok t_226872 (mem_cons_ok t_12546 (mem_cons_ok t_248742 (mem_cons_ok t_91278 (mem_cons_ok t_209376 (mem_cons_ok t_156888 (mem_cons_ok t_274986 (mem_cons_ok t_78156 (mem_cons_ok t_314352 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_560 : sub12 560 := by unfold sub12; decide +kernel
private theorem t_236756 : sub12 236756 := by unfold sub12; decide +kernel
private theorem t_197390 : sub12 197390 := by unfold sub12; decide +kernel
private theorem t_315488 : sub12 315488 := by unfold sub12; decide +kernel
private theorem t_66170 : sub12 66170 := by unfold sub12; decide +kernel
private theorem t_302366 : sub12 302366 := by unfold sub12; decide +kernel
private theorem t_105536 : sub12 105536 := by unfold sub12; decide +kernel
private theorem t_341732 : sub12 341732 := by unfold sub12; decide +kernel
private theorem t_162398 : sub12 162398 := by unfold sub12; decide +kernel
private theorem t_280496 : sub12 280496 := by unfold sub12; decide +kernel
private theorem t_201764 : sub12 201764 := by unfold sub12; decide +kernel
private theorem t_319862 : sub12 319862 := by unfold sub12; decide +kernel
private theorem t_31178 : sub12 31178 := by unfold sub12; decide +kernel
private theorem t_267374 : sub12 267374 := by unfold sub12; decide +kernel
private theorem t_70544 : sub12 70544 := by unfold sub12; decide +kernel
private theorem t_306740 : sub12 306740 := by unfold sub12; decide +kernel
private theorem t_54506 : sub12 54506 := by unfold sub12; decide +kernel
private theorem t_172604 : sub12 172604 := by unfold sub12; decide +kernel
private theorem t_93872 : sub12 93872 := by unfold sub12; decide +kernel
private theorem t_211970 : sub12 211970 := by unfold sub12; decide +kernel
private theorem t_67628 : sub12 67628 := by unfold sub12; decide +kernel
private theorem t_303824 : sub12 303824 := by unfold sub12; decide +kernel
private theorem t_106994 : sub12 106994 := by unfold sub12; decide +kernel
private theorem t_343190 : sub12 343190 := by unfold sub12; decide +kernel
private theorem t_19514 : sub12 19514 := by unfold sub12; decide +kernel
private theorem t_137612 : sub12 137612 := by unfold sub12; decide +kernel
private theorem t_58880 : sub12 58880 := by unfold sub12; decide +kernel
private theorem t_176978 : sub12 176978 := by unfold sub12; decide +kernel
private theorem t_32636 : sub12 32636 := by unfold sub12; decide +kernel
private theorem t_268832 : sub12 268832 := by unfold sub12; decide +kernel
private theorem t_72002 : sub12 72002 := by unfold sub12; decide +kernel
private theorem t_308198 : sub12 308198 := by unfold sub12; decide +kernel
private theorem t_119144 : sub12 119144 := by unfold sub12; decide +kernel
private theorem t_237242 : sub12 237242 := by unfold sub12; decide +kernel
private theorem t_79778 : sub12 79778 := by unfold sub12; decide +kernel
private theorem t_197876 : sub12 197876 := by unfold sub12; decide +kernel
private theorem t_184754 : sub12 184754 := by unfold sub12; decide +kernel
private theorem t_302852 : sub12 302852 := by unfold sub12; decide +kernel
private theorem t_224120 : sub12 224120 := by unfold sub12; decide +kernel
private theorem t_342218 : sub12 342218 := by unfold sub12; decide +kernel
private theorem t_22916 : sub12 22916 := by unfold sub12; decide +kernel
private theorem t_259112 : sub12 259112 := by unfold sub12; decide +kernel
private theorem t_219746 : sub12 219746 := by unfold sub12; decide +kernel
private theorem t_337844 : sub12 337844 := by unfold sub12; decide +kernel
private theorem t_154136 : sub12 154136 := by unfold sub12; decide +kernel
private theorem t_272234 : sub12 272234 := by unfold sub12; decide +kernel
private theorem t_114770 : sub12 114770 := by unfold sub12; decide +kernel
private theorem t_232868 : sub12 232868 := by unfold sub12; decide +kernel
private theorem t_54992 : sub12 54992 := by unfold sub12; decide +kernel
private theorem t_291188 : sub12 291188 := by unfold sub12; decide +kernel
private theorem t_94358 : sub12 94358 := by unfold sub12; decide +kernel
private theorem t_330554 : sub12 330554 := by unfold sub12; decide +kernel
private theorem t_186212 : sub12 186212 := by unfold sub12; decide +kernel
private theorem t_304310 : sub12 304310 := by unfold sub12; decide +kernel
private theorem t_225578 : sub12 225578 := by unfold sub12; decide +kernel
private theorem t_343676 : sub12 343676 := by unfold sub12; decide +kernel
private theorem t_11252 : sub12 11252 := by unfold sub12; decide +kernel
private theorem t_129350 : sub12 129350 := by unfold sub12; decide +kernel
private theorem t_89984 : sub12 89984 := by unfold sub12; decide +kernel
private theorem t_326180 : sub12 326180 := by unfold sub12; decide +kernel
private theorem t_24374 : sub12 24374 := by unfold sub12; decide +kernel
private theorem t_260570 : sub12 260570 := by unfold sub12; decide +kernel
private theorem t_221204 : sub12 221204 := by unfold sub12; decide +kernel
private theorem t_339302 : sub12 339302 := by unfold sub12; decide +kernel
private def R_74 : List ℕ := [560, 236756, 197390, 315488, 66170, 302366, 105536, 341732, 162398, 280496, 201764, 319862, 31178, 267374, 70544, 306740, 54506, 172604, 93872, 211970, 67628, 303824, 106994, 343190, 19514, 137612, 58880, 176978, 32636, 268832, 72002, 308198, 119144, 237242, 79778, 197876, 184754, 302852, 224120, 342218, 22916, 259112, 219746, 337844, 154136, 272234, 114770, 232868, 54992, 291188, 94358, 330554, 186212, 304310, 225578, 343676, 11252, 129350, 89984, 326180, 24374, 260570, 221204, 339302]
private theorem lift_74 : treeOk (fun r _ => decide (r ∈ R_74)) 6 729 486 s6 74 (powTwoMod M 9 74) = true := by unfold R_74; decide +kernel
private theorem all_74 : ∀ r ∈ R_74, sub12 r := (mem_cons_ok t_560 (mem_cons_ok t_236756 (mem_cons_ok t_197390 (mem_cons_ok t_315488 (mem_cons_ok t_66170 (mem_cons_ok t_302366 (mem_cons_ok t_105536 (mem_cons_ok t_341732 (mem_cons_ok t_162398 (mem_cons_ok t_280496 (mem_cons_ok t_201764 (mem_cons_ok t_319862 (mem_cons_ok t_31178 (mem_cons_ok t_267374 (mem_cons_ok t_70544 (mem_cons_ok t_306740 (mem_cons_ok t_54506 (mem_cons_ok t_172604 (mem_cons_ok t_93872 (mem_cons_ok t_211970 (mem_cons_ok t_67628 (mem_cons_ok t_303824 (mem_cons_ok t_106994 (mem_cons_ok t_343190 (mem_cons_ok t_19514 (mem_cons_ok t_137612 (mem_cons_ok t_58880 (mem_cons_ok t_176978 (mem_cons_ok t_32636 (mem_cons_ok t_268832 (mem_cons_ok t_72002 (mem_cons_ok t_308198 (mem_cons_ok t_119144 (mem_cons_ok t_237242 (mem_cons_ok t_79778 (mem_cons_ok t_197876 (mem_cons_ok t_184754 (mem_cons_ok t_302852 (mem_cons_ok t_224120 (mem_cons_ok t_342218 (mem_cons_ok t_22916 (mem_cons_ok t_259112 (mem_cons_ok t_219746 (mem_cons_ok t_337844 (mem_cons_ok t_154136 (mem_cons_ok t_272234 (mem_cons_ok t_114770 (mem_cons_ok t_232868 (mem_cons_ok t_54992 (mem_cons_ok t_291188 (mem_cons_ok t_94358 (mem_cons_ok t_330554 (mem_cons_ok t_186212 (mem_cons_ok t_304310 (mem_cons_ok t_225578 (mem_cons_ok t_343676 (mem_cons_ok t_11252 (mem_cons_ok t_129350 (mem_cons_ok t_89984 (mem_cons_ok t_326180 (mem_cons_ok t_24374 (mem_cons_ok t_260570 (mem_cons_ok t_221204 (mem_cons_ok t_339302 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_14978 : sub12 14978 := by unfold sub12; decide +kernel
private theorem t_133076 : sub12 133076 := by unfold sub12; decide +kernel
private theorem t_54344 : sub12 54344 := by unfold sub12; decide +kernel
private theorem t_172442 : sub12 172442 := by unfold sub12; decide +kernel
private theorem t_28100 : sub12 28100 := by unfold sub12; decide +kernel
private theorem t_264296 : sub12 264296 := by unfold sub12; decide +kernel
private theorem t_67466 : sub12 67466 := by unfold sub12; decide +kernel
private theorem t_303662 : sub12 303662 := by unfold sub12; decide +kernel
private theorem t_19352 : sub12 19352 := by unfold sub12; decide +kernel
private theorem t_137450 : sub12 137450 := by unfold sub12; decide +kernel
private theorem t_98084 : sub12 98084 := by unfold sub12; decide +kernel
private theorem t_334280 : sub12 334280 := by unfold sub12; decide +kernel
private theorem t_32474 : sub12 32474 := by unfold sub12; decide +kernel
private theorem t_268670 : sub12 268670 := by unfold sub12; decide +kernel
private theorem t_229304 : sub12 229304 := by unfold sub12; decide +kernel
private theorem t_347402 : sub12 347402 := by unfold sub12; decide +kernel
private theorem t_121412 : sub12 121412 := by unfold sub12; decide +kernel
private theorem t_239510 : sub12 239510 := by unfold sub12; decide +kernel
private theorem t_160778 : sub12 160778 := by unfold sub12; decide +kernel
private theorem t_278876 : sub12 278876 := by unfold sub12; decide +kernel
private theorem t_16436 : sub12 16436 := by unfold sub12; decide +kernel
private theorem t_134534 : sub12 134534 := by unfold sub12; decide +kernel
private theorem t_55802 : sub12 55802 := by unfold sub12; decide +kernel
private theorem t_173900 : sub12 173900 := by unfold sub12; decide +kernel
private theorem t_125786 : sub12 125786 := by unfold sub12; decide +kernel
private theorem t_243884 : sub12 243884 := by unfold sub12; decide +kernel
private theorem t_86420 : sub12 86420 := by unfold sub12; decide +kernel
private theorem t_204518 : sub12 204518 := by unfold sub12; decide +kernel
private theorem t_20810 : sub12 20810 := by unfold sub12; decide +kernel
private theorem t_138908 : sub12 138908 := by unfold sub12; decide +kernel
private theorem t_99542 : sub12 99542 := by unfold sub12; decide +kernel
private theorem t_335738 : sub12 335738 := by unfold sub12; decide +kernel
private theorem t_15464 : sub12 15464 := by unfold sub12; decide +kernel
private theorem t_133562 : sub12 133562 := by unfold sub12; decide +kernel
private theorem t_54830 : sub12 54830 := by unfold sub12; decide +kernel
private theorem t_172928 : sub12 172928 := by unfold sub12; decide +kernel
private theorem t_28586 : sub12 28586 := by unfold sub12; decide +kernel
private theorem t_264782 : sub12 264782 := by unfold sub12; decide +kernel
private theorem t_67952 : sub12 67952 := by unfold sub12; decide +kernel
private theorem t_304148 : sub12 304148 := by unfold sub12; decide +kernel
private theorem t_50456 : sub12 50456 := by unfold sub12; decide +kernel
private theorem t_168554 : sub12 168554 := by unfold sub12; decide +kernel
private theorem t_89822 : sub12 89822 := by unfold sub12; decide +kernel
private theorem t_207920 : sub12 207920 := by unfold sub12; decide +kernel
private theorem t_63578 : sub12 63578 := by unfold sub12; decide +kernel
private theorem t_299774 : sub12 299774 := by unfold sub12; decide +kernel
private theorem t_102944 : sub12 102944 := by unfold sub12; decide +kernel
private theorem t_339140 : sub12 339140 := by unfold sub12; decide +kernel
private theorem t_121898 : sub12 121898 := by unfold sub12; decide +kernel
private theorem t_239996 : sub12 239996 := by unfold sub12; decide +kernel
private theorem t_161264 : sub12 161264 := by unfold sub12; decide +kernel
private theorem t_279362 : sub12 279362 := by unfold sub12; decide +kernel
private theorem t_16922 : sub12 16922 := by unfold sub12; decide +kernel
private theorem t_135020 : sub12 135020 := by unfold sub12; decide +kernel
private theorem t_56288 : sub12 56288 := by unfold sub12; decide +kernel
private theorem t_174386 : sub12 174386 := by unfold sub12; decide +kernel
private theorem t_51914 : sub12 51914 := by unfold sub12; decide +kernel
private theorem t_170012 : sub12 170012 := by unfold sub12; decide +kernel
private theorem t_91280 : sub12 91280 := by unfold sub12; decide +kernel
private theorem t_209378 : sub12 209378 := by unfold sub12; decide +kernel
private theorem t_156890 : sub12 156890 := by unfold sub12; decide +kernel
private theorem t_274988 : sub12 274988 := by unfold sub12; decide +kernel
private theorem t_196256 : sub12 196256 := by unfold sub12; decide +kernel
private theorem t_314354 : sub12 314354 := by unfold sub12; decide +kernel
private def R_398 : List ℕ := [14978, 133076, 54344, 172442, 28100, 264296, 67466, 303662, 19352, 137450, 98084, 334280, 32474, 268670, 229304, 347402, 121412, 239510, 160778, 278876, 16436, 134534, 55802, 173900, 125786, 243884, 86420, 204518, 20810, 138908, 99542, 335738, 15464, 133562, 54830, 172928, 28586, 264782, 67952, 304148, 50456, 168554, 89822, 207920, 63578, 299774, 102944, 339140, 121898, 239996, 161264, 279362, 16922, 135020, 56288, 174386, 51914, 170012, 91280, 209378, 156890, 274988, 196256, 314354]
private theorem lift_398 : treeOk (fun r _ => decide (r ∈ R_398)) 6 729 486 s6 398 (powTwoMod M 9 398) = true := by unfold R_398; decide +kernel
private theorem all_398 : ∀ r ∈ R_398, sub12 r := (mem_cons_ok t_14978 (mem_cons_ok t_133076 (mem_cons_ok t_54344 (mem_cons_ok t_172442 (mem_cons_ok t_28100 (mem_cons_ok t_264296 (mem_cons_ok t_67466 (mem_cons_ok t_303662 (mem_cons_ok t_19352 (mem_cons_ok t_137450 (mem_cons_ok t_98084 (mem_cons_ok t_334280 (mem_cons_ok t_32474 (mem_cons_ok t_268670 (mem_cons_ok t_229304 (mem_cons_ok t_347402 (mem_cons_ok t_121412 (mem_cons_ok t_239510 (mem_cons_ok t_160778 (mem_cons_ok t_278876 (mem_cons_ok t_16436 (mem_cons_ok t_134534 (mem_cons_ok t_55802 (mem_cons_ok t_173900 (mem_cons_ok t_125786 (mem_cons_ok t_243884 (mem_cons_ok t_86420 (mem_cons_ok t_204518 (mem_cons_ok t_20810 (mem_cons_ok t_138908 (mem_cons_ok t_99542 (mem_cons_ok t_335738 (mem_cons_ok t_15464 (mem_cons_ok t_133562 (mem_cons_ok t_54830 (mem_cons_ok t_172928 (mem_cons_ok t_28586 (mem_cons_ok t_264782 (mem_cons_ok t_67952 (mem_cons_ok t_304148 (mem_cons_ok t_50456 (mem_cons_ok t_168554 (mem_cons_ok t_89822 (mem_cons_ok t_207920 (mem_cons_ok t_63578 (mem_cons_ok t_299774 (mem_cons_ok t_102944 (mem_cons_ok t_339140 (mem_cons_ok t_121898 (mem_cons_ok t_239996 (mem_cons_ok t_161264 (mem_cons_ok t_279362 (mem_cons_ok t_16922 (mem_cons_ok t_135020 (mem_cons_ok t_56288 (mem_cons_ok t_174386 (mem_cons_ok t_51914 (mem_cons_ok t_170012 (mem_cons_ok t_91280 (mem_cons_ok t_209378 (mem_cons_ok t_156890 (mem_cons_ok t_274988 (mem_cons_ok t_196256 (mem_cons_ok t_314354 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39606 : sub12 39606 := by unfold sub12; decide +kernel
private theorem t_275802 : sub12 275802 := by unfold sub12; decide +kernel
private theorem t_78972 : sub12 78972 := by unfold sub12; decide +kernel
private theorem t_197070 : sub12 197070 := by unfold sub12; decide +kernel
private theorem t_13362 : sub12 13362 := by unfold sub12; decide +kernel
private theorem t_249558 : sub12 249558 := by unfold sub12; decide +kernel
private theorem t_92094 : sub12 92094 := by unfold sub12; decide +kernel
private theorem t_210192 : sub12 210192 := by unfold sub12; decide +kernel
private theorem t_22110 : sub12 22110 := by unfold sub12; decide +kernel
private theorem t_258306 : sub12 258306 := by unfold sub12; decide +kernel
private theorem t_100842 : sub12 100842 := by unfold sub12; decide +kernel
private theorem t_218940 : sub12 218940 := by unfold sub12; decide +kernel
private theorem t_35232 : sub12 35232 := by unfold sub12; decide +kernel
private theorem t_271428 : sub12 271428 := by unfold sub12; decide +kernel
private theorem t_74598 : sub12 74598 := by unfold sub12; decide +kernel
private theorem t_192696 : sub12 192696 := by unfold sub12; decide +kernel
private theorem t_41064 : sub12 41064 := by unfold sub12; decide +kernel
private theorem t_159162 : sub12 159162 := by unfold sub12; decide +kernel
private theorem t_198528 : sub12 198528 := by unfold sub12; decide +kernel
private theorem t_316626 : sub12 316626 := by unfold sub12; decide +kernel
private theorem t_14820 : sub12 14820 := by unfold sub12; decide +kernel
private theorem t_132918 : sub12 132918 := by unfold sub12; decide +kernel
private theorem t_211650 : sub12 211650 := by unfold sub12; decide +kernel
private theorem t_329748 : sub12 329748 := by unfold sub12; decide +kernel
private theorem t_19194 : sub12 19194 := by unfold sub12; decide +kernel
private theorem t_137292 : sub12 137292 := by unfold sub12; decide +kernel
private theorem t_216024 : sub12 216024 := by unfold sub12; decide +kernel
private theorem t_334122 : sub12 334122 := by unfold sub12; decide +kernel
private theorem t_32316 : sub12 32316 := by unfold sub12; decide +kernel
private theorem t_150414 : sub12 150414 := by unfold sub12; decide +kernel
private theorem t_189780 : sub12 189780 := by unfold sub12; decide +kernel
private theorem t_307878 : sub12 307878 := by unfold sub12; decide +kernel
private theorem t_2184 : sub12 2184 := by unfold sub12; decide +kernel
private theorem t_120282 : sub12 120282 := by unfold sub12; decide +kernel
private theorem t_199014 : sub12 199014 := by unfold sub12; decide +kernel
private theorem t_317112 : sub12 317112 := by unfold sub12; decide +kernel
private theorem t_15306 : sub12 15306 := by unfold sub12; decide +kernel
private theorem t_133404 : sub12 133404 := by unfold sub12; decide +kernel
private theorem t_172770 : sub12 172770 := by unfold sub12; decide +kernel
private theorem t_290868 : sub12 290868 := by unfold sub12; decide +kernel
private theorem t_19680 : sub12 19680 := by unfold sub12; decide +kernel
private theorem t_137778 : sub12 137778 := by unfold sub12; decide +kernel
private theorem t_177144 : sub12 177144 := by unfold sub12; decide +kernel
private theorem t_295242 : sub12 295242 := by unfold sub12; decide +kernel
private theorem t_190266 : sub12 190266 := by unfold sub12; decide +kernel
private theorem t_308364 : sub12 308364 := by unfold sub12; decide +kernel
private theorem t_111534 : sub12 111534 := by unfold sub12; decide +kernel
private theorem t_347730 : sub12 347730 := by unfold sub12; decide +kernel
private theorem t_139236 : sub12 139236 := by unfold sub12; decide +kernel
private theorem t_257334 : sub12 257334 := by unfold sub12; decide +kernel
private theorem t_60504 : sub12 60504 := by unfold sub12; decide +kernel
private theorem t_296700 : sub12 296700 := by unfold sub12; decide +kernel
private theorem t_73626 : sub12 73626 := by unfold sub12; decide +kernel
private theorem t_309822 : sub12 309822 := by unfold sub12; decide +kernel
private theorem t_112992 : sub12 112992 := by unfold sub12; decide +kernel
private theorem t_231090 : sub12 231090 := by unfold sub12; decide +kernel
private theorem t_130488 : sub12 130488 := by unfold sub12; decide +kernel
private theorem t_248586 : sub12 248586 := by unfold sub12; decide +kernel
private theorem t_51756 : sub12 51756 := by unfold sub12; decide +kernel
private theorem t_287952 : sub12 287952 := by unfold sub12; decide +kernel
private theorem t_78000 : sub12 78000 := by unfold sub12; decide +kernel
private theorem t_314196 : sub12 314196 := by unfold sub12; decide +kernel
private theorem t_117366 : sub12 117366 := by unfold sub12; decide +kernel
private theorem t_235464 : sub12 235464 := by unfold sub12; decide +kernel
private def R_240 : List ℕ := [39606, 275802, 78972, 197070, 13362, 249558, 92094, 210192, 22110, 258306, 100842, 218940, 35232, 271428, 74598, 192696, 41064, 159162, 198528, 316626, 14820, 132918, 211650, 329748, 19194, 137292, 216024, 334122, 32316, 150414, 189780, 307878, 2184, 120282, 199014, 317112, 15306, 133404, 172770, 290868, 19680, 137778, 177144, 295242, 190266, 308364, 111534, 347730, 139236, 257334, 60504, 296700, 73626, 309822, 112992, 231090, 130488, 248586, 51756, 287952, 78000, 314196, 117366, 235464]
private theorem lift_240 : treeOk (fun r _ => decide (r ∈ R_240)) 6 729 486 s6 240 (powTwoMod M 9 240) = true := by unfold R_240; decide +kernel
private theorem all_240 : ∀ r ∈ R_240, sub12 r := (mem_cons_ok t_39606 (mem_cons_ok t_275802 (mem_cons_ok t_78972 (mem_cons_ok t_197070 (mem_cons_ok t_13362 (mem_cons_ok t_249558 (mem_cons_ok t_92094 (mem_cons_ok t_210192 (mem_cons_ok t_22110 (mem_cons_ok t_258306 (mem_cons_ok t_100842 (mem_cons_ok t_218940 (mem_cons_ok t_35232 (mem_cons_ok t_271428 (mem_cons_ok t_74598 (mem_cons_ok t_192696 (mem_cons_ok t_41064 (mem_cons_ok t_159162 (mem_cons_ok t_198528 (mem_cons_ok t_316626 (mem_cons_ok t_14820 (mem_cons_ok t_132918 (mem_cons_ok t_211650 (mem_cons_ok t_329748 (mem_cons_ok t_19194 (mem_cons_ok t_137292 (mem_cons_ok t_216024 (mem_cons_ok t_334122 (mem_cons_ok t_32316 (mem_cons_ok t_150414 (mem_cons_ok t_189780 (mem_cons_ok t_307878 (mem_cons_ok t_2184 (mem_cons_ok t_120282 (mem_cons_ok t_199014 (mem_cons_ok t_317112 (mem_cons_ok t_15306 (mem_cons_ok t_133404 (mem_cons_ok t_172770 (mem_cons_ok t_290868 (mem_cons_ok t_19680 (mem_cons_ok t_137778 (mem_cons_ok t_177144 (mem_cons_ok t_295242 (mem_cons_ok t_190266 (mem_cons_ok t_308364 (mem_cons_ok t_111534 (mem_cons_ok t_347730 (mem_cons_ok t_139236 (mem_cons_ok t_257334 (mem_cons_ok t_60504 (mem_cons_ok t_296700 (mem_cons_ok t_73626 (mem_cons_ok t_309822 (mem_cons_ok t_112992 (mem_cons_ok t_231090 (mem_cons_ok t_130488 (mem_cons_ok t_248586 (mem_cons_ok t_51756 (mem_cons_ok t_287952 (mem_cons_ok t_78000 (mem_cons_ok t_314196 (mem_cons_ok t_117366 (mem_cons_ok t_235464 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_54834 : sub12 54834 := by unfold sub12; decide +kernel
private theorem t_172932 : sub12 172932 := by unfold sub12; decide +kernel
private theorem t_212298 : sub12 212298 := by unfold sub12; decide +kernel
private theorem t_330396 : sub12 330396 := by unfold sub12; decide +kernel
private theorem t_28590 : sub12 28590 := by unfold sub12; decide +kernel
private theorem t_146688 : sub12 146688 := by unfold sub12; decide +kernel
private theorem t_225420 : sub12 225420 := by unfold sub12; decide +kernel
private theorem t_343518 : sub12 343518 := by unfold sub12; decide +kernel
private theorem t_46086 : sub12 46086 := by unfold sub12; decide +kernel
private theorem t_164184 : sub12 164184 := by unfold sub12; decide +kernel
private theorem t_203550 : sub12 203550 := by unfold sub12; decide +kernel
private theorem t_321648 : sub12 321648 := by unfold sub12; decide +kernel
private theorem t_32964 : sub12 32964 := by unfold sub12; decide +kernel
private theorem t_151062 : sub12 151062 := by unfold sub12; decide +kernel
private theorem t_229794 : sub12 229794 := by unfold sub12; decide +kernel
private theorem t_347892 : sub12 347892 := by unfold sub12; decide +kernel
private theorem t_165642 : sub12 165642 := by unfold sub12; decide +kernel
private theorem t_283740 : sub12 283740 := by unfold sub12; decide +kernel
private theorem t_86910 : sub12 86910 := by unfold sub12; decide +kernel
private theorem t_323106 : sub12 323106 := by unfold sub12; decide +kernel
private theorem t_152520 : sub12 152520 := by unfold sub12; decide +kernel
private theorem t_270618 : sub12 270618 := by unfold sub12; decide +kernel
private theorem t_113154 : sub12 113154 := by unfold sub12; decide +kernel
private theorem t_349350 : sub12 349350 := by unfold sub12; decide +kernel
private theorem t_170016 : sub12 170016 := by unfold sub12; decide +kernel
private theorem t_288114 : sub12 288114 := by unfold sub12; decide +kernel
private theorem t_91284 : sub12 91284 := by unfold sub12; decide +kernel
private theorem t_327480 : sub12 327480 := by unfold sub12; decide +kernel
private theorem t_143772 : sub12 143772 := by unfold sub12; decide +kernel
private theorem t_261870 : sub12 261870 := by unfold sub12; decide +kernel
private theorem t_104406 : sub12 104406 := by unfold sub12; decide +kernel
private theorem t_340602 : sub12 340602 := by unfold sub12; decide +kernel
private theorem t_132594 : sub12 132594 := by unfold sub12; decide +kernel
private theorem t_250692 : sub12 250692 := by unfold sub12; decide +kernel
private theorem t_93228 : sub12 93228 := by unfold sub12; decide +kernel
private theorem t_329424 : sub12 329424 := by unfold sub12; decide +kernel
private theorem t_145716 : sub12 145716 := by unfold sub12; decide +kernel
private theorem t_263814 : sub12 263814 := by unfold sub12; decide +kernel
private theorem t_66984 : sub12 66984 := by unfold sub12; decide +kernel
private theorem t_303180 : sub12 303180 := by unfold sub12; decide +kernel
private theorem t_123846 : sub12 123846 := by unfold sub12; decide +kernel
private theorem t_241944 : sub12 241944 := by unfold sub12; decide +kernel
private theorem t_84480 : sub12 84480 := by unfold sub12; decide +kernel
private theorem t_320676 : sub12 320676 := by unfold sub12; decide +kernel
private theorem t_150090 : sub12 150090 := by unfold sub12; decide +kernel
private theorem t_268188 : sub12 268188 := by unfold sub12; decide +kernel
private theorem t_71358 : sub12 71358 := by unfold sub12; decide +kernel
private theorem t_307554 : sub12 307554 := by unfold sub12; decide +kernel
private theorem t_8664 : sub12 8664 := by unfold sub12; decide +kernel
private theorem t_126762 : sub12 126762 := by unfold sub12; decide +kernel
private theorem t_205494 : sub12 205494 := by unfold sub12; decide +kernel
private theorem t_323592 : sub12 323592 := by unfold sub12; decide +kernel
private theorem t_34908 : sub12 34908 := by unfold sub12; decide +kernel
private theorem t_153006 : sub12 153006 := by unfold sub12; decide +kernel
private theorem t_192372 : sub12 192372 := by unfold sub12; decide +kernel
private theorem t_310470 : sub12 310470 := by unfold sub12; decide +kernel
private theorem t_13038 : sub12 13038 := by unfold sub12; decide +kernel
private theorem t_131136 : sub12 131136 := by unfold sub12; decide +kernel
private theorem t_209868 : sub12 209868 := by unfold sub12; decide +kernel
private theorem t_327966 : sub12 327966 := by unfold sub12; decide +kernel
private theorem t_26160 : sub12 26160 := by unfold sub12; decide +kernel
private theorem t_144258 : sub12 144258 := by unfold sub12; decide +kernel
private theorem t_183624 : sub12 183624 := by unfold sub12; decide +kernel
private theorem t_301722 : sub12 301722 := by unfold sub12; decide +kernel
private def R_402 : List ℕ := [54834, 172932, 212298, 330396, 28590, 146688, 225420, 343518, 46086, 164184, 203550, 321648, 32964, 151062, 229794, 347892, 165642, 283740, 86910, 323106, 152520, 270618, 113154, 349350, 170016, 288114, 91284, 327480, 143772, 261870, 104406, 340602, 132594, 250692, 93228, 329424, 145716, 263814, 66984, 303180, 123846, 241944, 84480, 320676, 150090, 268188, 71358, 307554, 8664, 126762, 205494, 323592, 34908, 153006, 192372, 310470, 13038, 131136, 209868, 327966, 26160, 144258, 183624, 301722]
private theorem lift_402 : treeOk (fun r _ => decide (r ∈ R_402)) 6 729 486 s6 402 (powTwoMod M 9 402) = true := by unfold R_402; decide +kernel
private theorem all_402 : ∀ r ∈ R_402, sub12 r := (mem_cons_ok t_54834 (mem_cons_ok t_172932 (mem_cons_ok t_212298 (mem_cons_ok t_330396 (mem_cons_ok t_28590 (mem_cons_ok t_146688 (mem_cons_ok t_225420 (mem_cons_ok t_343518 (mem_cons_ok t_46086 (mem_cons_ok t_164184 (mem_cons_ok t_203550 (mem_cons_ok t_321648 (mem_cons_ok t_32964 (mem_cons_ok t_151062 (mem_cons_ok t_229794 (mem_cons_ok t_347892 (mem_cons_ok t_165642 (mem_cons_ok t_283740 (mem_cons_ok t_86910 (mem_cons_ok t_323106 (mem_cons_ok t_152520 (mem_cons_ok t_270618 (mem_cons_ok t_113154 (mem_cons_ok t_349350 (mem_cons_ok t_170016 (mem_cons_ok t_288114 (mem_cons_ok t_91284 (mem_cons_ok t_327480 (mem_cons_ok t_143772 (mem_cons_ok t_261870 (mem_cons_ok t_104406 (mem_cons_ok t_340602 (mem_cons_ok t_132594 (mem_cons_ok t_250692 (mem_cons_ok t_93228 (mem_cons_ok t_329424 (mem_cons_ok t_145716 (mem_cons_ok t_263814 (mem_cons_ok t_66984 (mem_cons_ok t_303180 (mem_cons_ok t_123846 (mem_cons_ok t_241944 (mem_cons_ok t_84480 (mem_cons_ok t_320676 (mem_cons_ok t_150090 (mem_cons_ok t_268188 (mem_cons_ok t_71358 (mem_cons_ok t_307554 (mem_cons_ok t_8664 (mem_cons_ok t_126762 (mem_cons_ok t_205494 (mem_cons_ok t_323592 (mem_cons_ok t_34908 (mem_cons_ok t_153006 (mem_cons_ok t_192372 (mem_cons_ok t_310470 (mem_cons_ok t_13038 (mem_cons_ok t_131136 (mem_cons_ok t_209868 (mem_cons_ok t_327966 (mem_cons_ok t_26160 (mem_cons_ok t_144258 (mem_cons_ok t_183624 (mem_cons_ok t_301722 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13202 : sub12 13202 := by unfold sub12; decide +kernel
private theorem t_249398 : sub12 249398 := by unfold sub12; decide +kernel
private theorem t_52568 : sub12 52568 := by unfold sub12; decide +kernel
private theorem t_288764 : sub12 288764 := by unfold sub12; decide +kernel
private theorem t_26324 : sub12 26324 := by unfold sub12; decide +kernel
private theorem t_144422 : sub12 144422 := by unfold sub12; decide +kernel
private theorem t_65690 : sub12 65690 := by unfold sub12; decide +kernel
private theorem t_183788 : sub12 183788 := by unfold sub12; decide +kernel
private theorem t_8828 : sub12 8828 := by unfold sub12; decide +kernel
private theorem t_245024 : sub12 245024 := by unfold sub12; decide +kernel
private theorem t_205658 : sub12 205658 := by unfold sub12; decide +kernel
private theorem t_323756 : sub12 323756 := by unfold sub12; decide +kernel
private theorem t_21950 : sub12 21950 := by unfold sub12; decide +kernel
private theorem t_140048 : sub12 140048 := by unfold sub12; decide +kernel
private theorem t_100682 : sub12 100682 := by unfold sub12; decide +kernel
private theorem t_336878 : sub12 336878 := by unfold sub12; decide +kernel
private theorem t_125468 : sub12 125468 := by unfold sub12; decide +kernel
private theorem t_243566 : sub12 243566 := by unfold sub12; decide +kernel
private theorem t_86102 : sub12 86102 := by unfold sub12; decide +kernel
private theorem t_204200 : sub12 204200 := by unfold sub12; decide +kernel
private theorem t_72980 : sub12 72980 := by unfold sub12; decide +kernel
private theorem t_309176 : sub12 309176 := by unfold sub12; decide +kernel
private theorem t_112346 : sub12 112346 := by unfold sub12; decide +kernel
private theorem t_348542 : sub12 348542 := by unfold sub12; decide +kernel
private theorem t_129842 : sub12 129842 := by unfold sub12; decide +kernel
private theorem t_247940 : sub12 247940 := by unfold sub12; decide +kernel
private theorem t_169208 : sub12 169208 := by unfold sub12; decide +kernel
private theorem t_287306 : sub12 287306 := by unfold sub12; decide +kernel
private theorem t_37988 : sub12 37988 := by unfold sub12; decide +kernel
private theorem t_156086 : sub12 156086 := by unfold sub12; decide +kernel
private theorem t_116720 : sub12 116720 := by unfold sub12; decide +kernel
private theorem t_352916 : sub12 352916 := by unfold sub12; decide +kernel
private theorem t_171152 : sub12 171152 := by unfold sub12; decide +kernel
private theorem t_289250 : sub12 289250 := by unfold sub12; decide +kernel
private theorem t_210518 : sub12 210518 := by unfold sub12; decide +kernel
private theorem t_328616 : sub12 328616 := by unfold sub12; decide +kernel
private theorem t_66176 : sub12 66176 := by unfold sub12; decide +kernel
private theorem t_302372 : sub12 302372 := by unfold sub12; decide +kernel
private theorem t_105542 : sub12 105542 := by unfold sub12; decide +kernel
private theorem t_341738 : sub12 341738 := by unfold sub12; decide +kernel
private theorem t_18062 : sub12 18062 := by unfold sub12; decide +kernel
private theorem t_254258 : sub12 254258 := by unfold sub12; decide +kernel
private theorem t_214892 : sub12 214892 := by unfold sub12; decide +kernel
private theorem t_332990 : sub12 332990 := by unfold sub12; decide +kernel
private theorem t_31184 : sub12 31184 := by unfold sub12; decide +kernel
private theorem t_149282 : sub12 149282 := by unfold sub12; decide +kernel
private theorem t_109916 : sub12 109916 := by unfold sub12; decide +kernel
private theorem t_346112 : sub12 346112 := by unfold sub12; decide +kernel
private theorem t_3482 : sub12 3482 := by unfold sub12; decide +kernel
private theorem t_121580 : sub12 121580 := by unfold sub12; decide +kernel
private theorem t_82214 : sub12 82214 := by unfold sub12; decide +kernel
private theorem t_318410 : sub12 318410 := by unfold sub12; decide +kernel
private theorem t_134702 : sub12 134702 := by unfold sub12; decide +kernel
private theorem t_252800 : sub12 252800 := by unfold sub12; decide +kernel
private theorem t_95336 : sub12 95336 := by unfold sub12; decide +kernel
private theorem t_213434 : sub12 213434 := by unfold sub12; decide +kernel
private theorem t_51596 : sub12 51596 := by unfold sub12; decide +kernel
private theorem t_169694 : sub12 169694 := by unfold sub12; decide +kernel
private theorem t_90962 : sub12 90962 := by unfold sub12; decide +kernel
private theorem t_209060 : sub12 209060 := by unfold sub12; decide +kernel
private theorem t_38474 : sub12 38474 := by unfold sub12; decide +kernel
private theorem t_274670 : sub12 274670 := by unfold sub12; decide +kernel
private theorem t_77840 : sub12 77840 := by unfold sub12; decide +kernel
private theorem t_314036 : sub12 314036 := by unfold sub12; decide +kernel
private def R_80 : List ℕ := [13202, 249398, 52568, 288764, 26324, 144422, 65690, 183788, 8828, 245024, 205658, 323756, 21950, 140048, 100682, 336878, 125468, 243566, 86102, 204200, 72980, 309176, 112346, 348542, 129842, 247940, 169208, 287306, 37988, 156086, 116720, 352916, 171152, 289250, 210518, 328616, 66176, 302372, 105542, 341738, 18062, 254258, 214892, 332990, 31184, 149282, 109916, 346112, 3482, 121580, 82214, 318410, 134702, 252800, 95336, 213434, 51596, 169694, 90962, 209060, 38474, 274670, 77840, 314036]
private theorem lift_80 : treeOk (fun r _ => decide (r ∈ R_80)) 6 729 486 s6 80 (powTwoMod M 9 80) = true := by unfold R_80; decide +kernel
private theorem all_80 : ∀ r ∈ R_80, sub12 r := (mem_cons_ok t_13202 (mem_cons_ok t_249398 (mem_cons_ok t_52568 (mem_cons_ok t_288764 (mem_cons_ok t_26324 (mem_cons_ok t_144422 (mem_cons_ok t_65690 (mem_cons_ok t_183788 (mem_cons_ok t_8828 (mem_cons_ok t_245024 (mem_cons_ok t_205658 (mem_cons_ok t_323756 (mem_cons_ok t_21950 (mem_cons_ok t_140048 (mem_cons_ok t_100682 (mem_cons_ok t_336878 (mem_cons_ok t_125468 (mem_cons_ok t_243566 (mem_cons_ok t_86102 (mem_cons_ok t_204200 (mem_cons_ok t_72980 (mem_cons_ok t_309176 (mem_cons_ok t_112346 (mem_cons_ok t_348542 (mem_cons_ok t_129842 (mem_cons_ok t_247940 (mem_cons_ok t_169208 (mem_cons_ok t_287306 (mem_cons_ok t_37988 (mem_cons_ok t_156086 (mem_cons_ok t_116720 (mem_cons_ok t_352916 (mem_cons_ok t_171152 (mem_cons_ok t_289250 (mem_cons_ok t_210518 (mem_cons_ok t_328616 (mem_cons_ok t_66176 (mem_cons_ok t_302372 (mem_cons_ok t_105542 (mem_cons_ok t_341738 (mem_cons_ok t_18062 (mem_cons_ok t_254258 (mem_cons_ok t_214892 (mem_cons_ok t_332990 (mem_cons_ok t_31184 (mem_cons_ok t_149282 (mem_cons_ok t_109916 (mem_cons_ok t_346112 (mem_cons_ok t_3482 (mem_cons_ok t_121580 (mem_cons_ok t_82214 (mem_cons_ok t_318410 (mem_cons_ok t_134702 (mem_cons_ok t_252800 (mem_cons_ok t_95336 (mem_cons_ok t_213434 (mem_cons_ok t_51596 (mem_cons_ok t_169694 (mem_cons_ok t_90962 (mem_cons_ok t_209060 (mem_cons_ok t_38474 (mem_cons_ok t_274670 (mem_cons_ok t_77840 (mem_cons_ok t_314036 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39608 : sub12 39608 := by unfold sub12; decide +kernel
private theorem t_275804 : sub12 275804 := by unfold sub12; decide +kernel
private theorem t_78974 : sub12 78974 := by unfold sub12; decide +kernel
private theorem t_315170 : sub12 315170 := by unfold sub12; decide +kernel
private theorem t_144584 : sub12 144584 := by unfold sub12; decide +kernel
private theorem t_262682 : sub12 262682 := by unfold sub12; decide +kernel
private theorem t_183950 : sub12 183950 := by unfold sub12; decide +kernel
private theorem t_302048 : sub12 302048 := by unfold sub12; decide +kernel
private theorem t_140210 : sub12 140210 := by unfold sub12; decide +kernel
private theorem t_258308 : sub12 258308 := by unfold sub12; decide +kernel
private theorem t_100844 : sub12 100844 := by unfold sub12; decide +kernel
private theorem t_218942 : sub12 218942 := by unfold sub12; decide +kernel
private theorem t_35234 : sub12 35234 := by unfold sub12; decide +kernel
private theorem t_271430 : sub12 271430 := by unfold sub12; decide +kernel
private theorem t_232064 : sub12 232064 := by unfold sub12; decide +kernel
private theorem t_350162 : sub12 350162 := by unfold sub12; decide +kernel
private theorem t_41066 : sub12 41066 := by unfold sub12; decide +kernel
private theorem t_159164 : sub12 159164 := by unfold sub12; decide +kernel
private theorem t_80432 : sub12 80432 := by unfold sub12; decide +kernel
private theorem t_198530 : sub12 198530 := by unfold sub12; decide +kernel
private theorem t_172286 : sub12 172286 := by unfold sub12; decide +kernel
private theorem t_290384 : sub12 290384 := by unfold sub12; decide +kernel
private theorem t_211652 : sub12 211652 := by unfold sub12; decide +kernel
private theorem t_329750 : sub12 329750 := by unfold sub12; decide +kernel
private theorem t_128546 : sub12 128546 := by unfold sub12; decide +kernel
private theorem t_246644 : sub12 246644 := by unfold sub12; decide +kernel
private theorem t_167912 : sub12 167912 := by unfold sub12; decide +kernel
private theorem t_286010 : sub12 286010 := by unfold sub12; decide +kernel
private theorem t_36692 : sub12 36692 := by unfold sub12; decide +kernel
private theorem t_154790 : sub12 154790 := by unfold sub12; decide +kernel
private theorem t_115424 : sub12 115424 := by unfold sub12; decide +kernel
private theorem t_351620 : sub12 351620 := by unfold sub12; decide +kernel
private theorem t_118826 : sub12 118826 := by unfold sub12; decide +kernel
private theorem t_236924 : sub12 236924 := by unfold sub12; decide +kernel
private theorem t_79460 : sub12 79460 := by unfold sub12; decide +kernel
private theorem t_197558 : sub12 197558 := by unfold sub12; decide +kernel
private theorem t_66338 : sub12 66338 := by unfold sub12; decide +kernel
private theorem t_302534 : sub12 302534 := by unfold sub12; decide +kernel
private theorem t_105704 : sub12 105704 := by unfold sub12; decide +kernel
private theorem t_341900 : sub12 341900 := by unfold sub12; decide +kernel
private theorem t_123200 : sub12 123200 := by unfold sub12; decide +kernel
private theorem t_241298 : sub12 241298 := by unfold sub12; decide +kernel
private theorem t_162566 : sub12 162566 := by unfold sub12; decide +kernel
private theorem t_280664 : sub12 280664 := by unfold sub12; decide +kernel
private theorem t_31346 : sub12 31346 := by unfold sub12; decide +kernel
private theorem t_149444 : sub12 149444 := by unfold sub12; decide +kernel
private theorem t_110078 : sub12 110078 := by unfold sub12; decide +kernel
private theorem t_346274 : sub12 346274 := by unfold sub12; decide +kernel
private theorem t_2186 : sub12 2186 := by unfold sub12; decide +kernel
private theorem t_238382 : sub12 238382 := by unfold sub12; decide +kernel
private theorem t_199016 : sub12 199016 := by unfold sub12; decide +kernel
private theorem t_317114 : sub12 317114 := by unfold sub12; decide +kernel
private theorem t_15308 : sub12 15308 := by unfold sub12; decide +kernel
private theorem t_133406 : sub12 133406 := by unfold sub12; decide +kernel
private theorem t_94040 : sub12 94040 := by unfold sub12; decide +kernel
private theorem t_330236 : sub12 330236 := by unfold sub12; decide +kernel
private theorem t_6560 : sub12 6560 := by unfold sub12; decide +kernel
private theorem t_242756 : sub12 242756 := by unfold sub12; decide +kernel
private theorem t_45926 : sub12 45926 := by unfold sub12; decide +kernel
private theorem t_282122 : sub12 282122 := by unfold sub12; decide +kernel
private theorem t_19682 : sub12 19682 := by unfold sub12; decide +kernel
private theorem t_137780 : sub12 137780 := by unfold sub12; decide +kernel
private theorem t_59048 : sub12 59048 := by unfold sub12; decide +kernel
private theorem t_177146 : sub12 177146 := by unfold sub12; decide +kernel
private def R_242 : List ℕ := [39608, 275804, 78974, 315170, 144584, 262682, 183950, 302048, 140210, 258308, 100844, 218942, 35234, 271430, 232064, 350162, 41066, 159164, 80432, 198530, 172286, 290384, 211652, 329750, 128546, 246644, 167912, 286010, 36692, 154790, 115424, 351620, 118826, 236924, 79460, 197558, 66338, 302534, 105704, 341900, 123200, 241298, 162566, 280664, 31346, 149444, 110078, 346274, 2186, 238382, 199016, 317114, 15308, 133406, 94040, 330236, 6560, 242756, 45926, 282122, 19682, 137780, 59048, 177146]
private theorem lift_242 : treeOk (fun r _ => decide (r ∈ R_242)) 6 729 486 s6 242 (powTwoMod M 9 242) = true := by unfold R_242; decide +kernel
private theorem all_242 : ∀ r ∈ R_242, sub12 r := (mem_cons_ok t_39608 (mem_cons_ok t_275804 (mem_cons_ok t_78974 (mem_cons_ok t_315170 (mem_cons_ok t_144584 (mem_cons_ok t_262682 (mem_cons_ok t_183950 (mem_cons_ok t_302048 (mem_cons_ok t_140210 (mem_cons_ok t_258308 (mem_cons_ok t_100844 (mem_cons_ok t_218942 (mem_cons_ok t_35234 (mem_cons_ok t_271430 (mem_cons_ok t_232064 (mem_cons_ok t_350162 (mem_cons_ok t_41066 (mem_cons_ok t_159164 (mem_cons_ok t_80432 (mem_cons_ok t_198530 (mem_cons_ok t_172286 (mem_cons_ok t_290384 (mem_cons_ok t_211652 (mem_cons_ok t_329750 (mem_cons_ok t_128546 (mem_cons_ok t_246644 (mem_cons_ok t_167912 (mem_cons_ok t_286010 (mem_cons_ok t_36692 (mem_cons_ok t_154790 (mem_cons_ok t_115424 (mem_cons_ok t_351620 (mem_cons_ok t_118826 (mem_cons_ok t_236924 (mem_cons_ok t_79460 (mem_cons_ok t_197558 (mem_cons_ok t_66338 (mem_cons_ok t_302534 (mem_cons_ok t_105704 (mem_cons_ok t_341900 (mem_cons_ok t_123200 (mem_cons_ok t_241298 (mem_cons_ok t_162566 (mem_cons_ok t_280664 (mem_cons_ok t_31346 (mem_cons_ok t_149444 (mem_cons_ok t_110078 (mem_cons_ok t_346274 (mem_cons_ok t_2186 (mem_cons_ok t_238382 (mem_cons_ok t_199016 (mem_cons_ok t_317114 (mem_cons_ok t_15308 (mem_cons_ok t_133406 (mem_cons_ok t_94040 (mem_cons_ok t_330236 (mem_cons_ok t_6560 (mem_cons_ok t_242756 (mem_cons_ok t_45926 (mem_cons_ok t_282122 (mem_cons_ok t_19682 (mem_cons_ok t_137780 (mem_cons_ok t_59048 (mem_cons_ok t_177146 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_41568 : sub12 41568 := by unfold sub12; decide +kernel
private theorem t_277764 : sub12 277764 := by unfold sub12; decide +kernel
private theorem t_80934 : sub12 80934 := by unfold sub12; decide +kernel
private theorem t_199032 : sub12 199032 := by unfold sub12; decide +kernel
private theorem t_28446 : sub12 28446 := by unfold sub12; decide +kernel
private theorem t_264642 : sub12 264642 := by unfold sub12; decide +kernel
private theorem t_107178 : sub12 107178 := by unfold sub12; decide +kernel
private theorem t_225276 : sub12 225276 := by unfold sub12; decide +kernel
private theorem t_164040 : sub12 164040 := by unfold sub12; decide +kernel
private theorem t_282138 : sub12 282138 := by unfold sub12; decide +kernel
private theorem t_85308 : sub12 85308 := by unfold sub12; decide +kernel
private theorem t_321504 : sub12 321504 := by unfold sub12; decide +kernel
private theorem t_137796 : sub12 137796 := by unfold sub12; decide +kernel
private theorem t_255894 : sub12 255894 := by unfold sub12; decide +kernel
private theorem t_98430 : sub12 98430 := by unfold sub12; decide +kernel
private theorem t_334626 : sub12 334626 := by unfold sub12; decide +kernel
private theorem t_8034 : sub12 8034 := by unfold sub12; decide +kernel
private theorem t_126132 : sub12 126132 := by unfold sub12; decide +kernel
private theorem t_165498 : sub12 165498 := by unfold sub12; decide +kernel
private theorem t_283596 : sub12 283596 := by unfold sub12; decide +kernel
private theorem t_178620 : sub12 178620 := by unfold sub12; decide +kernel
private theorem t_296718 : sub12 296718 := by unfold sub12; decide +kernel
private theorem t_99888 : sub12 99888 := by unfold sub12; decide +kernel
private theorem t_336084 : sub12 336084 := by unfold sub12; decide +kernel
private theorem t_64896 : sub12 64896 := by unfold sub12; decide +kernel
private theorem t_182994 : sub12 182994 := by unfold sub12; decide +kernel
private theorem t_222360 : sub12 222360 := by unfold sub12; decide +kernel
private theorem t_340458 : sub12 340458 := by unfold sub12; decide +kernel
private theorem t_38652 : sub12 38652 := by unfold sub12; decide +kernel
private theorem t_156750 : sub12 156750 := by unfold sub12; decide +kernel
private theorem t_235482 : sub12 235482 := by unfold sub12; decide +kernel
private theorem t_353580 : sub12 353580 := by unfold sub12; decide +kernel
private theorem t_14352 : sub12 14352 := by unfold sub12; decide +kernel
private theorem t_132450 : sub12 132450 := by unfold sub12; decide +kernel
private theorem t_211182 : sub12 211182 := by unfold sub12; decide +kernel
private theorem t_329280 : sub12 329280 := by unfold sub12; decide +kernel
private theorem t_27474 : sub12 27474 := by unfold sub12; decide +kernel
private theorem t_145572 : sub12 145572 := by unfold sub12; decide +kernel
private theorem t_184938 : sub12 184938 := by unfold sub12; decide +kernel
private theorem t_303036 : sub12 303036 := by unfold sub12; decide +kernel
private theorem t_5604 : sub12 5604 := by unfold sub12; decide +kernel
private theorem t_241800 : sub12 241800 := by unfold sub12; decide +kernel
private theorem t_84336 : sub12 84336 := by unfold sub12; decide +kernel
private theorem t_202434 : sub12 202434 := by unfold sub12; decide +kernel
private theorem t_31848 : sub12 31848 := by unfold sub12; decide +kernel
private theorem t_268044 : sub12 268044 := by unfold sub12; decide +kernel
private theorem t_71214 : sub12 71214 := by unfold sub12; decide +kernel
private theorem t_189312 : sub12 189312 := by unfold sub12; decide +kernel
private theorem t_126618 : sub12 126618 := by unfold sub12; decide +kernel
private theorem t_244716 : sub12 244716 := by unfold sub12; decide +kernel
private theorem t_47886 : sub12 47886 := by unfold sub12; decide +kernel
private theorem t_284082 : sub12 284082 := by unfold sub12; decide +kernel
private theorem t_74130 : sub12 74130 := by unfold sub12; decide +kernel
private theorem t_310326 : sub12 310326 := by unfold sub12; decide +kernel
private theorem t_113496 : sub12 113496 := by unfold sub12; decide +kernel
private theorem t_231594 : sub12 231594 := by unfold sub12; decide +kernel
private theorem t_12894 : sub12 12894 := by unfold sub12; decide +kernel
private theorem t_130992 : sub12 130992 := by unfold sub12; decide +kernel
private theorem t_170358 : sub12 170358 := by unfold sub12; decide +kernel
private theorem t_288456 : sub12 288456 := by unfold sub12; decide +kernel
private theorem t_183480 : sub12 183480 := by unfold sub12; decide +kernel
private theorem t_301578 : sub12 301578 := by unfold sub12; decide +kernel
private theorem t_104748 : sub12 104748 := by unfold sub12; decide +kernel
private theorem t_340944 : sub12 340944 := by unfold sub12; decide +kernel
private def R_258 : List ℕ := [41568, 277764, 80934, 199032, 28446, 264642, 107178, 225276, 164040, 282138, 85308, 321504, 137796, 255894, 98430, 334626, 8034, 126132, 165498, 283596, 178620, 296718, 99888, 336084, 64896, 182994, 222360, 340458, 38652, 156750, 235482, 353580, 14352, 132450, 211182, 329280, 27474, 145572, 184938, 303036, 5604, 241800, 84336, 202434, 31848, 268044, 71214, 189312, 126618, 244716, 47886, 284082, 74130, 310326, 113496, 231594, 12894, 130992, 170358, 288456, 183480, 301578, 104748, 340944]
private theorem lift_258 : treeOk (fun r _ => decide (r ∈ R_258)) 6 729 486 s6 258 (powTwoMod M 9 258) = true := by unfold R_258; decide +kernel
private theorem all_258 : ∀ r ∈ R_258, sub12 r := (mem_cons_ok t_41568 (mem_cons_ok t_277764 (mem_cons_ok t_80934 (mem_cons_ok t_199032 (mem_cons_ok t_28446 (mem_cons_ok t_264642 (mem_cons_ok t_107178 (mem_cons_ok t_225276 (mem_cons_ok t_164040 (mem_cons_ok t_282138 (mem_cons_ok t_85308 (mem_cons_ok t_321504 (mem_cons_ok t_137796 (mem_cons_ok t_255894 (mem_cons_ok t_98430 (mem_cons_ok t_334626 (mem_cons_ok t_8034 (mem_cons_ok t_126132 (mem_cons_ok t_165498 (mem_cons_ok t_283596 (mem_cons_ok t_178620 (mem_cons_ok t_296718 (mem_cons_ok t_99888 (mem_cons_ok t_336084 (mem_cons_ok t_64896 (mem_cons_ok t_182994 (mem_cons_ok t_222360 (mem_cons_ok t_340458 (mem_cons_ok t_38652 (mem_cons_ok t_156750 (mem_cons_ok t_235482 (mem_cons_ok t_353580 (mem_cons_ok t_14352 (mem_cons_ok t_132450 (mem_cons_ok t_211182 (mem_cons_ok t_329280 (mem_cons_ok t_27474 (mem_cons_ok t_145572 (mem_cons_ok t_184938 (mem_cons_ok t_303036 (mem_cons_ok t_5604 (mem_cons_ok t_241800 (mem_cons_ok t_84336 (mem_cons_ok t_202434 (mem_cons_ok t_31848 (mem_cons_ok t_268044 (mem_cons_ok t_71214 (mem_cons_ok t_189312 (mem_cons_ok t_126618 (mem_cons_ok t_244716 (mem_cons_ok t_47886 (mem_cons_ok t_284082 (mem_cons_ok t_74130 (mem_cons_ok t_310326 (mem_cons_ok t_113496 (mem_cons_ok t_231594 (mem_cons_ok t_12894 (mem_cons_ok t_130992 (mem_cons_ok t_170358 (mem_cons_ok t_288456 (mem_cons_ok t_183480 (mem_cons_ok t_301578 (mem_cons_ok t_104748 (mem_cons_ok t_340944 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_1878 : sub12 1878 := by unfold sub12; decide +kernel
private theorem t_119976 : sub12 119976 := by unfold sub12; decide +kernel
private theorem t_159342 : sub12 159342 := by unfold sub12; decide +kernel
private theorem t_277440 : sub12 277440 := by unfold sub12; decide +kernel
private theorem t_172464 : sub12 172464 := by unfold sub12; decide +kernel
private theorem t_290562 : sub12 290562 := by unfold sub12; decide +kernel
private theorem t_93732 : sub12 93732 := by unfold sub12; decide +kernel
private theorem t_329928 : sub12 329928 := by unfold sub12; decide +kernel
private theorem t_63114 : sub12 63114 := by unfold sub12; decide +kernel
private theorem t_299310 : sub12 299310 := by unfold sub12; decide +kernel
private theorem t_102480 : sub12 102480 := by unfold sub12; decide +kernel
private theorem t_220578 : sub12 220578 := by unfold sub12; decide +kernel
private theorem t_36870 : sub12 36870 := by unfold sub12; decide +kernel
private theorem t_273066 : sub12 273066 := by unfold sub12; decide +kernel
private theorem t_115602 : sub12 115602 := by unfold sub12; decide +kernel
private theorem t_233700 : sub12 233700 := by unfold sub12; decide +kernel
private theorem t_3336 : sub12 3336 := by unfold sub12; decide +kernel
private theorem t_121434 : sub12 121434 := by unfold sub12; decide +kernel
private theorem t_200166 : sub12 200166 := by unfold sub12; decide +kernel
private theorem t_318264 : sub12 318264 := by unfold sub12; decide +kernel
private theorem t_16458 : sub12 16458 := by unfold sub12; decide +kernel
private theorem t_134556 : sub12 134556 := by unfold sub12; decide +kernel
private theorem t_173922 : sub12 173922 := by unfold sub12; decide +kernel
private theorem t_292020 : sub12 292020 := by unfold sub12; decide +kernel
private theorem t_20832 : sub12 20832 := by unfold sub12; decide +kernel
private theorem t_257028 : sub12 257028 := by unfold sub12; decide +kernel
private theorem t_60198 : sub12 60198 := by unfold sub12; decide +kernel
private theorem t_178296 : sub12 178296 := by unfold sub12; decide +kernel
private theorem t_73320 : sub12 73320 := by unfold sub12; decide +kernel
private theorem t_191418 : sub12 191418 := by unfold sub12; decide +kernel
private theorem t_230784 : sub12 230784 := by unfold sub12; decide +kernel
private theorem t_348882 : sub12 348882 := by unfold sub12; decide +kernel
private theorem t_171978 : sub12 171978 := by unfold sub12; decide +kernel
private theorem t_290076 : sub12 290076 := by unfold sub12; decide +kernel
private theorem t_93246 : sub12 93246 := by unfold sub12; decide +kernel
private theorem t_329442 : sub12 329442 := by unfold sub12; decide +kernel
private theorem t_145734 : sub12 145734 := by unfold sub12; decide +kernel
private theorem t_263832 : sub12 263832 := by unfold sub12; decide +kernel
private theorem t_106368 : sub12 106368 := by unfold sub12; decide +kernel
private theorem t_342564 : sub12 342564 := by unfold sub12; decide +kernel
private theorem t_49506 : sub12 49506 := by unfold sub12; decide +kernel
private theorem t_285702 : sub12 285702 := by unfold sub12; decide +kernel
private theorem t_88872 : sub12 88872 := by unfold sub12; decide +kernel
private theorem t_206970 : sub12 206970 := by unfold sub12; decide +kernel
private theorem t_36384 : sub12 36384 := by unfold sub12; decide +kernel
private theorem t_272580 : sub12 272580 := by unfold sub12; decide +kernel
private theorem t_115116 : sub12 115116 := by unfold sub12; decide +kernel
private theorem t_233214 : sub12 233214 := by unfold sub12; decide +kernel
private theorem t_17430 : sub12 17430 := by unfold sub12; decide +kernel
private theorem t_135528 : sub12 135528 := by unfold sub12; decide +kernel
private theorem t_214260 : sub12 214260 := by unfold sub12; decide +kernel
private theorem t_332358 : sub12 332358 := by unfold sub12; decide +kernel
private theorem t_30552 : sub12 30552 := by unfold sub12; decide +kernel
private theorem t_148650 : sub12 148650 := by unfold sub12; decide +kernel
private theorem t_188016 : sub12 188016 := by unfold sub12; decide +kernel
private theorem t_306114 : sub12 306114 := by unfold sub12; decide +kernel
private theorem t_8682 : sub12 8682 := by unfold sub12; decide +kernel
private theorem t_244878 : sub12 244878 := by unfold sub12; decide +kernel
private theorem t_87414 : sub12 87414 := by unfold sub12; decide +kernel
private theorem t_205512 : sub12 205512 := by unfold sub12; decide +kernel
private theorem t_34926 : sub12 34926 := by unfold sub12; decide +kernel
private theorem t_271122 : sub12 271122 := by unfold sub12; decide +kernel
private theorem t_74292 : sub12 74292 := by unfold sub12; decide +kernel
private theorem t_192390 : sub12 192390 := by unfold sub12; decide +kernel
private def R_420 : List ℕ := [1878, 119976, 159342, 277440, 172464, 290562, 93732, 329928, 63114, 299310, 102480, 220578, 36870, 273066, 115602, 233700, 3336, 121434, 200166, 318264, 16458, 134556, 173922, 292020, 20832, 257028, 60198, 178296, 73320, 191418, 230784, 348882, 171978, 290076, 93246, 329442, 145734, 263832, 106368, 342564, 49506, 285702, 88872, 206970, 36384, 272580, 115116, 233214, 17430, 135528, 214260, 332358, 30552, 148650, 188016, 306114, 8682, 244878, 87414, 205512, 34926, 271122, 74292, 192390]
private theorem lift_420 : treeOk (fun r _ => decide (r ∈ R_420)) 6 729 486 s6 420 (powTwoMod M 9 420) = true := by unfold R_420; decide +kernel
private theorem all_420 : ∀ r ∈ R_420, sub12 r := (mem_cons_ok t_1878 (mem_cons_ok t_119976 (mem_cons_ok t_159342 (mem_cons_ok t_277440 (mem_cons_ok t_172464 (mem_cons_ok t_290562 (mem_cons_ok t_93732 (mem_cons_ok t_329928 (mem_cons_ok t_63114 (mem_cons_ok t_299310 (mem_cons_ok t_102480 (mem_cons_ok t_220578 (mem_cons_ok t_36870 (mem_cons_ok t_273066 (mem_cons_ok t_115602 (mem_cons_ok t_233700 (mem_cons_ok t_3336 (mem_cons_ok t_121434 (mem_cons_ok t_200166 (mem_cons_ok t_318264 (mem_cons_ok t_16458 (mem_cons_ok t_134556 (mem_cons_ok t_173922 (mem_cons_ok t_292020 (mem_cons_ok t_20832 (mem_cons_ok t_257028 (mem_cons_ok t_60198 (mem_cons_ok t_178296 (mem_cons_ok t_73320 (mem_cons_ok t_191418 (mem_cons_ok t_230784 (mem_cons_ok t_348882 (mem_cons_ok t_171978 (mem_cons_ok t_290076 (mem_cons_ok t_93246 (mem_cons_ok t_329442 (mem_cons_ok t_145734 (mem_cons_ok t_263832 (mem_cons_ok t_106368 (mem_cons_ok t_342564 (mem_cons_ok t_49506 (mem_cons_ok t_285702 (mem_cons_ok t_88872 (mem_cons_ok t_206970 (mem_cons_ok t_36384 (mem_cons_ok t_272580 (mem_cons_ok t_115116 (mem_cons_ok t_233214 (mem_cons_ok t_17430 (mem_cons_ok t_135528 (mem_cons_ok t_214260 (mem_cons_ok t_332358 (mem_cons_ok t_30552 (mem_cons_ok t_148650 (mem_cons_ok t_188016 (mem_cons_ok t_306114 (mem_cons_ok t_8682 (mem_cons_ok t_244878 (mem_cons_ok t_87414 (mem_cons_ok t_205512 (mem_cons_ok t_34926 (mem_cons_ok t_271122 (mem_cons_ok t_74292 (mem_cons_ok t_192390 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39492 : sub12 39492 := by unfold sub12; decide +kernel
private theorem t_275688 : sub12 275688 := by unfold sub12; decide +kernel
private theorem t_78858 : sub12 78858 := by unfold sub12; decide +kernel
private theorem t_196956 : sub12 196956 := by unfold sub12; decide +kernel
private theorem t_13248 : sub12 13248 := by unfold sub12; decide +kernel
private theorem t_131346 : sub12 131346 := by unfold sub12; decide +kernel
private theorem t_210078 : sub12 210078 := by unfold sub12; decide +kernel
private theorem t_328176 : sub12 328176 := by unfold sub12; decide +kernel
private theorem t_61362 : sub12 61362 := by unfold sub12; decide +kernel
private theorem t_179460 : sub12 179460 := by unfold sub12; decide +kernel
private theorem t_218826 : sub12 218826 := by unfold sub12; decide +kernel
private theorem t_336924 : sub12 336924 := by unfold sub12; decide +kernel
private theorem t_153216 : sub12 153216 := by unfold sub12; decide +kernel
private theorem t_271314 : sub12 271314 := by unfold sub12; decide +kernel
private theorem t_113850 : sub12 113850 := by unfold sub12; decide +kernel
private theorem t_350046 : sub12 350046 := by unfold sub12; decide +kernel
private theorem t_14706 : sub12 14706 := by unfold sub12; decide +kernel
private theorem t_132804 : sub12 132804 := by unfold sub12; decide +kernel
private theorem t_172170 : sub12 172170 := by unfold sub12; decide +kernel
private theorem t_290268 : sub12 290268 := by unfold sub12; decide +kernel
private theorem t_67194 : sub12 67194 := by unfold sub12; decide +kernel
private theorem t_303390 : sub12 303390 := by unfold sub12; decide +kernel
private theorem t_106560 : sub12 106560 := by unfold sub12; decide +kernel
private theorem t_224658 : sub12 224658 := by unfold sub12; decide +kernel
private theorem t_163422 : sub12 163422 := by unfold sub12; decide +kernel
private theorem t_281520 : sub12 281520 := by unfold sub12; decide +kernel
private theorem t_84690 : sub12 84690 := by unfold sub12; decide +kernel
private theorem t_320886 : sub12 320886 := by unfold sub12; decide +kernel
private theorem t_32202 : sub12 32202 := by unfold sub12; decide +kernel
private theorem t_150300 : sub12 150300 := by unfold sub12; decide +kernel
private theorem t_229032 : sub12 229032 := by unfold sub12; decide +kernel
private theorem t_347130 : sub12 347130 := by unfold sub12; decide +kernel
private theorem t_45810 : sub12 45810 := by unfold sub12; decide +kernel
private theorem t_163908 : sub12 163908 := by unfold sub12; decide +kernel
private theorem t_203274 : sub12 203274 := by unfold sub12; decide +kernel
private theorem t_321372 : sub12 321372 := by unfold sub12; decide +kernel
private theorem t_137664 : sub12 137664 := by unfold sub12; decide +kernel
private theorem t_255762 : sub12 255762 := by unfold sub12; decide +kernel
private theorem t_98298 : sub12 98298 := by unfold sub12; decide +kernel
private theorem t_334494 : sub12 334494 := by unfold sub12; decide +kernel
private theorem t_23940 : sub12 23940 := by unfold sub12; decide +kernel
private theorem t_260136 : sub12 260136 := by unfold sub12; decide +kernel
private theorem t_63306 : sub12 63306 := by unfold sub12; decide +kernel
private theorem t_181404 : sub12 181404 := by unfold sub12; decide +kernel
private theorem t_194526 : sub12 194526 := by unfold sub12; decide +kernel
private theorem t_312624 : sub12 312624 := by unfold sub12; decide +kernel
private theorem t_115794 : sub12 115794 := by unfold sub12; decide +kernel
private theorem t_351990 : sub12 351990 := by unfold sub12; decide +kernel
private theorem t_16650 : sub12 16650 := by unfold sub12; decide +kernel
private theorem t_134748 : sub12 134748 := by unfold sub12; decide +kernel
private theorem t_213480 : sub12 213480 := by unfold sub12; decide +kernel
private theorem t_331578 : sub12 331578 := by unfold sub12; decide +kernel
private theorem t_147870 : sub12 147870 := by unfold sub12; decide +kernel
private theorem t_265968 : sub12 265968 := by unfold sub12; decide +kernel
private theorem t_69138 : sub12 69138 := by unfold sub12; decide +kernel
private theorem t_305334 : sub12 305334 := by unfold sub12; decide +kernel
private theorem t_51642 : sub12 51642 := by unfold sub12; decide +kernel
private theorem t_287838 : sub12 287838 := by unfold sub12; decide +kernel
private theorem t_91008 : sub12 91008 := by unfold sub12; decide +kernel
private theorem t_209106 : sub12 209106 := by unfold sub12; decide +kernel
private theorem t_156618 : sub12 156618 := by unfold sub12; decide +kernel
private theorem t_274716 : sub12 274716 := by unfold sub12; decide +kernel
private theorem t_117252 : sub12 117252 := by unfold sub12; decide +kernel
private theorem t_353448 : sub12 353448 := by unfold sub12; decide +kernel
private def R_126 : List ℕ := [39492, 275688, 78858, 196956, 13248, 131346, 210078, 328176, 61362, 179460, 218826, 336924, 153216, 271314, 113850, 350046, 14706, 132804, 172170, 290268, 67194, 303390, 106560, 224658, 163422, 281520, 84690, 320886, 32202, 150300, 229032, 347130, 45810, 163908, 203274, 321372, 137664, 255762, 98298, 334494, 23940, 260136, 63306, 181404, 194526, 312624, 115794, 351990, 16650, 134748, 213480, 331578, 147870, 265968, 69138, 305334, 51642, 287838, 91008, 209106, 156618, 274716, 117252, 353448]
private theorem lift_126 : treeOk (fun r _ => decide (r ∈ R_126)) 6 729 486 s6 126 (powTwoMod M 9 126) = true := by unfold R_126; decide +kernel
private theorem all_126 : ∀ r ∈ R_126, sub12 r := (mem_cons_ok t_39492 (mem_cons_ok t_275688 (mem_cons_ok t_78858 (mem_cons_ok t_196956 (mem_cons_ok t_13248 (mem_cons_ok t_131346 (mem_cons_ok t_210078 (mem_cons_ok t_328176 (mem_cons_ok t_61362 (mem_cons_ok t_179460 (mem_cons_ok t_218826 (mem_cons_ok t_336924 (mem_cons_ok t_153216 (mem_cons_ok t_271314 (mem_cons_ok t_113850 (mem_cons_ok t_350046 (mem_cons_ok t_14706 (mem_cons_ok t_132804 (mem_cons_ok t_172170 (mem_cons_ok t_290268 (mem_cons_ok t_67194 (mem_cons_ok t_303390 (mem_cons_ok t_106560 (mem_cons_ok t_224658 (mem_cons_ok t_163422 (mem_cons_ok t_281520 (mem_cons_ok t_84690 (mem_cons_ok t_320886 (mem_cons_ok t_32202 (mem_cons_ok t_150300 (mem_cons_ok t_229032 (mem_cons_ok t_347130 (mem_cons_ok t_45810 (mem_cons_ok t_163908 (mem_cons_ok t_203274 (mem_cons_ok t_321372 (mem_cons_ok t_137664 (mem_cons_ok t_255762 (mem_cons_ok t_98298 (mem_cons_ok t_334494 (mem_cons_ok t_23940 (mem_cons_ok t_260136 (mem_cons_ok t_63306 (mem_cons_ok t_181404 (mem_cons_ok t_194526 (mem_cons_ok t_312624 (mem_cons_ok t_115794 (mem_cons_ok t_351990 (mem_cons_ok t_16650 (mem_cons_ok t_134748 (mem_cons_ok t_213480 (mem_cons_ok t_331578 (mem_cons_ok t_147870 (mem_cons_ok t_265968 (mem_cons_ok t_69138 (mem_cons_ok t_305334 (mem_cons_ok t_51642 (mem_cons_ok t_287838 (mem_cons_ok t_91008 (mem_cons_ok t_209106 (mem_cons_ok t_156618 (mem_cons_ok t_274716 (mem_cons_ok t_117252 (mem_cons_ok t_353448 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_774 : sub12 774 := by unfold sub12; decide +kernel
private theorem t_236970 : sub12 236970 := by unfold sub12; decide +kernel
private theorem t_79506 : sub12 79506 := by unfold sub12; decide +kernel
private theorem t_197604 : sub12 197604 := by unfold sub12; decide +kernel
private theorem t_145116 : sub12 145116 := by unfold sub12; decide +kernel
private theorem t_263214 : sub12 263214 := by unfold sub12; decide +kernel
private theorem t_66384 : sub12 66384 := by unfold sub12; decide +kernel
private theorem t_302580 : sub12 302580 := by unfold sub12; decide +kernel
private theorem t_48888 : sub12 48888 := by unfold sub12; decide +kernel
private theorem t_285084 : sub12 285084 := by unfold sub12; decide +kernel
private theorem t_88254 : sub12 88254 := by unfold sub12; decide +kernel
private theorem t_206352 : sub12 206352 := by unfold sub12; decide +kernel
private theorem t_22644 : sub12 22644 := by unfold sub12; decide +kernel
private theorem t_140742 : sub12 140742 := by unfold sub12; decide +kernel
private theorem t_219474 : sub12 219474 := by unfold sub12; decide +kernel
private theorem t_337572 : sub12 337572 := by unfold sub12; decide +kernel
private theorem t_134910 : sub12 134910 := by unfold sub12; decide +kernel
private theorem t_253008 : sub12 253008 := by unfold sub12; decide +kernel
private theorem t_95544 : sub12 95544 := by unfold sub12; decide +kernel
private theorem t_331740 : sub12 331740 := by unfold sub12; decide +kernel
private theorem t_29934 : sub12 29934 := by unfold sub12; decide +kernel
private theorem t_266130 : sub12 266130 := by unfold sub12; decide +kernel
private theorem t_69300 : sub12 69300 := by unfold sub12; decide +kernel
private theorem t_187398 : sub12 187398 := by unfold sub12; decide +kernel
private theorem t_126162 : sub12 126162 := by unfold sub12; decide +kernel
private theorem t_244260 : sub12 244260 := by unfold sub12; decide +kernel
private theorem t_47430 : sub12 47430 := by unfold sub12; decide +kernel
private theorem t_283626 : sub12 283626 := by unfold sub12; decide +kernel
private theorem t_191772 : sub12 191772 := by unfold sub12; decide +kernel
private theorem t_309870 : sub12 309870 := by unfold sub12; decide +kernel
private theorem t_113040 : sub12 113040 := by unfold sub12; decide +kernel
private theorem t_349236 : sub12 349236 := by unfold sub12; decide +kernel
private theorem t_1260 : sub12 1260 := by unfold sub12; decide +kernel
private theorem t_119358 : sub12 119358 := by unfold sub12; decide +kernel
private theorem t_198090 : sub12 198090 := by unfold sub12; decide +kernel
private theorem t_316188 : sub12 316188 := by unfold sub12; decide +kernel
private theorem t_132480 : sub12 132480 := by unfold sub12; decide +kernel
private theorem t_250578 : sub12 250578 := by unfold sub12; decide +kernel
private theorem t_53748 : sub12 53748 := by unfold sub12; decide +kernel
private theorem t_289944 : sub12 289944 := by unfold sub12; decide +kernel
private theorem t_58122 : sub12 58122 := by unfold sub12; decide +kernel
private theorem t_176220 : sub12 176220 := by unfold sub12; decide +kernel
private theorem t_215586 : sub12 215586 := by unfold sub12; decide +kernel
private theorem t_333684 : sub12 333684 := by unfold sub12; decide +kernel
private theorem t_149976 : sub12 149976 := by unfold sub12; decide +kernel
private theorem t_268074 : sub12 268074 := by unfold sub12; decide +kernel
private theorem t_110610 : sub12 110610 := by unfold sub12; decide +kernel
private theorem t_346806 : sub12 346806 := by unfold sub12; decide +kernel
private theorem t_7092 : sub12 7092 := by unfold sub12; decide +kernel
private theorem t_243288 : sub12 243288 := by unfold sub12; decide +kernel
private theorem t_85824 : sub12 85824 := by unfold sub12; decide +kernel
private theorem t_203922 : sub12 203922 := by unfold sub12; decide +kernel
private theorem t_151434 : sub12 151434 := by unfold sub12; decide +kernel
private theorem t_269532 : sub12 269532 := by unfold sub12; decide +kernel
private theorem t_72702 : sub12 72702 := by unfold sub12; decide +kernel
private theorem t_308898 : sub12 308898 := by unfold sub12; decide +kernel
private theorem t_11466 : sub12 11466 := by unfold sub12; decide +kernel
private theorem t_129564 : sub12 129564 := by unfold sub12; decide +kernel
private theorem t_168930 : sub12 168930 := by unfold sub12; decide +kernel
private theorem t_287028 : sub12 287028 := by unfold sub12; decide +kernel
private theorem t_63954 : sub12 63954 := by unfold sub12; decide +kernel
private theorem t_300150 : sub12 300150 := by unfold sub12; decide +kernel
private theorem t_103320 : sub12 103320 := by unfold sub12; decide +kernel
private theorem t_221418 : sub12 221418 := by unfold sub12; decide +kernel
private def R_288 : List ℕ := [774, 236970, 79506, 197604, 145116, 263214, 66384, 302580, 48888, 285084, 88254, 206352, 22644, 140742, 219474, 337572, 134910, 253008, 95544, 331740, 29934, 266130, 69300, 187398, 126162, 244260, 47430, 283626, 191772, 309870, 113040, 349236, 1260, 119358, 198090, 316188, 132480, 250578, 53748, 289944, 58122, 176220, 215586, 333684, 149976, 268074, 110610, 346806, 7092, 243288, 85824, 203922, 151434, 269532, 72702, 308898, 11466, 129564, 168930, 287028, 63954, 300150, 103320, 221418]
private theorem lift_288 : treeOk (fun r _ => decide (r ∈ R_288)) 6 729 486 s6 288 (powTwoMod M 9 288) = true := by unfold R_288; decide +kernel
private theorem all_288 : ∀ r ∈ R_288, sub12 r := (mem_cons_ok t_774 (mem_cons_ok t_236970 (mem_cons_ok t_79506 (mem_cons_ok t_197604 (mem_cons_ok t_145116 (mem_cons_ok t_263214 (mem_cons_ok t_66384 (mem_cons_ok t_302580 (mem_cons_ok t_48888 (mem_cons_ok t_285084 (mem_cons_ok t_88254 (mem_cons_ok t_206352 (mem_cons_ok t_22644 (mem_cons_ok t_140742 (mem_cons_ok t_219474 (mem_cons_ok t_337572 (mem_cons_ok t_134910 (mem_cons_ok t_253008 (mem_cons_ok t_95544 (mem_cons_ok t_331740 (mem_cons_ok t_29934 (mem_cons_ok t_266130 (mem_cons_ok t_69300 (mem_cons_ok t_187398 (mem_cons_ok t_126162 (mem_cons_ok t_244260 (mem_cons_ok t_47430 (mem_cons_ok t_283626 (mem_cons_ok t_191772 (mem_cons_ok t_309870 (mem_cons_ok t_113040 (mem_cons_ok t_349236 (mem_cons_ok t_1260 (mem_cons_ok t_119358 (mem_cons_ok t_198090 (mem_cons_ok t_316188 (mem_cons_ok t_132480 (mem_cons_ok t_250578 (mem_cons_ok t_53748 (mem_cons_ok t_289944 (mem_cons_ok t_58122 (mem_cons_ok t_176220 (mem_cons_ok t_215586 (mem_cons_ok t_333684 (mem_cons_ok t_149976 (mem_cons_ok t_268074 (mem_cons_ok t_110610 (mem_cons_ok t_346806 (mem_cons_ok t_7092 (mem_cons_ok t_243288 (mem_cons_ok t_85824 (mem_cons_ok t_203922 (mem_cons_ok t_151434 (mem_cons_ok t_269532 (mem_cons_ok t_72702 (mem_cons_ok t_308898 (mem_cons_ok t_11466 (mem_cons_ok t_129564 (mem_cons_ok t_168930 (mem_cons_ok t_287028 (mem_cons_ok t_63954 (mem_cons_ok t_300150 (mem_cons_ok t_103320 (mem_cons_ok t_221418 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_136230 : sub12 136230 := by unfold sub12; decide +kernel
private theorem t_254328 : sub12 254328 := by unfold sub12; decide +kernel
private theorem t_96864 : sub12 96864 := by unfold sub12; decide +kernel
private theorem t_333060 : sub12 333060 := by unfold sub12; decide +kernel
private theorem t_149352 : sub12 149352 := by unfold sub12; decide +kernel
private theorem t_267450 : sub12 267450 := by unfold sub12; decide +kernel
private theorem t_70620 : sub12 70620 := by unfold sub12; decide +kernel
private theorem t_306816 : sub12 306816 := by unfold sub12; decide +kernel
private theorem t_9384 : sub12 9384 := by unfold sub12; decide +kernel
private theorem t_127482 : sub12 127482 := by unfold sub12; decide +kernel
private theorem t_206214 : sub12 206214 := by unfold sub12; decide +kernel
private theorem t_324312 : sub12 324312 := by unfold sub12; decide +kernel
private theorem t_35628 : sub12 35628 := by unfold sub12; decide +kernel
private theorem t_153726 : sub12 153726 := by unfold sub12; decide +kernel
private theorem t_193092 : sub12 193092 := by unfold sub12; decide +kernel
private theorem t_311190 : sub12 311190 := by unfold sub12; decide +kernel
private theorem t_172680 : sub12 172680 := by unfold sub12; decide +kernel
private theorem t_290778 : sub12 290778 := by unfold sub12; decide +kernel
private theorem t_93948 : sub12 93948 := by unfold sub12; decide +kernel
private theorem t_330144 : sub12 330144 := by unfold sub12; decide +kernel
private theorem t_146436 : sub12 146436 := by unfold sub12; decide +kernel
private theorem t_264534 : sub12 264534 := by unfold sub12; decide +kernel
private theorem t_107070 : sub12 107070 := by unfold sub12; decide +kernel
private theorem t_343266 : sub12 343266 := by unfold sub12; decide +kernel
private theorem t_50208 : sub12 50208 := by unfold sub12; decide +kernel
private theorem t_286404 : sub12 286404 := by unfold sub12; decide +kernel
private theorem t_89574 : sub12 89574 := by unfold sub12; decide +kernel
private theorem t_207672 : sub12 207672 := by unfold sub12; decide +kernel
private theorem t_37086 : sub12 37086 := by unfold sub12; decide +kernel
private theorem t_273282 : sub12 273282 := by unfold sub12; decide +kernel
private theorem t_115818 : sub12 115818 := by unfold sub12; decide +kernel
private theorem t_233916 : sub12 233916 := by unfold sub12; decide +kernel
private theorem t_120678 : sub12 120678 := by unfold sub12; decide +kernel
private theorem t_238776 : sub12 238776 := by unfold sub12; decide +kernel
private theorem t_81312 : sub12 81312 := by unfold sub12; decide +kernel
private theorem t_317508 : sub12 317508 := by unfold sub12; decide +kernel
private theorem t_133800 : sub12 133800 := by unfold sub12; decide +kernel
private theorem t_251898 : sub12 251898 := by unfold sub12; decide +kernel
private theorem t_55068 : sub12 55068 := by unfold sub12; decide +kernel
private theorem t_291264 : sub12 291264 := by unfold sub12; decide +kernel
private theorem t_24450 : sub12 24450 := by unfold sub12; decide +kernel
private theorem t_260646 : sub12 260646 := by unfold sub12; decide +kernel
private theorem t_63816 : sub12 63816 := by unfold sub12; decide +kernel
private theorem t_181914 : sub12 181914 := by unfold sub12; decide +kernel
private theorem t_76938 : sub12 76938 := by unfold sub12; decide +kernel
private theorem t_195036 : sub12 195036 := by unfold sub12; decide +kernel
private theorem t_234402 : sub12 234402 := by unfold sub12; decide +kernel
private theorem t_352500 : sub12 352500 := by unfold sub12; decide +kernel
private theorem t_43404 : sub12 43404 := by unfold sub12; decide +kernel
private theorem t_161502 : sub12 161502 := by unfold sub12; decide +kernel
private theorem t_200868 : sub12 200868 := by unfold sub12; decide +kernel
private theorem t_318966 : sub12 318966 := by unfold sub12; decide +kernel
private theorem t_17160 : sub12 17160 := by unfold sub12; decide +kernel
private theorem t_135258 : sub12 135258 := by unfold sub12; decide +kernel
private theorem t_213990 : sub12 213990 := by unfold sub12; decide +kernel
private theorem t_332088 : sub12 332088 := by unfold sub12; decide +kernel
private theorem t_21534 : sub12 21534 := by unfold sub12; decide +kernel
private theorem t_257730 : sub12 257730 := by unfold sub12; decide +kernel
private theorem t_100266 : sub12 100266 := by unfold sub12; decide +kernel
private theorem t_218364 : sub12 218364 := by unfold sub12; decide +kernel
private theorem t_34656 : sub12 34656 := by unfold sub12; decide +kernel
private theorem t_270852 : sub12 270852 := by unfold sub12; decide +kernel
private theorem t_74022 : sub12 74022 := by unfold sub12; decide +kernel
private theorem t_192120 : sub12 192120 := by unfold sub12; decide +kernel
private def R_150 : List ℕ := [136230, 254328, 96864, 333060, 149352, 267450, 70620, 306816, 9384, 127482, 206214, 324312, 35628, 153726, 193092, 311190, 172680, 290778, 93948, 330144, 146436, 264534, 107070, 343266, 50208, 286404, 89574, 207672, 37086, 273282, 115818, 233916, 120678, 238776, 81312, 317508, 133800, 251898, 55068, 291264, 24450, 260646, 63816, 181914, 76938, 195036, 234402, 352500, 43404, 161502, 200868, 318966, 17160, 135258, 213990, 332088, 21534, 257730, 100266, 218364, 34656, 270852, 74022, 192120]
private theorem lift_150 : treeOk (fun r _ => decide (r ∈ R_150)) 6 729 486 s6 150 (powTwoMod M 9 150) = true := by unfold R_150; decide +kernel
private theorem all_150 : ∀ r ∈ R_150, sub12 r := (mem_cons_ok t_136230 (mem_cons_ok t_254328 (mem_cons_ok t_96864 (mem_cons_ok t_333060 (mem_cons_ok t_149352 (mem_cons_ok t_267450 (mem_cons_ok t_70620 (mem_cons_ok t_306816 (mem_cons_ok t_9384 (mem_cons_ok t_127482 (mem_cons_ok t_206214 (mem_cons_ok t_324312 (mem_cons_ok t_35628 (mem_cons_ok t_153726 (mem_cons_ok t_193092 (mem_cons_ok t_311190 (mem_cons_ok t_172680 (mem_cons_ok t_290778 (mem_cons_ok t_93948 (mem_cons_ok t_330144 (mem_cons_ok t_146436 (mem_cons_ok t_264534 (mem_cons_ok t_107070 (mem_cons_ok t_343266 (mem_cons_ok t_50208 (mem_cons_ok t_286404 (mem_cons_ok t_89574 (mem_cons_ok t_207672 (mem_cons_ok t_37086 (mem_cons_ok t_273282 (mem_cons_ok t_115818 (mem_cons_ok t_233916 (mem_cons_ok t_120678 (mem_cons_ok t_238776 (mem_cons_ok t_81312 (mem_cons_ok t_317508 (mem_cons_ok t_133800 (mem_cons_ok t_251898 (mem_cons_ok t_55068 (mem_cons_ok t_291264 (mem_cons_ok t_24450 (mem_cons_ok t_260646 (mem_cons_ok t_63816 (mem_cons_ok t_181914 (mem_cons_ok t_76938 (mem_cons_ok t_195036 (mem_cons_ok t_234402 (mem_cons_ok t_352500 (mem_cons_ok t_43404 (mem_cons_ok t_161502 (mem_cons_ok t_200868 (mem_cons_ok t_318966 (mem_cons_ok t_17160 (mem_cons_ok t_135258 (mem_cons_ok t_213990 (mem_cons_ok t_332088 (mem_cons_ok t_21534 (mem_cons_ok t_257730 (mem_cons_ok t_100266 (mem_cons_ok t_218364 (mem_cons_ok t_34656 (mem_cons_ok t_270852 (mem_cons_ok t_74022 (mem_cons_ok t_192120 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_474 : sub12 474 := by unfold sub12; decide +kernel
private theorem t_118572 : sub12 118572 := by unfold sub12; decide +kernel
private theorem t_197304 : sub12 197304 := by unfold sub12; decide +kernel
private theorem t_315402 : sub12 315402 := by unfold sub12; decide +kernel
private theorem t_26718 : sub12 26718 := by unfold sub12; decide +kernel
private theorem t_144816 : sub12 144816 := by unfold sub12; decide +kernel
private theorem t_184182 : sub12 184182 := by unfold sub12; decide +kernel
private theorem t_302280 : sub12 302280 := by unfold sub12; decide +kernel
private theorem t_127320 : sub12 127320 := by unfold sub12; decide +kernel
private theorem t_245418 : sub12 245418 := by unfold sub12; decide +kernel
private theorem t_87954 : sub12 87954 := by unfold sub12; decide +kernel
private theorem t_324150 : sub12 324150 := by unfold sub12; decide +kernel
private theorem t_140442 : sub12 140442 := by unfold sub12; decide +kernel
private theorem t_258540 : sub12 258540 := by unfold sub12; decide +kernel
private theorem t_61710 : sub12 61710 := by unfold sub12; decide +kernel
private theorem t_297906 : sub12 297906 := by unfold sub12; decide +kernel
private theorem t_41298 : sub12 41298 := by unfold sub12; decide +kernel
private theorem t_277494 : sub12 277494 := by unfold sub12; decide +kernel
private theorem t_80664 : sub12 80664 := by unfold sub12; decide +kernel
private theorem t_198762 : sub12 198762 := by unfold sub12; decide +kernel
private theorem t_28176 : sub12 28176 := by unfold sub12; decide +kernel
private theorem t_264372 : sub12 264372 := by unfold sub12; decide +kernel
private theorem t_106908 : sub12 106908 := by unfold sub12; decide +kernel
private theorem t_225006 : sub12 225006 := by unfold sub12; decide +kernel
private theorem t_163770 : sub12 163770 := by unfold sub12; decide +kernel
private theorem t_281868 : sub12 281868 := by unfold sub12; decide +kernel
private theorem t_85038 : sub12 85038 := by unfold sub12; decide +kernel
private theorem t_321234 : sub12 321234 := by unfold sub12; decide +kernel
private theorem t_137526 : sub12 137526 := by unfold sub12; decide +kernel
private theorem t_255624 : sub12 255624 := by unfold sub12; decide +kernel
private theorem t_98160 : sub12 98160 := by unfold sub12; decide +kernel
private theorem t_334356 : sub12 334356 := by unfold sub12; decide +kernel
private theorem t_42270 : sub12 42270 := by unfold sub12; decide +kernel
private theorem t_278466 : sub12 278466 := by unfold sub12; decide +kernel
private theorem t_81636 : sub12 81636 := by unfold sub12; decide +kernel
private theorem t_199734 : sub12 199734 := by unfold sub12; decide +kernel
private theorem t_16026 : sub12 16026 := by unfold sub12; decide +kernel
private theorem t_252222 : sub12 252222 := by unfold sub12; decide +kernel
private theorem t_94758 : sub12 94758 := by unfold sub12; decide +kernel
private theorem t_212856 : sub12 212856 := by unfold sub12; decide +kernel
private theorem t_138498 : sub12 138498 := by unfold sub12; decide +kernel
private theorem t_256596 : sub12 256596 := by unfold sub12; decide +kernel
private theorem t_99132 : sub12 99132 := by unfold sub12; decide +kernel
private theorem t_335328 : sub12 335328 := by unfold sub12; decide +kernel
private theorem t_151620 : sub12 151620 := by unfold sub12; decide +kernel
private theorem t_269718 : sub12 269718 := by unfold sub12; decide +kernel
private theorem t_72888 : sub12 72888 := by unfold sub12; decide +kernel
private theorem t_309084 : sub12 309084 := by unfold sub12; decide +kernel
private theorem t_61224 : sub12 61224 := by unfold sub12; decide +kernel
private theorem t_179322 : sub12 179322 := by unfold sub12; decide +kernel
private theorem t_218688 : sub12 218688 := by unfold sub12; decide +kernel
private theorem t_336786 : sub12 336786 := by unfold sub12; decide +kernel
private theorem t_34980 : sub12 34980 := by unfold sub12; decide +kernel
private theorem t_153078 : sub12 153078 := by unfold sub12; decide +kernel
private theorem t_231810 : sub12 231810 := by unfold sub12; decide +kernel
private theorem t_349908 : sub12 349908 := by unfold sub12; decide +kernel
private theorem t_52476 : sub12 52476 := by unfold sub12; decide +kernel
private theorem t_288672 : sub12 288672 := by unfold sub12; decide +kernel
private theorem t_91842 : sub12 91842 := by unfold sub12; decide +kernel
private theorem t_209940 : sub12 209940 := by unfold sub12; decide +kernel
private theorem t_39354 : sub12 39354 := by unfold sub12; decide +kernel
private theorem t_275550 : sub12 275550 := by unfold sub12; decide +kernel
private theorem t_118086 : sub12 118086 := by unfold sub12; decide +kernel
private theorem t_236184 : sub12 236184 := by unfold sub12; decide +kernel
private def R_474 : List ℕ := [474, 118572, 197304, 315402, 26718, 144816, 184182, 302280, 127320, 245418, 87954, 324150, 140442, 258540, 61710, 297906, 41298, 277494, 80664, 198762, 28176, 264372, 106908, 225006, 163770, 281868, 85038, 321234, 137526, 255624, 98160, 334356, 42270, 278466, 81636, 199734, 16026, 252222, 94758, 212856, 138498, 256596, 99132, 335328, 151620, 269718, 72888, 309084, 61224, 179322, 218688, 336786, 34980, 153078, 231810, 349908, 52476, 288672, 91842, 209940, 39354, 275550, 118086, 236184]
private theorem lift_474 : treeOk (fun r _ => decide (r ∈ R_474)) 6 729 486 s6 474 (powTwoMod M 9 474) = true := by unfold R_474; decide +kernel
private theorem all_474 : ∀ r ∈ R_474, sub12 r := (mem_cons_ok t_474 (mem_cons_ok t_118572 (mem_cons_ok t_197304 (mem_cons_ok t_315402 (mem_cons_ok t_26718 (mem_cons_ok t_144816 (mem_cons_ok t_184182 (mem_cons_ok t_302280 (mem_cons_ok t_127320 (mem_cons_ok t_245418 (mem_cons_ok t_87954 (mem_cons_ok t_324150 (mem_cons_ok t_140442 (mem_cons_ok t_258540 (mem_cons_ok t_61710 (mem_cons_ok t_297906 (mem_cons_ok t_41298 (mem_cons_ok t_277494 (mem_cons_ok t_80664 (mem_cons_ok t_198762 (mem_cons_ok t_28176 (mem_cons_ok t_264372 (mem_cons_ok t_106908 (mem_cons_ok t_225006 (mem_cons_ok t_163770 (mem_cons_ok t_281868 (mem_cons_ok t_85038 (mem_cons_ok t_321234 (mem_cons_ok t_137526 (mem_cons_ok t_255624 (mem_cons_ok t_98160 (mem_cons_ok t_334356 (mem_cons_ok t_42270 (mem_cons_ok t_278466 (mem_cons_ok t_81636 (mem_cons_ok t_199734 (mem_cons_ok t_16026 (mem_cons_ok t_252222 (mem_cons_ok t_94758 (mem_cons_ok t_212856 (mem_cons_ok t_138498 (mem_cons_ok t_256596 (mem_cons_ok t_99132 (mem_cons_ok t_335328 (mem_cons_ok t_151620 (mem_cons_ok t_269718 (mem_cons_ok t_72888 (mem_cons_ok t_309084 (mem_cons_ok t_61224 (mem_cons_ok t_179322 (mem_cons_ok t_218688 (mem_cons_ok t_336786 (mem_cons_ok t_34980 (mem_cons_ok t_153078 (mem_cons_ok t_231810 (mem_cons_ok t_349908 (mem_cons_ok t_52476 (mem_cons_ok t_288672 (mem_cons_ok t_91842 (mem_cons_ok t_209940 (mem_cons_ok t_39354 (mem_cons_ok t_275550 (mem_cons_ok t_118086 (mem_cons_ok t_236184 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift1_2 : treeOk (fun r _ => decide (r = 2 ∨ r = 164)) 1 243 162 s5 2 (powTwoMod M 8 2) = true := by decide +kernel
private theorem lift1_8 : treeOk (fun r _ => decide (r = 8 ∨ r = 332)) 1 243 162 s5 8 (powTwoMod M 8 8) = true := by decide +kernel
private theorem lift1_20 : treeOk (fun r _ => decide (r = 20 ∨ r = 344)) 1 243 162 s5 20 (powTwoMod M 8 20) = true := by decide +kernel
private theorem lift1_24 : treeOk (fun r _ => decide (r = 24 ∨ r = 186)) 1 243 162 s5 24 (powTwoMod M 8 24) = true := by decide +kernel
private theorem lift1_26 : treeOk (fun r _ => decide (r = 26 ∨ r = 188)) 1 243 162 s5 26 (powTwoMod M 8 26) = true := by decide +kernel
private theorem lift1_56 : treeOk (fun r _ => decide (r = 56 ∨ r = 218)) 1 243 162 s5 56 (powTwoMod M 8 56) = true := by decide +kernel
private theorem lift1_62 : treeOk (fun r _ => decide (r = 62 ∨ r = 386)) 1 243 162 s5 62 (powTwoMod M 8 62) = true := by decide +kernel
private theorem lift1_72 : treeOk (fun r _ => decide (r = 72 ∨ r = 396)) 1 243 162 s5 72 (powTwoMod M 8 72) = true := by decide +kernel
private theorem lift1_74 : treeOk (fun r _ => decide (r = 74 ∨ r = 398)) 1 243 162 s5 74 (powTwoMod M 8 74) = true := by decide +kernel
private theorem lift1_78 : treeOk (fun r _ => decide (r = 240 ∨ r = 402)) 1 243 162 s5 78 (powTwoMod M 8 78) = true := by decide +kernel
private theorem lift1_80 : treeOk (fun r _ => decide (r = 80 ∨ r = 242)) 1 243 162 s5 80 (powTwoMod M 8 80) = true := by decide +kernel
private theorem lift1_96 : treeOk (fun r _ => decide (r = 258 ∨ r = 420)) 1 243 162 s5 96 (powTwoMod M 8 96) = true := by decide +kernel
private theorem lift1_126 : treeOk (fun r _ => decide (r = 126 ∨ r = 288)) 1 243 162 s5 126 (powTwoMod M 8 126) = true := by decide +kernel
private theorem lift1_150 : treeOk (fun r _ => decide (r = 150 ∨ r = 474)) 1 243 162 s5 150 (powTwoMod M 8 150) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H1 := by
  intro n hlo hhi hr
  have hlt : n < 258280326 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h2 | h8 | h20 | h24 | h26 | h56 | h62 | h72 | h74 | h78 | h80 | h96 | h126 | h150
  · exact row162_sound 2 (by decide) 2 164 lift1_2 n h2
      (fun hm => row486_sound 2 (by decide) R_2 lift_2 all_2 n hm hlo hlt)
      (fun hm => row486_sound 164 (by decide) R_164 lift_164 all_164 n hm hlo hlt)
  · exact row162_sound 8 (by decide) 8 332 lift1_8 n h8
      (fun hm => row486_sound 8 (by decide) R_8 lift_8 all_8 n hm hlo hlt)
      (fun hm => row486_sound 332 (by decide) R_332 lift_332 all_332 n hm hlo hlt)
  · exact row162_sound 20 (by decide) 20 344 lift1_20 n h20
      (fun hm => row486_sound 20 (by decide) R_20 lift_20 all_20 n hm hlo hlt)
      (fun hm => row486_sound 344 (by decide) R_344 lift_344 all_344 n hm hlo hlt)
  · exact row162_sound 24 (by decide) 24 186 lift1_24 n h24
      (fun hm => row486_sound 24 (by decide) R_24 lift_24 all_24 n hm hlo hlt)
      (fun hm => row486_sound 186 (by decide) R_186 lift_186 all_186 n hm hlo hlt)
  · exact row162_sound 26 (by decide) 26 188 lift1_26 n h26
      (fun hm => row486_sound 26 (by decide) R_26 lift_26 all_26 n hm hlo hlt)
      (fun hm => row486_sound 188 (by decide) R_188 lift_188 all_188 n hm hlo hlt)
  · exact row162_sound 56 (by decide) 56 218 lift1_56 n h56
      (fun hm => row486_sound 56 (by decide) R_56 lift_56 all_56 n hm hlo hlt)
      (fun hm => row486_sound 218 (by decide) R_218 lift_218 all_218 n hm hlo hlt)
  · exact row162_sound 62 (by decide) 62 386 lift1_62 n h62
      (fun hm => row486_sound 62 (by decide) R_62 lift_62 all_62 n hm hlo hlt)
      (fun hm => row486_sound 386 (by decide) R_386 lift_386 all_386 n hm hlo hlt)
  · exact row162_sound 72 (by decide) 72 396 lift1_72 n h72
      (fun hm => row486_sound 72 (by decide) R_72 lift_72 all_72 n hm hlo hlt)
      (fun hm => row486_sound 396 (by decide) R_396 lift_396 all_396 n hm hlo hlt)
  · exact row162_sound 74 (by decide) 74 398 lift1_74 n h74
      (fun hm => row486_sound 74 (by decide) R_74 lift_74 all_74 n hm hlo hlt)
      (fun hm => row486_sound 398 (by decide) R_398 lift_398 all_398 n hm hlo hlt)
  · exact row162_sound 78 (by decide) 240 402 lift1_78 n h78
      (fun hm => row486_sound 240 (by decide) R_240 lift_240 all_240 n hm hlo hlt)
      (fun hm => row486_sound 402 (by decide) R_402 lift_402 all_402 n hm hlo hlt)
  · exact row162_sound 80 (by decide) 80 242 lift1_80 n h80
      (fun hm => row486_sound 80 (by decide) R_80 lift_80 all_80 n hm hlo hlt)
      (fun hm => row486_sound 242 (by decide) R_242 lift_242 all_242 n hm hlo hlt)
  · exact row162_sound 96 (by decide) 258 420 lift1_96 n h96
      (fun hm => row486_sound 258 (by decide) R_258 lift_258 all_258 n hm hlo hlt)
      (fun hm => row486_sound 420 (by decide) R_420 lift_420 all_420 n hm hlo hlt)
  · exact row162_sound 126 (by decide) 126 288 lift1_126 n h126
      (fun hm => row486_sound 126 (by decide) R_126 lift_126 all_126 n hm hlo hlt)
      (fun hm => row486_sound 288 (by decide) R_288 lift_288 all_288 n hm hlo hlt)
  · exact row162_sound 150 (by decide) 150 474 lift1_150 n h150
      (fun hm => row486_sound 150 (by decide) R_150 lift_150 all_150 n hm hlo hlt)
      (fun hm => row486_sound 474 (by decide) R_474 lift_474 all_474 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H1.main

