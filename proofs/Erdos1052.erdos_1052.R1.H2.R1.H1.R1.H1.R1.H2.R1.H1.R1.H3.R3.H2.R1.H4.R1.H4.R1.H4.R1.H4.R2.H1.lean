import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2

/-!
Classifying the first three primes in the 283 residual balance.

After 283, split the remaining 3-adic cost 2 into the partitions [2] and
[1,1].  The first is impossible.  In the second, two short explicit
catalogues enforce first 383 and then 751 or 991.  Independent replay
certificates rule out the other catalogue entries.

The shared lemmas and the kernel replay checker below are adapted from
kaleidoKurt's merged proof of the sibling with minimum 281, PR #107144,
blob 616b0ee3a6ddc8bc0d4a04939cd153a3b4685361, under Apache-2.0.
The credits for the census and enumeration algorithms are retained below.
The partition argument, finite catalogues, row table, certificates and
final proof for 283 are new here. All plan data are checked by the kernel.
-/

/-!
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may retain composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := rapid_smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenParentRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenParentRapid

namespace OMA.ElevenParentRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [rapid_smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (rapid_tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [rapid_fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.rapid_smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

end OMA.ElevenParentRapid

/-! Checked dyadic rows used in the 71, 73 and 127 branch.
The row algorithm and the range and completeness proofs are taken from the
credited 23-and-31 certificate. The 2,000 row witnesses are specific to this branch. -/
namespace OMA.ResidualRows
open ElevenCensusReplay Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  simp only [baseline,ElevenCensusReplay.choices,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

/-- Bit j marks a surviving dyadic candidate 2*d*2^j-1. -/
private def survivors : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, z, m =>
    if m == 0 then [] else
    let xs := survivors n (2*z) (m/2)
    if m%2 == 1 then (z-1)::xs else xs
private def r (d v : Nat) (left right : Cache) : Cache :=
  .node d (((2*d) <<< (v%64))-2) (survivors (v%64) (2*d) (v/64)) left right
private def l (d v : Nat) : Cache := r d v .nil .nil

def tree1 : Cache := (r 381 4295 (r 73 16846890 (r 31 5772704814184 (r 3 72654 (l 1 68740716027) .nil) (l 47 524852)) (r 219 4104 (l 127 1073741873) (l 283 65578))) (r 761 34493956133 (r 743 134226590 (r 563 44565157 (l 383 2236568) .nil) (l 751 261)) (r 991 65812 (l 849 326) (l 1457 33438))))
def tree2 : Cache := (r 5827 1073741849 (r 3061 274877907041 (r 2263 34 (r 2251 1049 (l 1531 1140921442) .nil) (l 2971 1053978)) (r 3937 262225 (l 3431 158) (l 3967 4211806))) (r 7873 65822 (r 6091 17465148454 (l 5969 2207613190187) (l 6121 16846943)) (r 7933 4380 (l 7927 1140850714) (l 8191 5218))))
def tree3 : Cache := (r 1523 524437 tree1 tree2)
def tree4 : Cache := (r 17453 21 (r 12241 21239127 (r 9343 1048614 (r 9271 68720525665 (l 9007 262227) .nil) (l 11887 1108)) (r 13723 22 (l 13301 32799) (l 16381 65570))) (r 20659 67387422 (r 18013 281 (l 18001 1043) (l 18541 4419795308581)) (r 23591 32795 (l 23311 1039) (l 23767 67108955))))
def tree5 : Cache := (r 48641 10 (r 35941 273944668 (r 34921 89130008 (r 27959 8201 (l 24481 1327133) .nil) (l 35767 31)) (r 47461 65551 (l 41099 542) (l 47533 40))) (r 62983 13 (r 54239 2228244 (l 48991 67125284) (l 55553 29)) (r 63487 29 (l 63463 29) (l 70183 4114))))
def tree6 : Cache := (r 23773 69658 tree4 tree5)
def tree7 : Cache := (r 8773 286 tree3 tree6)
def tree8 : Cache := (r 98047 25 (r 94361 23 (r 72031 86 (r 71957 536881180 (l 71881 16407) .nil) (l 74167 67371034)) (r 95071 4210969 (l 94891 16843804) (l 97927 67125275))) (r 131071 285230115 (r 111763 25 (r 108389 8206 (l 106361 32911) .nil) (l 126943 1118235)) (r 143867 139288 (l 139637 12) (l 144103 69655))))
def tree9 : Cache := (r 215363 34079260 (r 194437 16408 (r 189751 278868 (r 186449 17 (l 159329 18) .nil) (l 190207 17438)) (r 195967 28 (l 194911 1073745953) (l 210269 521))) (r 262111 68786585700 (r 253921 21 (l 223453 4294971419) (l 253951 1379762443369)) (r 287687 22 (l 286277 34368659616) (l 289633 25))))
def tree10 : Cache := (r 149503 268435491 tree8 tree9)
def tree11 : Cache := (r 391711 4259923 (r 380287 27 (r 377317 4195347 (r 372851 524430 (l 372569 14) .nil) (l 379501 5198)) (r 384977 2236439 (l 380383 1118486) (l 388747 22))) (r 433273 268501018 (r 425371 4364 (l 412331 2067) (l 425443 18)) (r 439121 8388757 (l 435737 659) (l 444643 13))))
def tree12 : Cache := (r 579109 16717 (r 558689 522 (r 524221 4311744544 (r 507901 16777242 (l 507811 16778263) .nil) (l 524287 17179870306)) (r 576031 266255 (l 575327 8207) (l 578671 4172))) (r 640429 16460 (r 597943 18 (l 579583 4295033121) (l 637033 6)) (r 745951 1073823769 (l 657583 24) (l 759001 262227))))
def tree13 : Cache := (r 446833 13 tree11 tree12)
def tree14 : Cache := (r 291463 13 tree10 tree13)
def tree15 : Cache := (r 71501 526366 tree7 tree14)
def tree16 : Cache := (r 866263 23 (r 783487 26 (r 777367 16464 (r 770047 71303199 (l 769907 36315289) .nil) (l 783421 16777491)) (r 861953 11 (l 840793 8) (l 862133 32779))) (r 1040257 4194325 (r 970973 19 (r 893593 16 (l 871427 8396818) .nil) (l 1015423 277)) (r 1048573 268501030 (l 1048447 4456538) (l 1108777 16404))))
def tree17 : Cache := (r 1165091 14 (r 1145107 4194391 (r 1122661 1041 (r 1117471 82960 (l 1117331 8390802) .nil) (l 1143889 65611)) (r 1157341 21 (l 1150607 131091) (l 1158217 8))) (r 1491403 274 (r 1195813 4115 (l 1186561 272891927) (l 1280857 1040)) (r 1509649 4108 (l 1491967 15) (l 1518001 336))))
def tree18 : Cache := (r 1117049 2097685 tree16 tree17)
def tree19 : Cache := (r 1723753 12 (r 1568767 4195346 (r 1554607 74 (r 1521133 20 (l 1518721 1042) .nil) (l 1566847 18)) (r 1701703 4361 (l 1689227 12) (l 1722143 164500))) (r 1742821 16460 (r 1734991 65550 (l 1732243 1048595) (l 1735429 4106)) (r 1787113 65810 (l 1756483 22) (l 2031103 267))))
def tree20 : Cache := (r 2318053 20 (r 2243341 262221 (r 2228059 4114 (r 2216531 8 (l 2096893 30) .nil) (l 2234051 35)) (r 2290213 21 (l 2245039 66575) (l 2302577 655380))) (r 2610991 263443 (r 2373247 85 (l 2329421 2068) (l 2549233 14)) (r 2644069 4194326 (l 2623693 1048592) (l 2982761 524311))))
def tree21 : Cache := (r 2080387 263188 tree19 tree20)
def tree22 : Cache := (r 1518007 1043 tree18 tree21)
def tree23 : Cache := (r 3364021 71 (r 3043063 1048591 (r 3036041 32779 (r 3036001 4195604 (l 3019171 262158) .nil) (l 3042943 20)) (r 3109213 26 (l 3079627 23) (l 3135487 1058))) (r 3485849 14 (r 3464203 14 (r 3445807 19 (l 3378407 15) .nil) (l 3469909 16777305)) (r 3578369 9 (l 3576343 16777243) (l 3883609 4426))))
def tree24 : Cache := (r 4602569 526 (r 4486681 66829 (r 4459877 18 (r 4434967 4456465 (l 4194271 1048862) .nil) (l 4468337 17)) (r 4576063 25 (l 4548601 1103) (l 4600447 1050))) (r 4632799 17 (r 4608209 8201 (l 4605247 16) (l 4611533 17)) (r 4634551 17423 (l 4632871 329) (l 4634593 16))))
def tree25 : Cache := (r 4063201 84 tree23 tree24)
def tree26 : Cache := (r 5966321 8388628 (r 5219573 34839 (r 4746493 4118 (r 4658081 524306 (l 4636663 4128) .nil) (l 5097679 16650)) (r 5247313 16 (l 5247103 23) (l 5252861 8))) (r 6086623 18 (r 6036691 97 (l 6032447 15) (l 6037013 33290)) (r 6221857 71565336 (l 6160337 8211) (l 6233351 8421394))))
def tree27 : Cache := (r 7148671 265 (r 6928123 1118225 (r 6888353 13 (r 6727759 1290 (l 6676253 8209) .nil) (l 6888571 15)) (r 7026641 19 (l 6939817 1039) (l 7110023 8209))) (r 8123383 20 (r 8059801 10 (l 7157431 4105) (l 8062849 16655)) (r 8126401 83 (l 8125441 15) (l 8126431 22021459))))
def tree28 : Cache := (r 6267367 1043 tree26 tree27)
def tree29 : Cache := (r 4635823 22 tree25 tree28)
def tree30 : Cache := (r 3018409 4178 tree22 tree29)
def tree31 : Cache := (r 760567 4195410 tree15 tree30)
def tree32 : Cache := (r 10122061 85 (r 9224191 16409 (r 9160817 33299 (r 9138539 9 (l 8939729 9) .nil) (l 9210449 16)) (r 9492991 13 (l 9265741 265) (l 9568183 21))) (r 12073381 85 (r 11931223 12 (r 10577407 78 (l 10502291 10) .nil) (l 11935697 16)) (r 12144007 78 (l 12074017 9) (l 12144031 81939))))
def tree33 : Cache := (r 13612751 142 (r 12534271 1078198301 (r 12465941 16 (r 12451969 267 (l 12436729 8) .nil) (l 12474367 4194328)) (r 12540421 262413 (l 12535807 16406) (l 13451839 4365))) (r 13864453 17 (r 13620223 268501022 (l 13613623 4119) (l 13851823 8)) (r 14296903 65810 (l 14193901 65552) (l 14304133 65548))))
def tree34 : Cache := (r 12319217 8213 tree32 tree33)
def tree35 : Cache := (r 17836547 6 (r 16252861 29 (r 16248823 34 (r 16248703 4294971421 (l 16123903 14) .nil) (l 16250851 14)) (r 16646017 16468 (l 16252897 85) (l 16777183 35))) (r 17966821 4110 (r 17878001 139 (l 17873489 11) (l 17960029 334)) (r 18271109 14 (l 17967073 4113) (l 18301081 9))))
def tree36 : Cache := (r 20363831 148 (r 18986881 275 (r 18538423 69648 (r 18445183 4110 (l 18420991 16778260) .nil) (l 18630041 2063)) (r 20234783 9 (l 19134103 4114) (l 20244121 13))) (r 21001151 2054 (r 20898221 7 (l 20887927 15) (l 20989261 14)) (r 23867117 15 (l 21154813 4119) (l 23871347 530))))
def tree37 : Cache := (r 18410417 6 tree35 tree36)
def tree38 : Cache := (r 15721499 33554453 tree34 tree37)
def tree39 : Cache := (r 24887809 270 (r 24288097 263183 (r 24288007 13 (r 24162997 12 (l 24157183 4117) .nil) (l 24288013 17)) (r 24638387 19 (l 24338143 21) (l 24641489 23))) (r 25100287 79 (r 25079311 262164 (r 25072651 334 (l 24948607 1050) .nil) (l 25083391 1049)) (r 26905093 15 (l 26854153 18) (l 27240401 8388635))))
def tree40 : Cache := (r 32501857 78 (r 28386271 65550 (r 27758053 9 (r 27747301 8 (l 27713341 8) .nil) (l 28103321 32780)) (r 28601983 268 (l 28598923 18) (l 32251777 262157))) (r 33288097 16 (r 32505763 14 (l 32505727 17) (l 32505793 14)) (r 33548287 33 (l 33292033 12) (l 33554167 1047))))
def tree41 : Cache := (r 27581933 34078741 tree39 tree40)
def tree42 : Cache := (r 36896767 20 (r 36386107 4 (r 35920057 17 (r 35759071 66573 (l 35746649 520) .nil) (l 35924869 1036)) (r 36823889 8207 (l 36803071 24) (l 36829951 5243924))) (r 37283011 5195 (r 37076773 13 (l 37063681 12) (l 37093093 25)) (r 38272951 68162582 (l 38268133 21) (l 38273023 285212697))))
def tree43 : Cache := (r 48560047 11 (r 47724881 8 (r 42309349 67371285 (r 41756021 10 (l 40714361 12) .nil) (l 42309559 278545)) (r 48296449 279633 (l 48295343 13) (l 48308641 76))) (r 48687103 65808 (r 48576223 11 (l 48576127 1043) (l 48676351 5329175)) (r 49277009 17 (l 48689023 12) (l 49282931 8388640))))
def tree44 : Cache := (r 40469003 10 tree42 tree43)
def tree45 : Cache := (r 35743181 141 tree41 tree44)
def tree46 : Cache := (r 23871457 17 tree38 tree45)
def tree47 : Cache := (r 55768367 134 (r 54454423 17825811 (r 50200543 17 (r 50142241 14 (l 50138623 17) .nil) (l 53699533 265)) (r 55159813 8 (l 55025671 1035) (l 55458661 10))) (r 57188503 4110 (r 56754001 9 (r 56213431 65615 (l 56203211 12) .nil) (l 56908213 4118)) (r 57194551 20 (l 57189367 17426) (l 64502791 1048591))))
def tree48 : Cache := (r 71493251 10 (r 66576067 1044 (r 65011447 17432 (r 65003683 275 (l 64983427 10) .nil) (l 66572383 15)) (r 67108351 1048857 (l 66584449 268435479) (l 71346329 13))) (r 72769153 268 (r 71868133 4112 (l 71850301 12) (l 72212051 32783)) (r 73286911 20562 (l 72773023 18) (l 73607041 4194330))))
def tree49 : Cache := (r 64503427 262223 tree47 tree48)
def tree50 : Cache := (r 76545829 17826068 (r 74559931 1035 (r 74125879 4367 (r 74118019 16394 (l 73792973 9) .nil) (l 74177413 15)) (r 76528513 268 (l 74613767 140) (l 76536631 16398))) (r 81966139 66897 (r 81455323 10 (l 81415421 11) (l 81544577 7)) (r 83994311 32781 (l 83551711 69648) (l 84170189 131085))))
def tree51 : Cache := (r 99615751 274 (r 98553971 12 (r 97778189 10 (r 97198597 262157 (l 97152511 1037) .nil) (l 97795969 1052752)) (r 99494467 12 (l 98554111 17488) (l 99551743 13))) (r 106820017 16397 (r 100278271 16402 (l 99745031 18) (l 100335583 65560)) (r 107648389 4426 (l 107614711 15) (l 108948491 13))))
def tree52 : Cache := (r 96592009 10 tree50 tree51)
def tree53 : Cache := (r 73785343 17830163 tree49 tree52)
def tree54 : Cache := (r 124271243 10252 (r 112426861 1103 (r 111080729 10 (r 110814511 76 (l 110329421 11) .nil) (l 111542609 8)) (r 113771783 19 (l 113549677 16396) (l 114367663 9))) (r 133168771 65556 (r 130022401 5133 (l 129006853 17) (l 133152769 66573)) (r 141865223 138 (l 141857953 11) (l 141918817 9))))
def tree55 : Cache := (r 146573071 65611 (r 143735983 15 (r 143680231 78 (r 143018321 11 (l 142972723 269) .nil) (l 143710513 11)) (r 144400511 138 (l 143736553 12) (l 145553701 4109))) (r 147367889 29 (r 147214303 22 (l 146573821 13) (l 147283711 69643)) (r 147587071 262228 (l 147568493 2099216) (l 148354543 15))))
def tree56 : Cache := (r 142692047 526 tree54 tree55)
def tree57 : Cache := (r 153073189 1043 (r 151887871 76 (r 149130887 32910 (r 149113771 16396 (l 149082943 13) .nil) (l 151868251 12)) (r 153047683 12 (l 151895047 14) (l 153064063 1118484))) (r 169238527 76 (r 163085723 2187 (l 161952929 12) (l 168088121 32781)) (r 193183891 16393 (l 190970447 138) (l 193185793 10))))
def tree58 : Cache := (r 200519821 8 (r 197108221 14 (r 195591937 81 (r 194336767 13 (l 193256711 2062) .nil) (l 197096191 1064981)) (r 199102471 65611 (l 197130737 17) (l 199466471 32780))) (r 200669701 13 (r 200548351 16777242 (l 200523871 5) (l 200555743 269)) (r 217883681 32913 (l 215240461 9) (l 217923161 32784))))
def tree59 : Cache := (r 193233881 10 tree57 tree58)
def tree60 : Cache := (r 148373221 15 tree56 tree59)
def tree61 : Cache := (r 109482787 13 tree53 tree60)
def tree62 : Cache := (r 50137111 1376527 tree46 tree61)
def tree63 : Cache := (r 8918297 32782 tree31 tree62)
def tree64 : Cache := (r 228725983 4111 (r 223085171 17 (r 221726821 82 (r 220410713 12 (l 218929807 12) .nil) (l 223073341 4170)) (r 224812771 14 (l 223085311 14) (l 224853721 78))) (r 260046847 18 (r 259979263 16781338 (r 251543911 9 (l 228890551 76) .nil) (l 260045791 4277270)) (r 283724477 540 (l 266305411 73) (l 285948263 5))))
def tree65 : Cache := (r 295174141 68161815 (r 294566249 11 (r 293146141 76 (r 292967497 12 (l 292427279 8) .nil) (l 294428671 1035)) (r 295136423 18 (l 295122943 14) (l 295173581 2187))) (r 303775741 69900 (r 296746159 1048597 (l 296710501 76) (l 303720121 10)) (r 306151423 29 (l 303792127 10) (l 306181783 16))))
def tree66 : Cache := (r 287360461 266 tree64 tree65)
def tree67 : Cache := (r 386444171 32779 (r 338477053 15 (r 338474791 1042 (r 334171081 5131 (l 334052599 7) .nil) (l 338476399 262164)) (r 381942257 9 (l 381799001 10) (l 386356351 17426))) (r 388457023 266 (r 386512661 8 (l 386453761 12) (l 386553133 8)) (r 388610017 16401 (l 388562401 10) (l 389410807 16463))))
def tree68 : Cache := (r 430480639 8 (r 398982407 655506 (r 398206849 4296015963 (r 391183873 8 (l 391112629 1314831) .nil) (l 398932181 11)) (r 401285281 4108 (l 401208331 1033) (l 429595981 17418))) (r 443453641 9 (r 440687713 263 (l 440678443 13) (l 441062663 2189)) (r 449704601 137 (l 446146681 9) (l 449707441 1100))))
def tree69 : Cache := (r 389496823 265 tree67 tree68)
def tree70 : Cache := (r 313783891 9 tree66 tree69)
def tree71 : Cache := (r 532672417 15 (r 519825433 4105 (r 457722913 14 (r 457628683 13 (l 455034623 8328) .nil) (l 497084689 266)) (r 520029463 10 (l 519962623 65814) (l 520092673 270))) (r 582153223 9 (r 567460891 9 (r 567448907 8203 (l 536866807 16) .nil) (l 572144921 8)) (r 585899227 11 (l 585664691 32778) (l 586005767 141))))
def tree72 : Cache := (r 590348287 14 (r 589279231 262157 (r 589110737 13 (r 588856201 4117 (l 586295249 9) .nil) (l 589182929 11)) (r 590275661 137 (l 589471711 268) (l 590346599 529))) (r 593421001 12 (r 593229463 4107 (l 592934809 70927) (l 593420719 65805)) (r 596233607 17 (l 593492863 17) (l 596523547 10))))
def tree73 : Cache := (r 586292281 262162 tree71 tree72)
def tree74 : Cache := (r 738910453 10 (r 612366631 16 (r 607576063 270 (r 607551487 14 (l 607551103 4110) .nil) (l 612228103 8)) (r 671584183 266 (l 659226143 521) (l 673365943 9))) (r 772736903 138 (r 763694681 557084 (l 763689041 9) (l 763883101 265)) (r 777218569 8 (l 773209813 4365) (l 777219103 11))))
def tree75 : Cache := (r 798355423 277 (r 788527601 143 (r 779089739 9 (r 779024383 1048592 (l 778821613 65807) .nil) (l 782362799 7)) (r 797868167 2187 (l 796413697 262161) (l 797964053 557071))) (r 802521571 263 (r 802285591 16394 (l 802193407 15) (l 802321771 8)) (r 802683397 262159 (l 802668511 1044) (l 871534441 6))))
def tree76 : Cache := (r 778638073 10 tree74 tree75)
def tree77 : Cache := (r 607501897 10 tree73 tree76)
def tree78 : Cache := (r 454195561 17 tree70 tree77)
def tree79 : Cache := (r 899414881 327694 (r 887342821 5127 (r 886799743 65803 (r 886566613 269 (l 881309353 7) .nil) (l 887341573 12)) (r 892383407 8 (l 887343103 278) (l 899302841 140))) (r 1012105069 1096 (r 915113911 1049616 (r 915107863 4105 (l 915001783 65804) .nil) (l 994276279 4106)) (r 1039587403 9 (l 1032056737 73) (l 1039996897 262157))))
def tree80 : Cache := (r 1164369097 8 (r 1141728481 11 (r 1134957683 135 (r 1073733343 1048602 (l 1073602561 74) .nil) (l 1135387601 2058)) (r 1155203327 9 (l 1149885883 4106) (l 1164352363 5))) (r 1177714687 17 (r 1171472383 14 (l 1171472257 14) (l 1172584529 11)) (r 1178558431 4111 (l 1178414597 9) (l 1178727617 8206))))
def tree81 : Cache := (r 1040179177 262159 tree79 tree80)
def tree82 : Cache := (r 1224734359 10 (r 1186985983 4113 (r 1186461481 1048591 (r 1186028449 9 (l 1178941957 10) .nil) (l 1186978693 15)) (r 1224579073 271 (l 1224512503 11) (l 1224596353 16))) (r 1336683563 13 (r 1264539371 7 (l 1224734431 14) (l 1318236923 2569)) (r 1344149381 9 (l 1343257519 14) (l 1527769169 8201))))
def tree83 : Cache := (r 1595929627 11 (r 1577045849 14 (r 1576769489 27 (r 1557358051 8 (l 1554436063 14) .nil) (l 1576865791 1034)) (r 1592047489 8 (l 1577046271 5199) (l 1595735573 2061))) (r 1604640481 12 (r 1604445943 11 (l 1604381431 4105) (l 1604452351 11)) (r 1605165697 72 (l 1604842507 9) (l 1605365263 11))))
def tree84 : Cache := (r 1554409471 16649 tree82 tree83)
def tree85 : Cache := (r 1178919377 8 tree81 tree84)
def tree86 : Cache := (r 1830059743 12 (r 1798832081 2188 (r 1774103563 9 (r 1764250651 15 (l 1760785531 7) .nil) (l 1798828697 8)) (r 1821053473 16842772 (l 1820165887 14) (l 1821248311 5129))) (r 1988549273 2057 (r 1831087543 13 (l 1830919681 8) (l 1988539403 137)) (r 2024210137 6 (l 2012136509 9) (l 2064113347 13))))
def tree87 : Cache := (r 2147205121 4103 (r 2080366303 4110 (r 2080112641 265 (r 2079833983 65556 (l 2079326563 10) .nil) (l 2080358881 4104)) (r 2130702241 13 (l 2130434143 17) (l 2147074051 78))) (r 2298917389 20492 (r 2147483647 23 (l 2147477503 1048597) (l 2283077969 14)) (r 2344023067 14 (l 2339465857 75) (l 2356444217 521))))
def tree88 : Cache := (r 2064113473 8 tree86 tree87)
def tree89 : Cache := (r 2448903073 7 (r 2386105607 135 (r 2361374573 523 (r 2357113867 1034 (l 2356685327 137) .nil) (l 2361393127 17)) (r 2430205927 10 (l 2430187411 20) (l 2430205951 76))) (r 2610441269 14 (r 2449165183 7 (l 2449024951 73) (l 2449454191 262224)) (r 2674686011 8 (l 2610446053 11) (l 2687900249 525))))
def tree90 : Cache := (r 3153539071 270 (r 3107691583 12 (r 3092095961 136 (r 2707816063 14 (l 2693463991 1095) .nil) (l 3092119423 10)) (r 3115164457 10 (l 3108880351 4104) (l 3129469103 131088))) (r 3154092541 16653 (r 3153731551 278797 (l 3153719551 9) (l 3154092497 8206)) (r 3185590657 12 (l 3154110403 4108) (l 3191472667 1097))))
def tree91 : Cache := (r 2688143897 2567 tree89 tree90)
def tree92 : Cache := (r 2356515281 138 tree88 tree91)
def tree93 : Cache := (r 1743375371 10 tree85 tree92)
def tree94 : Cache := (r 871534723 4108 tree78 tree93)
def tree95 : Cache := (r 3209681953 266 (r 3208749151 74 (r 3193432117 10 (r 3193030111 81933 (l 3191865343 27) .nil) (l 3193438207 74)) (r 3209166847 1101 (l 3209160727 7) (l 3209296267 7))) (r 3486338411 7 (r 3393966397 72 (r 3210739711 1292 (l 3210343183 4104) .nil) (l 3459530927 131092)) (r 3528500543 9 (l 3502905491 14) (l 3528507391 77))))
def tree96 : Cache := (r 4159700983 11 (r 3597221657 6 (r 3547633381 263 (r 3547627543 9 (l 3547198693 4106) .nil) (l 3553021441 11)) (r 3660119479 264 (l 3597653963 9) (l 4159668223 10))) (r 4294148101 1034 (r 4261379209 65614 (l 4260632449 10) (l 4261412863 18)) (r 4575180653 520 (l 4294434817 10) (l 4597831939 6))))
def tree97 : Cache := (r 3546057271 4105 tree95 tree96)
def tree98 : Cache := (r 4722785791 1032 (r 4712886271 1048598 (r 4688016457 5 (r 4685889409 16395 (l 4599559663 14) .nil) (l 4710858751 13)) (r 4714908937 12 (l 4713457687 1097) (l 4715772401 2055))) (r 4747942789 12 (r 4747364353 10 (l 4745835631 4106) (l 4747365751 18)) (r 4860411901 18 (l 4860052891 14) (l 4860608503 13))))
def tree99 : Cache := (r 5415043969 69651 (r 4898909623 10 (r 4898413441 7 (r 4897796803 267 (l 4860673921 81932) .nil) (l 4898908381 1036)) (r 5373287323 11 (l 5347273801 7) (l 5414951149 1287))) (r 6230197843 8 (r 6181894463 10 (l 6104162569 7) (l 6214741201 8)) (r 6230572927 1043 (l 6230572903 10) (l 6307454977 70))))
def tree100 : Cache := (r 4860664777 9 tree98 tree99)
def tree101 : Cache := (r 4598382949 6 tree97 tree100)
def tree102 : Cache := (r 7060455781 74 (r 6418315333 5 (r 6417542017 70 (r 6386858143 16 (l 6386843383 12) .nil) (l 6417544087 1031)) (r 6418333693 4108 (l 6418333183 14) (l 6973541387 7))) (r 7194010961 15 (r 7098744823 4106 (r 7098599653 11 (l 7097445013 12) .nil) (l 7193241101 7)) (r 7324301473 65551 (l 7194549121 15) (l 8093495209 10))))
def tree103 : Cache := (r 9314899411 4104 (r 8588345347 13 (r 8321465311 1048911 (r 8321304577 7 (l 8318158873 8) .nil) (l 8522760577 9)) (r 8588877823 20 (l 8588861443 9) (l 9314448523 7))) (r 9487908889 264 (r 9421717471 83 (l 9374924137 6) (l 9425772497 6)) (r 9494149123 7 (l 9490694113 267) (l 9494165221 10))))
def tree104 : Cache := (r 8256453769 9 tree102 tree103)
def tree105 : Cache := (r 12363403231 265 (r 9796817539 1040 (r 9721320283 65549 (r 9539749127 8 (l 9538580231 5) .nil) (l 9795640321 7)) (r 10831265509 73 (l 10422876133 267) (l 12222201809 12))) (r 12742619041 74 (r 12461146111 8 (l 12368427221 12) (l 12614156287 1034)) (r 12833454301 10 (l 12767436263 8201) (l 12835070047 8))))
def tree106 : Cache := (r 17176674313 8 (r 14389116881 8421400 (r 13934178229 5 (r 13775407333 10 (l 12838663531 11) .nil) (l 13947069473 136)) (r 16634350393 11 (l 14390543801 8) (l 16640641057 5))) (r 18843434941 77 (r 18743558017 8 (l 18398239501 72) (l 18752173129 65803)) (r 18983342743 10 (l 18890996021 2060) (l 18991663333 5))))
def tree107 : Cache := (r 12835082053 4359 tree105 tree106)
def tree108 : Cache := (r 9495829261 16395 tree104 tree107)
def tree109 : Cache := (r 6367605121 1031 tree101 tree108)
def tree110 : Cache := (r 24920933971 16400 (r 21547711949 522 (r 19595507713 7 (r 19592200063 4108 (l 19591271299 4109) .nil) (l 21544958879 11)) (r 21662494207 1037 (l 21547712293 267) (l 24870975487 11))) (r 25534721087 12 (r 25232739929 8202 (r 25228312567 16 (l 24922291711 7) .nil) (l 25530246407 6)) (r 25682111011 16401 (l 25673132791 16649) (l 25685344417 9))))
def tree111 : Cache := (r 33025815457 15 (r 28241914333 269 (r 27549318739 17 (r 25685917687 12 (l 25685590657 73) .nil) (l 27894164561 6)) (r 28781231657 10 (l 28554919889 7) (l 29125770503 134))) (r 36604615811 6 (r 33285860863 271 (l 33285733633 5) (l 34355273761 10)) (r 36795985921 74 (l 36782075929 10) (l 37487115907 12))))
def tree112 : Cache := (r 25685392351 4259858 tree110 tree111)
def tree113 : Cache := (r 43320342409 12 (r 39186380833 4108 (r 37978906633 12 (r 37782290047 12 (l 37703090129 8) .nil) (l 38885086441 7)) (r 41705125841 134 (l 39187073953 4364) (l 42986502673 4106))) (r 51063562663 11 (r 50459705341 16399 (l 43324978999 1094) (l 50465467121 20)) (r 51354957163 8 (l 51069455111 10) (l 51364466977 7))))
def tree114 : Cache := (r 73593257701 72 (r 66545588299 9 (r 55778222053 10 (r 51371835391 74 (l 51371429677 9) .nil) (l 55788341201 7)) (r 68718821377 7 (l 66571993057 8) (l 68718952447 18))) (r 78382479361 10 (r 75373593727 15 (l 75373593601 7) (l 75966523393 262)) (r 86649397249 10 (l 78382534039 4106) (l 98971580893 270))))
def tree115 : Cache := (r 51370639843 4112 tree113 tree114)
def tree116 : Cache := (r 37522704881 9 tree112 tree115)
def tree117 : Cache := (r 115124336641 1291 (r 101938900897 70 (r 100931600383 274 (r 100931442641 7 (l 100930830337 1097) .nil) (l 100931731409 8200)) (r 102691306507 7 (l 102680748031 14) (l 102741573631 14))) (r 137422045183 267 (r 133143444991 10 (l 133125445891 8) (l 136364134561 4210707)) (r 137437872127 262157 (l 137437511683 271) (l 150017671121 6))))
def tree118 : Cache := (r 190562212637 8 (r 156765857719 7 (r 156749220769 10 (r 151934205823 4109 (l 151915079713 10) .nil) (l 156764809219 11)) (r 171937070821 5 (l 156766306231 74) (l 172381698343 9))) (r 227154757033 11 (r 205481530561 12 (l 204342616117 77) (l 220406516479 263)) (r 266286886903 271 (l 266286886783 65547) (l 272729642881 4104))))
def tree119 : Cache := (r 150747219841 7 tree117 tree118)
def tree120 : Cache := (r 591394077091 8 (r 313532612461 77 (r 274842779647 15 (r 274841862403 8 (l 272730423169 8) .nil) (l 303867832321 270)) (r 446306150401 4361 (l 403725631489 7) (l 549683986633 12))) (r 626993323393 12 (r 607736133349 8 (l 607735085059 65803) (l 607737872101 1035)) (r 627065224921 16395 (l 627056097313 6) (l 796243913251 1034))))
def tree121 : Cache := (r 4861879631899 6 (r 2429851478083 4107 (r 1864768317493 10 (r 1642959192031 74 (l 1375496567983 9) .nil) (l 2199006445567 7)) (r 3270080724991 1310800 (l 2430636114523 9) (l 3285918384061 272))) (r 9417541580809 7 (r 5015603216383 14 (l 4861880680471 328) (l 8796067856383 8)) (r 19444016824321 6 (l 17038077079579 1038) (l 35177827944451 13))))
def tree122 : Cache := (r 1254122061823 12 tree120 tree121)
def tree123 : Cache := (r 272729643007 262159 tree119 tree122)
def tree124 : Cache := (r 100913249791 269 tree116 tree123)
def tree125 : Cache := (r 19441591993 17 tree109 tree124)
def tree126 : Cache := (r 3191840231 141 tree94 tree125)
def tree127 : Cache := (r 217923301 262160 tree63 tree126)
def table := tree127


def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_node {d hi : Nat} {ps : List Nat} {l r : Cache}
    (ok : (0 < d && ps == scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) :
    validate (.node d hi ps l r) = true := by
  simp only [validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified1 : validate tree1 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified2 : validate tree2 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified3 : validate tree3 = true := (checked_node (by decide +kernel) verified1 verified2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified4 : validate tree4 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified5 : validate tree5 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified6 : validate tree6 = true := (checked_node (by decide +kernel) verified4 verified5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified7 : validate tree7 = true := (checked_node (by decide +kernel) verified3 verified6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified8 : validate tree8 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified9 : validate tree9 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified10 : validate tree10 = true := (checked_node (by decide +kernel) verified8 verified9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified11 : validate tree11 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified12 : validate tree12 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified13 : validate tree13 = true := (checked_node (by decide +kernel) verified11 verified12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified14 : validate tree14 = true := (checked_node (by decide +kernel) verified10 verified13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified15 : validate tree15 = true := (checked_node (by decide +kernel) verified7 verified14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified16 : validate tree16 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified17 : validate tree17 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified18 : validate tree18 = true := (checked_node (by decide +kernel) verified16 verified17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified19 : validate tree19 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified20 : validate tree20 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified21 : validate tree21 = true := (checked_node (by decide +kernel) verified19 verified20)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified22 : validate tree22 = true := (checked_node (by decide +kernel) verified18 verified21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified23 : validate tree23 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified24 : validate tree24 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified25 : validate tree25 = true := (checked_node (by decide +kernel) verified23 verified24)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified26 : validate tree26 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified27 : validate tree27 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified28 : validate tree28 = true := (checked_node (by decide +kernel) verified26 verified27)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified29 : validate tree29 = true := (checked_node (by decide +kernel) verified25 verified28)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified30 : validate tree30 = true := (checked_node (by decide +kernel) verified22 verified29)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified31 : validate tree31 = true := (checked_node (by decide +kernel) verified15 verified30)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified32 : validate tree32 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified33 : validate tree33 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified34 : validate tree34 = true := (checked_node (by decide +kernel) verified32 verified33)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified35 : validate tree35 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified36 : validate tree36 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified37 : validate tree37 = true := (checked_node (by decide +kernel) verified35 verified36)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified38 : validate tree38 = true := (checked_node (by decide +kernel) verified34 verified37)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified39 : validate tree39 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified40 : validate tree40 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified41 : validate tree41 = true := (checked_node (by decide +kernel) verified39 verified40)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified42 : validate tree42 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified43 : validate tree43 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified44 : validate tree44 = true := (checked_node (by decide +kernel) verified42 verified43)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified45 : validate tree45 = true := (checked_node (by decide +kernel) verified41 verified44)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified46 : validate tree46 = true := (checked_node (by decide +kernel) verified38 verified45)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified47 : validate tree47 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified48 : validate tree48 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified49 : validate tree49 = true := (checked_node (by decide +kernel) verified47 verified48)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified50 : validate tree50 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified51 : validate tree51 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified52 : validate tree52 = true := (checked_node (by decide +kernel) verified50 verified51)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified53 : validate tree53 = true := (checked_node (by decide +kernel) verified49 verified52)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified54 : validate tree54 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified55 : validate tree55 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified56 : validate tree56 = true := (checked_node (by decide +kernel) verified54 verified55)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified57 : validate tree57 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified58 : validate tree58 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified59 : validate tree59 = true := (checked_node (by decide +kernel) verified57 verified58)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified60 : validate tree60 = true := (checked_node (by decide +kernel) verified56 verified59)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified61 : validate tree61 = true := (checked_node (by decide +kernel) verified53 verified60)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified62 : validate tree62 = true := (checked_node (by decide +kernel) verified46 verified61)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified63 : validate tree63 = true := (checked_node (by decide +kernel) verified31 verified62)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified64 : validate tree64 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified65 : validate tree65 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified66 : validate tree66 = true := (checked_node (by decide +kernel) verified64 verified65)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified67 : validate tree67 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified68 : validate tree68 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified69 : validate tree69 = true := (checked_node (by decide +kernel) verified67 verified68)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified70 : validate tree70 = true := (checked_node (by decide +kernel) verified66 verified69)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified71 : validate tree71 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified72 : validate tree72 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified73 : validate tree73 = true := (checked_node (by decide +kernel) verified71 verified72)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified74 : validate tree74 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified75 : validate tree75 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified76 : validate tree76 = true := (checked_node (by decide +kernel) verified74 verified75)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified77 : validate tree77 = true := (checked_node (by decide +kernel) verified73 verified76)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified78 : validate tree78 = true := (checked_node (by decide +kernel) verified70 verified77)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified79 : validate tree79 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified80 : validate tree80 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified81 : validate tree81 = true := (checked_node (by decide +kernel) verified79 verified80)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified82 : validate tree82 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified83 : validate tree83 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified84 : validate tree84 = true := (checked_node (by decide +kernel) verified82 verified83)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified85 : validate tree85 = true := (checked_node (by decide +kernel) verified81 verified84)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified86 : validate tree86 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified87 : validate tree87 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified88 : validate tree88 = true := (checked_node (by decide +kernel) verified86 verified87)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified89 : validate tree89 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified90 : validate tree90 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified91 : validate tree91 = true := (checked_node (by decide +kernel) verified89 verified90)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified92 : validate tree92 = true := (checked_node (by decide +kernel) verified88 verified91)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified93 : validate tree93 = true := (checked_node (by decide +kernel) verified85 verified92)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified94 : validate tree94 = true := (checked_node (by decide +kernel) verified78 verified93)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified95 : validate tree95 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified96 : validate tree96 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified97 : validate tree97 = true := (checked_node (by decide +kernel) verified95 verified96)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified98 : validate tree98 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified99 : validate tree99 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified100 : validate tree100 = true := (checked_node (by decide +kernel) verified98 verified99)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified101 : validate tree101 = true := (checked_node (by decide +kernel) verified97 verified100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified102 : validate tree102 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified103 : validate tree103 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified104 : validate tree104 = true := (checked_node (by decide +kernel) verified102 verified103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified105 : validate tree105 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified106 : validate tree106 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified107 : validate tree107 = true := (checked_node (by decide +kernel) verified105 verified106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified108 : validate tree108 = true := (checked_node (by decide +kernel) verified104 verified107)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified109 : validate tree109 = true := (checked_node (by decide +kernel) verified101 verified108)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified110 : validate tree110 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified111 : validate tree111 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified112 : validate tree112 = true := (checked_node (by decide +kernel) verified110 verified111)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified113 : validate tree113 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified114 : validate tree114 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified115 : validate tree115 = true := (checked_node (by decide +kernel) verified113 verified114)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified116 : validate tree116 = true := (checked_node (by decide +kernel) verified112 verified115)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified117 : validate tree117 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified118 : validate tree118 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified119 : validate tree119 = true := (checked_node (by decide +kernel) verified117 verified118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified120 : validate tree120 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified121 : validate tree121 = true := (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified122 : validate tree122 = true := (checked_node (by decide +kernel) verified120 verified121)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified123 : validate tree123 = true := (checked_node (by decide +kernel) verified119 verified122)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified124 : validate tree124 = true := (checked_node (by decide +kernel) verified116 verified123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified125 : validate tree125 = true := (checked_node (by decide +kernel) verified109 verified124)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified126 : validate tree126 = true := (checked_node (by decide +kernel) verified94 verified125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified127 : validate tree127 = true := (checked_node (by decide +kernel) verified63 verified126)
theorem all_checked : validate table = true := verified127


namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]


end OMA.ResidualRows

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/


namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-- A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
            (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks


namespace OMA.FirstThree283
open Finset ElevenCensusReplay ElevenGuidedFullChunks ElevenPartitionBridge ElevenReplaySound
/- Certificates for the one-double and two-single cases. A reference is
accepted only when its entire replay point agrees with a proved point. -/
private def x0 : Box := ⟨(80,⟨[31,47,73,127,283],[2],8841952981413,44,284⟩),unpack 5 0x15f854c4007eb40d06a4101080d20⟩
private def x1 : Box := ⟨(79,⟨[31,73,127,283,563],[1],35305103039259,46,564⟩),unpack 9 0x629fe63eeaa509f05f0b2002f86b41902f87bd6c1a2e25f52100be2c8005f164010a2002f86b20⟩
private def x2 : Box := ⟨(79,⟨[47,73,127,283,743],[1],70640549088063,47,744⟩),unpack 7 0x621486e233e2bf521a40fc31eb4000fc590007e2c802144010a20⟩
private def x3 : Box := ⟨(79,⟨[31,73,127,283,751],[1,1],141283121043429,48,752⟩),unpack 15 0x1c435220c15119b4467d486928c7ad0061d52080d2001a4008a200c2a2019f3115fa984c3a510816403112fa904041ae26fe6a40⟩
private def x4 : Box := ⟨(79,⟨[31,47,73,283,761],[1],17660698737153,45,762⟩),unpack 2 0xc1520e847fca40⟩
private def x5 : Box := ⟨(79,⟨[47,73,127,283,991],[1,1],282657271115493,49,992⟩),unpack 1 0xcf988a40⟩
private def x6 : Box := ⟨(79,⟨[47,73,127,283,1487],[1],141376172939367,48,1488⟩),unpack 1 0x188a40⟩
private def x7 : Box := ⟨(79,⟨[31,47,73,283,1523],[1],35344604699979,46,1524⟩),unpack 1 0x10a20⟩
private def x8 : Box := ⟨(79,⟨[31,47,73,127,1697],[1],17673491412789,45,1698⟩),unpack 1 0x20⟩
private def x9 : Box := ⟨(70,⟨[127,283,563,48991,149503,253951,262111,4194271],[],10633825977586989694318663310414473153,124,4194272⟩),unpack 60 0x23e902f8c791420bf0529f18f8b18157162101b88420e704018f033f72f61083084506f4023f0bf03de2feb14208f8905f450d60be13183101c44021011c42914790010810803f4914150c79363df18103f2c918f8a08496e3020162c00ff02c50c204081607e04c8020408816e5160051e4207e136f61015e8002bc8920af41141140483fc2c50120be0f41141e826387308084104081617e15e801fe3be0be05fc2fe2c209f11f05f0f6008f811df98a12c1bf85f82fc68851cf601426284e607208c43b9043112f9e18033ee06e410c2bc84b3356280018f11f58a084f9278c7811f05f8c080fee43d8017e5077ee30201624411f2ff017e0bf181017c47c3d0063c47cd7c05f82fc60520be0f40⟩
private def x10 : Box := ⟨(69,⟨[127,563,8191,48991,149503,253951,524287,579583,4194271],[],356812055762589144098652852066526858649583091,149,4194272⟩),unpack 79 0x1df48c7847ca9a1847c902fa2840be0228205ac5000bf288a0805f08a0840810047d205f0c7927ce0c47c7bc03336300abe5670601878c7cce88024f959b0001810802cc8041f0dbc63c7be67881af855f36b3a000b121011f1534002d6284053d00077ca18f9a0002702100b33400063c7bd66c40262c001624400b88407182000959a00a099a0b8031f336100b334150abc9127ce0402c50160959a081fdc8134125422c2a09f045082038102407e09902c17c133820bf281341017c112100be02fd340240b340017c2463e684016e6841df0c78199d01278ef863c0cce0002dcd040c78199a0a4509a08a171a1003020517f4847c3de61f38108f85f805f0c7cd0805f04cd08242cd0001664320be584d04047d48c1002f8891940890140890ac811204805f134000bf1161002f9141080910017e0be1734100be13341b0bf017c63c4d04a0bfa5142101041010ad81160011f2a28206208231eb02fc77d1c0⟩
private def x11 : Box := ⟨(66,⟨[127,283,563,149503,1048447,1048573,4194271,8126431,25083391],[],730750838083112038396883671348171313888998625053,160,25083392⟩),unpack 75 0x14f85f80f78bfacd082fe120be9a1ac17c31e6de4ce90c0a8918c151420481fa2400901fa640307f8a8a0801fac27d340183fc2a680a43e07bc99b2240fc1121149228213e0a448402c4854128a08058a007bc0c78b3430c7aac27c4d0031eab04f849f54006112210149a202549a000b3140015e400162402af1bf063c59a11607e1ef15f1b7987d60016b84bf24102863ee6802af1bf031e2d584169c63e3ff4410283df35401ef10f8c3c31f31c39507f8f7857d1612813f61ef8c09821042005c40103984042b207e0016b122063c24fb58c081207e990031e127ad670005ac48418f0df8abed674029218f8b0d82be262c4016244482c50418f5249b012059a00058909207f8b340482fac6fc8b10a49142061cc4022010008004201204031e0df96d1a1584a30202a242242a6802927a08c7837e524f7c0ac25f020210a26240b0bf0c78b1400ff23f05f1b782fe17f36104f8bf82f87bed1a0⟩
private def x12 : Box := ⟨(68,⟨[127,283,563,48991,149503,253951,1048447,1048573,4194271],[],44601498848797585691046394322814801884787613,146,4194272⟩),unpack 81 0x11f240be31e4d082fc0a53e31f363063d4266c6e00fc18f8a11c03f063e2c218a5cd054098a0824b122016e2c0a04c50400c0841528a08080e00fc18f9b0157923c13e79e49e31f1c34893cb661f182092bd002c13eb1a01813888914f210a07fcc50409589012151200f7807e5c5041ef00fc49f73601255e166c20262c201624200b34000f98788f808efccd8831e2af4ef02fc17e7442a463c8b080731008004202031f48c78524f9b10cfb8a31e4584e208910e2922820c55cd864086fc31f3a1281734114133220059a00a1733610029100e2493400cf8a5c50449fa0f7a63021c2c4840f7b863cb36012780c788facd0427cabc7bcc3c08f82fce04b918f162823de95b11410c79527b0920f62120c7bf04147a0831e2ae340143c8414450017e283bf738100599105fd07c49e91e0bf05f9c080be2fe91ef4584047caf61005f1e44900be7a080812017c8a00f78bfa3f95780bf05f9c0a417c77ec93c8b08a17f93d8463c08fa8f7be04017c7911202fdbd0402c6009017d7140⟩
private def x13 : Box := ⟨(70,⟨[127,283,563,48991,131071,149503,253951,524287,1048447],[],696899250283484282822540503152678015515647,140,1048448⟩),unpack 61 0x1a03f4847e6845817ea18f9a2007c480be89085f807f82f8efc60418f00fc17f1801202fdc4882fc63c07f962c4501c5854098a1091ef162c2143fc45840a44880a450005268052463c8b0a8491420291210c0a042144c5806024904706291080ab99080a99b080808fc5fe401fbc60823e17ea1142902fac4501417e59161303a0c562128b116407f8f7c600b255e03fc7be740103408410349005038a0a8131222847c4c504482fd8f7a2c5604f8a8a0016d16201512318f9054600a027c8908007e8a08480fee3405013e0ff4d04003f26821203f5ce8003418401408402a64007f231e23e1ef22c0b1413e8a08bfac7bca09f8d04818f11f526c01ef708fd417f36123f5885fe49a1077d2211f4580485890c9878efac2feb1a0⟩
private def x14 : Box := ⟨(71,⟨[127,283,563,48991,131071,149503,253951,262111],[],332307141028394285019742767875355553,119,262112⟩),unpack 41 0x5224801f2405f3c842fc07f82f8efbe0400fc17ef802405fb79105f8c781fe57a1140dec2a0979100af6100dc8200b880a07b0a80df42504c505407a0802e2023f17f900fddf0411f0bf50f42902f83d01417e0f61301cc2a03c8540790804e2115f2927b085c1b880506f41501e44508f92f41120be3d88027112ca4bd84512f802c597a0050fa15013e3c800fe463c47c3d816504f9e822feb2827df4120c788fa9160⟩
private def x15 : Box := ⟨(71,⟨[31,127,283,563,48991,131071,149503,524221],[],81129837809764431685447406170723,107,524222⟩),unpack 78 0x13e0b122b045fe41ef9b20cf80ff05f97c09c03f1be8803908040021081020041c820b27a011fc823ea0c7cd8817e03bef16200b1225058c7c50801408005791144dbd812058a0000bef21b04bd040ad42010008404002f811f98a0802e20b029c590a0771439028c7c584020c202000b14100b1210059a0002e23b02bd8120af41011008004007f207b0241463e28417f506fa01ef17f0198b080589081fac2fc22822417c450463c905f1180482bd04506f41281e4200b88093e41c6382284c484950f41141e4205f127901405f912154823e7b02427f11f5450547be411f18f7d092017de84283c84040143c843072080be0f214817c22c0a18bfd87be2c43bea08fc863e2c20bf00be790b805cc402bc80602e2114348004ce41009c42a017ed40⟩
private def x16 : Box := ⟨(72,⟨[127,283,563,8191,48991,131071,149503,253951],[],10384637776222965036174418516075393,114,253952⟩),unpack 76 0x67c6176c1100be01f808fc48e418f11f293430bf00beb2ff18f9b10017f59a000a47f334229f018eface84018f4ce0a40ab9a10285f97340051121002fca34001624200b34000c77d6682b005f82fcd8850450440710940890020820140ff0bf22c001fe0be98a12401f914102f82624402f83d0005f0b99c02c09f162823be900fcf16105f942282a0bf0450400c08401664120f78bf94c3e34223e02fca8a102fc02f9ec005f09b8a080b31410bfd8958a10079081f863c47e47b004f8f78bfd858b02813e47f617f8e028cf827cb0bfcd89620bfa493e68603f24437e23e8c08b615f0bf458417c027c8a088f82fc82280918f0f788f9534154863c47c3de6df36108f8905f26840905f0c7cd842ff18f2973c1023e07be66c604aa68202018f017c9b4d8ca04480a095d50804202205f1ef04c5816408a000599a080959d08081202cd0463d216b3a000bf1624200bf1668008f957a417c3df3a000f803f0890a8c78cf827ca7ed1a0⟩
private def x17 : Box := ⟨(70,⟨[73,127,283,563,48991,131071,262111,507901,524287],[],170141734741482998718312835943692952251,128,524288⟩),unpack 69 0x1409f02fe3ff342b007e926825023f231e49f34211f00bf50f7cd080be098a08bf817c93c7bc98d01b782f848c7dce0455e0f2b362093c1a957cd0831e23eb2134202ae2c80162840017e2c0000bf360010808002c50d2058b0063c0b1412c00bf3800c780b34001318100b1410059b01617ea31e450031e23f215342149228602a2c6020101022003020001910008804002002ae304016244006042016282012040003221024b34100a990001811001820000c9000ab8a0863c13181003021120b3402417d60f7ce09404cd0ca04cd01602cd085011f4d500011f1ef59d02c02d504008f927ad6802a418f9d08c78099b124059a10a047c9a00a023e18faa0002cc84b016a80015321047e431e2ce005057c2fee3005027c77c23f180⟩
private def x18 : Box := ⟨(61,⟨[73,127,48991,524221,1048573,4636663,33554167,260045791,295174141],[],766247771517496991321724118306107895897935366451721891,180,295174142⟩),unpack 88 0x1741223f3641883a48a02fc2c508017c98a0050f7a6340047d218f59a1802f931410916280017e5268416017e68000be22c0054dcd0402c484063c58c001df2d3b563005f1334201ef5966801c240882817e8a1014f200902fa2c00c7ad9314216b22fef60169545041ef5caa34000be0a92836f1ef2817f560005f49360002f817f342018324001102116b217f8a00017c4d5040c148845ac89a084949a096289b08504c82402f84d0004be18d18c016644006040009e442092c500341ff1940802cc840a4480015521503deb4cd8018f093d65340040910a921278c7a6c05703de17f1a20c42086023e0e684005f02fe68202204259648b00681940808048a890010e2151218f7a00620921090af3200210215120c7c5003dee0a17f3622c4127caac6063c1ef591ffab0010284561218f59a0a42ad3c1002fcb342010000be4d8144849e31e4bf560020722152af2461f63df36004253620269a502016240049b8b007bdc0a17f5610412ab101031f233f58100599001137360⟩
private def x19 : Box := ⟨(64,⟨[73,127,563,524221,1048573,4194271,4636663,8126431,25083391],[],2923003290328857070885999454445487202746871421829,162,25083392⟩),unpack 69 0x5f852d38570153259028c7a6862a564d0405f8b71602cac7a05aa40c7a68452c7be48fe342006040548abd661f3c0081042010a84912102c88fc580042a122642014e6c20686502003221003020084a244083410402a640084a68070d149047063c531fac01c031eaaa00148b1808002c48000c08820381024059a0014f420110080040603a04207108a0890017c0c7a538202af928ffcf0c02c5824054d10a04480204080a0264200bf5b4c880598a04808fa8c7c600a01ea4200bf55ed508054cd024047d431f380029e3400162c2600c10c20710040e204847e18f2af59c000c78a9a10049eb1819016286103710040dc4050132114b924f4e002c54d8561433f1a0⟩
private def x20 : Box := ⟨(64,⟨[73,127,563,48991,524221,1048573,4636663,8126431,33554167],[],45671926871051664722781439067143487665218988333,156,33554168⟩),unpack 45 0x15782f8f7a17831e79f336201ef536f92af9d084ad493e6c402a668049e1e7aa6c7be78218f05b8a09208fd62c2002fbd89491ac002bd01659063d3432bf494b4e0c03e3020c40820840c0c080180c8801040840824801ff2451df9a10e093e63440c18f58c10185c40015320021c42022080694b4e043947bf638055f22969b12c291a20410201411420a116105133200a09b0093d431e4a7020c7836f58e08513143055be040b73140051ec20511f98a004859a0802cc8092d9160⟩
private def x21 : Box := ⟨(66,⟨[73,127,563,48991,253951,524221,1048573,4194271,4636663],[],178405991610790856407524542640819615176827909,148,4636664⟩),unpack 71 0x3cf11f2417c63c3df3a205f2af030c7cd9007e01f02fd826682a2c924f9d100599a200599b180389000f794f34001ef14f540027c1628400fc3de31ef140007e1ef0c7bcd000ff0599b0803f127a5b54003fc0b356000b12300b142005c4000b320010803f0890013e059a0017ec253229031e166c41bf122ce8809f0f7831eb3800099b101c70810108031910002cc8400b54010f92157ace8809f04588044020010008404244002e66c424f07bc31f31c1010802cc80016642012b54009f02fd893c1ef9d0002cd0c01664000b321077c91668202fc1664600be2244005f2280005f134000bf0b341002f8c7a55610061a10005f82d500300c884a47eb1336103bf22af2ce8405f82cc8c017c448800bf28a00017d29a0005f859a08017d2baa0802aa40017e0b540⟩
private def x22 : Box := ⟨(71,⟨[73,127,283,563,48991,131071,253951,524221],[],324520244008223929251053320074853,109,524222⟩),unpack 72 0x1ff0ff00fc63e62c2a19f09f02fe4bf342b340fd24d080a11f8a105fac017e28205ac508057900054d045044840598a08058908915e800017e242a02242e287a08c0e61041c82d0878300108fc8f7a6862fe2c2fd449f34308f8905f18f8b082f808a184a91820114823e518f7a00082c00bf8b104081000181092005f990582f831e4c5002399041012282514200b142005020005020016628200604218f06fd6b180010040810040488003ea23e02fc63c3df3410bf85f805f5cd8405f04cd0401668200b320011bf0bf18f8b0848af82fdc50417c027c8a185031f1610a0c7dc58405790017c08910c788fa84c50145fd22e2823fe11f5491810cf85f8a46047148a1030e815123d01c308308088108608920017c63c3de09f470058c785fa893e6832a9e0c788fa893e7801c0fc0bf8908308f817e2823be0c47c0bf180⟩
private def x23 : Box := ⟨(73,⟨[73,127,283,563,8191,48991,131071,253951],[],5070657830707587457380337195063,103,253952⟩),unpack 77 0x37ed04fae2c4003f4c50c0ff00fc63e62c404f817f58a1127807e908f8cfcd04585f8c7833440bf6cf017ec49e31f3c200a73420efa8591fce1411f058b1004e200059908482f9141029141010047c0a99280be08a0017e15e86017c6a0005f0f41010005f08b0808005f0448802fa5716000be4ae6c008f828c7cd0402f879e18f9ab1001ef2d50000a44008f81463ea8002f805fc48802f80bf8a08002fcd040437207bc5fd62c0017c02fe68008f897b100bf1b0200be6908017cf40017e2bc8402fc58a0017e023f16100be02fe24200be02fe6802ff0c7802fce000598b105f83de28c7c580c028112415e420a3e0404402000302003f90c78b8a0007f82fa62825813e0befa10109c21c82903d84507908508a000af82fcdc505200fc8a10bf96422c028224322d88b00017d3732150b0bf4502c03f2512001f807e43fe1fe0b3411ef90ff87f9afa93be7401c07e98a08c786fd07de40fca9f3c0⟩
private def x24 : Box := ⟨(74,⟨[73,127,283,563,8191,48991,63487],[],9671471815833447938133961,84,63488⟩),unpack 85 0x380fc63e5ec60a53f2f611df031e23eaf4302f835084144006620829a422d47a0829a802be23e05f82fb50413e0be2d000fc47c05f9ec402f96d41b096b094935086e09c440200102545e000fc2fc3500023eaf43005febc807bc282ff6282033eb58b10127847ce28c4831ea3df144d02bd0860af63003020010808004202018162c4021010008404002bd08057b0808002c58016af6102cbd08042283c800598a00a59278c7c584296f6002f8c7824f98a138a0c7bd88207300425e449057a08a41ec2146a080816058a08a411620a1e820200a1e820138804831eb1410a58c7c585628f8008308003c880fc23f2127be0402fc9ac2020508f92d40005f8bd0057ca7c047ce2c002bc504002fc484287a04829e41208450ad4251424a83d845908f9e821417f6f40918f514fd8dbe30090423ef80⟩
private def x25 : Box := ⟨(74,⟨[31,283,563,8191,48991,74167],[],37779272469088337035561,76,74168⟩),unpack 83 0xe09f358c0fc07908423f224f7d085f80bf63c840be06f61015e8202be5791480be3504a24f602847c63cd82005f5908017dac0017c6912453506401f9a40b017e4f4070c07ed630866100133109417f49f429047d4f601036109411f96b0280f225183c88b10bfcbe08027caf212403f3d0463d224f03f3f00918f08fabd8447c017e5e8605f03d0417c07a18891e8410640880b58a084f80b141040e040284c5807bc49127be800be23e18f1f03202f8790a405f5a2c0e334e411efb0bf063cfc0002fcbd847685c82003f3d041c6e41501e42509450023e55e2df05f97d00211f4bd84b05f95e82a02fd6f6102f81e820be247a19817c1e8402292967a0280f400114945a280a0b450011f28f429017c3c89202f8f41141161101020480be228005f83d8402f87909205f114018f08f8a7a0ac2fc1ec2482f87909720be22812ae0c79ec002621001f9a82a0bfc8f60501e432a2cf60⟩
private def x26 : Box := ⟨(74,⟨[31,73,563,8191,48991,71881],[],9444814067421874885213,74,71882⟩),unpack 43 0x749ac807e2c7908f7851ec00215126a038656b184934800998c46027100084017d640a607a10218442817ed210905f6910482fb5840400bf14d41017c350402f8d2150350404c22053484007e790802e210108a437000a790002f9a42a585f9b00a307908249e42017ea790a9617e31e3def410bf920bf6f61054be0401710029a440a6a09811c42a018f7c094b1f8120efa8f80⟩
private def x27 : Box := ⟨(73,⟨[283,563,1531,8191,63487,74167,131071],[],316914566394635819190443698867,99,131072⟩),unpack 84 0x188f80fde8603f12790027c05f1e460ff0a7a1003f2de8201b906c12f8005f093d0242be15142009f28f7c68017c128b0815f0c6fe280a097a100ff15e8017e057a080af4124f18f0df86f60915f0447c7bd16118f50ff017e8a0ac13e02f8c7c5085098a1833ed060842807fc50a4003f8a180c3020280e28404d8cd0140448560b314100502201000af402807341500990ac0b334100291100249000b58a00009f8b0893c1ef2af04fc701407f931220ff50f78c784f93fbe00a18fb09f228231e4a837f1425940afc58aca013f1632a43c5866c511612811404ac01fc588047391080919b08013920c8059b00a2ce2c2a0230095801fcd8450b39b0a8069c01201ff1810a027e2820a027e6c03df6282bf1610c7c807fc604b5013f14116a027e6c031e03fc58b005f80b14100b14124f18f06fc38b02463c0fc5c5045b1314111f122c50417e297141017e422820a22421409f4484a11f08b1002f88911215120002f89a04805f11420410204805f1360⟩
private def x28 : Box := ⟨(74,⟨[73,127,283,563,1531,8191,63487,131071],[],39614854922602622186614040371,96,131072⟩),unpack 64 0x81fe18f8b107027d1420301fa284027c03fb8a1003f023f122054ae682007e729f19f9d180623f1a0002fe7342000bf1605007be6686026380602082102042081a48033e00c1043de058c0002704190017e24207f600bf8c0049463e28636f0598c081671434d857a00afd8f7837c001fcd8228403f9b0f60903fb18f0fa0001f9e4001fe598b080af405013eb0bfcd8522ca3df3431e7816670202ce686918f058a00afd8f781c6000fe6c09a100fe6c22c1207f631e1180000fd12104102036f00ff2ccd8831e0b39e1804e724009f28228401cc2a03c8402c48007e07b100840a989000730a80f2003f48063e704010400a118101080148803de058b0582be31ef03f4e81437e17f24f0ff46806827d714150df81fe49e31f180⟩
private def x29 : Box := ⟨(75,⟨[31,73,127,283,563,8191,48991],[],4722472731281000615593,73,48992⟩),unpack 69 0x857c3deef4705f8e18f96c1a45fca3d045fd447d224f7a082fc0bed6a0815a84260c200100c13084917f5350402fc9a8416ad4103fb017ed4101fc8bc002b4800ad220956a08c7a477d47a02849e8204610802f85fb60013e07f067c1fe18f38b1b46119f410c0be07f807e31e8a100fd40ff0c7877e66c2b02ff219a1921499105fca05fa242e00c1900f78eb181005c800162401038806018108a0f200efa817e49eb9a082fe017d3341017e063de6c200be4dcd0423e482f91802408f8c5045017e890a8c7a411f7d02c117f948f1ef9d0586fc603f24f4d8003e013eb18a1087c09f58c586c00fd29a087fc801fbd0063c4feb09f06700083fc7b0a9a0ff3d8433e027edec4013721000fcf4150047e282b605fe51611405fbc86ca02fdf0121607e8b0004dc83219f2c0fd16090857c3def80⟩
private def x30 : Box := ⟨(75,⟨[73,127,283,563,1531,8191,63487],[],302239663408401722628301,79,63488⟩),unpack 40 0x3c86fcaf831c36220311f2bd0c07f648f7bd8013e02f8f2102308428d41103081404488a1fe02fde82a18f0ff1ef05fbf0404710828f41101c412a2be08f91400623e31ed8200b0840ad2100b10004c22005f96a05802fcbd003a5b0205691015a8320a790280f41083081417f5b58070d88603f0e09f6c0800fda841207ed613013881407a0a80f21015e80a0bf83fdac001f⟩
private def x31 : Box := ⟨(76,⟨[31,73,127,283,563,1531,8191],[],147580285186895796013,68,8192⟩),unpack 82 0x1b215de8c03f00f9e456b103a531686e6310418456152f2111f9057a082fd45bd0405f07a0804e20504fac63da80304c2204f80be690013e02f9e4201fa56f4124f00fd36fa006520a9631eb800d418f7b0867c3a1ff730818e41013e5bd84086e21003f2624209545045fc254afe300750f79b58811ce430cf874731018e42061390c609dc400c2ee415013e5c585600fd3141481bfb58a082f826e342016305202c58000c1040420209d03fc23df18006d398408710a809f0c7a280a1c5fcf61519f0af847c93df4203fc17e31ef81061388463c04f817ee28202bf258b00159ec2a356f41519f0af96f8101fe93e0404f8af415013e2282003f3c84062e210104820c7bd803058c2046208873106541ac0750df9b58411ce42020ff3d854683fdec2a33e15f03fdf0203fc31e13ef81013e01fbd05404f88a0c801f91212815f4c5842fc058a0d8057c62812082bef606c89fcaf180⟩
private def x32 : Box := ⟨(76,⟨[73,283,383,2251,7873],[],36037689524719567,56,7874⟩),unpack 60 0x1c55a094ec6a1041df0ff6b2002f9a8401610a923501419a8220610020bf35094585f9f045037b08385cc20617108b15e820a3f0640da10830816c9d3d04914f20002fb485646b504525a82494d800c1621000fda8402102b481407a080af20b0c03f7c00df9c17f09f7b0802fc0fde840ff017e07ef41507f863c17e8b0ad896c509404f8c7ae2c2054c48858c78f7abd04164f6201308404012ad40063d656f4116b2d402453c48423ea0714102fc062820c785fac31a090af87bc23e07f1a00ab6a1051bfb6b0a815f96a11415f96b0803fd5ec2009f3d04107114807e5a281201f96f602815f97a058a43e31ed60⟩
private def x33 : Box := ⟨(71,⟨[127,283,383,8191,9343,18013,63463],[],309493815886938909545470537,89,63464⟩),unpack 81 0x51857cf4301d631805884020501e82a03d040421497a00af8188fbe84005f791027c017dec1609f005f8b08e6060800623ed6100b08800bed2050c7927817ef80017398857c1c27d16204f8108fc50947bc27c0abc47e704581f831e09f9a0852512058c781f824f0bf9b0964099102f8121ff342031e0f7981fcd087bc92c0bf3429b0518f8a10a0f6100e6101016411410a2e2c200e0c201624200b3600c78a911f8b08f7d8285fc58431f200bf141242e2852287b09408900513141051334009581fc68001ef509f9b08f782c45fe6c202a2429b1ef15ec231eb23de1ec25247a18080040052282020b1427c4505201f88908c794262c2500ff0bf8a08a01fe17f360901f822429b03f08a09642e28217e2844840be009f8a09278c78481fc6001fe013e8c0827c00fd141504f8047e6833603f017f9a0942be0abc2fe7420be0027e6820162400e13e7a08027cf61009c8321ef007e8c00083fd1410704fa282a1bf05fc3fd160⟩
private def x34 : Box := ⟨(73,⟨[73,127,283,383,7933,9007,16381],[],302275495151398198217413,79,16382⟩),unpack 83 0x123deb57a09279463d255ef41486fc2bed62140ff6a10e04fb50827c10f22b03f241ff8a0941b12205f01e2c4006088006101200c600040a03d0000c18400c108040a03d0015f0af1410f787f81c684b03f07162021c4201c8402001094017f1405243d85448f60903f2c7a0ca8af8b7c088fa84bf06c2fc15f0031e180fdb02fa08e4148a3c8418f165ec200b900d1cdc821c17e07ef4150af9c17e8a08c792783fc605f8b0a407e112216c945081498918a49142015121144a2800522420120402813e45082040856148a12408c08a08a08504d809045842845041426800903f45040a44854959141054a2c202a282022010800c8800405013e450820408831e95077e2c23de9047c8d105017f162000bf1400005f9a005017f141063ca0bf2700a49f218fb228018f524f1efb09f468024a8909878bf8f7a4b71c0b48c781f893c67e340281fed41067d42be1fef60⟩
private def x35 : Box := ⟨(77,⟨[31,73,127,283,563,1531],[],18017370917701843,55,1532⟩),unpack 77 0x241ef5b6a22c37f2b6201feab4201082410004fdb58413e581fb58403f0790811f953d042fc05f59e8405f18f093cdf4211f287b0817c0f22482f83d041537140482f8228005f127a081447de82002fbc840fc63c47c3de0bf7b0242beab41141fe31ed610af847c13ed61027d607eda1b00fd27a0007c31e5be519f6b29855a0d886fe56c21320845248412425124228b4006fca6d4501fe56a1808540d40003f5a0a81a82a0690004fb9e820ff0ef80fcdf4231e09f0ef8316100fc23e4fe0bf8c08017cf20055a1021000cc4100b08541fe0de8014d7420310860c61301f8690287f8358038a9040cc41515f11f83fdb8006fcafd4dec058dfa5ac425568237e255b8014b21050ff6a0031e3feabc02e757401ef595b42346c630330880a411bfb05f95a82031eed80019c80053000a90402c60⟩
private def x36 : Box := ⟨(77,⟨[73,127,283,383,563,3967],[],576787060847651543,60,3968⟩),unpack 59 0x44b50863c41ef96b0c815e8207e63f649e18f97b1033eb697a101bf515f3d880671180d88213e005f7a000ddc821fe003f38a0a87f807341901f8132228b26684027c5b8b005f828990803de13eb34258480fe6c32b0c78a49f36148017e284092c484287a002459a085131400240fd3235c8c78a8b048c7d8f7852af9b0a400bf14200b121021c4000b32102102018f1efb24f240fe2c13631e07e1140039ec10003fcd6101b1043fc013ef609390f86fcf6301f946350805d88407372100c0fde84b09f0c780fdf0123de1fe051812827c2282b604f88a093607e22822c8afac93e3020a4c501457c03fdec0021feda01462be47ef6028c2be7a08a31bf15f458003f20579087fc8abc3deaf60⟩
private def x37 : Box := ⟨(78,⟨[31,73,127,283,383,563],[],4507284821345399,53,564⟩),unpack 35 0x386de31e07ed8302f829a463de631e53509a73311403f3ad8522ac8000bed2270ff8b5900a18d21302a41085108a2c841568004f80fcd415027c11f7a0a80de432b6057df003de08f84f9b80003f3c8646fc2be11f03f4581252d0463d2a5a000fd497c24f90ff7a0833e49e18f03f7a0876a1ff7c1b8233e6308c2906562d800c8df9ec2056a0d82b6000c9ac001f⟩
private def x38 : Box := ⟨(72,⟨[47,1531,2971,8191,9343,71881,131071],[],39614376217198716150635898577,96,131072⟩),unpack 53 0x18af2404f82bc8e407f655e1ef1ff8d0007e0f21013eab7a02827c1e8200fc690803f918f6e0057c08fabd0c09f017cf41007f26b0804fab4801fe02fd5e8202bc8863c09f55bd002fcb24f53e800ff017eb1424962c50863c04faae282b00fc31f31a1144ec5894011f8b08005f8908002fcd0002c5002fcab0c7a28205f136f61015e4004f92780be8b080ff953d8037e18bfabd0542be047e6284027c02fc488901f88a10a0ff922801422420bf6128a08a0891480b140003041031040007e114100902105fb124502493c2be08fac58404f80be8a1001fc9ec2009f5790058b1420291200bf0017e24205f136f80b21f0c3beb160⟩
private def x39 : Box := ⟨(69,⟨[47,127,283,8191,9343,131071,195967,524287,760567],[],340283222443647825855587303544279494371,129,760568⟩),unpack 56 0x281fe05fe6686580fc05fcd0c95589a10031e3de33409001fdc504304104172b14302916003f0b918f8b004f816e24209f057b00a099910063c19a04801fda282582c6041528b012005f9a085f8a0990c82f81141281121b02a282b051bf8c02809f047c63e6865802fccd0c007e3de71610c0b900549a9a081463de2c2063c918e0960b160120b32105f8a22800c780fc0bfb9a1090af817e3020be01c5040d1820c81514304abd04054504017106a8b3e00a07a080c410108080b0df80bf338111f2455ed59e00b01f82fe2825c805f8a088f92a224320be07a0940f40013e047d668200fc05fdcd0403fc05f8b082f807140⟩
private def x40 : Box := ⟨(68,⟨[47,127,283,1531,9343,131071,524221,524287,760567],[],170141505755513810417053688485543601293,128,760568⟩),unpack 63 0x3fc17e17f59a1ae400bf342255626845018f1cd06c0a99b11408a10005f8900084018c88020410460410410408408248172007e31f1412826284a0230201204001628200e0c04a82643617e508a0a417c1141141121902a2825007fc60049e03f017f7363031e79e157ace8807bc959a08f78dbca2be0bf4d8848af410a24fb7d080c610108080a908a08297181011001810000c882401fd914109f02bd0407e90f61055bf0090af80bf162b050bfc604002fc5040598920080057910255ec004ac5800598a08061e59b0812b14000b33400bf145c500b005f99a0890599082feca228024f04f817c23e3df3412c07e05fc6047bc90af817e30217f6282ff1c0⟩
private def x41 : Box := ⟨(70,⟨[47,127,283,1531,9343,95071,131071,524221],[],40565026755150692673156985437307,106,524222⟩),unpack 54 0x1bf10bf88fe6304a15f047c3bf334318f027c05f268922c1ef05f9b094924f0c7a6c205b450413eb151401521fe0f7cd01218f1bf36f157acf08013e54c802fc002fcc880be027ed16024f05f30f04f8f7ad3a101512111f01624605f03c8850790c833e53e005044854098a08058a0818502008f816282284dcd0941369a1838b161019624050926c2032c600a098b0052c63e28011f0166809b01f88a08b22e2820a22420bf18f283fc7be30001f013e02f847e682027c6fc0be11f9c0127857c11f2c5043de0ff05f96284b901f88a102889012a2e28217e2844854098c08098c1004fa9e40021010063c13e05f2282480fc7a08525e8217f628f80⟩
private def x42 : Box := ⟨(71,⟨[47,127,283,8191,9343,95071,131071,195967],[],81130103800719024214800888039829,107,195968⟩),unpack 79 0x2be18b144027c08fac5141417e33f1619093d4efa00282fc67e6c320abd4f1a0009f2a2416005f98a1001f8dec20308120589082fd41e8000fc57c0bf8c0283fc05fe6689604f82cd1063e6c07e097e6c436f54957867f674092ac8a0a8247be302004fbe0418c804d80fc6fc4d816c63c13e43e2bf4e881427c4c8059171420284fec504007e38a1008e2030062836031e58a100af43011080e20010020e220a1e4004208018398402f8790802f88a004fa8b0f7c60807e24f81029f82a03c8404003f127b0814f61501e452287b0152114005112102f804fbc504003f38a080181088c7ac4c5055691e821fea31e91ec0901f82682480fc57c3ff1a000f9413e023f3415013e047e682007e2be05fce041427cd9a05a857c0efcce007bc2be196302a31e0ff131422d827c458495171410bf14224123de31e0ff163025b04f87fd1a10a4bd08007e6f610130802fc29df41215f0877ee2825022432507f82ff140⟩
private def x43 : Box := ⟨(73,⟨[47,127,283,2971,8191,9343,48991],[],4835744746320474267948727,83,48992⟩),unpack 75 0xe03f4bd100fc017e31f1410df88f893c0bef610bf02fac7a0c82f835842fd41ac0007e97b18047d5ec605f8eaf41053582411f2af6ac6040b6f60502fc3d00023eaf420017d121585fc7bc0bef8090bf81feaf60917f817f58c0c8c7877c0ff58b080bf01f863e2c01c0fd2f8190217fb8c15a8262c4502244038c109605891837e1fe18f2c50ca098a1828f200ff01628403f0228202001f826284503c81413e0f4000b14109062c2103881609f15e821fe901f8f4104f943d043fc13e51f40b04f94f20141e80596f82cd8047c18f2462c20bf2caf4102f923d0418721050f2148a1fe45800471081489001c304117f07bd218b0847c18f53d040bf691e8414b7b1002e22482bc8120589000ce81005c4200a08002fda5b80b204508505f9d140141e421417e7908017cde82d0172014017f1415002fe2825047c0bf8c00c79df9c07e4ff31a0⟩
private def x44 : Box := ⟨(73,⟨[47,127,283,1531,8191,9343,95071],[],4835792588053655599174807,83,95072⟩),unpack 70 0xd097f87f87bdf043680fd714301f887cc3be07eb8d1007e437e0bf8b3422af90df82fe59c087bc0ff05f9668618f9b01f89b1054927863e7005ac863c9b088f8c7a4a0cfcd05404cd840266c20201278c7827c0be4d8850b0bf9a18144c802fc0b05f9a10495140b05134100b12200b141010814f1400059a0004810d801fca2c20a3d0404402001012a2e284144c486d43de262c2122c50c147b0804e20052e2c4016280022010008014b8b080ce8101080281008f92a0c7c70031e04f817c9a093603f2282164b8a085f82912102fc82282b2898c04a86fc2fe23fb9a0940ff05f85fe682013e05f08fcd04027cdbc17c23f3c018f09c4cd0560c77cb34118f36fb27f191f9674070cf84f863dec2180fd6f420c07eb7b0d820efcc60463e40b141918f50b8c09641141254228031e180fd7180⟩
private def x45 : Box := ⟨(65,⟨[47,16381,18541,131071,1048573,778821613,887343103],[],348449144208755421087983161331431077142783,139,887343104⟩),unpack 41 0x18fb017e07ef4403fb90d8304fa86a082184009f507a0820e2004fa86a1808020c20027d46e02e405f3d0c951ef24f08fc60c093e4b1805093c80c559ec211279012a3de11f7b1a81a44056a0015a4250690051a84106c2008308050c782fdec21605f7a05a546a02e402fa2844a87bc23f163501e4402bd00057909425e40143d08206e20081c402831e0bf8b082c0bf160b4a87a048c7d80be7a08c7adc8d40⟩
private def x46 : Box := ⟨(66,⟨[47,283,1531,16381,18541,131071,1048573,778821613],[],170141183887423631173536859348928908153,128,778821614⟩),unpack 53 0x3de08bf87f827e28a003f6919201fb508286f420a1e82013881418f48f7bd014918f76b0a81a420b2d6102b4809007ef4152431eef61501e420a97b080af2095807ed4000f84f8c7841fe7c100fec09f3d084807e8a1281ff2d45894068910c1102103f5927c00028308028202809f1122011141009021003021029e409007e45040241040416495780fd1a092c07e7a0daa5a7a0dc8a3d052a0f410a1e4003fb013e8a0c9601fa2c36a935141b91445052a08a085089007bc5fc41fe09f8e0831e08f84f80fe68360c782fc0fc9b08c7c9649e07e8d0063c08f84f80fe68231e1ef047c27c07f360⟩
private def x47 : Box := ⟨(67,⟨[47,283,1531,16381,18541,131071,1048573,389410807],[],85070592052941696375543889077089467867,127,389410808⟩),unpack 68 0x14e47e37e15f8b280bf87f827e30b2017c451440ce2101f833e00a3417f1430913d04147a0a80f41011c40a2c98c081f9693d0004710800bef202849ed05fcd8c1228a08148a0a808a08088100c7858734203f063c945000a4cd080545002fc14f607011c104002fc480a0790ca81e425127b09229ec031f202f823f1c000b108007ed612453c864b0c7abd001607ef60b00bf03f7a184fa83505491a80900be7a100c7c9628213e0b6f809296d604805f08fc5864a2dec007e013e7a100fc04f9ec204f803f458540689000fc027d160011f09f01fc504023e13e03f9b0007c0c3fdac2026c410084fbd007bc18bf87fbe0827ec1350813f61358403f90f415123d06428f41281e42053c8013f609ec018f0447c27de820c78223e13f18015f2b86fcf80⟩
private def x48 : Box := ⟨(68,⟨[47,283,1531,16381,18541,131071,1048573,48676351],[],10633824033925182244136850985292436931,124,48676352⟩),unpack 70 0x41f1ef29df87fb63460bf007e7920a1a4416e5b02056e0015a465069024b56b0281a4228c7a5a822cad410b66a102ad00165b0005f807e7a1005f1d141b027d431e8b181489004a91204807e31f68e08a25161902a2c20288fc50002f9cf425057ee4f415813ea7a0801f8f410100519e43604fa8f415903d08507a10082414f2092967a09449e425247a0017e00fd14100be3a284a0afda51415813e5450400fc45040401434486c09f2914159022842822840288fc50063c16477e28125168a0942514148163020017e282020908f807e7b005fc11f09f3e0ac17e02fb508a91a84615642021505a00098405487a11853484042a06a0004e20047c17e07e7a0811f05f81fa2c001f⟩
private def x49 : Box := ⟨(69,⟨[47,283,1531,16381,95071,131071,524287,2373247],[],1329228739113716136155252833232968123,121,2373248⟩),unpack 77 0x5b07bc98a20a0f21900fc1fe7d08bf801f9ec4003f3d04062810047c04f9f03205f0d411643d042c8fa024f48df8afd962c4161ef09f8b080584202bc82d413142281e284283d0403730800bef2009f5053ed8b04d816282284c584063c58b081830422834840400900fe6803be921f18f162840bf03fd4f61003f1e84020101c4049e17e0ff516f8c7c60d201f8f62043b9024a057de8018f01f843f31622407fac58640f7a916024f581bf58b0a83a628400c7ac60057d419f80007e3d08260e2117f01fc87c081f80f82901f4001cc0130710a4a1e84503d0e407d0940f6000e61010180e61281e422822c16507a0a447c1e82285f8790850bf1140141e4203fc27d4f41013e07e3d0400fc7a08861c42a247a081f80f4200dc84002fbc814017ef212802fe2c001b9054079094017f140⟩
private def x50 : Box := ⟨(70,⟨[47,283,1531,16381,18541,95071,131071,524287],[],10384603900018586721253431598553569,114,524288⟩),unpack 60 0x49e13e67e31e61e0be1ef8b181087e62c603fb2af48f18f10f963825813e58a182b9e43207e07a02807f827e28a17f287fc17f16029613ed821278bfa40fdb84283c88287a0940f20526c7a0162b50428d4100b08049e2fe481fbf04b0af410a1e820138824580fde8652423ef4300be26280002fbd84057a04823e56a09417e3600a2fe4847e2840017e2c2016281208f8af411ef505f831ef8029211f790c82b48463e42b680a18f07f827e2821609f01fcd042407e11f9a0814890ca811412811411411202831e0ff04fcd80924f01f857e302141fed400130840fc0d4000fac0fd23d04907fa9e820bf604fe9e822867a1014f2128b3d80407910449f0205f83d000fcc0f80⟩
private def x51 : Box := ⟨(70,⟨[47,1531,16381,18541,95071,131071,579583],[],40564866366178520500436043281587,106,579584⟩),unpack 56 0x63c27c3de05f3d8a54047de88506a1804f81fb48017c04f9a400c4c20281ff27a105f80ff53c80027d4f2017f52c17ef4218e2c22017c13e6b0800fda822869000be09f3584007ed41043080005f79080be13e5bd885cc3084c0c60003f1e8201e40951bf15fb6e0240fd66a08a4b5042fc07fab504901fbb50450da82231f25b5083bf22b58806c84010008140d222d897d0141ac2086100058c20210100e1b10805f8da1005f3580185882017e17a0051a4431e3bf2a358520d43043082541ac250bf07a00a1a82143d800fd21a8203f48da0⟩
private def x52 : Box := ⟨(72,⟨[47,283,1531,16381,18541,95071],[],151117316798077171440097,78,95072⟩),unpack 66 0x1803fb6918211f4bc9007e01f07f8f782fcaf4348afad8f41023b9081427cf40b1413e7b0027c63cabc17c3def625063c97a201184031e07fc95e802fe58af2202f8358404002bc8820ce21145b00f7c815f57a0942d040a41010821840507fc9b4001fc8d41013ea6a09433506428efb68063c13e05f0f7bd05203f1a822c8d410534840bf21a82928d4007f90f88f785f9f001725ac5238af82b1ef052f6324a3c8c0b6f611407fbd01253b5840406df72518f3f00b61bf918f7b09604fabe842acf80486fed4f61501ff27a1000fda40013ea79029278cb7b10611c44496cf6055c863cf40015e442556f81092bd0240af400656a0a8c78d6d6114348854db58256a350063cc67c53e07f6f60⟩
private def x53 : Box := ⟨(67,⟨[47,73,127,16381,47533,524287,579583,3135487,4194271],[],348449156712943925164077127655638776486769,139,4194272⟩),unpack 54 0x5004fdcd100c796a9a08088200c787bc5a96fcd8f4028221878ed24f1ef8c1a429e821631eafa00f79c24f7b0920be0f7bf0402c200f78abc3731632456901614be825609e812a04500040902a68428132005f483d000b58b2027c15e80002fbc90005f790ae5463cd6003fc02fbd8004000608021f09b8d100b31610603220015e820420400488fc604017208058a08903f11402a40afc58058959b080979a100b59a1964047e30214d0bf8c0002cc843fcb2118104f8a3c604042901fe3de316100c7aa2c0304710803f0f20003bab0c8059b00a17140⟩
private def x54 : Box := ⟨(68,⟨[47,73,127,1531,16381,47533,524287,579583,4194271],[],170141244064324664534154369780765465397,128,4194272⟩),unpack 57 0x2802fe64a0bf0ab8a100af431201fbd0004202031c1720808005f24f2e63420162820162400bf143df69a180b7144015e8520b7b10915e83228d40283484507a0012f410108081216b141141e40082042004fdc5842c331402c01fcc50400ff09f8e1006b161010a83fc04fbd00009f03f8d080d59a10018308082402cd040166820c440800951ef9a187f863c00fe284016282091668003f48790031e2553611ef2c50c7cd00050ff18f9a0863d61666c20a224043e55e0be2e630201628201624201628200b3400bf96c49e17f16008f9527a058ef9463c49e17f160⟩
private def x55 : Box := ⟨(68,⟨[47,73,127,16381,47533,131071,524287,579583,3135487],[],10889038743448449853426436488951770181969,134,3135488⟩),unpack 54 0xb2b0c7a68a01f480fc07f8c7cd14054cd1545863e63003de58a8b000c7859a0685cac58017c48f400f7a809fb8b10058a00a01ff1600c7a84a684014e70201c63e6840b4c6840fc07b080fc08a004f817180b0c7824f54d04018f959a18041080400200355342005d243162be800141043414a8000ba88004bd000d54d04037202d4133422543c58428b8b08038208058a04ac063d66825480ffcd0414b8b08098a08058a01203f11400f78b2450449e31e0ff523025a92f210a93d04097a0812fa0009f2bc85b63de13e57d028f782bf368a0947bcdbc57e6d1c0⟩
private def x56 : Box := ⟨(69,⟨[73,127,283,1531,16381,47533,131071,524287,770047],[],42535339309565751182934623690811554297,126,770048⟩),unpack 84 0x24f03f00bfd9a1013e063d467e706029c5885013e4bf1410a07fbe0000c084281fef601ef812fb8c990004f82fcd0c28b8c0986bba04042081c080281fe31f1605063c09f11f8c00c78087c47be688504c48c15af6100dcc401610002e2100304018f1205f7a0ac51ec2486b0851a420a3d0152b1f00902c5087bca915f24f7b080d5ec2a03c84087102a5643e4bef604807f82fc504a24f027d14215215f7a0a890afbd05ae027de841803f7a1010dc840060820209023e00083820c812e3406b813efc09093c07e2ff71414893c07e2ff71c059022432b60f40067c68c18401710808404c215126b0002f041101c800256684016282a004fc484141fef61000fdec4003f3d04017100007e8a08018100c780a73614863c2c5801ef005f79a08bf92b08f7cd0c23e2a463e28218f0bfb15e8249479112a1f8201c812507a1140f40281e4201c8202101002889058ef957a431e3180⟩
private def x57 : Box := ⟨(71,⟨[47,73,127,283,1531,16381,47533,131071],[],4951781089985266138812802231,93,131072⟩),unpack 77 0x37e0bf88fcb1420af823e1df31f59a1863c2af382f8efcd18042a902bef40144dc490054508007f223f14400ffacc508019f18f59d080c7d0fc5e542a090ff8b0580b14148017e2800285fc50ca0791015a4003172001aa9a24b41467e6c21812fbcd84019f58d0060233f24000d624001ac484482f801ef30f050bf8d0000fe5ec206ac5854098b00007f223f340023ec10001f928a1040e204816282a904484287c0807300f78b218f7b048a2beb7a0017c07e4831e23df142165618f8c1280f220188203650006e42005c8200e30000b90400c180027caf432401fbd04287a0807208084040b00fc13ef62144bd00507900609c822403f7c0055cbc8125be1ef092788fce085b18f02fe280292790007c13e48f05f08f92f9b7cd8809f582f9ec001f80bfd8a0800bef1411df2af061e0bef1a00af823e2c485207e3447e2822870bf8a08ef9879431ee17f180⟩
private def x58 : Box := ⟨(65,⟨[47,127,23767,131071,1048573,4636663,25083391,153064063],[],89202981236479459966026301974399733509375427,147,153064064⟩),unpack 85 0x52c1c510147a204c1c4607e918f1a82a12d6000fe567a0007f25a2c0103891207e0f4000fc348c65b350540d42010a4a350004032d8f41501e8402bd04a079000826ca35042fca1a8405f0691041840928d2002f8348428d2191431ed8038987109255a28223e2928a082fc16e28202f84c5049058a0007e0890027c0f4203f04f86a1011842a069085fa8360001f8790a80f210bf503e0009f2cfa009f0ff06b080fc1a4201f84fd8f402926a116518f6e148a348004401610002e2005358461d9020210a1e4024f4831e318207bd4b458805448c90af4307f9527a003fca4927c581520f21015ec05854504496c9a0812a9b080a4c8018f054d000fc12f4201f9697a0837f692c505492d141054a28202cc50404003f2c98a0052d14109f05be0407e12f4100fc262c02418f18b0852d1410ff0f79431ef80⟩
private def x59 : Box := ⟨(66,⟨[47,73,127,23767,48991,131071,1048573,4636663,33548287],[],2787593209892979625596304200598199119805179,142,33548288⟩),unpack 47 0xbf54c845904be9a28591278c7c7040d3830801810802cc8015a3df1620df8a718f8c1013e0b143031e91458414790829a82020031e48a6c20a1c504147a080800fc09f59ec2007e6a08818420be06a0808009f0af2101512101662c20162801bf14e31f161027c2bc8404f8a8b00c78b23d85628f41144bd0805790814f200050410050400a0f78ffa6840a77a1002e22005c8202103f01e80006080031802831e33e9a0807be6e30016433efc0⟩
private def x60 : Box := ⟨(72,⟨[47,73,127,283,16381,23767,48991],[],604470455279776790692879,80,48992⟩),unpack 78 0x13e5bd086fc01f957a62c2a2be03be57f334291ef03f1624f9a19617e18f0f7acd10017f03f99a10a07bc63c3fe70402bc88057a00058a0017207f34202e40fe6820187cadd586403df6b360017207f54001512000fc0ef84fdcd14a7c7bc93c59f54ef2bf9c100fc23eb2157927c68c05f48f8100dcc4a03c80042020017d23d08147a10218422c27caf40041c4400fc3c8001f8448060c4104308401f87900c7817d26a0ac5350450d220a35041071080af200a1e80b003f98b0007c005facc885038904863c7bc02fa68216445080a7a1040e2200fc1e4001f82240103888107108b03f2628001f82240023c10401c1840df893ee638000fc228003fcb28b0804f9463e2c2003f9450405f0c7c9e2c1a07f82fa5e805908f8f411df2c88f863df00918f03f1df5957c58003f00bfd99087fe3be2af15f05f79b08ef823e18f09f0cd8823e02fa463e24011f017e4890a85fc0bfb7a0001fa5e832017f58a0da80c7cc584b613140⟩
private def x61 : Box := ⟨(70,⟨[47,283,8191,18541,47533,131071,195967],[],633829252572322872016686092227,100,195968⟩),unpack 78 0x3995e86185ae4400fd23df6fa1007e1e42021503582c153122003f4a244021501ec0007e9460047e40b14105fa8b450410720805f0f80900fd67c0a809f1f040be9031efa0302390001f8790c803f1ec1215f38893e30431ea0ff191824807eb450c483fcb1420bf07bd478d08288900504f9e2829003f45800c2821080d04105112018f2af027ca8e05a463c07e460163de09f0a2c4480fd68c1004f95141143a2c600a08607e03d0c20710040810284f81e8202bc8416af40030a102021016d340048538001906203f01e841038840171004081081a3040048c78f7c7003fc06f8104f80bd0409f018b02804f918205f5a44680c048202463c07eb45064b6114111f524450417e2889080be08a08c41020283fc6450543de0ff1a2c2007e2244007e94504024086431e0b1a09003f22c1a7189c827184e2150c783fc6f40⟩
private def x62 : Box := ⟨(74,⟨[47,73,127,283,1531,2971,16381],[],2361360263201873683807,72,16382⟩),unpack 80 0x3fc93ca3de7a192a2be3ded4317f90ad4105fd8ad4002f867ca0ff18f7a0800fe5e441c07f2f41906fdc58c08c792781fe298b12463c03fb1ef8d085089185f80b1610100013eb141000fd1410410210190800027d6282301410410408549591805813e31ea8b0c941142281e840be03c800171008fa84a2820bf05448403182101207f1410017e990a84916001207f340b10fe807f31602457ca7a2809f2de8603f02fe07e97a105b1ff3d8240bf877d62c231e017e33eb14214922443de027f58c048ab3e00a0c78c47e2c600b904057900c7848a2c290518f8a0a4151411640cfc504044020005020018b9040a790815a8210610003f25e83202c5047be415f91fac60003e25463db0243e156fa1015e42a15f023f3141013e017e28200fed28a0807fc96240143fc63da82009fb7a0800fe5e83215f058a08f7c857c2c60048af947be28004f93f94f611726a0829a4270a31ef40⟩
private def x63 : Box := ⟨(74,⟨[127,283,1531,2971,8191,13723],[],4722664688886033383441,73,13724⟩),unpack 69 0x67c27c63d4d8300be96912d87bc649ef6316c31ed6202b51004002feeaf401aab81505b00c7823f56c0015a420dd48200fe5642007f2d401435081d5ac12297016905b42951db0228b41035202c509f6a18c79564fed80145902407e1ef6c08a2d003515f359030f5b27f6d0803f95910355b0ac96b80003f96a011f8d56c003753100ae05521a8002a22005f5902863c0bf6c00719c84d0c5dc8407f807f2f420c0b8887bc33f1c17e2c49003f79085f943bd06c2fca368077ec0514205fa83c80506f21508fc8d80b027c57c0281fe0ffcc506463c03f2e2c29b00fcfa0b0df8607e31f160521f05fc3fc7bdec0381f90f987b70409644e05483a61d8c2310c42188620a80f215027c3d0401f87a080ff905f3d0241fe21ec0032d40⟩
private def x64 : Box := ⟨(74,⟨[47,127,283,1531,2971,8191,9343],[],151120107909955830749107,78,9344⟩),unpack 68 0x1da8df8f4402f9aab6a20317f56a1802f9a82189440a023f2f43005fabd1005790828f400c7c8f78af8190a3d08172f411256a0828f802893d01631e15ec261c2e422923d054b4b60407e25a84056a0a81a8002bd05520f40281e43252da80b00be7a08b2b6c0000bef220463886c04fa8c7bd84a12f60021c43604fa8c79ec123de047d5ec2005f3d0804fa9a40002fbc8401fa5a820161082f81a80a12d22280bf6a0aac0bf6b0811842056908e1b10404f81f9a416a0bfcb58007e356db82096b1015a84056b000af42281e401257d0015a42a097a0840e21054bd02450c7b58003e0c857c3df161033ea1fe18f8a0a807f863e282510f83fc31f1c0⟩
private def x65 : Box := ⟨(71,⟨[47,127,283,6121,131071,149503,380383],[],19807111069944942613157641501,95,380384⟩),unpack 79 0x2c2bea1df3d0ca09f18f08fa288918f5a9143005fce28320ab8c2014f40019d00e037208c05c82180c18093d438c7be8460c6005f240cfc508018f58a107bc2af162c6582c48c2817e8a0803f2e62820161084ab580287a00b059a01215e44b590f811413e3d004858a0063ce7c3de4c684524f21009f2a282162c48000bf05f8a100710280f41063104611842494790050a7f62826de590fc77ce2c4035c6080298b100af4002cb3415092e6c49003f264030140800172081c30800017de402c83fcf4158a09f7c0240b123051dfb46802fcb635f24f4604156f42015e420b2c5007bc2adf802c83fcf400902fdc50c63ca09f23f3e005a931420bf01dfb58c0817c0bfca300013ea7a00bf87bd283e0bf71a00c7a827d6f4018f907fa8f62289b7a104a9e80053c840be9067dec05127a1008e21501bc8402c4101b10427c170017e5b0f605857d43befa0⟩
private def x66 : Box := ⟨(71,⟨[47,127,283,743,131071,149503,391711],[],2475895094934017162421321011,92,391712⟩),unpack 52 0xff10f80fd2f615057c1fe0bf8a1d809f017e2869b00fc8a081489008fc8c780fc45080544843fc01fa516101fac97a008f8a4bc8c17e0af40001fcbd0806902415e8250b7b100af41017c2624002bc8405f858c00df85f8518f7a083fc5fc03f97b1007e17f66b0480fec3d04a0d2150358806310084602e20010808006308084040900fc44845fd201f927be80a07f827d14117f013e03f450417e005f8a104f817cb3d042fc0fc35f4017e05f045040be079081f80f41021c4201ba08017210730ba040401c61840002e4100306023f50af83fc17f1a0⟩
private def x67 : Box := ⟨(73,⟨[47,73,127,283,743,97927],[],2305872350182248467,62,97928⟩),unpack 84 0x9f2da8643e01f92f41921f06fc58c0d8f784f82c58c5918f15fdc600b63de05fa2c217e0c780be8b09579229e7c60405448d218f530f22fc5900a13ef41010a81a800177220007ef43000fdec0000fe2c0601720a80f415034800440200100043fde82000fe2826001fc505404505407900021ff14012a49e5fe73f1630191bf7a181427dec400f781fc600c007ef42081c40a03d0540d4002b484057a000646fe3400ab8101100800400631e21f8b1026df02053c840598a000b867e08201b2af1bf9b00a91ef2df7e00c7ca8f7d8f400c7c897caf41256cd402c83d042879098782f85f863d6fc1127877e4afa2015e4452c63cf4302b50404047e52cabdf4217f0a17ef61017c2628202bd8026c5fde820b27a08166e2c031f6905f2af6c00c7ac02fbd85250f4114358404401610008001fa5a852017eda812057caf41b500bf7c0940f21011c4001f92d21b24f01f92f60⟩
private def x68 : Box := ⟨(73,⟨[47,73,127,283,743,12241,131071],[],37779510139984249498331,76,131072⟩),unpack 76 0x41fe0c7bd885be3de09f5be8815f90efabd0d603f05f8c7be8031e09f147be286518f48f7897e28050b98a19609f2bd0400be79005f80b142b1527a0c815e8655a4f602a43d00a079088184005f2431e8a08165ec02827c7a0063e402fdc5045fd6a2628211f4a8f4018f1ef07fa8f41144bd0c951ac2255daca02a20010015a860a69000800400a6a080805c8b6080554002005f01e400a3c8003e27f18f09f2dec21fe01f92f41b09f0df858a08c7a81fe4c5096a18f09f22822fe9581f914102f8b04fc50c17c2c67e62c360be06f6001ef925f03f8b001531210b1628762831ef61284bc88512f4100b141162a2c0284c5002c8f4201200af20005c4000b8840b05f8c00018100951e8203104042020b2a44504a90f61051ec201cc202101011f8c7a8f787f93180⟩
private def x69 : Box := ⟨(74,⟨[47,73,127,283,743,12241],[],288236987128993061,59,12242⟩),unpack 48 0x305f15f0d450c792b4409f286a103fd463d2d6001f85a01655b088c308092ac8821440146910a1a40918f51ef370027c2ac86c27c2b58004fdad0c3fca09f350c07e0d2001f835044144003f0b210851080be2d0413288092ac8c2144428b4005f12b41055908828816d235096e435817253604549a81631e955c007f807f2b41b09f06fd5a836a02fda84950d410bf2d8d4011f900bed4105fa869088288007e01f083fc31ed41013eb6a087f807e96908c787f92780fd2f80⟩
private def x70 : Box := ⟨(71,⟨[47,283,3061,8191,18541,380383,524287],[],316913700648254319946804139227,99,524288⟩),unpack 85 0xb660f43b1ef9116f91fbe0c9b50afbd042b827dec290c7d95e8207e958f610a96d0a84b50405790804e202da47a18b633e0bf7a0849e902fbe802817ef210c7c947b116a18f6c10a4b484a09f0f2002308a401f9a400a3c816a18f1f020838885079005089009508fbd040c0bef416827720c82b504a0c7bb58412d4100b084057a01521e8400ff05f790ad405fbd0c50d43013089229a8090a7a000ca2010008404006630809842013881218f017df040242c917a000584000b8844818b0006302006d77310098440a690014f20021c420a1c480900bef610a3bd85c0d8c2021041c40141fe17ef411a09f05f7a01221e84143c8c298f2158f7947b08ab35840440161000af202d647b08591e8125a8fc0141e4322857cf8055987a09220c7be04592de82a097a080af40⟩
private def x71 : Box := ⟨(69,⟨[47,127,3061,8191,23773,131071,149503,524287,579583],[],5444527506566687884652133905675416367407,133,579584⟩),unpack 75 0x31e04fa84d0cb20af86fee6841520ff1ff9c005f8a0ff0afa683602a684b02c582463c0b1804d816686284a6485802fccd04483deb18005f00ff0f785fce04007eb24f9b10c783de482fa68292c58d0816de8204bd04057908058a05818f1628015218f8c00287f893c2fe68230f027c0fc31e55f36207bc03f0c7c606450f40063c03f4c58427c7bc31e162c218f04c68402c50059162ff3410bf0a047e682015322502d34201ef262c4022044059790002810058b141058b38003de2536116153410b0aac04a8114011f2c80bfcd0423e59063e30090166842815f911f9a082f803fc17f32118f04aa688a58abc3de17f382050f7dc6080958d080a890012b122025628200b320012b3400a1ef5a704092a646e0958c0024a9a08009d08540268004927aaac033e018f98d08058908e059b04a9622803204504524f415093d040a7a08b28c7bf026c0b14011f49443e6de2ff380⟩
private def x72 : Box := ⟨(72,⟨[47,73,127,283,3061,8191,23773,131071],[],2475910015497205585174793251,92,131072⟩),unpack 83 0x24fd04f971620afd9858a1813ea0bfa28206fc3fc77e0bf1a1003f14fec584abc093ece30204bd04057908058a0283fe40efa68601f283fe40bfcd8418f04fa823f34201bf0ff1df82fce84007e29fd9b09879e78127d9ce08abc92df0c7966c8503fc27cf20582be54501610f8af953405837e2be58a0800fed162005c4002a24029278b8b0818f2df127cc7045858a0858f78b3602c07e37e05fcd844802fcd042fc28d9a04a857ec23f2af9c00f783fe44450404fa8890a863c1ff231f8d0087c7bc13e5c68418f01f9314190df8c7853e59a0927a857ec4cd85604fa89a08a0dfac27e684090ff81fcd002fc057c03f990927807bc6668624166840262c401cc2021010005890802cd0000f7ccd8804c5840420032200059908016a8007f2b031e9c22561ef2c5840171002831f163501122281141001910802cc880682fcd00040504dcd000b98c0805890802cd0014b8b08084166d1401523d06c63c51f42283d005488a0d851141481bf5c6845045042924d806c25140⟩
private def x73 : Box := ⟨(73,⟨[47,73,127,283,3061,8191,23773],[],18889838450131650671581,75,23774⟩),unpack 79 0x20ff063de8818ad422456b101fe57f20beda2b00fcb4148ab6102885404fad04007ed4101080a88009f2927b60401f96c250b2001fe63f20befa30b957b100af4201308401f96c0009f2c5000c63d5e8231e06c7bdec2b12d60b007e6a0a42b5840690a84b504a12f80013e524f7c0801f9ac2506904ac43d84a90f415123d041413ef41122be03f790063dc07f2d622456a18a5b58063c52df016285fdac12b10f4218f5487a12451e442c83fcf81009c402827c1fef61015e42494d4214358c00fcd200100088040020b146a0a41a8208610850f20518f247a09650bfbd840c2e21240fc3d0c08c420a3600c0c6148b6e0011884146c0585370010720d8a1f80548790c9563d8003e6827d6f41063c13eb7b0801fa5e8360c780fd3160⟩
private def x74 : Box := ⟨(75,⟨[47,73,127,283,743,3061,8191],[],590381944577790621671,70,8192⟩),unpack 88 0x953d10e0bf1bf127be04302f9a82047730838dc82a49e37e2df0043e33e549b7be0c0cf82f93f8c7bd0821442020060ff6a080a8834e03f96a20af8ff81fe57a180fdc31e6d4200fccb40d01f9968009f00fcd2101a400ff027c0bef4100fd26a0882886442e00615a8921063dac2506908a1ac010dd8872d0af430605f6a0854b50402c4190b6a0942c84549a80518d4101840500bf7b08080915a822817ed4102510122b485425b003fe10ddc86b48af4129c0bf7a1009842484dc00017de821817100915e424857a08a0f21010024dbe8010d212834864a1ac031ee62b50807e31f66236057223504951a444ad9ac2a06a1008004c20b254da0bd18af6118f97087bdf02b530f41558f798f610a1e441647a08082428f6000fb423e56a08198842be007f6f41515f009fb8a0cd81f8f784584b2b1e8223e2c8f401ef013f6da0077ca31e7a092f817e2be3ded80⟩
private def x75 : Box := ⟨(76,⟨[47,73,127,283,1531,2971],[],144152387717591947,58,2972⟩),unpack 65 0x347bc93ca6d08a0f2503f817c07e19f09f51a823c8df927b588107f8c7b50819fd23f09fb7b1007c380fe5e841bf38bf81fcbd8542be311f22843de55e0ff085fa2c45b128a18508918080007e4500c048200907f9628417f629b18114114059413ed8a09200fd14017f2d928d0063c13e1ef05f46064a15f047e2c76a027c8b102fc81160181208023ea00bf8b1017c0f2005f8017e280503d040271000ff085fa282027d60be8a0d809f02fa2c121bf38bf9628249ea15f188fa28218f03fc217f1412c13e18f05f8a08c79609f02fc580684fdb504684fdb58400fe5a436340fe5ec0043fc63da82067f427edec2003f97910381fcbd0642be3962c231ea0ff2ff1957c605201f8891007f85f9628417e00be78a0808810004f82f9e282003f22816918f01f8efa30161bf340fe62c025f548f79e821ff1ef28c79e82690f94f610f23ded80⟩
private def x76 : Box := ⟨(78,⟨[47,73,127,283,383,743],[],9018443433576043,54,744⟩),unpack 56 0x7e2cd4124f7157c9b4407f0956a208fe4a6c184f9278af947bda865a5783692ad05641a84b549a80950d402c0fe5645692ad09641a87231eab360050d2105348050d2102b482e4a5a0a54590852c82c92b506e4535052a1a822869016f81f8f787f831ef810dfac0fd2f6202fc857ca1df450863d41fe90f7c589201fad14201662440be0919f8b002ac7fe28259018f8a00f7a6c07e7d02403f2e282122c50817c128a0009d040283fc1ef98a08a09f0c788fc70007e1ef0bf15f2d8402fa504194820ab21918f0ff15ac001f013085c098821dac410288406c40b063d4d60⟩
private def x77 : Box := ⟨(72,⟨[47,73,283,761,7927,8191,98047,131071,524287],[],83076985555535945231267756970911843,117,524288⟩),unpack 88 0x515f0b94d8e6c0fc09a18a2be2536003fc2af28ffcd00504488b0b3141015e86016102463c581fc504057a0804e20902bd02c123161902a2425916f42005c8404be04042020015f400ff28d4103fd46d0013e0a9a196007e31f343013e0b342003040007e0f79e6c20153219014abe6c014224201628231e01c5845898b0890b121015f09f5acd08013e07e890000fd2f3210059a084f80599008f9203361905f05c504a03df31811ef05f8b18b124067c6282283d012058a08ef824f1e2c217f07bc38a0817e58b34200be4a28013e02f84500001fdcd081818108031eb141015e28614b18f8c1002702301000b314000b334000e610108080207100981c82086108a1a42a959a8017e00668320be0b8a01207e11411207e3e8141fe249a1013e1455f342007e1121010851a8202611029a40053c8027f007e3de9b1009f1512017f007bd6682a17e0450018f09f151412c0fc4c58428790802e20⟩
private def x78 : Box := ⟨(74,⟨[47,73,283,383,761,7927,8191,131071],[],618979270251130675697307421,90,131072⟩),unpack 74 0xcf80ff24f98a11a0ef84fac50815f02fed628807f80bf28a258067c0fd34208e34104403821001810c80c780fe2c120be031e8d011fc8696683617e028b0a417c2e2c32504586d417e1161281120013e2bd82403f1d1415013e2240027cd58a08003f8a1040e2105f483d802fec007f1805057c0bfb4e0c31e04f8b1609b00fcd4d864a07f89a0063c09f067d66840e0a48400b323140c78ffa6c202be958a0831e0ff2a282013e57a0004482c0905f9a0940f205009f0f7c6040be0450428b8a0831e13161161628216166804800fe6841422420be904584040141321905fb04504a908a0817ea114101000ff00fdf0031e07f817eb180b10f982fe3deb3624857c4b8a0d9413e2282b6027c8a09201f914114114110620426044106e43dea2af30f8e00f7c857c411f4d8431ea0ff017f34190c781fe02fcd04ab04f9b3610901f934148a0ff27020be9026c02df08fc3fc7be62c203be13e31eb14118f16f847e13e3deb380⟩
private def x79 : Box := ⟨(67,⟨[761,6121,770047,1048447,4194271,8126431,10577407],[],348449166174672947890043233889155759117471,139,10577408⟩),unpack 73 0xbf05f07b1024f0cfbbd800be0790818f38bd1058d5ec80a944940a79101ef903f3d014079002a6e2861fe1578c7a9f400c3c63c3fd5181018f59458457c2d51a018f0abd643fd16129723de31f1810ff09518f8c080fc1314100b14150112003f04bd0404490c7ac0fde8224a7a104f851e8403f03d8020720808028790802e21015f003de13e18f581fbd800a98a0d81427e282063d613e07f1405095c500245ac20a690815a8231e5c81fb58048463df0407e12d415035045c1b080152f21029e8200b88564a9e8213eb14f4101fa43d0404013e02d6010f96358b181fe48be040a790d809f1ef57b08240fde4207f207a104f941f00283d001bf496f88c7c6080fc0ff25e82a027c7a0c803f1e40054c484027ca8a0801f889081207f14103f485c68027c2be05ec02acdac02c6af4109f0af82d60⟩
private def x80 : Box := ⟨(71,⟨[73,283,761,6121,8191,131071,253951,770047],[],5192304513177862586219845265480851,113,770048⟩),unpack 73 0xe13e1ef2a284284c4882fc0ff0abd62c202a24433e05ce410c78b6d8050918f7a02921fe24f7e01690628800fcc7c6fe718200b14219f0e63fee405019fb7a000841a33e49f181058afac5140b7ecf3cf7d6686009f18f19f8a0015d1410017de4202bd02c057c7bd62800a97a08080254c3ee2c52007eb8c0014f21010014afee286b013eafc002ebc855604fb500dbc0af81f8ffcc704007eef2051367b00915f5b7a085f80ff2bd0817e02f6349637e31efa0010da8350240be0f41b518f07bdb00007e37b0808540ef6011f25418f8a1285f82e2c401f05f816284019f918b080af21093ca33e7b095f87bc49e67c11cb26c080584205690031e1ef13e042a6d1430ff0a31e7b0a849e8320ad4000c7a85fc5841207e89000af42018b880062e202af05f86fe49eb1a0511f247a0817e29e8202f83d04041610fc83160⟩
private def x81 : Box := ⟨(71,⟨[31,47,73,283,761,6121,131071,262111,524287],[],649037748624103850689153142147837,110,524288⟩),unpack 81 0x30f04f92796c85f38403557c17e6c62af0f7c87e33eb342241ff25f0cd803067c5c803de054cd15231e51e8204e7209619f020c272084851602c863e4505650f78c7bd080a7d13809c4002014b97a10255e8402a284020010014f4102b6800958a080a8a082fc15f40503c8020c209b02c500005f7a05c857d47c0242bea5c50c00fd2f61005c820060800be04c584097c7fdc60c1690afa9f4049f227f07bd6286007f27a100800420518f7a0826df420569080af6005fb09461005790006b163019f30f598c1024b14600f7927cacd840ae13f120029e80053c800a790014890280f4101001617eb345005082015e421061000a8900120bf14202417e2c12005f7b00120bf14202417e2c12005f7b001617eb360b005fac580019f4480042a03df6fa014350a415a8002014350440c209b50af8f40⟩
private def x82 : Box := ⟨(71,⟨[47,73,283,761,131071,262111,379501],[],2475880723301245491235116401,92,379502⟩),unpack 31 0x289fc1ef97a10189c8434b2fa2122bd14144488152f4102b50804002005b6a082cb50028d220a348009440046110058400210a5a000af40958ad800916288023888040a06a0008e22005c40a06a00058a04815e8002a20950af8d80⟩
private def x83 : Box := ⟨(70,⟨[47,73,761,8191,131071,579583,759001],[],316912977325762151689784778281,99,759002⟩),unpack 59 0x1207e0f4201fe53e00424f43903bd0c24f5a0f9bf0454a7f95fbf0824d4009f166c084410807e2d000461449e17ef6104abd100b6f4310308049e15796634249658b0063c2b6000ad220101c15e80056a080af60025628003bc8149127b5825605ec495168010388450d210a31e6a08518f36802fc1467de820c78aef830a590020e22505a0808027c58efb60807e49a82053d0641467de8003f0b2100fc3500044119440b2b1a8007f8a33ef41027c5d7b1003f2d00037a102d1ff372008c1c44549680548d210b66a08198820a690814f40⟩
private def x84 : Box := ⟨(71,⟨[47,73,283,761,8191,131071,379501,524287],[],40564907161027243484723465270447,106,524288⟩),unpack 77 0x507f9245112a1712211f28ef924bf16105f828cfc5840578b1008001c504a483ff14028bf8df924bf14101fe28cfc50404f8bb161003f35003de13e2957a2c2921f03deb1a25027c77c100881c2e4002b48001720880e215906a0013e17628a00fc3d040171000e7145011008004710029a80067cd1810810f78c7bf0406c40018f2bf0c6044067c7040300a084106104d80bd8004f95ac20215096c0003f1a4200fc6d0007e35e2c200fc3de38d007bc63c27c524f8b0093c63c27ca4508527f07be62c409145086888229251ef3e00590f79f020238800c7888a10591124092d668412b54d040b2f6001512003f093d001568a02891ec00b2264607e0978b00157b34050922c034441041644c8c0fc045000a2640a12450034449000ad2091457c7c007bec0fc318f8d092a1e4217e28bfd9e820bf16cfa0⟩
private def x85 : Box := ⟨(71,⟨[47,73,283,761,8191,131071,759001],[],154742931699498931004203181,88,759002⟩),unpack 51 0x21fe48f42027c53c8801f86fa2005c84093da3def40501e44534d411256b18017cf200536014168202059031ed60031610380fc1bd88da05c84512d200bf50b790a88fc86b00c07eb6d0283fd23d040fc1fe930f3e04605dc863de27f065f44901f8d4200b08050d4150348017c63c49e8a036100a1a820569080af4024ab420100a2d000bf22d84040053d06c0d5ec25347bcf4005ccc4105f12690829a84020010825a820161080af401df0849f2f41911f08d40⟩
private def x86 : Box := ⟨(66,⟨[31,73,761,6121,579583,770047,2096893,4194271,16777183],[],178405970606594282787842148232000542824714779,148,16777184⟩),unpack 77 0x50bf9b1804810808040ce20005991004486d425e889057e18080001fc4800171082fc017de809057b10080507b0820e204a86a08a0f410102d4262c018f07bcf7cb1415831e6fe58a101467c63e2c4e0358b28003f890040704200302100b140b000fe2829002fc60020408d205b9a10a08a00a131405884c582c63c402fe3029002fc5002071102070405183d006010ff9c08204884c10490404210122003562c2018c10401acd80a4d957a2861ff1467c63dec40797c180d5ec6022081c40b2079000598202000427e30202110102001abd84014184042a58458002c41005c800cf9aafc10e357a08185061009021501a2c0d525ac2056b080c61010840e20293655e6df1c0⟩
private def x87 : Box := ⟨(69,⟨[31,73,761,6121,131071,524287,579583,770047,1048447],[],87112357840431586479205102683095969976649,137,1048448⟩),unpack 83 0x147bc31e3cd0ec28afa6280249fd449f734417f10bc54f1ef59d100c78333620c7816f85fa6cc3de00fd6fc002d62840285fc50493c0a17f180015ec002be04f82f987d6840c1810005890003b04101000af817eb344003f11209007e2240003f2240013e02fa682023710015261f34214133410309220093c162c22c2c508147908148a005859a0007c06fc18f59a1940890c808efbe8ca027db02a06b01408a10018101803021b0017e280503d05407a0940f200f7803f1dcd90504486e463c1e8295b0f4115222820a2282016240610710860e43009c40143d024a0f214940ff46809031e318152418f45006de31e00fc7be674036f03fd57d3bc17c5fe742180c109651b140524224252433ef410c3b90dca0de8402159b07d00c0306104102150c2300083721002e200a0e2c02477d00487fabd81449714102a62820060820319f183014f8b928c7cd0447e4a8abee68208f92af60⟩
private def x88 : Box := ⟨(70,⟨[31,73,761,6121,8191,131071,524287,579583,770047],[],680565944745871870348400058445719325897,130,770048⟩),unpack 63 0xb2af09f02f831f36312093c66863be1424f99a100518f9a2141314009f503c80204084507908a2de823fe033e6e420cf818f57a08e54a304052240046730024f0f7cbf007bec059a09878c7c81ef58b0a42d628600f7ac6080545000b58a100af20016b3a025f509458c33e063e51641c2be8400c08016a8a1002e200149a08018101a5aa284043904042a06a003149a1000c880044100304e21062a24019f057b100af23010008002c50070af2202308404750070b14000f7aa2c2018f946840271080a8900a251410a4be8017e14f600a43e0f7ccd081427cf4051ef24b8d0028f2000f9207e1ef5927ce86407f8b120⟩
private def x89 : Box := ⟨(71,⟨[31,47,73,761,6121,8191,131071,524287,579583],[],41538502718737918472995547995055897,116,579584⟩),unpack 80 0xf7a8af8047e68601f5827c1668448f781fac55f382050ff4c500289b9920ef8a9e2a674205f0f3d224f9c180af2018f0951ef8d094077e628604ac60804acd8402c5000598c0d8017df0004ac58804acd1002c50400c100504480301810850f607180c084a07b0808000bfb8b08080501df99b004f817cb1ef7d0010f953343281bc816093d47be34042f057d659d0800fe5e800a3c8144ad140240fcb43f24f9b0804f8b120b1ef36f15f30f0f3c2fe6c2481f8f78b9a1854ae284006042a4d95f91400bf055c50402c504a09890052514202562860a1c48005448428d4118318410c210a1e4002a2425069005f80b1211ef4854608a0d20584ac5081a2f04305acc58c0ba8a080af20017534100b12003f04be00031e3716102d666c207e04c600018f1b9b02d643fe45802c18f39a111f892863e6821df152b9b0820e41041c40065618f9b0814f20⟩
private def x90 : Box := ⟨(72,⟨[31,47,73,283,761,6121,8191,131071,524287],[],20282507025573267207384861327197,105,524288⟩),unpack 85 0x493f8849e08fcd8c03e51bf031e0bf9a100ff240bf342049e13e55cd0c087c199b2003316324162820a22440a0ff98b00141ff3360005c44503d0008c215946b0482d62825592f420a1e8600b888003f7a0280ff04fbd8014791004f80fde80009f01fc50012dc100b084057b02c51e82283c882a4f410151600a4a2800bea9e187cc3e6e74400c7ac58463c0b714218f5a8f78f8300b080a0d43010008050da04aac7a112b63d842a48c08048108058a012ab22c0518f90f412d463c7b08a0f220b23d041641ff1c00a922802be0be12f60009c40a04c505407a08082c481f9ec2021015ec202bc800f781f9a49f3610b03f1ef458004f8ab9a0801f8f40b06fc18f02fcd04a0ff2af4863e6c4007f27a0814f2105f483d04040013e54504e683042242bc8017c09890a85fac3d80a37e0c7817f341b06fc31e02fcd04a0ff4831f342b2827c7e0004f95141070608402bc802fc03de31a0⟩
private def x91 : Box := ⟨(72,⟨[31,47,283,761,6121,8191,131071,149503],[],79228164241745565093887297141,97,149504⟩),unpack 84 0x31e11f43f58a200588600b88c2c57d5ec1624af60013610005842a2e5b00a0690a82d04054400c7c6fe3beb14606e6a0802e42009cc12017b0030fd19f02fc60c12af22d0b72f210b26b0284b5000579180281000af405035000c7a45144005c481037f73161043630040dc40a61af605306a005953343048b341100d2220030205903c500122cd0d60a8c000eb14100502004b56740a124500245890a85a62812063d5714195167a01b78a3de23e7d1ad2360049e7925f3f1051642a0b60146b20053488156420a69080840402cbaf402cd4d4138c4730808e2151d27b001ad00287a0850f410108080a0c785fb5804ef2bf31f0bfac6040cc40002fbbd0427d4d3604067a1008c418e20021c40a48d40101c44103881641a8000bf57a08b2af05f3e041cce60⟩
private def x92 : Box := ⟨(72,⟨[31,47,73,283,761,6121,131071,262111],[],1237943623671965642270651651,91,262112⟩),unpack 74 0x1bf063c05f89380fc03f91a820ab21010027c93cb63cf8b1c83fd46a002bf20be0801f8d6100b1040e2e6005f04bd8093c4fe0cbe0801fc9a84020010a81b000bf624f8302b48051685215680020145a088288003f203f1ef171422923d042fc28f21015e826207101425e8217e057908f7a453e08a1640b12af4204abd08057a100588002bc800958b025418f3d000ff05f48c7987c6080df83316400cbd88057a0808240af412896a100c4200b08004202018310450d41010802e200bf030f05f24f8c08063d5ec2053c8ad21ac2950d41141e820200b8620921a8228690850f40013081412f4150350404000fc69001fe91b7ac58401f8d20⟩
private def x93 : Box := ⟨(72,⟨[47,73,283,761,6121,8191,131071,253951],[],316913528809747381071977070851,99,253952⟩),unpack 68 0x604813027c31e52af3df8c00f789618c7cd09624914117f4d947bc7fe282a23e91878c78ffc68423e0be276284029c508042639ae40003041081021141e42123d84147a0017e15e2c2017c1c584017c448a40f780bf1412831e5c60470ce61009c4202a240480be7a08a0f402ff18f2af4837341b29f18f2861f334118f91dfb291409703f0c787bd161143fc94588104085361a822869096b23d0004c41010851b0001f384f8a450412df2179dc70c04f87bd5163010815a4202bd0002c2101b1080420161000584202bc80166b162014e28161228b0a42b50028791008140afc9ec03be0c78589128bf893e79e3df31c205f82f83d0804005f03d0640be0cf9e8011f05f12f41015e82203881447c91e40ba1fe49140⟩
private def x94 : Box := ⟨(72,⟨[47,283,761,6121,8191,149503,253951],[],4951778545377284559921542891,93,253952⟩),unpack 69 0x38433914027123830b9056425f24f6b00495f00053d00494f410a4bd0402c2057063d28c20a07142b018f5451463c9031834801fbd01640f2100b080602e20d001fbc88042136af8039203f7a09843100a1ef49ec050f7a4f404861eb54e04031e54d840064420952640012042a9097cf40589245849b15ec217e287b1040e40005c40b1098a08b21e4217e28ef61005c801ef359516158f79498a1050f4200e200104ac162c211f2898b1017e51ec202000b1410050210631004c0e2329967b014c1e805358f410523d0463c291f8000b88830af410a1e420be03c840a79082af953d84147a12849e8002053863d2f40009c42a724f40⟩
private def x95 : Box := ⟨(72,⟨[47,283,761,8191,149503,379501],[],1208931883833640486238921,81,379502⟩),unpack 51 0xc56a1a80f2495b03fefa3005c42283c8002f8791127815e8202bc8850d210a4bd00b03deb1402417c1ef7d016e43d80463c49f064857b01629e844857b0a80f43010004e20285d01215e42146c0014f41015e82a037a10080b22e80a12f412e457a092a1e42142fcda1018412a31e59ec0608c421906b10a1a420205486a0881884a0690008540d600830855363500c2b3684225a82a12d4103f096c0841882020⟩
private def x96 : Box := ⟨(71,⟨[47,73,283,761,6121,253951,524221],[],154743229032009156927609911,88,524222⟩),unpack 51 0x4acaf425392450d463c7622822454604054486e41ac4950d224d8ad404d831eaf40143484952de800c5448854971420bf01628402a2443de0a7a0a42b48851642146b01215e80a097a0017c2514205abd08027208068b06d833d05b60d160501e8233ea16fc05093d840a7b00b90628412b6f41504be0417e02f62281e442813e7b00a027d160015e4231ea3de93582c4831600652242043b8d0828f215093d024ea1e82118710809dcc20a979082f8c781be040bf20f40⟩
private def x97 : Box := ⟨(73,⟨[31,47,73,283,761,6121,8191,131071],[],38685885832708549339168931,86,131072⟩),unpack 71 0x16fbc8abca2ff16706f82fc13e49e2be6b2be0c0fe610711817d3607e1e8202fc3fcaf410111641bf11f7a2050ff097e2876027c0fc63dec25069000ff03f1578cfc5880579000af4103f123d0814d6002b50063c07f81f8cfbd84a0d2103f126a0122be05f6b01202fb48813e03f1a43203f168213ea1640a04f8d22003f5a096d2b40007e76a0890b504296804805f7910509f0cfbd06401f9a8213ea0d2103f096c1008140d21010090ff02fbe0028d210f79278ed612c63c2d4113657b084f8518f6b02d8c784f87a000fc2be6ab6b1283fc4bd0e463c07eb3e0004f8af42141e4004388140ff25e8200fe47a1003f0f2002b484041609f118f3605203f1a42286a088184001f24f1bf35171610c787f880bf8b08621e042a584f831f160⟩
private def x98 : Box := ⟨(73,⟨[47,73,283,761,6121,8191,253951],[],2417876790516188791357181,82,253952⟩),unpack 68 0xdb01fa5e46580fd2f4325657a18a91e863de59455f140501e40053c840579080814248a1a80890816b1415a84be49e3df14117f483feafa2b0357a2240ebe0c507a10080406e201411420100807020141e42a03d0420710240b50850d220a1e81228d60141e432287b02c1abd84504488084105404584a044824501ff140581ac5800be1e5e8402f8f2f41161ac58401410525831c0017c3cc5000544885098a080802ca31f1802892af4682450f41081c422897b0007ec33f218f2c586e5aa2af46852a718f157c60448431f1810a95c50417c63c093ce30205f904501b603f4bd0463cf21ef2c58463ec6a2302b908c791812542282a4845041498b00f792fed80fd3160⟩
private def x99 : Box := ⟨(73,⟨[31,47,73,283,761,6121,262111],[],9444832370791141001981,74,262112⟩),unpack 57 0x31e09f59ec6601fada84112d4291657a14a81e84503c880a7a00a4b3d0ac63c24f53e04254f812af0a31e7e0829a42053d00524f41518f093e4fa2041c4214b60010140f2100bf2bd04182e210a3485625b0648ad425946b02ca1ec008a220a59080584014690122b48448af60352cc3cfa1029e44053d01c31e29e8231eb147bdf00056908983104325b682c418f4bd8520af413b507b0820e220a1e421c17209215ec204be04057a08058b001fa463c3d00b04fae04901fac86455b506e453681603f49e8231eb01fa5160⟩
private def x100 : Box := ⟨(68,⟨[47,73,283,761,24481,524287,4194271,8126431],[],83076753498477847376528089105673387,117,8126432⟩),unpack 39 0x5fcb0d62863de17e50abd14303f018fb2df8b20007ef2000b0840fc49b4003f16d6001f835807bec09f36816c91ef3d08524f423053d8820c200803fe300053f040a7a10080054480928c79e821ff0a3def620c53c8c194fa1010e04202a242020023084047200315140349b7c1011842023900195a420657a002fc51141b05157c509214c3c93e3003df21493dec0241450414d20⟩
private def x101 : Box := ⟨(69,⟨[47,73,283,761,24481,253951,524287,4194271],[],2596148866297141736528210816836427,112,4194272⟩),unpack 65 0x2feb30f07bd62cc01f05f96c93cfa2051e800a3c800be128a2808004be6b18106a6280056b1005840206c20017c358404002a28361468d081493c7be3420318fb8b10255e800256684092dcd040a45801258c0815314002f84bd0d40d40092af57d1028c79e8121493c7bde822c27c0bef430290f87fc58401c48014d200593c8404202facd424856a004f851ef6d102ac856c95a08080255a840205136d42010002fac8024af41011c42b0a3def80b0bf287a1140f2200e20101c42143d0120be2d84516800bf524f2d1620956a1029a42056c0009842907bd5b4002fa4d410130840ad20⟩
private def x102 : Box := ⟨(70,⟨[47,73,283,761,24481,131071,253951,524287],[],81129671414754236087388993218027,107,524288⟩),unpack 49 0x31e55e0ff0c3e6288287fa4f43003f1e84013720002e209007e6a0941b5040ad410a1ec0027ed4f81007f22af7d082a5e8001f5927f03df7144911f515f0f42285f83fc7b1008e41029e8405224002388002f84f8f419018fb7b084fa8b690827d45bd80a09f0f41007e1e420a3c8547bc92af24f7b08255ec402a2c4020010014f41010077d487c18f98b1023ea2be97d0804f95e8202002be5ac50407f8a8b0801f9a8203080b237e5bd0463c17ea1fe6a0801f9a42286a0a85b50093d646fcb7c05c8c78dfa8f40⟩
private def x103 : Box := ⟨(71,⟨[31,47,73,283,761,24481,131071,524287],[],9903563340397877223200770187,94,524288⟩),unpack 81 0x921f07bca23f16118f50ff2df13161480fc87cb8a0804f9712411f049e18f58b100b71430a93d0040d84001624292caf412863e4abcf42025ec802bd0c04c20005c4000604002bd080424857a0008490a8a0019902021005c4002bc8402c50097cb524f3d88172f6404abd12c929f0002201000800a7a100281000840ad40015141010814f401693e840a7a0964aa3000a6c00255e8204ac501a2e5ec63927d08329e820654580729b000957908725628120be16f612835000af96b1442d92d410736508084013eaf205957a4dbc5f0214b7d18080057a100800400318404202000ff02f8f7c584902f420c79647c02925bc8493d47bd36d6124358804c200a3484147a05809f2bd80027d5a816027c31ef40⟩
private def x104 : Box := ⟨(73,⟨[31,47,73,283,761,24481],[],144117188594747531,58,24482⟩),unpack 80 0x1fe5350c01fa4f4304f8a3c900ff093e5e8601f8690829b486c29b6002fc49e292fbd9429279b680026e42031efb7b0826d62842463cb7140021b888287900902fb600040046112891ef6b0947bd66d0028f7b60140da42a069081fc87fc97d70025568204a2102908040021010483fd46a000fc20ff063de84027cb791047e493ca7b182fcac3d04507a0b831c823147a0821904102d342800a7a18a2c8090af40242bd0240be1a8250690a818fb6a085cb504255a420957a048bf803f3d842fe17e29e8205f8f794fa0013e5bc86c4fe13e18f3d80e13e43e530f7c003fc03f5a0a83fc96a0a41fea6a1009842056b0003f1a4001f007f269138956a1829a4030a7910a908fbd80292f221434840416292f60130610925350a429a80a06a0817c1a81600fe4f60503fc31ed80⟩
private def x105 : Box := ⟨(74,⟨[31,47,73,283,761,12241],[],72061537747163291,57,12242⟩),unpack 85 0x516fdb5ac9604f968804a21582b402c8691827c5348870588410a21254b82010802f9a40053100a8800420261002f8c7896b0340b10c09f2ac8404017e0ad6102f85b0015a42a09f16800ff2a4f235b097a09215e4205f2d2f42053484525a42096b20058420161100800ad415034800ad43045100218400838806150202100be35000ad21015e801257a0831e504fbd0031e13e29e8402bc8c79e18f554f2af7c096a5a100802964014b20524b802457c17b11203fb6c002f863c4bd8448ff85f0009f0a31ef41027c518f7d0051a42903f0d2114350440d84224ad4149469026c07eb4203f12b439056a0282c8015640a4ada85214d42143480a0d400a96a0815a420210a5900afd827cba000f9c37f249ed610e3ac4100ff518f7a015649eb80⟩
private def x106 : Box := ⟨(70,⟨[31,47,283,761,3061,9343,16381,131071,16777183],[],83076752358758755640771763298580333,117,16777184⟩),unpack 88 0x1279431f3344048fd4acd9c4849e0bf1607143d0005791008140d8001ae2ca03f06b0820e40015e8404f82c5014079080584002d6688083882c0959b1893c031eb3a000b14100b12028114104308015f02cd8142be13161021c4003f12dc018f05ac5096058a048c782bd8005790812b1400b2cc5042c599c0042f1ca31f5a105cac58243bf0c79634400be22880c7ac2f82122bd8004c2005033f3200110210e0b988042a06902964bd0408c220a348028d219558d41010280f411030800bf8d71832ff017c36f18f8c1017c1ef4bd8802c20010047ca1e40005f6a0804e20005f8b362002f863ee6c2052240a022840138840c4e20005c421063d2f61013086429ac0053d0063cb2df96674691431e6df163140ff6b00a25f0401f0004bd805098a08058b0801820801ff03f9b024157abd8122971411493d0406720804e41005060⟩
private def x107 : Box := ⟨(70,⟨[31,47,761,3061,9343,16381,579583,4194271],[],324518564926184076626727984419351,109,4194272⟩),unpack 66 0x3de5b98a2120c7a987c58c01411093c90d7c0fe300021091628002101102000a9a0024b14302a62c204966c448a5cd08040142282020041020015e420162800496680146a02c818f27f45100903f8a28013e0bf182103084040206200009f8a00007ef6100b140000fdec20162800142fe6c2a004fc4801613eb1440288f8c7c51000bf2f42055900080015f05f99d08080005f7a04828c7be800a23e31f1420017eb3622c127ac58405790c815e804816684144c580283ff31a0905b7b0000fede82001fdc5800903f1ef9a081207f1a02c86c00a59ec20518f7c082447df02021005c412b29879b7bd84a9063dec202bd800ad40⟩
private def x108 : Box := ⟨(72,⟨[31,47,283,761,3061,9343,16381,131071],[],4951770053337247119541568051,93,131072⟩),unpack 85 0x43e9de07be563460ff031e05f1ef9a4035f18f2cc684051ef8a080b31432c2bd000579016059a08b059c00929122029e82702721821842017c3c8010c2100be1e4008f834502451714148a18f7b000fc03f0c7a5e84026200595ec001fac98a1028890a863c263822422c2020009c43363de29f4001fad2f41092bd06455e55bd8448d4004f87bd605f8d089291225093d040579059250c7c68009f2af58dbd66c249e01f8c79316010fa817f98a1807cf3c27c55eb1ef58d1863c92bd04a013ef410007f141000bf121501e802af0c79493e6286053d041498a00a1a420520808404121ef558c7a2c65487b100721002e20005c42000fe2c001c84021004e040009fb7c0152b3d0416cf41019c82053d04054700ab063e62821218f58b082ad161025e8202bd807bc63c0fd661f2fa054831e23ef6001f82e28407e587a1009f5350401fa5a82056a008faa43d8003fb0f80⟩
private def x109 : Box := ⟨(75,⟨[31,47,73,283,761,6121],[],36033712323371171,56,6122⟩),unpack 77 0x17da883fe3de0ff29e8c093d467dac2146a081f9259080fed26a002fdb603f93d9013e487bd4f640534802c17ef44087e61e23e05f8b00525e8024b6f40050c7bd00160bf8a22452e300b24a31f1405850f7c5004948a1028f2101000af212c86c00017ef22281e4220610140f2101001fec6a24f0c7c5887be4249e0bfc6896a017f1422540c7c6042c97141031e0f7ac502563de05f22c2152448840710015312100b1410030205a84c5065631e162c2548b8c0808121063c47e2c22894506452d16002f80fcf407e34847bcf407eb7b007fda33e2c43063c13f6d4121f2c07f2f6191bf1431f716218f50ff07bd316248c781f968a0809f5aa2c09b03f08a10108100b21e820a3c840be07a0840e20287f84c50404f85890803f08a0808417c12f6002c846fcb4b58024f0af8f78bd0003e0ab40⟩
private def x110 : Box := ⟨(69,⟨[47,761,7933,8191,9343,131071,195967,524287,579583],[],43556267056850529978889060214984344560347,136,579584⟩),unpack 85 0x7bd42be013f3634807e132392d857c4d8447d4909a08c785f8ab0f7ce005904d082827c63d736011f1640c7ce00901f818f9c00c7d813e16684b918f01f89b10a907fa28417e063d571a00504fa28207bc2c5884831eb162012b32102cb34200b140012b32101001f825ec00a3c840a98c015209a105f8509a0817c249a0859653400a09f13410c79413f63de9c02e407e13411409f228420208001204224518f8c10007e8a200801258b001259b00085412f40011808004000a041231e3de0ff0b3622407e13435009f2284009c084b30f033f163091f460a3d800a7a0028f2102916003de0e308031e0c58c0a790058b16202899001fac1f000b166c207eb018f8c0048f61011c42052280123d84047108048200d03041018f03360019f0e104093d840271080a890068304100c7833607013d8200504f914105f011201409a08806910c83de55a6c202018f5b1ef04f9180⟩
private def x111 : Box := ⟨(70,⟨[47,283,761,1531,7933,9343,131071,524221],[],20282528496207397142711781184823,105,524222⟩),unpack 74 0x5be0ff23f01fcc58644fe03f1df1278c7ce0893c15f047c07f3434d80fc26822c8268223e3de59031f3801ef18f24f04f817c9b1140ff017f34305f091360001f9120003f099084f81512116c4c50c14b8b18058a10080041602c508a04588057900058901404d880c1820002cc8002c5080958d0802e20012b3a100b12016c2af98d08f78a2e30450945100b68a000b69a0002e20003020181cc2483f00abcb6187cc7012b611421520ff45082fec2918058a09f45052a1716100b16200b1410029100058a1002e200005f9a008f95222820bf144504104104905f08c0063c13e02f934292822845013e4508a04486d455e31e936f8d02401f914011f92863c8d01203f11610a114105f011202857c0bf5cd0463c07f817d33414807e13421409f1342000fd12005f009908a249a0c831e295fa70008641042fc52d180⟩
private def x112 : Box := ⟨(72,⟨[47,283,761,1531,7933,8191,9343,131071],[],316916321384368024165289447933,99,131072⟩),unpack 78 0x39f0cf8af97f827ee3041c27c58a1837e03f0c7dc61009f0a8b1003f0f21029e820177208077160021b88063c09f0c3d53822813f631e8e080a8a0802f042005c42038c10001dcd00a04f863ee281201f8450940791004e21145bf08042020025f0602bd0804002001080800420207027ae40281e820be03c8004f858a0a808a1004e2005f01121029120910f841ef0ff9c180fca0ff099a10c7941fe26682a31e1ef07f933a11409f1342000fd12005f0099080a4c824a15f173802857c5ccd0647bc15f2d6682518f07f929a08b04f962822407e4504147a082f80f2024f0df8c0fc31f1615827c24504308810a8c7ac13e450007f807f314200fd8b7c13e47e2af59a0987c887c07e3be18f9b0863d41fe05fa68231eb027c0be9a0ad203f134124a13410bf14134102f8099084859a1001fe05f9a0004cd88020c2021010002cd0400b540⟩
private def x113 : Box := ⟨(76,⟨[31,47,73,283,761,3061],[],18019799611475111,55,3062⟩),unpack 57 0x1423ed445166a00088c01f9a8412ad23063e42d42025100903f5b0483df617b11493580240fdac2056b0809840a243fda8250b6091031f6f61b5097a0ad84bd045243fde841203f7c0805840152d800351080d88003f5049e0bf7b1067c15e84013f63fef6200f800fe5e8430f007f2fa102d6286147bd617f1610b2cc504057c1002e4401000800400162c000b90804001628095858b00a248fe2c2043884044020005c4123fe03deb141b682c508b6611404b82c5045318f1f01a11d88218f081fef40285bf2da0⟩
private def x114 : Box := ⟨(77,⟨[47,73,283,383,761,991],[],72077109546049813,57,992⟩),unpack 59 0x53508915a842057d6f436813e3df6f4315f09728a2027c28abe28201f83c84042052080840ad2001f80a8912c27c162c2481f8450450ff131810063d628202a24492caf40015e4232b0f41152690aa5649eda0918f0ff0a8c0005890c857c5ac580700fe5f440957c08082412d1629502284502240b3608a08080a098a0a81314100b141010004f8c7dbe8400fee5e832031f6b141b50945052058a08a0890007c33e03fe5e82a08fc57edec0146fc93dac0a487a10c0f410cd7c2be3befa03826209a7362100bf01fb505405f863de833618f02f9ec20597a00007ef21927f05fc23e07f160⟩
private def x115 : Box := ⟨(78,⟨[31,47,73,283,383,761],[],2254682538776533,52,762⟩),unpack 58 0x18f0b5080be49e595b0403f05348863ec535047fe541e8611bf03fc63dec6088f863e5ec649e02fd6b1632826240b02c51001720024f2c17e2c40238800c78a8a101f823f92af7b0805dc84005f3c8003b8a0029a804818f58a01218f2be800dbcb31820c78a49e6fc002d624031e02fcaf42281e82203881602f8f6201015605fbe8404000be9790a80bf5be8003e0cf8af827ede82057c13f6f6101fe03f97a08c780ff01fcc581ab621f6c08637e15f6c0813b1846fc3827dec270172103fc00fde82a0ff098b0941fe0bf22820162820b18f98c0804dc4202cc48242be007f18028c7967a0824f4100ff53d0401fea31f140b1ef18f14f60⟩
private def x116 : Box := ⟨(78,⟨[47,73,127,283,383,1487],[],18049024745259187,55,1488⟩),unpack 1 0x11cc80⟩
private def x117 : Box := ⟨(68,⟨[47,283,6091,6121,8191,9343,63463,524287],[],324519918246289569341705126567431,109,524288⟩),unpack 87 0x280714400b125281122122a28520a4bf7140051141010824b14002562c3649e2a4c7e2c0918f16b163122a282012042b612f40015e28362418b0ad893d00590f8059031f68a18a5ca2840ff86ee63033e13721848cfb68404c21165d7b001ef39be042c28b1014f21504bd814248a0a825161015141030bc08007bce718016c6b0033e09b9040f78e71400718c1080a44800a448463ec02fdec4b900bef2225477b1120b1c00a350414d21053504043250d402543c584287a0828f21051e82021b2897b012017de425c805f8a00b64bd0848af60122bd04704e420230800a7908080507908a31eb97c0240c7dac504512f41015e8200be31e7b02c81e405022842894504054484487bd6e30125063ed1600031429016284512b8a100af20029e412ab063df00030c105407a058031414816283252cf40⟩
private def x118 : Box := ⟨(66,⟨[47,283,6121,7933,9343,131071,194911,262111,524287],[],5444536310876692943693390006933604725431,133,524288⟩),unpack 80 0x1235f1bf01f927863e70631e49e29f0ff07bc0fe7084847c57c59a105f802f89a1017c129b081f8c79213612417362009f0b3200a133410c78b09f0f7ad6000be124d04054cc80505f87f8c793613809a484482a6c02be49f600fe53a02c847c57c4e0447c49ea0bf1ef27412a31e1df2d342002f84fa2842401fc580014104419b0401df5585fd29a0847ca0bf134202fc05f18f26c4015321121628325858b00e0c3241b24525f4d04a078b1005890067c070c10030810059b0017e017c9a083de17e02f8c7a74090bf81f969c1000fe5140005f09f228200a08220204212a4508b288b12a411420a262c201624014266c200b3200210220511210019100284c82c31e511414ac22c22a444842a44d00a04f84d08908f81f89a04863c03f5a68200be13e2684b007f233e9c0063c02f84fd927ce8003fc01fcd0a431e01f9734200bf0ff166c2003fb18f39b084f863c15e68203f581cd842418b08c7852e30207e03c8807f20f410a112191422c003f9045012b0bf81fa34005fc27c2cd86408f81f9180⟩
private def x119 : Box := ⟨(67,⟨[47,283,6121,7933,9343,131071,194911,262111],[],10384648695994165302007087734263113,114,262112⟩),unpack 65 0x43e0ff92c50c15f01f9714424f14f87f831e03f9b21417e1fe063e68200be13e31eb9b0800fed33810c0324112093c7bc6ac0505f87f831e9a08a0bf0ff18f4701463c3be4ae6822fe908f859b102fc05f09a180be2c73a109f029340017c4a28202a24002f961cd04022442a0d5cd8800a48031e079ee99c0ac0cb36114241ff5420a5ca682a55e121ef9c0a41431f34091424f1e787fd68023e505f89b0817e017ee2c2017c4c5840fcb08b002fe07e61e924fb9e00c788fc3fc1ef03f8b180bf0b1220bf00be228205f0945840fc63c911612463c3fc3de8e08508a0005f09f1141001f912115f5807f28d01417e11410bf00be22812a17f2d142005f09f3d044807ef6017f5047d28a0847c0bf2a28205f817c63c8b080a8908915e83258af60013e03fb458418882000ff007f141b077c27c58c0007c7bc15f01fae284b027c07e31f1612403f2282242c50031e07f807f14118f5877c27cb1c0⟩
private def x120 : Box := ⟨(69,⟨[47,283,6091,6121,7933,8191,9343,131071],[],10141349213282849385157684940893,104,131072⟩),unpack 73 0xff8df8c7827c97e2c42df0cf8afd81fcc58803e31e27f384fa893e6c455f621f181f9878f7ce0831f20ff093622d413e268431e5a827c9b0ac918f01fa6856122cd0122d8bf8df927cf0447c0a17e9a11801910a804d84042018342005f8017d341017c1334100599029604f93410901f9341050bf13410bf002f932102f82534100a99016a09f1341518f5813e4d04b480fc31f3412d23be07e18f9d007bd42be027e6840c7a83fc99a0c8f7863c0ff2cd04a31eb1df09f27022d22fe07f1810a05f87fc508040000fe28213ea588b00c7893d437e04fcd8031e5fe37e709f54f000afd80fc67e284057ec07e33f14118f16f83fe419f9b0927a86fc0e68618f907f80fc9a096a09f1341b247bc07e18f9a09403fd33420bf02d6702592519f9a00013e59a0ac00fe53600f782be06684009f1664418f5827c3deb3412d203f45845013e8a102f80890002810805890aa5622c205228402201000800210202101028c7ac09f450018f07f803f9a0a9609f228049e3dea15f073601ef19f857ec07e3ff360⟩
private def x121 : Box := ⟨(66,⟨[47,73,6091,8191,24481,524287,579583,1015423],[],332307577700050466624494599042009421,119,1015424⟩),unpack 45 0x18810234a9278dfd9141031e1fea3de8b10594e288b0a17e8a024017d1211ef04bd0d66c350450d2048c7857e10080902f60083084507902c81e82a90d615a86d00288911228ff8f7c601431e488fbd0048f780ff63440b728c1008404c50402c484006480a03c800538a080182080840171080720b831d40951bf591404a83c84a18f0ff0f7bd04584f863dec202bc8c507902a43500047108549e8201c82021003020⟩
private def x122 : Box := ⟨(66,⟨[47,73,6091,7933,24481,524287,579583,1048447],[],332307588008088885248857591055401447,119,1048448⟩),unpack 39 0x16c0d1441457d2448c027d6f62092bd0012af4001fe518f4508438dc861c47210b956a00dfae547fcfc02893d800172080840ad202af1e78c79c0fd1c20c792545801617e31410151210a93d04507a004f8a31f67b0123df617b180584028c787f87bdf036255ac217e16dac205f24d601463c3fc3def61b12ad4200b084a18f4b6802fc29a8205f06900a0f21172a7908953bd84147a08082d64abc87c63cf60⟩
private def x123 : Box := ⟨(67,⟨[47,73,6091,7933,8191,24481,524287,579583],[],2596155507502292494588083640217191,112,579584⟩),unpack 51 0x63c0a13f14559578f7831eb183507bc57d249f1611613e0c7c5883de518f2630605224224acf61051e420a3d05407a08c0e4101080809033e3160501e400a4c50802c5044805f8a04ac53e800c787f95122b12a7a1da893d802fc28f4202f81e420b57a0017c0f21009c40b093e55f802c27c18f8a0848f780fe2c20f78a98c00a2be48f7c586c495e856a48f600bf0a3d040be079000fc03eb1ef063cc0fe3044d82f6201308050ff063de8207e24d810130844a9a82146a080c6101080805079048c79578f78af60⟩
private def x124 : Box := ⟨(68,⟨[47,73,283,7933,8191,24481,194911],[],77371347515801772292042153,87,194912⟩),unpack 42 0xffb81d72205fc3fc1ef97d1017c4bbd10485ac2a25680071731014f22700be31ed41086a4110820140bf24f78b00088c0c20107660092b5040fc91a820310440c21281e41202d4110308b42352124ab6b0a82d025605f590944908080047c17dac2a0691082d0001720804e215096b0282fc76a0805f1b6047bc05b8017f0ff1278f7cbd894b1b58428d20908fa8dc014969048efd82d40⟩
private def x125 : Box := ⟨(65,⟨[47,283,6091,8191,63463,97927,131071,149503,524287],[],10889090317729436158330701068861511099127,134,524288⟩),unpack 40 0x141fe039a1d813e033435a827c0c7cd84918f01f97342004fa93411409a00b61334111f1218f2cd040be124d082024422813800149a08a04c816c09f099116c13e0c7a6c21422862407e45841888100027d5140101a04202a2821020420b6458802382002423f1a102912100c7a82fe6c0ab027c8a093603f22822c845042fc28890817c25141482a2c2a022c20210102407e0990aac13e2280907f824d82d42be07360⟩
private def x126 : Box := ⟨(66,⟨[47,283,6091,8191,63463,97927,131071,149503],[],20769331144448434079675256241069321,115,149504⟩),unpack 75 0x1bf1c07fb16304102324f027d4d8d08808120167162b028afc58ca04490507908c7bd42ff68e001f957c847f6fa104f80bfac50403f18f047e62802809f7908505fc27e2c028584fcd006073001f80f2101fc85c50004efc7bc57e38201c80a13f602ff14001f81e40a13f60f4005f80fc63cb8b0047c07e262820bf02c48417c5a47fe2c4053d0840720080e20092a2821bf14e8b0ac27c2bd840372128027de425004fc600009f7d001fe0714300fc1121030b88417c5a5f4000fc1322037e31e5b99c08434f24118f01ac50831e06b1612c0463e6c21422420a2282013408031e0359b014089082f85a63420060820017e2c1201f84488027d48a083fc55e30f18f05f8b0807e1ef2afb458493c3de31eb57b084f8c7aca7b0804e21029e42056b0140f42009f53d0040ce21029e821038840390828790d8596c0008404001f⟩
private def x127 : Box := ⟨(67,⟨[47,73,283,6091,8191,63463,97927,131071],[],10141342806129212710221826355311,104,131072⟩),unpack 76 0xd04f867e28601f0703f4c5080ff00fd3162027c3ac50863c3be07e0ee681201f84501409f0e9a14d807e134100ff5067e68402566881d307920027c0a99080599a180903f9a0940f20002feb342000bf03fac00003f8a000a1df15fae0040810a56a0f7c58804c5915208a1824b1a101003a4b3c10110400a1e4202000b1435816340242c5803de9059c00058910058a0800c88001668001624200b34018f145c589618f131a22416284142284243df659d00951f4014134112a2340482c50424f958b38058262c2482c484482cd0140264204fad849f141027d6c24f8d0000fc99a08301920a804c84a5c9141517245842548b0804188040021010001f839908325f19f38c9042fc02f9631f321511f017e31e8b05818b34118f907f824d0431f247e1fe61e12af9e006fc04fb62c2003f3c506c37e00fdb360⟩
private def x128 : Box := ⟨(66,⟨[47,283,8191,12241,63463,131071,149503,194911],[],83077746703272618602400995662434403,117,194912⟩),unpack 87 0x1efd09fb8b102c0fe62861fe23f0af80fe634409f03fc58b1283be09f2e6c600be09f26827180c90540264251244865431eb23009047c07e18f9b002fd85fc0f7ccd045fd211f07bd668243e17e02f969b1027c17c114200fc116000fc11200df82f84ecf046fc1fe0a9c08c787f80fc05f927ce85207e031f14201316350262826027100058a1026d630000b3200030410059b05a8063e2c36a098a1240b1421409a100a4c8004008208362a463df80b504cd02400fc8912411f01fa2c017ea11f08a08bf85fa847c468240fc07f89b15a804f93624d82fe03f4e002fd6c2fe134117f05f4847c4d0423e505f89a08af82fc05f13611b80648413e282683207e00c7cd04a05cd0463c04cd85602cd04b016a81603f904d046c91161b494450572511614a822c201042011016512000191000840405009f268217eb007e4d04017c1fe99a0980192100fe41180b03f002fe68213f607e31e11800581fcc50640afacb34118f501fe94d85631e1df04f96742282fc1fe18f9b085f802f97340b037e18f03f99b007f8681fcc50463c27c1bf3966c23df607e0af8d3610c7c80ff0cd045fd6a04f934191df0c7a94f83fd3a0⟩
private def x129 : Box := ⟨(69,⟨[47,73,283,6091,7933,8191,24481],[],2417867014784945924195293,82,24482⟩),unpack 78 0x1c27c6bd1007e0509f7a32d2118f7a081fae431ed6024f5a4231f1411ef18f4aade82b292f4108fc857a0817ea1e8202fd4dc0501e44027d6d621256a004ab50027d431f66b003de18f2bd8407fa863de84027cb7b1009840031e57a04853584a0d4101840206710941b48404f8d22013eb6c080a88242ad8243de2b581416716400f94131429283c5056455e3de31e78a0807fa863e2c4013e5c588027100063cb1409053d84a12f41021c41202c504a1ef0c78e2c212a7905a869c585404488b23de31e745042d8de84013eb7a100af2201d19f720808810d840086710281a80a06a08080027d6f42009f24fb7c080584120ad6095b1af40b0284fc509655e24f284fc6064a3de3bd84a49a820a6905c82bd00122f430c7927887be5f020838856d243e31e7a03980b90540790ca8c7d8d4018f24f122f60⟩
private def x130 : Box := ⟨(71,⟨[47,73,283,6091,6121,7933,8191],[],604540827478397696254213,80,8192⟩),unpack 81 0x2c87bc31e7b18487c7bc1fe57ef431e4d7b20495e822562f420af80bf6d8302510015a8001f8b2003f24690893ab610a590a82c84b63dfab80015e4c25463ede8031e2547bee2c0a2e4f41037641009b188042020009c84016304ac19f17e0014800627100495e8205690281a4009f18f0437b12411e82083885492df00701720cac2bd0655636000fe0ff8df8c784fdbd05421f1ef0ff18f7b01d253c900be7351bf1e861a8af87bdf0403f1a09f19f7a111f8d09fb7e0800fe5e8417f007f2fa1501142029e284505c50027ec0b1611403fe2c32007fc584a009f8a0863c023e07f36124b05f26c2149b8c0140890480b14195022825908f88a02807f8cfbe00310af897e2c40467c1fe3ff16200fa824f07f8cfc50457c21f027c67e2c20ff003fd8a08c783fc43e2af03f19f9e00119f0ff0c7c50644fe115f0f7c700310af92fbd0408cf87f8c7bd06408af8f7bd80e91bf53d04727f91bf524f8c035d243ea8a0355643ed60⟩
private def x131 : Box := ⟨(66,⟨[47,3967,6091,9343,12241,16381,579583,1048573],[],332307197318019959221396066946069251,119,1048574⟩),unpack 46 0x16c922860a09f7a005b0e28407bca31f7160052e24424a3fe8a10956a30202dc5880238200087043010048b14302827e28801204204f802fc58140791808140d210104a835800903f8a2802e20015120902bc8401710002e210102825141500bf3d04005f79000af601ef0a49e09f8b14a81e86002fbc8140d210104a8358404090a7c028027de8021698a0c8807fbd00a7cb9519f7e0482dbd000a790850f20⟩
private def x132 : Box := ⟨(68,⟨[47,283,3967,9343,12241,16381,194911],[],4951760418711262150811170927,93,194912⟩),unpack 59 0xa3de1bd0c3fc509f0c7bd0c057b1480ef81fbd8423f023e07f14200be1e4200b884c559e82022010008540d8005fc02fdc588040017c3d00003f791142d016003f8a0027c03f35842fe07e1b42a069080bf017de42043885407a0027ec07e6a0807f23506c29a832a59a44950d41009c40952cf40093ec57c2f610a13e3d0400fcd42511f06e0a81a42503d000620a81a42503d00063c5a842e55b06003f6908007ef400a5910128880400a6a000a88804005690014420bf0bc007f92ad41027cab41504f8b61029044144205f02fcd60⟩
private def x133 : Box := ⟨(68,⟨[47,283,3967,6091,9343,12241,16381,524287],[],81129904196284008096038144797669,107,524288⟩),unpack 58 0x503fd3144b1ef031e07f316526c545041641ff14129a19f45080fa8b158063c630450228400322102c07f340501141005021504a240504a684a0228202100502050133410059a08024884a026400b145080141840420092219001f936002c538024f29a19f8d0007cb20f43009c422ca13ef60526c63cf601643c8463c2c87fbd01231e59628424a7908591ec2b0a13ef6092c63ca8a1028f42015e40013880a9b24f6c60416463d16102da28200e082024f30f09f8e0140f21b28c78f7927cbe002813e8a08240fd141029e240287bc3fd31619003f3d84a0ef41501e4162827cf40⟩
private def x134 : Box := ⟨(61,⟨[47,8191,9343,131071,194911,579583,1048573,12534271,16248703],[],2923003319826970630572692786974982965329336294829,162,16248704⟩),unpack 63 0x3fe2bf70497f648600324314133210a262822c2c5056293144144bd0052e516200b120005c412507a08a25f00a9168a105251410030200a1e820200a13321512228014135215122e6c037f2b5114200502007f8a230408208600fc2284021c080041c88001f84504041c88001f8268004f80c7c60408410400fc268018f127d947be282b0f7c8b16203df25470c0140801c6841808c0271000c502001852200110080014080042018a440063d568e0b831d420210050204863d4b8c0828f62025f0402204abc80125890008402c48003984042020⟩
private def x135 : Box := ⟨(63,⟨[47,9343,24481,126943,131071,194911,524287,579583,1048447],[],2854495832601920349479624078234313410512520497,152,1048448⟩),unpack 63 0x142fc3fc93c7bc9b1049e05f09f18f1ef4e0b4302f2422d40e6c0b2458a0ad9222c22ac45881b830210ff8a1ef98b0812b1411ef049e31f2b1a0009022029121063c90ff2cd800526402c59d9a1018f2d33420a073430a1fe1354025422802457c0cd84041c8840a44802d259a082d25aa0048b14204962c205228270c41840a44842826420c792faae53c05122282055c5042c98a080589081259a0002f84f8c79341026c668360594d052063ed62844863d6b161516945880b68b180a8a000a8900098b0801810802cd0024a8a082d91810050220151212400fd34000a9904a818fb4504a0c7ae628216958a0849514102da28200e0c200604200b320⟩
private def x136 : Box := ⟨(64,⟨[47,283,9343,24481,126943,131071,194911,524287,1048447],[],1393799198089563460113104791100344032131797,141,1048448⟩),unpack 59 0x495783fc93c63c59b083be07e31f25cd0808f8afcaa28217e017c45080be1ef26e3420b958b101417f1420b613e7a005b04fa2800282fe68416c13e3df1400b604fa68005f0945043fc0b314005fd6a4cd0447c0bf509a102fc05f09a100be26e2821fe0598a000be2c734100491081569c1c80a9a18b039a004805f9a00581d50002a64601534000a9a0002aa8002538100a990802aa800bf017c450405f128a080a890d81f8c783df28a11525a3036054588a0448c5044880a45000a2680282242029340149134049622c2282242149268095831eb1611ef2c968b0863c5262c24822c41422440a224201534005493400a1121010d240⟩
private def x137 : Box := ⟨(64,⟨[283,8191,9343,24481,126943,131071,194911,524287,770047],[],178406235835633326248509600035757248819260741,148,770048⟩),unpack 56 0x523f09f18fb13a1063c77c0fee49c0805f09f593430165321b02c957ce00007f369a081f8c7807f893e7420047e66c80017d342030a0441654501424f41284bc8463c0af8000ff496682003f224000b340501122001f91410c0a040004f966c0002fd66420017eb540003fb918f4d040fc01fe17f9a1812b9b148059a10027d45480a0268203140800421012200027c31f381b00bfa66c49b06fc63cb361000fc7bd75610031e49eb54095b045042894c8404acd8824a4c8640a8b00001fcc800ffcf3c47c27c93e78231e091dfb9a1ac0b33425011210027d6282001fdc604040480b5410a12aa080319105c816242b902cd8063e4023f180⟩
private def x138 : Box := ⟨(65,⟨[47,283,8191,9343,24481,126943,131071,194911,524287],[],10889066620965689540612392752235370950741,134,524288⟩),unpack 55 0xa0ff04cd0e47bc07e31f6268607f017c27c1e684007e31e1cd080be37e127a6c3361b1bf0b24d0521fe0c796284509f0c7d927a2c40954589204608104080042141320b18f0a4684a044885908a00b209a0025463e2840262c6a02282012042053c58000c1080958b001259b0005890802cd0063c1571615818f4c6849058a089059b00a13e18fb45041bf01fae62c2057c958c0d831e13e230492c0fc8b10a4da283250b8a09408a00a4d93419285a68250266809007e450492c0fc9b006de0be13e3de49e79d01463c77c87ee51611df2c5fe551811ef0bf017c63ed1c3482a30002a240095448007e01f⟩
private def x139 : Box := ⟨(63,⟨[47,6091,9343,24481,126943,131071,524221,524287,579583],[],44601513510701551198498059406243265410918351,146,579584⟩),unpack 83 0x63cb92a6842feb4a987867e74417231e19a1a80abdc7be70402d66861b78f3d72b3a2031e1534000b12006de2e56b04031e155400059904816b34000292101a293080b555041654d500068a8c003deadb9a18f78063ed66869028c7aa460032200059912c07e09a000589080840c1810969017e242494450645047d181b548450052463d7340584ac5043de4a91422c597b0031e592280b6094d04509890042f58d67440b2af09f59c180181000a8b0880e2002b427e6840162412001fc4800526a84029341010dc828c7a6c25013409005ab09424558402ccd00063c799b082c6b36102493c556101573419018f2dce00256c990831e4adc5043df628c7cc584b907bd62c2254458402084282280021020910047d2518f26c205f95631e9b0805f129a02c2bf2a0cfcd84907fa89a08504f89a08007e4c8402a642ab241ef9b0850b9a1004ce04016682090b5600099b0800c90400b540⟩
private def x140 : Box := ⟨(66,⟨[47,283,8191,9343,24481,126943,131071,194911],[],20769285946372291398818572179427243,115,194912⟩),unpack 50 0x2be0cb16300fc63e4b8a0823e953c842fc05f0f4202f893e040a17ef610430800be24f41029e4001f00b122480fc224248ef81f8c7da302047c57e5514205f093d7231f18109f031e49f6b16201f8918f4508cd390810810200070629063c1fe58c08480fc31f3a000b1210059a000fc5ca2c202a2846704188a908a01408908a909a0004104042021220003f1122485ac5052a08a08208208038308084006440095b890d8df8c78a49f314148afd858a08a1ff22282013ea458400fc450402082a022425122681231e0ff0b140⟩
private def x141 : Box := ⟨(69,⟨[47,283,3967,6091,8191,9343,24481],[],154746432427075937926408537,88,24482⟩),unpack 72 0x350af9e84041fe3fef620701fec50c07e001fbc5082be038a1013e059a2007c3de03f18fb4a68004f9278c7acb361095224217e1445040be045040140866c18f2a2c0a04fac8a0013e0b122480fc7bc63d71405b04f87a0486fc0f361b027c16686924f01f8f78c7ae68218783fe5493cf7e782003f13220b16668049e2af0f780fe6e700b04f9278f7863d66c229728a1004fa9141001f912100b1215b063e48a08a491620124852e3000200100080054584020c202101008f84aa2820bf0a450405f13714150922840820400522c20106101080816c09f0c7a28031e4fe1c07e33f3600d09fb7a08027edec2003f97a0d8d7cabc7bc07f31c0022df0ff1ff8b086827ee28210f837e13f718100af81fcc50641bf057cb3411ef5057c93c1ff33615809f00fe6824807f64d06c50bf8dfca6c22ff2023ea9b0817c1373422ac4a7020a1e70202000b3320⟩
private def x142 : Box := ⟨(74,⟨[47,73,283,3061,3967,6091],[],18456715016433142837,65,6092⟩),unpack 86 0x24d6230a6b1482b50c0fe10610c9463c9fcd610a1fe31ed42003f76a10a4b48240ef61902bc8ca5a5e4090c7ad5f020a6a02c966a0015f04f8cfbd0403fc0fe5e4231e27f03fc0fe62c13655e5360240af422923d05433e31f23d0960df8de8805f009f2bd1463c487fd628451ef92bf73f04384e62001f9e4002100b08406208084040b2b1b1621522284053d080579000af2005114104962402a47a08099c82013884127caebf024595e86026108a1b0400be690008401710029a4214690ac31ea13ed80b50c7957c9f82524d61172ad600903f3d04087110119c40a24d4011f063c0fd2f6202f8348408c220a13e69002ac840a4002f834864b53504a91a8209f14d409007e6a000fc503fe5e44b2813ef40b18f2827da8001f952af18f1279ec251ff59a823c86fdac4246fc57db020a1fed410287fbd801a9a4206a2bef4018f2af24da0⟩
private def x143 : Box := ⟨(78,⟨[31,47,73,283,383,1523],[],4512327866697319,53,1524⟩),unpack 58 0x1c19f0b10423e1ef0b584c17c31e23f6c101f8b358803e604c4218a6a0cd82bd08b20f4150cfc87b0944fe1bf24f7b1187807e24fb7b18f7d9578a18f8a10525e4432c63d5f00790c795e821ad897df020a6a100840171000c804a957ac63df022cd9b40b624f442d46a0854b500495a420f7c95b40286909e546a0164b6b00c05c422d957c9f04152d202d47bc7c0809f0f4100dc8402105962c0a0690804e20041e4403772093f8027ee2c0040ff18f8a04ad83d04a91a824a8d4103b10406c2100dc8031e614f60096b81095a09855a0c883504a0d21928f78d60⟩
private def x144 : Box := ⟨(78,⟨[31,47,73,127,283,1531],[1],4512343338181101,53,1532⟩),unpack 20 0x13ff457e93e2c42033e1620983de56b081f8b3505c49b02314d41b1ef124f81281e4325b0f60187fcf7dd8c66137fd1ff631688dfdc7fd8c44bfa07e59e80d03f59a803fe21ce400daa41d09d48233ee0d8804be2abe33e7be6c612bfd1c2e40⟩
private def x145 : Box := ⟨(78,⟨[31,47,73,127,383,1697],[],2256315737032729,52,1698⟩),unpack 1 0x67c2c40⟩
private def x146 : Box := ⟨(78,⟨[31,47,73,127,283,2297],[],2256662888700629,52,2298⟩),unpack 1 0x2c20⟩
private def x147 : Box := ⟨(78,⟨[47,73,127,283,383,3967],[1],144452887352609001,58,3968⟩),unpack 1 0x30c20⟩
private def x148 : Box := ⟨(78,⟨[73,127,283,383,5827],[1],4514515897664523,53,5828⟩),unpack 1 0xa20⟩
private def x149 : Box := ⟨(78,⟨[31,47,73,127,283,383,6143],[],2311452541569564733,62,6144⟩),unpack 1 0x20⟩
private def x150 : Box := ⟨(78,⟨[31,47,73,127,383,6791],[],9029251720795087,54,6792⟩),unpack 1 0x20⟩
private abbrev G (x : Box) (rs : List Box) := checkWith OMA.ResidualRows.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def ticket (x : Box) (rs : List (Ticket true)) (h : G x (rs.map Subtype.val)) : Ticket true := give x rs (useExact OMA.ResidualRows.choices_eq_reference h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a0 : G x0 [] := by decide +kernel
private def c0 := ticket x0 [] a0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a1 : G x1 [] := by decide +kernel
private def c1 := ticket x1 [] a1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a2 : G x2 [] := by decide +kernel
private def c2 := ticket x2 [] a2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a3 : G x3 [] := by decide +kernel
private def c3 := ticket x3 [] a3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a4 : G x4 [] := by decide +kernel
private def c4 := ticket x4 [] a4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a5 : G x5 [] := by decide +kernel
private def c5 := ticket x5 [] a5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a6 : G x6 [] := by decide +kernel
private def c6 := ticket x6 [] a6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a7 : G x7 [] := by decide +kernel
private def c7 := ticket x7 [] a7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a8 : G x8 [] := by decide +kernel
private def c8 := ticket x8 [] a8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a9 : G x9 [] := by decide +kernel
private def c9 := ticket x9 [] a9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a10 : G x10 [] := by decide +kernel
private def c10 := ticket x10 [] a10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a11 : G x11 [] := by decide +kernel
private def c11 := ticket x11 [] a11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a12 : G x12 [x11] := by decide +kernel
private def c12 := ticket x12 [c11] a12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a13 : G x13 [x12] := by decide +kernel
private def c13 := ticket x13 [c12] a13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a14 : G x14 [x9] := by decide +kernel
private def c14 := ticket x14 [c9] a14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a15 : G x15 [] := by decide +kernel
private def c15 := ticket x15 [] a15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a16 : G x16 [x13,x10,x14] := by decide +kernel
private def c16 := ticket x16 [c13,c10,c14] a16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a17 : G x17 [] := by decide +kernel
private def c17 := ticket x17 [] a17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a18 : G x18 [] := by decide +kernel
private def c18 := ticket x18 [] a18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a19 : G x19 [] := by decide +kernel
private def c19 := ticket x19 [] a19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a20 : G x20 [x18] := by decide +kernel
private def c20 := ticket x20 [c18] a20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a21 : G x21 [x20,x19] := by decide +kernel
private def c21 := ticket x21 [c20,c19] a21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a22 : G x22 [x21] := by decide +kernel
private def c22 := ticket x22 [c21] a22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a23 : G x23 [x22,x17] := by decide +kernel
private def c23 := ticket x23 [c22,c17] a23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a24 : G x24 [] := by decide +kernel
private def c24 := ticket x24 [] a24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a25 : G x25 [] := by decide +kernel
private def c25 := ticket x25 [] a25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a26 : G x26 [] := by decide +kernel
private def c26 := ticket x26 [] a26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a27 : G x27 [] := by decide +kernel
private def c27 := ticket x27 [] a27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a28 : G x28 [] := by decide +kernel
private def c28 := ticket x28 [] a28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a29 : G x29 [x23,x15,x16,x25,x26,x24] := by decide +kernel
private def c29 := ticket x29 [c23,c15,c16,c25,c26,c24] a29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a30 : G x30 [x28,x27] := by decide +kernel
private def c30 := ticket x30 [c28,c27] a30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a31 : G x31 [x30,x29] := by decide +kernel
private def c31 := ticket x31 [c30,c29] a31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a32 : G x32 [] := by decide +kernel
private def c32 := ticket x32 [] a32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a33 : G x33 [] := by decide +kernel
private def c33 := ticket x33 [] a33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a34 : G x34 [] := by decide +kernel
private def c34 := ticket x34 [] a34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a35 : G x35 [x31] := by decide +kernel
private def c35 := ticket x35 [c31] a35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a36 : G x36 [x34,x33] := by decide +kernel
private def c36 := ticket x36 [c34,c33] a36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a37 : G x37 [x36,x32,x35] := by decide +kernel
private def c37 := ticket x37 [c36,c32,c35] a37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a38 : G x38 [] := by decide +kernel
private def c38 := ticket x38 [] a38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a39 : G x39 [] := by decide +kernel
private def c39 := ticket x39 [] a39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a40 : G x40 [] := by decide +kernel
private def c40 := ticket x40 [] a40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a41 : G x41 [x40] := by decide +kernel
private def c41 := ticket x41 [c40] a41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a42 : G x42 [x39] := by decide +kernel
private def c42 := ticket x42 [c39] a42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a43 : G x43 [] := by decide +kernel
private def c43 := ticket x43 [] a43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a44 : G x44 [x41,x42] := by decide +kernel
private def c44 := ticket x44 [c41,c42] a44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a45 : G x45 [] := by decide +kernel
private def c45 := ticket x45 [] a45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a46 : G x46 [x45] := by decide +kernel
private def c46 := ticket x46 [c45] a46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a47 : G x47 [x46] := by decide +kernel
private def c47 := ticket x47 [c46] a47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a48 : G x48 [x47] := by decide +kernel
private def c48 := ticket x48 [c47] a48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a49 : G x49 [] := by decide +kernel
private def c49 := ticket x49 [] a49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a50 : G x50 [x49,x48] := by decide +kernel
private def c50 := ticket x50 [c49,c48] a50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a51 : G x51 [] := by decide +kernel
private def c51 := ticket x51 [] a51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a52 : G x52 [x51,x50] := by decide +kernel
private def c52 := ticket x52 [c51,c50] a52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a53 : G x53 [] := by decide +kernel
private def c53 := ticket x53 [] a53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a54 : G x54 [] := by decide +kernel
private def c54 := ticket x54 [] a54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a55 : G x55 [x53] := by decide +kernel
private def c55 := ticket x55 [c53] a55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a56 : G x56 [] := by decide +kernel
private def c56 := ticket x56 [] a56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a57 : G x57 [x56,x54,x55] := by decide +kernel
private def c57 := ticket x57 [c56,c54,c55] a57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a58 : G x58 [] := by decide +kernel
private def c58 := ticket x58 [] a58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a59 : G x59 [] := by decide +kernel
private def c59 := ticket x59 [] a59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a60 : G x60 [x59,x58] := by decide +kernel
private def c60 := ticket x60 [c59,c58] a60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a61 : G x61 [] := by decide +kernel
private def c61 := ticket x61 [] a61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a62 : G x62 [x60,x57,x52] := by decide +kernel
private def c62 := ticket x62 [c60,c57,c52] a62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a63 : G x63 [] := by decide +kernel
private def c63 := ticket x63 [] a63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a64 : G x64 [x44,x38,x43] := by decide +kernel
private def c64 := ticket x64 [c44,c38,c43] a64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a65 : G x65 [] := by decide +kernel
private def c65 := ticket x65 [] a65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a66 : G x66 [] := by decide +kernel
private def c66 := ticket x66 [] a66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a67 : G x67 [] := by decide +kernel
private def c67 := ticket x67 [] a67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a68 : G x68 [x66] := by decide +kernel
private def c68 := ticket x68 [c66] a68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a69 : G x69 [x68,x67] := by decide +kernel
private def c69 := ticket x69 [c68,c67] a69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a70 : G x70 [] := by decide +kernel
private def c70 := ticket x70 [] a70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a71 : G x71 [] := by decide +kernel
private def c71 := ticket x71 [] a71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a72 : G x72 [x71] := by decide +kernel
private def c72 := ticket x72 [c71] a72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a73 : G x73 [x72] := by decide +kernel
private def c73 := ticket x73 [c72] a73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a74 : G x74 [x73,x70] := by decide +kernel
private def c74 := ticket x74 [c73,c70] a74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a75 : G x75 [x61,x62,x63,x64] := by decide +kernel
private def c75 := ticket x75 [c61,c62,c63,c64] a75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a76 : G x76 [x74,x69,x65,x75] := by decide +kernel
private def c76 := ticket x76 [c74,c69,c65,c75] a76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a77 : G x77 [] := by decide +kernel
private def c77 := ticket x77 [] a77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a78 : G x78 [] := by decide +kernel
private def c78 := ticket x78 [] a78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a79 : G x79 [] := by decide +kernel
private def c79 := ticket x79 [] a79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a80 : G x80 [x79] := by decide +kernel
private def c80 := ticket x80 [c79] a80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a81 : G x81 [] := by decide +kernel
private def c81 := ticket x81 [] a81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a82 : G x82 [] := by decide +kernel
private def c82 := ticket x82 [] a82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a83 : G x83 [] := by decide +kernel
private def c83 := ticket x83 [] a83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a84 : G x84 [] := by decide +kernel
private def c84 := ticket x84 [] a84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a85 : G x85 [] := by decide +kernel
private def c85 := ticket x85 [] a85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a86 : G x86 [] := by decide +kernel
private def c86 := ticket x86 [] a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a87 : G x87 [x86] := by decide +kernel
private def c87 := ticket x87 [c86] a87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a88 : G x88 [x87] := by decide +kernel
private def c88 := ticket x88 [c87] a88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a89 : G x89 [x88] := by decide +kernel
private def c89 := ticket x89 [c88] a89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a90 : G x90 [x89] := by decide +kernel
private def c90 := ticket x90 [c89] a90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a91 : G x91 [] := by decide +kernel
private def c91 := ticket x91 [] a91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a92 : G x92 [x81,x82] := by decide +kernel
private def c92 := ticket x92 [c81,c82] a92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a93 : G x93 [x80] := by decide +kernel
private def c93 := ticket x93 [c80] a93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a94 : G x94 [] := by decide +kernel
private def c94 := ticket x94 [] a94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a95 : G x95 [] := by decide +kernel
private def c95 := ticket x95 [] a95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a96 : G x96 [] := by decide +kernel
private def c96 := ticket x96 [] a96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a97 : G x97 [x90,x85,x83,x84,x92,x93,x91] := by decide +kernel
private def c97 := ticket x97 [c90,c85,c83,c84,c92,c93,c91] a97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a98 : G x98 [x96] := by decide +kernel
private def c98 := ticket x98 [c96] a98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a99 : G x99 [] := by decide +kernel
private def c99 := ticket x99 [] a99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a100 : G x100 [] := by decide +kernel
private def c100 := ticket x100 [] a100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a101 : G x101 [x100] := by decide +kernel
private def c101 := ticket x101 [c100] a101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a102 : G x102 [x101] := by decide +kernel
private def c102 := ticket x102 [c101] a102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a103 : G x103 [] := by decide +kernel
private def c103 := ticket x103 [] a103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a104 : G x104 [x103,x102] := by decide +kernel
private def c104 := ticket x104 [c103,c102] a104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a105 : G x105 [x104] := by decide +kernel
private def c105 := ticket x105 [c104] a105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a106 : G x106 [] := by decide +kernel
private def c106 := ticket x106 [] a106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a107 : G x107 [] := by decide +kernel
private def c107 := ticket x107 [] a107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a108 : G x108 [x107,x106] := by decide +kernel
private def c108 := ticket x108 [c107,c106] a108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a109 : G x109 [x105,x99,x98,x95,x94,x97] := by decide +kernel
private def c109 := ticket x109 [c105,c99,c98,c95,c94,c97] a109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a110 : G x110 [] := by decide +kernel
private def c110 := ticket x110 [] a110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a111 : G x111 [] := by decide +kernel
private def c111 := ticket x111 [] a111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a112 : G x112 [x111,x110] := by decide +kernel
private def c112 := ticket x112 [c111,c110] a112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a113 : G x113 [x108,x109] := by decide +kernel
private def c113 := ticket x113 [c108,c109] a113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a114 : G x114 [x78,x77] := by decide +kernel
private def c114 := ticket x114 [c78,c77] a114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a115 : G x115 [x112,x113,x114] := by decide +kernel
private def c115 := ticket x115 [c112,c113,c114] a115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a116 : G x116 [] := by decide +kernel
private def c116 := ticket x116 [] a116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a117 : G x117 [] := by decide +kernel
private def c117 := ticket x117 [] a117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a118 : G x118 [] := by decide +kernel
private def c118 := ticket x118 [] a118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a119 : G x119 [x118] := by decide +kernel
private def c119 := ticket x119 [c118] a119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a120 : G x120 [x119] := by decide +kernel
private def c120 := ticket x120 [c119] a120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a121 : G x121 [] := by decide +kernel
private def c121 := ticket x121 [] a121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a122 : G x122 [] := by decide +kernel
private def c122 := ticket x122 [] a122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a123 : G x123 [x122,x121] := by decide +kernel
private def c123 := ticket x123 [c122,c121] a123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a124 : G x124 [] := by decide +kernel
private def c124 := ticket x124 [] a124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a125 : G x125 [] := by decide +kernel
private def c125 := ticket x125 [] a125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a126 : G x126 [x125] := by decide +kernel
private def c126 := ticket x126 [c125] a126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a127 : G x127 [x126] := by decide +kernel
private def c127 := ticket x127 [c126] a127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a128 : G x128 [] := by decide +kernel
private def c128 := ticket x128 [] a128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a129 : G x129 [x123,x124] := by decide +kernel
private def c129 := ticket x129 [c123,c124] a129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a130 : G x130 [x128,x127,x129,x120,x117] := by decide +kernel
private def c130 := ticket x130 [c128,c127,c129,c120,c117] a130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a131 : G x131 [] := by decide +kernel
private def c131 := ticket x131 [] a131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a132 : G x132 [] := by decide +kernel
private def c132 := ticket x132 [] a132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a133 : G x133 [x131] := by decide +kernel
private def c133 := ticket x133 [c131] a133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a134 : G x134 [] := by decide +kernel
private def c134 := ticket x134 [] a134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a135 : G x135 [] := by decide +kernel
private def c135 := ticket x135 [] a135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a136 : G x136 [] := by decide +kernel
private def c136 := ticket x136 [] a136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a137 : G x137 [] := by decide +kernel
private def c137 := ticket x137 [] a137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a138 : G x138 [x136,x137,x134,x135] := by decide +kernel
private def c138 := ticket x138 [c136,c137,c134,c135] a138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a139 : G x139 [] := by decide +kernel
private def c139 := ticket x139 [] a139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a140 : G x140 [x138] := by decide +kernel
private def c140 := ticket x140 [c138] a140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a141 : G x141 [x139,x140] := by decide +kernel
private def c141 := ticket x141 [c139,c140] a141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a142 : G x142 [x141,x133,x132,x130] := by decide +kernel
private def c142 := ticket x142 [c141,c133,c132,c130] a142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a143 : G x143 [x142] := by decide +kernel
private def c143 := ticket x143 [c142] a143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a144 : G x144 [] := by decide +kernel
private def c144 := ticket x144 [] a144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a145 : G x145 [] := by decide +kernel
private def c145 := ticket x145 [] a145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a146 : G x146 [] := by decide +kernel
private def c146 := ticket x146 [] a146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a147 : G x147 [] := by decide +kernel
private def c147 := ticket x147 [] a147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a148 : G x148 [] := by decide +kernel
private def c148 := ticket x148 [] a148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a149 : G x149 [] := by decide +kernel
private def c149 := ticket x149 [] a149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a150 : G x150 [] := by decide +kernel
private def c150 := ticket x150 [] a150

private def twice : Node := ⟨[31,47,73,127,283],[2],8841952981413,44,284⟩
private theorem impossibleTwice : Closed true (80,twice) := c0.property

private def nodeTwo : Node := ⟨[31,47,73,127,283],[1,1],8841952981413,44,284⟩

private theorem blockTwo_563 : Closed true (79,after nodeTwo 563) := c1.property
private theorem blockTwo_743 : Closed true (79,after nodeTwo 743) := c2.property
private theorem blockTwo_751 : Closed true (79,after nodeTwo 751) := c3.property
private theorem blockTwo_761 : Closed true (79,after nodeTwo 761) := c4.property
private theorem blockTwo_991 : Closed true (79,after nodeTwo 991) := c5.property
private theorem blockTwo_1487 : Closed true (79,after nodeTwo 1487) := c6.property
private theorem blockTwo_1523 : Closed true (79,after nodeTwo 1523) := c7.property
private theorem blockTwo_1697 : Closed true (79,after nodeTwo 1697) := c8.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem catalogueTwo :
    choices true nodeTwo (floor nodeTwo) (ceiling nodeTwo) = [383,563,743,751,761,991,1487,1523,1697] := by
  rw [← OMA.ResidualRows.choices_eq_reference]
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem atTwo {a : ℕ} {S : Finset ℕ} (ha : 262 ≤ a)
    (real : Realizes true a nodeTwo S) :
    ∃ r ∈ S, (∀q∈S, r ≤ q) ∧ (r = 383) := by
  obtain ⟨r,hr,hp,least,lim⟩ := next_live real ha (below_two real ha)
    (by decide +kernel) (by decide +kernel)
  refine ⟨r,hp,least,?_⟩
  rw [catalogueTwo] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact (close blockTwo_563 a (S.erase 563) ha (after_realizes real hp least lim)).elim
  · exact (close blockTwo_743 a (S.erase 743) ha (after_realizes real hp least lim)).elim
  · exact (close blockTwo_751 a (S.erase 751) ha (after_realizes real hp least lim)).elim
  · exact (close blockTwo_761 a (S.erase 761) ha (after_realizes real hp least lim)).elim
  · exact (close blockTwo_991 a (S.erase 991) ha (after_realizes real hp least lim)).elim
  · exact (close blockTwo_1487 a (S.erase 1487) ha (after_realizes real hp least lim)).elim
  · exact (close blockTwo_1523 a (S.erase 1523) ha (after_realizes real hp least lim)).elim
  · exact (close blockTwo_1697 a (S.erase 1697) ha (after_realizes real hp least lim)).elim

private def nodeThree : Node := ⟨[31,47,73,127,283,383],[1],1128822663960393,51,384⟩

private theorem blockThree_563 : Closed true (78,after nodeThree 563) := c37.property
private theorem blockThree_743 : Closed true (78,after nodeThree 743) := c76.property
private theorem blockThree_761 : Closed true (78,after nodeThree 761) := c115.property
private theorem blockThree_1487 : Closed true (78,after nodeThree 1487) := c116.property
private theorem blockThree_1523 : Closed true (78,after nodeThree 1523) := c143.property
private theorem blockThree_1531 : Closed true (78,after nodeThree 1531) := c144.property
private theorem blockThree_1697 : Closed true (78,after nodeThree 1697) := c145.property
private theorem blockThree_2297 : Closed true (78,after nodeThree 2297) := c146.property
private theorem blockThree_3967 : Closed true (78,after nodeThree 3967) := c147.property
private theorem blockThree_5827 : Closed true (78,after nodeThree 5827) := c148.property
private theorem blockThree_6143 : Closed true (78,after nodeThree 6143) := c149.property
private theorem blockThree_6791 : Closed true (78,after nodeThree 6791) := c150.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem catalogueThree :
    choices true nodeThree (floor nodeThree) (ceiling nodeThree) = [563,743,751,761,991,1487,1523,1531,1697,2297,3967,5827,6143,6791] := by
  rw [← OMA.ResidualRows.choices_eq_reference]
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem atThree {a : ℕ} {S : Finset ℕ} (ha : 262 ≤ a)
    (real : Realizes true a nodeThree S) :
    ∃ r ∈ S, (∀q∈S, r ≤ q) ∧ (r = 751 ∨ r = 991) := by
  obtain ⟨r,hr,hp,least,lim⟩ := next_live real ha (below_two real ha)
    (by decide +kernel) (by decide +kernel)
  refine ⟨r,hp,least,?_⟩
  rw [catalogueThree] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (close blockThree_563 a (S.erase 563) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_743 a (S.erase 743) ha (after_realizes real hp least lim)).elim
  · simp
  · exact (close blockThree_761 a (S.erase 761) ha (after_realizes real hp least lim)).elim
  · simp
  · exact (close blockThree_1487 a (S.erase 1487) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_1523 a (S.erase 1523) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_1531 a (S.erase 1531) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_1697 a (S.erase 1697) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_2297 a (S.erase 2297) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_3967 a (S.erase 3967) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_5827 a (S.erase 5827) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_6143 a (S.erase 6143) ha (after_realizes real hp least lim)).elim
  · exact (close blockThree_6791 a (S.erase 6791) ha (after_realizes real hp least lim)).elim

/- The sum of positive valuations is two.  The partition lemma from
the census records counts, including repeated entries of cost one. -/

private def origin (parts : List ℕ) : Node :=
  ⟨[31,47,71,73,127],parts,2218299157881,42,283⟩

private theorem cost_cases {S : Finset ℕ} (total : ∑r∈S,cost r = 2) :
    (∀ j, 0 < j → ([2] : List ℕ).count j = count S j) ∨
    (∀ j, 0 < j → ([1,1] : List ℕ).count j = count S j) := by
  have small (r : ℕ) (hr : r∈S) : cost r ≤ 2 := by
    rw [←total]
    exact Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hr
  have high (j : ℕ) (hj : 2 < j) : count S j = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h,eq⟩ := Finset.mem_filter.mp hp
    have := small p h
    omega
  have eq := (partition_value S (fun q h => (small q h).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5 = 2 at eq
  rw [high 3 (by decide), high 4 (by decide), high 5 (by decide)] at eq
  by_cases has : count S 2 = 1
  · left
    have zero : count S 1 = 0 := by omega
    intro j hj
    by_cases e : j=1
    · subst j; rw [zero]; decide
    by_cases f : j=2
    · subst j; rw [has]; decide
    rw [high j (by omega)]
    simp [Ne.symm f]
  · right
    have two : count S 1 = 2 := by omega
    have zero : count S 2 = 0 := by omega
    intro j hj
    by_cases e : j=1
    · subst j; rw [two]; decide
    by_cases f : j=2
    · subst j; rw [zero]; decide
    rw [high j (by omega)]
    simp [Ne.symm e]

private theorem normalized {p : ℕ} {S : Finset ℕ} (pp : p.Prime) (large : 53 ≤ p)
    (pr : ∀r∈S,283≤r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1)) = 2^(8*p+1)*8631514233*(∏r∈S,r))
    (no257 : ∀r∈S,¬257∣r+1) (total : ∑r∈S,cost r = 2)
    (parts : List ℕ) (sum : parts.sum = 2) (pos : 0 ∉ parts)
    (cnt : ∀ j, 0 < j → parts.count j = count S j) :
    Realizes true (8*p) (origin parts) S := by
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:ℕ)^8=256 by decide]
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^42*(∏r∈S,(r+1)) =
      2^(8*p+1)*2218299157881*(∏r∈S,r) := by
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^42*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  have ds : Disjoint (origin parts).openPrimes.toFinset S := by
    apply disjoint_left.mpr
    intro r hr hs
    have old : ∀ x ∈ ([31,47,71,73,127] : List ℕ).toFinset, x ≤ 127 := by decide
    have := old r hr
    have := (pr r hs).1
    omega
  have value : (origin parts).denominator =
      denominator (origin parts).parts.sum (origin parts).openPrimes.toFinset := by
    change 2218299157881 = denominator parts.sum ([31,47,71,73,127] : List ℕ).toFinset
    rw [sum]
    decide
  refine ⟨⟨?_,fun r hr => ⟨(pr r hr).2.1, by have := (pr r hr).1; omega⟩,
    ds,no257,total.trans sum.symm,?_⟩,value,?_,pos,cnt,sum.le.trans (by decide),
    fun r hr => (pr r hr).1,?_,?_⟩
  · change ∀ r ∈ ([31,47,71,73,127] : List ℕ).toFinset, r.Prime ∧ 5 ≤ r
    decide
  · rw [←value]
    exact natbal
  · change ([31,47,71,73,127] : List ℕ).Nodup
    decide
  · apply disjoint_left.mpr
    intro r he hs
    have cover : ∀x∈(excluded true).toFinset,x≤127 ∨ x∈({257,331,661}:Finset ℕ) := by decide
    rcases cover r he with lo|hi
    · have := (pr r hs).1
      omega
    · exact (pr r hs).2.2 hi
  · exact (by decide : 2 ≤ 283)

private theorem prefix_filter {S : Finset ℕ} {q : ℕ} (h : 283 ∈ S)
    (h' : 383 ∈ S.erase 283) (hq : q ∈ (S.erase 283).erase 383)
    (least : ∀r ∈ (S.erase 283).erase 383, q ≤ r) (big : 383 ≤ q) :
    S.filter (·≤q) = {283,383,q} := by
  have h383 : 383 ∈ S := mem_of_mem_erase h'
  have hqS : q ∈ S := mem_of_mem_erase (mem_of_mem_erase hq)
  ext x
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · intro hx
    by_cases a : x=283
    · exact Or.inl a
    by_cases b : x=383
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (le_antisymm hx.2 (least x (mem_erase.mpr
      ⟨b,mem_erase.mpr ⟨a,hx.1⟩⟩))))
  · rintro (rfl|rfl|rfl)
    · exact ⟨h, by omega⟩
    · exact ⟨h383,big⟩
    · exact ⟨hqS,le_rfl⟩

end OMA.FirstThree283

open OMA.FirstThree283 OMA.ElevenReplaySound OMA.ElevenGuidedFullChunks

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2.H1 := by
  intro p S pp large pr bal no257 total h283
  have ha : 262 ≤ 8*p := by omega
  have least (r : ℕ) (hr : r ∈ S) : 283 ≤ r := (pr r hr).1
  rcases cost_cases total with dbl|singles
  · have first := normalized pp large pr bal no257 total [2] (by decide) (by decide) dbl
    have next : Realizes true (8*p) twice (S.erase 283) :=
      after_realizes first h283 least (by decide)
    exact (close impossibleTwice (8*p) _ ha next).elim
  · have first := normalized pp large pr bal no257 total [1,1] (by decide) (by decide) singles
    have next : Realizes true (8*p) nodeTwo (S.erase 283) :=
      after_realizes first h283 least (by decide)
    obtain ⟨r,hr,lr,rfl⟩ := atTwo ha next
    have third : Realizes true (8*p) nodeThree ((S.erase 283).erase 383) :=
      after_realizes next hr lr (by decide)
    obtain ⟨q,hq,lq,eq⟩ := atThree ha third
    refine ⟨q,?_,prefix_filter h283 hr hq lq (by omega)⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using eq
