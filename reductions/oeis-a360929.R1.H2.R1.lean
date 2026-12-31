import OMAReductions.R_oeis_a360929_R1

-- Reduction oeis-a360929.R1.H2.R1 of step oeis-a360929.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a360929_R1_H2_R1

open Finset
open OMA.S_oeis_a360929

-- At bit i store the candidate 2*i+1. Periodic masks eliminate composite
-- candidates. A shift by q*(q+1)/2 then tests the required representation.
set_option maxHeartbeats 5400000 in
private lemma run_checked {m : ℕ} (hm : Odd m) (hl : 1446377 < m) (hu : m < 8388608) :
    Representable m := by
  let period (N d : ℕ) := (2^((N/d+1)*d) - 1) / (2^d - 1)

  have period_has {d n N : ℕ} (hd : 0<d) (hn : n≤N) (hm : d ∣ n) :
      (period N d).testBit n = true := by
    let b := (N/d+1)*d
    have h : n < b := hn.trans_lt (by
      unfold b
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ N hd)
    have he : (2^b-1)/2^n = 2^(b-n)-1 := by
      have ht := Nat.two_pow_pos (b-n)
      have ht' := Nat.two_pow_pos n
      have eq : (2:ℕ)^b = 2^(b-n)*2^n := by rw [←pow_add,Nat.sub_add_cancel h.le]
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_mul,one_mul,←eq]
        omega
      · rw [Nat.sub_add_cancel ht,←eq]
        have := Nat.two_pow_pos b
        omega
    have hodd : Odd (2^(b-n)-1 : ℕ) := by
      have h2 : 2 ∣ 2^(b-n) := dvd_pow_self 2 (by omega)
      have := Nat.two_pow_pos (b-n)
      rw [Nat.odd_iff]
      omega
    have hh : 2^d - 1 ∣ (2^(b-n)-1:ℕ) :=
      Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.dvd_sub (dvd_mul_left _ _) hm)
    unfold period
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.div_div_eq_div_mul,
      Nat.mul_comm (2^d-1),←Nat.div_div_eq_div_mul,he]
    exact Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.div_dvd_of_dvd hh))

  let tree (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) f (fun j r a => r a ||| r (a+2^j)) k

  have tree_bit (f : ℕ → ℕ) (k a i : ℕ) :
      (tree f k a).testBit i = true ↔ ∃ d, a ≤ d ∧ d < a+2^k ∧ (f d).testBit i = true := by
    induction k generalizing a with
    | zero =>
      change (f a).testBit i = true ↔ _
      simp only [pow_zero]
      exact ⟨fun h => ⟨a,le_rfl,by omega,h⟩,fun ⟨d,h1,h2,h3⟩ => (show d=a by omega) ▸ h3⟩
    | succ k ih =>
      change (tree f k a ||| tree f k (a+2^k)).testBit i = true ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ]
      constructor
      · rintro (⟨d,h1,h2,h3⟩|⟨d,h1,h2,h3⟩) <;> exact ⟨d,by omega,by omega,h3⟩
      · rintro ⟨d,h1,h2,h3⟩
        by_cases h : d < a+2^k
        · exact Or.inl ⟨d,h1,h,h3⟩
        · exact Or.inr ⟨d,by omega,by omega,h3⟩

  let isSmallPrime (d : ℕ) := if d ≤ 63 then decide d.Prime else decide (d.gcd (Nat.factorial 63) = 1)

  have small_correct {d : ℕ} (hd : d < 4096) : isSmallPrime d = true ↔ d.Prime := by
    unfold isSmallPrime
    split_ifs with h
    · exact decide_eq_true_iff
    rw [decide_eq_true_eq,←Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro hc
      by_contra hn
      have h1 := Nat.minFac_sq_le_self (by omega : 0<d) hn
      have h2 := Nat.minFac_prime (by omega : d≠1)
      have h3 : d.minFac ≤ 63 := by nlinarith
      exact h2.coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.minFac_dvd _))
        (Nat.dvd_factorial h2.pos h3)
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun h' => h (hp.dvd_factorial.mp h'))


  have odd_offset {i d : ℕ} (hd : d ∣ 2*i+1) :
      d/2 ≤ i ∧ d ∣ i - d/2 := by
    obtain ⟨k,hk⟩ := hd
    have ho : Odd k := (show Odd (2*i+1) from ⟨i,rfl⟩).of_dvd_nat
      (by rw [hk];exact dvd_mul_left _ _)
    obtain ⟨t,ht⟩ := ho
    have he : 2*i+1 = 2*(d*t)+d := by rw [hk,ht]; ring
    exact ⟨by omega, t, by omega⟩

  let good (N : ℕ) :=
    (2^N-1) ^^^ (1 ||| tree (fun d => if 2 < d ∧ d < 2897 ∧ isSmallPrime d = true then period N d <<< (d/2) else 0) 12 0)

  have good_prime {N i : ℕ} (hN : N ≤ 4194304) (hi : i < N)
      (hg : (good N).testBit i = true) : (2*i+1).Prime := by
    unfold good at hg
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,decide_eq_true hi] at hg
    simp only [Bool.true_bne,Bool.not_eq_true',Bool.or_eq_false_iff] at hg
    have hi1 : i ≠ 0 := by
      rintro rfl
      exact (by decide : ¬ (1:ℕ).testBit 0 = false) hg.1
    by_contra hn
    let d := (2*i+1).minFac
    have h1 : d^2 ≤ 2*i+1 := Nat.minFac_sq_le_self (by omega) hn
    have h2 : d.Prime := Nat.minFac_prime (by omega : 2*i+1≠1)
    have h3 : d < 2897 := by nlinarith
    have hd : d ∣ 2*i+1 := Nat.minFac_dvd _
    have h5 : 2<d := by
      have := h2.two_le
      by_contra! h
      rw [show d=2 by omega] at hd
      omega
    have h4 := hg.2
    rw [Bool.eq_false_iff] at h4
    apply h4
    refine (tree_bit (fun d => if 2 < d ∧ d < 2897 ∧ isSmallPrime d = true then period N d <<< (d/2) else 0) 12 0 i).mpr ⟨d,Nat.zero_le _,by norm_num;omega,?_⟩
    rw [if_pos ⟨h5,h3,(small_correct (by omega : d<4096)).mpr h2⟩,
      Nat.testBit_shiftLeft,Bool.and_eq_true]
    exact ⟨decide_eq_true (odd_offset hd).1, period_has h2.pos (by omega) (odd_offset hd).2⟩

  let sums (s : ℕ) :=
    tree (fun q => if q < 1428 ∧ isSmallPrime q = true then s <<< (q*(q+1)/2) else 0) 11 0

  have sum_ok {N i : ℕ} (hN : N ≤ 4194304) (hi : i < N)
      (hs : (sums (good N)).testBit i = true) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*i+1=p+q*(q+1) := by
    unfold sums at hs
    obtain ⟨q,_,hq,h⟩ := (tree_bit (fun q => if q < 1428 ∧ isSmallPrime q = true then good N <<< (q*(q+1)/2) else 0) 11 0 i).mp hs
    split_ifs at h with h1
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have he : 2 ∣ q*(q+1) := by
        rcases Nat.even_or_odd q with hq|hq
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hq) _
        · exact dvd_mul_of_dvd_right (by rw [Nat.odd_iff] at hq;omega) _
      exact ⟨_,q,good_prime hN (by omega) h.2,
        (small_correct (by omega : q<4096)).mp h1.2,by omega⟩
    · simp [Nat.zero_testBit] at h

  let cert (N : ℕ) := (sums (good N) ||| (2^723189-1)) &&& (2^N-1)

  have extract_bits {a b k i : ℕ} (hk : k ≤ i)
      (h : ((a ||| (2^k-1)) &&& b).testBit i = true) : a.testBit i = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Nat.testBit_two_pow_sub_one k i,
      decide_eq_false (not_lt.mpr hk),Bool.or_false] at h
    exact h.1

  have certify {N : ℕ} (hN : N ≤ 4194304) (hh : cert N = 2^N - 1) {n : ℕ}
      (ho : Odd n) (hlo : 1446377 < n) (hn : n < 2*N) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q*(q+1) := by
    obtain ⟨i,rfl⟩ := ho
    have hi : i < N := by omega
    have h1 : (cert N).testBit i = true := by
      rw [hh,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
    unfold cert at h1
    exact sum_ok hN hi (extract_bits (k:=723189) (by omega) h1)
  have bit_check : cert 4194304 = 2^4194304 - 1 := by decide +kernel
  exact certify (by decide : 4194304 ≤ 4194304) bit_check hm hl hu

-- A composite surviving the finer sieve has two prime factors u ≤ v with v^6 < u^7.
private lemma narrow {m : ℕ} (hm : 2 ≤ m) (hc : ¬m.Prime)
    (hs : ∀ d ∈ Icc 2 (Nat.nthRoot (2*6+1) (m^6)), ¬d ∣ m) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ m = u*v ∧ u ≤ v ∧ v^6 < u^7 := by
  let u := m.minFac
  let v := m/u
  have h1 : u.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have h2 : u ≤ v := Nat.minFac_le_div (by omega) hc
  have he : u*v=m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have h3 : m^6 < u^13 := by
    by_contra! h
    exact hs u (mem_Icc.mpr ⟨h1.two_le,(Nat.le_nthRoot_iff (by decide : 2*6+1 ≠ 0)).mpr h⟩)
      (Nat.minFac_dvd m)
  have h4 : v^6 < u^7 := by
    rw [← he, mul_pow, show u^13=u^6*u^7 by ring] at h3
    exact (Nat.mul_lt_mul_left (Nat.pow_pos h1.pos)).mp h3
  have h5 : v < u^2 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h 6
    rw [← pow_mul] at h'
    exact (not_le.mpr h4) ((Nat.pow_le_pow_right h1.pos (by decide : 7≤2*6)).trans h')
  refine ⟨u,v,h1,?_,he.symm,h2,h4⟩
  by_contra h
  have hv : 2 ≤ v := h1.two_le.trans h2
  have hh := Nat.minFac_prime (by omega : v≠1)
  have hd : v.minFac ∣ m := (Nat.minFac_dvd v).trans (he ▸ dvd_mul_left v u)
  have : u ≤ v.minFac := Nat.minFac_le_of_dvd hh.two_le hd
  exact (not_le.mpr h5) ((Nat.pow_le_pow_left this 2).trans (Nat.minFac_sq_le_self (by omega) h))

-- More than half the survivors remain when the sieve advances from 3/7 to 6/13.
def H1 : Prop :=
  let S (n a : ℕ) := (Icc 2 n.sqrt).filter (fun q =>
    let m := n - q*(q+1)
    q.Prime ∧ 2 ≤ m ∧ ∀ d ∈ Icc 2 (Nat.nthRoot (2*a+1) (m^a)), ¬d ∣ m)
  ∀ n : ℕ, Odd n → 8388608 ≤ n → (S n 3).card < 2 * (S n 6).card

-- A one-sided bound on simultaneous prime values of a linear and a quadratic
-- polynomial, summed over at most two progressions per prime modulus.
def H2 : Prop :=
  let S (n a : ℕ) := (Icc 2 n.sqrt).filter (fun q =>
    let m := n - q*(q+1)
    q.Prime ∧ 2 ≤ m ∧ ∀ d ∈ Icc 2 (Nat.nthRoot (2*a+1) (m^a)), ¬d ∣ m)
  let roots (n u : ℕ) := (range u).filter (fun r => r*(r+1) % u = n % u)
  let classes (n u : ℕ) : Finset ℕ :=
    if h : (roots n u).Nonempty then
      let r := (roots n u).min' h
      {r,u-1-r}
    else ∅
  let hits (n u r : ℕ) := (range (n.sqrt/u + 1)).filter (fun j =>
    let v := (n-r*(r+1))/u - (u*j+2*r+1)*j
    (u*j+r).Prime ∧ v.Prime ∧ u ≤ v ∧ v^6 < u^7)
  let two_class_sum (n : ℕ) := ∑ u ∈ (Icc 2 n.sqrt).filter Nat.Prime,
    ∑ r ∈ classes n u, (hits n u r).card
  ∀ n : ℕ, Odd n → 8388608 ≤ n → 2 * two_class_sum n ≤ (S n 3).card

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → OMA.R_oeis_a360929_R1.H2 := by
  intro hl hu m hm
  obtain ⟨ho,hno⟩ := hm
  by_contra! h
  by_cases he : m < 8388608
  · exact hno (run_checked ho h he)
  have hm : 8388608 ≤ m := le_of_not_gt he
  let S (n a : ℕ) := (Icc 2 n.sqrt).filter (fun q =>
    let m := n - q*(q+1)
    q.Prime ∧ 2 ≤ m ∧ ∀ d ∈ Icc 2 (Nat.nthRoot (2*a+1) (m^a)), ¬d ∣ m)

  let roots (n u : ℕ) := (range u).filter (fun r => r*(r+1) % u = n % u)

  let classes (n u : ℕ) : Finset ℕ :=
    if h : (roots n u).Nonempty then
      let r := (roots n u).min' h
      {r,u-1-r}
    else ∅

  let hits (n u r : ℕ) := (range (n.sqrt/u + 1)).filter (fun j =>
    let v := (n-r*(r+1))/u - (u*j+2*r+1)*j
    (u*j+r).Prime ∧ v.Prime ∧ u ≤ v ∧ v^6 < u^7)

  let terms (n : ℕ) := ∑ u ∈ (Icc 2 n.sqrt).filter Nat.Prime,
    ∑ r ∈ roots n u, (hits n u r).card

  let two_class_sum (n : ℕ) := ∑ u ∈ (Icc 2 n.sqrt).filter Nat.Prime,
    ∑ r ∈ classes n u, (hits n u r).card

  -- Write q = u*j + r. Dividing the remainder by u gives the quadratic in j.
  have as_progression {n q u v : ℕ} (hu : u.Prime) (hv : v.Prime)
      (hle : u≤v) (hv6 : v^6<u^7) (hq : q.Prime) (hq' : q≤n.sqrt)
      (hn : n = q*(q+1)+u*v) :
      u ∈ (Icc 2 n.sqrt).filter Nat.Prime ∧
      q%u ∈ roots n u ∧ q/u ∈ hits n u (q%u) := by
    let r := q%u
    let j := q/u
    have he : u*j+r = q := Nat.div_add_mod q u
    have hu' : u ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    have eq : n = r*(r+1) + u*(v + (u*j+2*r+1)*j) := by
      rw [hn,← he]
      ring
    have he' : n-r*(r+1)=u*(v + (u*j+2*r+1)*j) := by omega
    have hv' : (n-r*(r+1))/u - (u*j+2*r+1)*j = v := by
      rw [he',Nat.mul_div_cancel_left _ hu.pos,Nat.add_sub_cancel]
    have hmod : r*(r+1) ≡ n [MOD u] := by
      apply (Nat.modEq_iff_dvd' (by omega : r*(r+1) ≤ n)).mpr
      exact ⟨_,he'⟩
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu.two_le,hu'⟩,hu⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hu.pos),hmod⟩,mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hq')),?_⟩⟩
    change (u*j+r).Prime ∧ _
    rw [he]
    exact ⟨hq,hv'.symm ▸ hv,hv'.symm ▸ hle,hv'.symm ▸ hv6⟩

  have bad_count {n : ℕ}
      (hn : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q*(q+1)) :
      (S n 6).card ≤ terms n := by
    let W := ((Icc 2 n.sqrt).filter Nat.Prime).sigma (fun u =>
      (roots n u).sigma (fun r => hits n u r))
    have hw : W.card = terms n := by simp only [W,terms,card_sigma]
    rw [←hw]
    apply card_le_card_of_surjOn (fun z : Σ _u : ℕ, Σ _r : ℕ, ℕ => z.1*z.2.2+z.2.1)
    intro q hq
    obtain ⟨ha,hb,hc,hd⟩ := mem_filter.mp hq
    let m := n-q*(q+1)
    have hm : n = m+q*(q+1) := by unfold m;omega
    have hn' : ¬m.Prime := fun h => hn ⟨m,q,h,hb,hm⟩
    obtain ⟨u,v,h1,h2,he,h3,h4⟩ := narrow hc hn' hd
    obtain ⟨a,b,c⟩ := as_progression h1 h2 h3 h4 hb (mem_Icc.mp ha).2
      (by rw [← he];exact hm.trans (Nat.add_comm _ _))
    exact ⟨⟨u,⟨q%u,q/u⟩⟩,mem_sigma.mpr ⟨a,mem_sigma.mpr ⟨b,c⟩⟩,Nat.div_add_mod q u⟩

  -- The two possible residues are r and -1-r. A repeated root contributes once.
  have roots_mirror {n u r s : ℕ} (hp : u.Prime) (h : r ∈ roots n u) (g : s ∈ roots n u) :
      s=r ∨ s=u-1-r := by
    obtain ⟨hr,hr1⟩ := mem_filter.mp h
    obtain ⟨hs,hs1⟩ := mem_filter.mp g
    rw [mem_range] at hr hs
    let _ : Fact u.Prime := ⟨hp⟩
    have he := (ZMod.natCast_eq_natCast_iff' (s*(s+1)) (r*(r+1)) u).mpr (hs1.trans hr1.symm)
    push_cast at he
    have hm : ((s:ZMod u)-r)*((s:ZMod u)+r+1)=0 := by
      rw [show ((s:ZMod u)-r)*((s:ZMod u)+r+1)=s*(s+1)-r*(r+1) by ring,he,sub_self]
    rcases mul_eq_zero.mp hm with h1|h1
    · exact Or.inl (((ZMod.natCast_eq_natCast_iff s r u).mp (sub_eq_zero.mp h1)).eq_of_lt_of_lt hs hr)
    · have h2 : u ∣ s+r+1 := Nat.modEq_zero_iff_dvd.mp
        ((ZMod.natCast_eq_natCast_iff (s+r+1) 0 u).mp (by push_cast;exact h1))
      obtain ⟨k,hk⟩ := h2
      have h3 : k < 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left u h
        omega
      interval_cases k <;> simp at hk
      omega

  have two_classes (n : ℕ) : terms n ≤ two_class_sum n := by
    unfold terms two_class_sum
    apply sum_le_sum
    intro u hu
    have hs : roots n u ⊆ classes n u := by
      intro r hr
      have hn : (roots n u).Nonempty := ⟨r,hr⟩
      unfold classes
      rw [dif_pos hn]
      simp only [mem_insert,mem_singleton]
      exact roots_mirror (mem_filter.mp hu).2 (min'_mem _ hn) hr
    exact sum_le_sum_of_subset_of_nonneg hs (fun r _ _ => Nat.zero_le _)

  have tail {n : ℕ} (hl : (S n 3).card < 2 * (S n 6).card)
      (hu : 2 * two_class_sum n ≤ (S n 3).card) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q*(q+1) := by
    by_contra h
    have := (bad_count h).trans (two_classes n)
    omega

  exact hno (tail (hl m ho hm) (hu m ho hm))

end OMA.R_oeis_a360929_R1_H2_R1
