import OMAReductions.R_oeis_a005234_R1
import Mathlib

/-!
# Prime offsets after a primorial

Reduction of oeis-a005234.R1.H1 by @kumagi.
Source: https://oeis.org/A005234 (Wesolowski's proposed bound).

For P = primorial p and p ≥ 50 every prime in (P+1,P+e*p) comes
from a prime offset in (p,e*p). The corresponding integers are
pairwise coprime, and each prime d above p can hit at most one of them.

The uniform cutoff in the sieve uses an odd-square gap. If P+u is an odd
square with 0 < u ≤ 3p, then u is 3 modulo 4 and a square modulo 5.
For some k in {2,4,10}, u+k² is divisible by 5 and at most 5p. Thus it
has a prime divisor 3 modulo 4 at most p, forcing -1 to be a square
at that prime. In particular the least prime divisor of each composite
candidate is at most sqrt P. We obtain an exact finite-set identity
by striking the first odd multiple of each sieving prime after P+p.

For p < 379 we settle the original claim by explicit witnesses and
base-two Fermat checks, with Lucas primality for the witness at 31.
A concrete certificate at 379 and the uniform count beyond remain open.
-/

namespace OMA.R_oeis_a005234_R1_H1_R1
open Finset Real


/-- A single numerical primality certificate would settle the next possible input. -/
def H1 : Prop := (primorial 379 + 409).Prime

/-- The set of first odd multiples, expressed as offsets, misses a prime offset. -/
def H2 : Prop := ∀ p : ℕ, 379 < p → p.Prime → (primorial p + 1).Prime →
    let A := (Ioo p (3*p)).filter (fun r : ℕ => r.Prime ∧ (r:ℝ) < exp 1*p)
    let B := ((Ioc p (primorial p).sqrt).filter Nat.Prime).image
      (fun d => p+(2*d-(primorial p+p+d)%(2*d)))
    (A ∩ B).card < A.card

lemma three_factor (n : ℕ) (hn : n%4=3) : ∃ d : ℕ, d.Prime ∧ d ∣ n ∧ d%4=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨d,hd,h⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    by_cases hc : d%4=3
    · exact ⟨d,hd,h,hc⟩
    obtain ⟨a,ha⟩ := h
    have hmod := hn
    rw [ha,Nat.mul_mod] at hmod
    have hm : a%4=3 := by
      have : d%4=0 ∨ d%4=1 ∨ d%4=2 := by omega
      rcases this with h|h|h <;> rw [h] at hmod <;> omega
    have hlt : a<n := by
      rw [ha]; exact lt_mul_of_one_lt_left (by omega) hd.one_lt
    obtain ⟨q,hq,hqa,hq4⟩ := ih a hlt hm
    exact ⟨q,hq,hqa.trans (ha.symm ▸ dvd_mul_left a d),hq4⟩

lemma no_odd_square {p u x : ℕ} (hp : 50 ≤ p) (hu : u ≤ 3*p)
    (ho : Odd x) (he : x^2 = primorial p+u) : False := by
  have h2 := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ p by omega)
  have h4 : ¬ 4 ∣ primorial p := fun h =>
    (by decide : ¬IsUnit (2:ℕ)) ((squarefree_primorial p) 2 h)
  have hxo := Nat.odd_iff.mp ho
  have hx : x^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : x%4=1 ∨ x%4=3 := by omega
    rcases this with h|h <;> rw [h]
  have hm : u%4=3 := by omega
  have h5 := (by decide : Nat.Prime 5).dvd_primorial_iff.mpr (show 5 ≤ p by omega)
  have hh : x^2%5=0 ∨ x^2%5=1 ∨ x^2%5=4 := by
    rw [Nat.pow_mod]
    have ht : x%5≤4 := by omega
    interval_cases x%5 <;> decide
  obtain ⟨k,hk,hk5⟩ : ∃ k : ℕ, (k=2 ∨ k=4 ∨ k=10) ∧ 5 ∣ u+k^2 := by
    have ht : u%5=1 ∨ u%5=4 ∨ u%5=0 := by omega
    rcases ht with h|h|h
    · exact ⟨2,by decide,by norm_num;omega⟩
    · exact ⟨4,by decide,by norm_num;omega⟩
    · exact ⟨10,by decide,by norm_num;omega⟩
  have hs : u+k^2 ≤ 5*p ∧ (u+k^2)%4=3 := by
    rcases hk with rfl|rfl|rfl <;> norm_num <;> omega
  obtain ⟨d,hd,hdu,hd4⟩ := three_factor _ hs.2
  have hd5 : d ≠ 5 := by omega
  have hdk : ¬d ∣ k := by
    have hdl := hd.two_le
    rcases hk with rfl|rfl|rfl <;> intro h <;>
      have hh' := Nat.le_of_dvd (by decide) h
    · omega
    · interval_cases d <;> norm_num at *
    · interval_cases d <;> norm_num at *
  have hp5 : Nat.Prime 5 := by decide
  have hdvd := (hd.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hd hp5).mp hd5)).mul_dvd_of_dvd_of_dvd hdu hk5
  have hdp : d ≤ p := by have := Nat.le_of_dvd (by omega : 0 < u+k^2) hdvd;omega
  have hd' : d ∣ x^2+k^2 := by
    rw [he,add_assoc]
    exact dvd_add (hd.dvd_primorial_iff.mpr hdp) hdu
  let : Fact d.Prime := ⟨hd⟩
  have hz := (ZMod.natCast_eq_zero_iff _ d).mpr hd'
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq'
    (mt (ZMod.natCast_eq_zero_iff k d).mp hdk) (eq_neg_of_add_eq_zero_left hz) hd4

lemma offset_prime {p r : ℕ} (hp : 3 ≤ p) (hr : 1 < r) (hr' : r < 3*p)
    (h : (primorial p+r).Prime) : r.Prime ∧ p < r := by
  let d := r.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hv : d ∣ r := Nat.minFac_dvd r
  have hle := Nat.le_of_dvd (by omega : 0 < r) hv
  have hlt : p < d := by
    by_contra! hh
    have he := (Nat.prime_dvd_prime_iff_eq hd h).mp (dvd_add (hd.dvd_primorial_iff.mpr hh) hv)
    have := primorial_pos p
    omega
  refine ⟨?_,by omega⟩
  by_contra hn
  have hsq : d^2 ≤ r := Nat.minFac_sq_le_self (by omega) hn
  nlinarith

lemma rough {p r d : ℕ} (hr : r.Prime) (hpr : p < r) (hd : d.Prime)
    (h : d ∣ primorial p+r) : p < d := by
  by_contra! hle
  have h' := (Nat.dvd_add_right (hd.dvd_primorial_iff.mpr hle)).mp h
  have := (Nat.prime_dvd_prime_iff_eq hd hr).mp h'
  omega

lemma separated {p r s : ℕ} (_hp : 3 ≤ p) (hr : r.Prime) (hs : s.Prime)
    (hpr : p < r) (hrs : r < s) (hsp : s < 3*p) :
    Nat.Coprime (primorial p+r) (primorial p+s) := by
  by_contra h
  obtain ⟨d,hd,hd1,hd2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpd := rough hr hpr hd hd1
  have hdv : d ∣ s-r := by
    rw [show s-r = primorial p+s-(primorial p+r) by omega];exact Nat.dvd_sub hd2 hd1
  have h2 : 2 ∣ s-r := by
    have hr2 := hr.eq_two_or_odd'.resolve_left (by omega)
    have hs2 := hs.eq_two_or_odd'.resolve_left (by omega)
    have := Nat.odd_iff.mp hr2
    have := Nat.odd_iff.mp hs2
    omega
  have hc := (Nat.coprime_primes Nat.prime_two hd).mpr (by omega)
  have := Nat.le_of_dvd (by omega : 0 < s-r) (hc.mul_dvd_of_dvd_of_dvd h2 hdv)
  omega

lemma two_test (n k : ℕ) :
    (2 : ZMod n)^k = 1 ↔
      (Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f t => (f (t/2)^2 * 2^(t%2)) % n) (k.log2+1) k) % n = 1 % n := by
  let f : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f t => (f (t/2)^2 * 2^(t%2)) % n)
  have h (a t : ℕ) (ht : t < 2^a) : (Nat.cast (f a t : ℕ) : ZMod n) = 2^t := by
    induction a generalizing t with
    | zero =>
      rw [pow_zero] at ht
      change (Nat.cast (1:ℕ) : ZMod n) = 2^t
      rw [show t=0 by omega,pow_zero,Nat.cast_one]
    | succ a ih =>
      change (Nat.cast ((f a (t/2)^2 * 2^(t%2))%n : ℕ) : ZMod n) = _
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih (t/2) (by rw [pow_succ] at ht;omega),
        Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add]
      congr 1;omega
  rw [← h _ k Nat.lt_log2_self,← Nat.cast_one (R:=ZMod n),
    ZMod.natCast_eq_natCast_iff]
  rfl

lemma fermat_filter {n : ℕ} (hp : 2 < n) (h : n.Prime) : (2 : ZMod n)^(n-1) = 1 := by
  let : Fact n.Prime := ⟨h⟩
  apply ZMod.pow_card_sub_one_eq_one
  have hh : ¬n ∣ 2 := by intro hd;have := Nat.le_of_dvd (by decide : 0<2) hd;omega
  simpa using mt (ZMod.natCast_eq_zero_iff 2 n).mp hh

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
lemma thirty_one : Nat.Prime 200560490197 := by
  apply lucas_primality _ 2
  · rw [two_test]; decide +kernel
  intro q hq hd
  rw [show 200560490197-1 = 2*(2*(3*(11*(311*4885523)))) by decide] at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 311),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4885523)] at hd
  rcases hd with h|h|h|h|h|h <;> subst q <;> rw [Ne,two_test] <;> decide +kernel

lemma prim_eval (p : ℕ) : primorial p =
    Nat.rec (motive:=fun _ => ℕ) 1 (fun i z => if (i+1).Prime then z*(i+1) else z) p := by
  induction p with
  | zero => exact primorial_zero
  | succ p ih =>
    change primorial (p+1) = if (p+1).Prime then _ else _
    rw [← ih]
    unfold primorial
    simp only [prod_filter,prod_range_succ _ (p+1)]
    split <;> simp_all

theorem early {p : ℕ} (hp : p.Prime) (hh : (primorial p+1).Prime)
    (hl : p < 32) : ∃ q : ℕ, q.Prime ∧ primorial p+1 < q ∧
      (q:ℝ) < (primorial p:ℝ) + exp 1*p := by
  have list : ∀ i : Fin 32, i.val.Prime → (i.val < 13 ∨ i.val = 31) ∨
      (2 : ZMod (primorial i.val+1))^(primorial i.val) ≠ 1 := by
    simp only [Ne,two_test,prim_eval]
    decide +kernel
  have hbig : 2 < primorial p+1 := by have := hp.two_le;have := le_primorial_self (n:=p);omega
  have hc := (list ⟨p,hl⟩ hp).resolve_right (by
    simpa using fermat_filter hbig hh)
  change p < 13 ∨ p = 31 at hc
  have he := exp_one_gt_d9
  rcases hc with hc|rfl
  · have ht : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by
      have chk : ∀ i : Fin 13, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 :=
        by decide +kernel
      exact chk ⟨p,hc⟩ hp
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · rw [show primorial 2=2 by rw [prim_eval];decide]
      exact ⟨5,by norm_num,by decide,by norm_num;linarith⟩
    · rw [show primorial 3=6 by rw [prim_eval];decide]
      exact ⟨11,by norm_num,by decide,by norm_num;linarith⟩
    · rw [show primorial 5=30 by rw [prim_eval];decide]
      exact ⟨37,by norm_num,by decide,by norm_num;linarith⟩
    · rw [show primorial 7=210 by rw [prim_eval];decide]
      exact ⟨223,by norm_num,by decide,by norm_num;linarith⟩
    · rw [show primorial 11=2310 by rw [prim_eval];decide]
      exact ⟨2333,by norm_num,by decide,by norm_num;linarith⟩
  · rw [show primorial 31=200560490130 by rw [prim_eval];decide +kernel]
    exact ⟨200560490197,thirty_one,by decide,by norm_num;linarith⟩

lemma hit_unique {p r d : ℕ} (hp : 3 ≤ p) (hr : r.Prime) (hpr : p < r)
    (hsp : r < 3*p) (hd : d.Prime) (hpd : p < d) :
    d ∣ primorial p+r ↔ r = p+(2*d-(primorial p+p+d)%(2*d)) := by
  have hor : r%2 = 1 := Nat.odd_iff.mp (hr.eq_two_or_odd'.resolve_left (by omega))
  have hod : d%2 = 1 := Nat.odd_iff.mp (hd.eq_two_or_odd'.resolve_left (by omega))
  have h2 := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ p by omega)
  have hu : (primorial p+p+d)%(2*d) < 2*d := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    have hsum : 2*d ∣ primorial p+r+d :=
      ((Nat.coprime_primes Nat.prime_two hd).mpr (by omega)).mul_dvd_of_dvd_of_dvd
        (by omega) (dvd_add h (dvd_refl d))
    have ht : 2*d ∣ (primorial p+p+d)%(2*d)+(r-p) := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,
        show primorial p+p+d+(r-p) = primorial p+r+d by omega]
      exact Nat.dvd_iff_mod_eq_zero.mp hsum
    obtain ⟨a,ha⟩ := ht
    have : a ≤ 1 := by
      by_contra! h
      have := Nat.mul_le_mul_left (2*d) h
      omega
    interval_cases a <;> simp at ha <;> omega
  · intro he
    have ht : 2*d ∣ primorial p+r+d := by
      rw [Nat.dvd_iff_mod_eq_zero,
        show primorial p+r+d = primorial p+p+d+(r-p) by omega,← Nat.mod_add_mod,
        show (primorial p+p+d)%(2*d)+(r-p) = 2*d by omega,Nat.mod_self]
    exact (Nat.dvd_add_left (dvd_refl d)).mp ((dvd_mul_left d 2).trans ht)

lemma sieve_iff {p r : ℕ} (hp : 50 ≤ p) (hr : r.Prime) (hpr : p < r)
    (hsp : r < 3*p) :
    (primorial p+r).Prime ↔ r ∉ ((Ioc p (primorial p).sqrt).filter Nat.Prime).image
      (fun d => p+(2*d-(primorial p+p+d)%(2*d))) := by
  constructor
  · intro hn hmem
    obtain ⟨d,hd,he⟩ := mem_image.mp hmem
    obtain ⟨hd,hdp⟩ := mem_filter.mp hd
    obtain ⟨hpd,hdle⟩ := mem_Ioc.mp hd
    have hv := (hit_unique (by omega) hr hpr hsp hdp hpd).mpr he.symm
    have hd' := (Nat.prime_dvd_prime_iff_eq hdp hn).mp hv
    have := Nat.sqrt_le_self (primorial p)
    omega
  · intro hn
    by_contra hc
    let d := (primorial p+r).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hv : d ∣ primorial p+r := Nat.minFac_dvd _
    have hpd := rough hr hpr hd hv
    have hle : d^2 ≤ primorial p+r := Nat.minFac_sq_le_self (by omega) hc
    have hcut : d^2 ≤ primorial p := by
      by_contra! hh
      exact no_odd_square hp (by omega : d^2-primorial p ≤ 3*p)
        (hd.eq_two_or_odd'.resolve_left (by omega)) (by omega)
    apply hn
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hpd,Nat.le_sqrt.mpr (by rw [← sq];exact hcut)⟩,hd⟩,
      ((hit_unique (by omega) hr hpr hsp hd hpd).mp hv).symm⟩

theorem exact_image {p : ℕ} (hp : 50 ≤ p) :
    let A := (Ioo p (3*p)).filter (fun r : ℕ => r.Prime ∧ (r:ℝ) < exp 1*p)
    let B := ((Ioc p (primorial p).sqrt).filter Nat.Prime).image
      (fun d => p+(2*d-(primorial p+p+d)%(2*d)))
    (A \ B).image (fun r => primorial p+r) =
      (Ioo (primorial p+1) (primorial p+3*p)).filter
        (fun q : ℕ => q.Prime ∧ (q:ℝ) < (primorial p:ℝ)+exp 1*p) := by
  intro A B
  ext q
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
    obtain ⟨hv,hpr,hr'⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Ioo.mp hv
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
      (sieve_iff hp hpr h1 h2).mpr hb,by rw [Nat.cast_add];linarith⟩
  · intro h
    obtain ⟨hv,hq,hb⟩ := mem_filter.mp h
    obtain ⟨hv1,hv2⟩ := mem_Ioo.mp hv
    let r := q-primorial p
    have he : primorial p+r=q := by unfold r;omega
    have hr : 1<r := by omega
    have hs : r < 3*p := by omega
    rw [← he] at hq hb
    obtain ⟨hpr,hl⟩ := offset_prime (by omega) hr hs hq
    rw [Nat.cast_add] at hb
    exact mem_image.mpr ⟨r,mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_Ioo.mpr ⟨hl,hs⟩,hpr,by linarith⟩,(sieve_iff hp hpr hl hs).mp hq⟩,he⟩

theorem count_iff {p : ℕ} (hp : 50 ≤ p) :
    let A := (Ioo p (3*p)).filter (fun r : ℕ => r.Prime ∧ (r:ℝ) < exp 1*p)
    let B := ((Ioc p (primorial p).sqrt).filter Nat.Prime).image
      (fun d => p+(2*d-(primorial p+p+d)%(2*d)))
    (A ∩ B).card < A.card ↔ ∃ q : ℕ, q.Prime ∧ primorial p+1 < q ∧
      (q:ℝ) < (primorial p:ℝ) + exp 1*p := by
  intro A B
  have hcard := card_sdiff_add_card_inter A B
  have hiff : (A ∩ B).card < A.card ↔ (A \ B).Nonempty := by rw [← card_pos];omega
  rw [hiff,← image_nonempty (f:=fun r => primorial p+r),exact_image hp]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨hv,h,h'⟩ := mem_filter.mp hq
    exact ⟨q,h,(mem_Ioo.mp hv).1,h'⟩
  · rintro ⟨q,hq,h1,h2⟩
    refine ⟨q,mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1,?_⟩,hq,h2⟩⟩
    have h : (q:ℝ) < (primorial p:ℝ)+3*p :=
      h2.trans (by have : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
                   gcongr; exact exp_one_lt_three)
    exact_mod_cast h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma no_middle : ∀ p : Fin 379, 32 ≤ p.val → p.val.Prime →
    (2 : ZMod (primorial p.val+1))^(primorial p.val) ≠ 1 := by
  simp only [Ne,two_test,prim_eval]
  decide +kernel

theorem initial_range {p : ℕ} (hp : p.Prime) (hh : (primorial p+1).Prime)
    (hl : p < 379) : ∃ q : ℕ, q.Prime ∧ primorial p+1 < q ∧
      (q:ℝ) < (primorial p:ℝ) + exp 1*p := by
  by_cases hs : p < 32
  · exact early hp hh hs
  have ht : (2 : ZMod (primorial p+1))^primorial p ≠ 1 :=
    no_middle ⟨p,hl⟩ (by simpa using Nat.le_of_not_lt hs) hp
  have hu := le_primorial_self (n:=p)
  exact (ht (by simpa using fermat_filter (by omega : 2 < primorial p+1) hh)).elim

theorem main : H1 → H2 → OMA.R_oeis_a005234_R1.H1 := by
  intro h1 h2 p hp hh
  rcases lt_trichotomy p 379 with hl|rfl|hl
  · exact initial_range hp hh hl
  · refine ⟨primorial 379+409,h1,by omega,?_⟩
    push_cast
    linarith [exp_one_gt_two]
  · exact (count_iff (p:=p) (by omega)).mp (h2 p hl hp hh)

end OMA.R_oeis_a005234_R1_H1_R1
