import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @a458312

/-!
Necessary conditions for the nonsquare branch of A245212.

For every fixed count of distinct primes the search is finite. The proof of
general_bound also covers even numbers which are not powers of two.
At an exact cutoff, at most one prime power can straddle the threshold.
Two one-product inequalities at that prime then control the exponents.
For a fixed support we get a sharper bound with exponent 2^s-1, and
exclude the last five-prime support containing neither 5 nor 7.

In H1 and H2 the support has size five. In H3 and H4 it is larger.
H1 and H3 have no vanishing component after simultaneous cancellation
at three. In H2 and H4 both components vanish. All four leaves carry the
nonzero prime-power remainders and a congruence modulo 256 after cancellation.
The conclusions are inequalities between explicit integer products.

The cutoff estimates for the related fourth-power case and some local
identities come from https://github.com/lefttosolve2/open-math-agents/pull/401332 .
For related results for controlled supports and four odd primes see
Yi Yu, https://aixiv.online/abs/2612.02176 .
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card=5 → 3 ∈ s → (5 ∈ s ∨ 7 ∈ s) →
  ((∀ p ∈ s, p%3=2 → Even (e p)) ∧
    (∀ p ∈ s, p ≠ 3 →
      e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
    Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) →
  (∃ p ∈ s, Odd (e p)) →
  (∃ p ∈ s, e p%4 = 2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let n := ∏ p ∈ s, p^e p
  let r := s.card
  let N := 6^r
  let E := (N+1)*N
  let D := r*((1+E*r)*N)*2
  let L := 2*(Nat.log 3 (3*D)+1)*D
  let T := (3*r*L^r)^E
  (n ≤ ((3*r+T^T)*T^r)^N ∧ (∀ p ∈ s, e p+1 ≤ T)) →
  let R := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let k := 3*r*(∏ p ∈ s, (e p+1))*f^2
  2*f < R →
  n ≤ k^(2^r-1) →
  (∃ i ∈ s, i^e i ≤ k) →
  (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*f)*p*(e p+1)) →
  (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j*(j+1)
      let G := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j
      W ≠ (p-1)*G ∧ W ≡ (p-1)*G+2*(p-1)^2*(∏ i ∈ s, (e i+1)*i^(e i)) [MOD p^(e p+1)]) →
  let unitCoeff : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 1
    | 2 => 172
    | 3 => 2
    | 4 => 208
    | 5 => 176
    | 6 => 192
    | 7 => 16
    | _ => 0
  let digit (q e l : ℕ) :=
    ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)
  (2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
  (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
    (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*n [MOD 256]) →
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) ≠ 2*(∏ i ∈ s, (e i+1)*i^(e i))

def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  s.card=5 → 3 ∈ s → (5 ∈ s ∨ 7 ∈ s) →
  ((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
   ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) →
  (∃ p ∈ s, Odd (e p)) →
  (∃ p ∈ s, e p%4 = 2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let n := ∏ p ∈ s, p^e p
  let r := s.card
  let N := 6^r
  let E := (N+1)*N
  let D := r*((1+E*r)*N)*2
  let L := 2*(Nat.log 3 (3*D)+1)*D
  let T := (3*r*L^r)^E
  (n ≤ ((3*r+T^T)*T^r)^N ∧ (∀ p ∈ s, e p+1 ≤ T)) →
  let R := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let k := 3*r*(∏ p ∈ s, (e p+1))*f^2
  2*f < R →
  n ≤ k^(2^r-1) →
  (∃ i ∈ s, i^e i ≤ k) →
  (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*f)*p*(e p+1)) →
  (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j*(j+1)
      let G := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j
      W ≠ (p-1)*G ∧ W ≡ (p-1)*G+2*(p-1)^2*(∏ i ∈ s, (e i+1)*i^(e i)) [MOD p^(e p+1)]) →
  let unitCoeff : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 1
    | 2 => 172
    | 3 => 2
    | 4 => 208
    | 5 => 176
    | 6 => 192
    | 7 => 16
    | _ => 0
  let digit (q e l : ℕ) :=
    ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)
  (2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
  (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
    (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*n [MOD 256]) →
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) ≠ 2*(∏ i ∈ s, (e i+1)*i^(e i))

def H3 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  6 ≤ s.card → 3 ∈ s →
  ((∀ p ∈ s, p%3=2 → Even (e p)) ∧
    (∀ p ∈ s, p ≠ 3 →
      e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
    Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) →
  (∃ p ∈ s, Odd (e p)) →
  (∃ p ∈ s, e p%4 = 2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let n := ∏ p ∈ s, p^e p
  let r := s.card
  let N := 6^r
  let E := (N+1)*N
  let D := r*((1+E*r)*N)*2
  let L := 2*(Nat.log 3 (3*D)+1)*D
  let T := (3*r*L^r)^E
  (n ≤ ((3*r+T^T)*T^r)^N ∧ (∀ p ∈ s, e p+1 ≤ T)) →
  let R := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let k := 3*r*(∏ p ∈ s, (e p+1))*f^2
  2*f < R →
  n ≤ k^(2^r-1) →
  (∃ i ∈ s, i^e i ≤ k) →
  (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*f)*p*(e p+1)) →
  (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j*(j+1)
      let G := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j
      W ≠ (p-1)*G ∧ W ≡ (p-1)*G+2*(p-1)^2*(∏ i ∈ s, (e i+1)*i^(e i)) [MOD p^(e p+1)]) →
  let unitCoeff : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 1
    | 2 => 172
    | 3 => 2
    | 4 => 208
    | 5 => 176
    | 6 => 192
    | 7 => 16
    | _ => 0
  let digit (q e l : ℕ) :=
    ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)
  (2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
  (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
    (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*n [MOD 256]) →
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) ≠ 2*(∏ i ∈ s, (e i+1)*i^(e i))

def H4 : Prop := ∀ (s : Finset ℕ) (e : ℕ → ℕ),
  6 ≤ s.card → 3 ∈ s →
  ((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
   ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) →
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) →
  (∃ p ∈ s, Odd (e p)) →
  (∃ p ∈ s, e p%4 = 2) →
  (2^(s.filter fun p => Odd (e p)).card ∣
    ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
  let n := ∏ p ∈ s, p^e p
  let r := s.card
  let N := 6^r
  let E := (N+1)*N
  let D := r*((1+E*r)*N)*2
  let L := 2*(Nat.log 3 (3*D)+1)*D
  let T := (3*r*L^r)^E
  (n ≤ ((3*r+T^T)*T^r)^N ∧ (∀ p ∈ s, e p+1 ≤ T)) →
  let R := ∏ p ∈ s, p
  let f := ∏ p ∈ s, (p-1)
  let k := 3*r*(∏ p ∈ s, (e p+1))*f^2
  2*f < R →
  n ≤ k^(2^r-1) →
  (∃ i ∈ s, i^e i ≤ k) →
  (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*f)*p*(e p+1)) →
  (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j*(j+1)
      let G := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j
      W ≠ (p-1)*G ∧ W ≡ (p-1)*G+2*(p-1)^2*(∏ i ∈ s, (e i+1)*i^(e i)) [MOD p^(e p+1)]) →
  let unitCoeff : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 1
    | 2 => 172
    | 3 => 2
    | 4 => 208
    | 5 => 176
    | 6 => 192
    | 7 => 16
    | _ => 0
  let digit (q e l : ℕ) :=
    ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)
  (2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
  (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
    (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*n [MOD 256]) →
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
  (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) ≠ 2*(∏ i ∈ s, (e i+1)*i^(e i))

lemma tau_product {n : ℕ} (hn : n ≠ 0) :
    σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  simp [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]

/- Sort implicit bounds without choosing any order among equal values. -/
lemma sorted_bound {ι : Type*} (s : Finset ι) (v w : ι → ℕ) (k : ℕ)
    (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ w j) :
    k * (∏ j ∈ s, v j ^ w j) ≤ k ^ (∏ j ∈ s, (w j + 1)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image v hne
    have mem (j : ι) (hj : j ∈ s.erase i) := (mem_erase.mp hj).2
    have sub (j : ι) (hj : j ∈ s) :
        s.filter (fun a => v a < v j) = (s.erase i).filter (fun a => v a < v j) := by
      ext l
      simp only [mem_filter,mem_erase]
      refine ⟨fun z => ⟨⟨?_,z.1⟩,z.2⟩, fun z => ⟨z.1.2,z.2⟩⟩
      intro he
      exact (not_lt.mpr (hmax j hj)) (he ▸ z.2)
    have small := ih (s.erase i) (erase_ssubset hi) (fun j hj => hp j (mem j hj))
      (fun j hj => (sub j (mem j hj)) ▸ h j (mem j hj))
    have top : v i ≤ k * ∏ j ∈ s.erase i, v j ^ w j := by
      refine (h i hi).trans (Nat.mul_le_mul_left k ?_)
      rw [sub i hi]
      exact prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
        fun j hj _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (hp j (mem j hj)).ne')
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase s (fun j => w j+1) hi]
    calc
      _ = v i^w i * (k * ∏ j ∈ s.erase i, v j ^ w j) := by ring
      _ ≤ (k ^ (∏ j ∈ s.erase i, (w j+1)))^w i *
          (k ^ (∏ j ∈ s.erase i, (w j+1))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (top.trans small) _) small
      _ = _ := by rw [← pow_succ,← pow_mul,Nat.mul_comm _ (w i+1)]

/- Clear all denominators before propagating the local errors. -/
lemma sum_error {ι : Type*} (s : Finset ι) (u v c : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, u i ≤ c i ∧ v i ≤ c i ∧ t*u i ≤ t*v i+c i) :
    t*(∏ i ∈ s, u i) ≤ t*(∏ i ∈ s, v i) + s.card*(∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' (j : ι) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih h'
    have h₃ : (∏ j ∈ s, u j) ≤ (∏ j ∈ s, c j) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (h' j hj).1
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have a := Nat.mul_le_mul_right (∏ j ∈ s, u j) h₁.2.2
    have b := Nat.mul_le_mul_left (v i) h₂
    have d := Nat.mul_le_mul_left (c i) h₃
    have e := Nat.mul_le_mul_right (s.card*(∏ j ∈ s, c j)) h₁.2.1
    linarith only [a,b,d,e]

lemma two_errors {ι : Type*} (s : Finset ι) (u v c : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, u i ≤ c i ∧ v i ≤ c i ∧
      t*u i ≤ t*v i+c i ∧ t*v i ≤ t*u i+c i) :
    t*(∏ i ∈ s, u i) ≤ t*(∏ i ∈ s, v i) + s.card*(∏ i ∈ s, c i) ∧
    t*(∏ i ∈ s, v i) ≤ t*(∏ i ∈ s, u i) + s.card*(∏ i ∈ s, c i) :=
  ⟨sum_error s u v c t fun i hi => by obtain ⟨a,b,d,_⟩ := h i hi; exact ⟨a,b,d⟩,
   sum_error s v u c t fun i hi => by obtain ⟨a,b,_,e⟩ := h i hi; exact ⟨b,a,e⟩⟩

lemma discrete_gap {a b p x y d s t : ℕ} (hp : 0 < p) (e : a+b = 2*p)
    (hn : x+y ≠ 2*d)
    (ha : t*(a*d) ≤ t*(x*p) + s*(a*d))
    (ha' : t*(x*p) ≤ t*(a*d) + s*(a*d))
    (hb : t*(b*d) ≤ t*(y*p) + s*(p*d))
    (hb' : t*(y*p) ≤ t*(b*d) + s*(p*d)) :
    t ≤ 3*s*d := by
  apply Nat.le_of_mul_le_mul_right _ hp
  have ea := Nat.mul_le_mul_right (s*d) (show a ≤ 2*p by omega)
  have he := congrArg (fun z : ℕ => t*(z*d)) e
  change t*((a+b)*d) = t*(2*p*d) at he
  rcases Nat.lt_or_gt_of_ne hn with h|h
  · have hh := Nat.mul_le_mul_right (t*p) (show x+y+1 ≤ 2*d from h)
    linarith only [ha,hb,hh,he,ea]
  · have hh := Nat.mul_le_mul_right (t*p) (show 2*d+1 ≤ x+y from h)
    linarith only [ha',hb',hh,he,ea]

lemma log_cut {u d : ℕ} (hd : 0 < d) (hu : 3^u ≤ (3*(u+1))^d) :
    u+1 ≤ 2*(Nat.log 3 (3*d)+1)*d := by
  let q := u/d
  have qle : q*d ≤ u := Nat.div_mul_le_self u d
  have ult : u < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have cut : 3^q ≤ 3*(u+1) := by
    apply (Nat.pow_le_pow_iff_left hd.ne').mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) qle).trans hu
  have half : q+1 ≤ 3^((q+1)/2) := by
    by_cases h : q = 0
    · simp [h]
    exact le_trans (show q+1 ≤ 3*((q+1)/2) by omega)
      (Nat.mul_le_pow (by decide : 3 ≠ 1) _)
  have pow : 3^(q/2) ≤ 3*d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^((q+1)/2) by positivity)
    rw [← pow_add,show q/2+(q+1)/2=q by omega]
    calc
      _ ≤ 3*(u+1) := cut
      _ ≤ 3*((q+1)*d) := Nat.mul_le_mul_left _ ult
      _ ≤ 3*(3^((q+1)/2)*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ half)
      _ = _ := by ring
  have level := Nat.le_log_of_pow_le (by decide : 1 < 3) pow
  exact le_trans ult (Nat.mul_le_mul_right d (by omega))

lemma coarse_power (q k : ℕ) :
    (q+1)^(k+1) ≤ q^k*(q+1)+k*(q+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_left q ih
    rw [pow_succ q]
    have e := pow_succ (q+1) k
    rw [pow_succ (q+1) (k+1)]
    linarith only [h,congrArg (fun z : ℕ => k*z) e,Nat.zero_le (k*(q+1)^k)]

lemma grow_one {p q : ℕ} (h : 3 ≤ p) (h' : p ≤ q) :
    (q+1)^p ≤ q^p*p := by
  obtain ⟨k,rfl⟩ : ∃ k, p=k+1 := ⟨p-1,by omega⟩
  have hh : (q+1)^2 ≤ q*(k+1)*(q+1-k) := by
    have a : 2*q ≤ (k+1)*(q+1-k) := by
      have l := Nat.sub_add_cancel (show k ≤ q+1 by omega)
      nlinarith only [l,show 1 ≤ k by omega,show 2 ≤ q+1-k by omega]
    have b : (q+1)^2 ≤ 2*q^2 := by nlinarith
    linarith only [b,Nat.mul_le_mul_left q a]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (q+1)^2 by positivity)
  have cut : (q+1)^k*(q+1-k) ≤ q^k*(q+1) := by
    have c := coarse_power q k
    rw [pow_succ] at c
    have a := congrArg (fun z : ℕ => (q+1)^k*z) (Nat.sub_add_cancel (show k ≤ q+1 by omega))
    linarith only [c,a]
  rw [pow_succ,pow_succ q]
  linarith only [Nat.mul_le_mul_left ((q+1)^k*(q+1)) hh,
    Nat.mul_le_mul_right (q*(k+1)*(q+1)) cut]

lemma swap_exponents {p q : ℕ} (h : 3 ≤ p) (h' : p ≤ q) :
    q^p ≤ p^q := by
  induction q, h' using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    rw [pow_succ p]
    exact (grow_one h hq).trans (Nat.mul_le_mul_right _ ih)

lemma mixed_exponents {p q a b : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (ha : p ≤ a) (ha' : q ≤ a) (hb : b < p) :
    q^b * ((p-1-b)*(q-1)+1) < p^a := by
  have large : q ^ p ≤ p ^ a :=
    (Nat.pow_le_pow_left ha' _).trans (swap_exponents hp ha)
  have he : b+(p-1-b)+1=p := by omega
  have hx : (p-1-b)*(q-1)+1 < (p-1-b+1)*q := by
    have := Nat.mul_le_mul_left (p-1-b) (Nat.sub_le q 1)
    linarith
  have hm : p-1-b+1 ≤ q^(p-1-b) := by
    induction (p-1-b) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith
  apply lt_of_lt_of_le _ large
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by positivity : 0 < q^b)) ?_
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q hm)) ?_
  rw [← mul_assoc,← pow_add,← pow_succ,he]

lemma advantage {p q a b : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (ha : p ≤ a) (ha' : q ≤ a) (hb : b < p) :
    q^b * ((p-1-b)*(q-1)+1) < p^a * ((a-q+1)*(p-1)-1) := by
  apply lt_of_lt_of_le (mixed_exponents hp hq ha ha' hb)
  apply Nat.le_mul_of_pos_right
  exact Nat.sub_pos_of_lt (lt_of_lt_of_le (show 1 < p-1 by omega)
    (Nat.le_mul_of_pos_left (p-1) (by omega : 0 < a-q+1)))

lemma gain {p q a b : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (ha : p ≤ a) (ha' : q ≤ a) (hb : b < p) (hb' : 0 < b) :
    p^a*((q-1)*(p-1)) + q^b*((p-1)*(q-1)) <
    p^a*(a*(p-1)-1) + q^b*(b*(q-1)-1) := by
  have hlarge : a*(p-1)-1 = (q-1)*(p-1)+((a-q+1)*(p-1)-1) := by
    have d : 1 ≤ (a-q+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    rw [show a*(p-1) = (q-1)*(p-1)+(a-q+1)*(p-1) by rw [← add_mul]; congr 1; omega,
      Nat.add_sub_assoc d]
  have hsmall : (p-1)*(q-1) = (b*(q-1)-1)+((p-1-b)*(q-1)+1) := by
    have d : 1 ≤ b*(q-1) := Nat.mul_pos hb' (by omega)
    have f : (p-1)*(q-1) = b*(q-1)+(p-1-b)*(q-1) := by rw [← add_mul]; congr 1; omega
    omega
  have z := advantage hp hq ha ha' hb
  rw [hlarge,hsmall]
  linarith only [z]

lemma two_changes {x y u v s t a b r w : ℕ}
    (hy : u+r*a=y) (hv : v+w*b=t)
    (h : b*w*y+a*r*t < b*x+a*s) :
    x*s+y*t < (x+a)*(s+b)+u*v := by
  rw [← hy,← hv] at h ⊢
  linarith only [h,Nat.zero_le (a*b),Nat.zero_le (r*a*w*b)]

lemma lift_weight {a b x y c d k : ℕ} (ha : x ≤ a)
    (h : k*x+y ≤ k*a+b) (hm : k*d ≤ c) :
    c*x+d*y ≤ c*a+d*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  rw [hu]
  linarith only [Nat.mul_le_mul_left d h,Nat.mul_le_mul_left u ha]

lemma lift_strict {a b x y c d k : ℕ} (ha : x < a)
    (h : k*x+y ≤ k*a+b) (hm : k*d < c) :
    c*x+d*y < c*a+d*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm.le
  have up : 0 < u := by omega
  rw [hu]
  linarith only [Nat.mul_le_mul_left d h,Nat.mul_lt_mul_of_pos_left ha up]

lemma chain (s : Finset ℕ) (a b x y : ℕ → ℕ) (k : ℕ)
    (h : ∀ i ∈ s, x i ≤ a i ∧ y i ≤ x i ∧ b i ≤ a i ∧ k*x i+y i ≤ k*a i+b i) :
    k * (∏ i ∈ s, x i) + (∏ i ∈ s, y i) ≤ k * (∏ i ∈ s, a i) + (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' (j : ℕ) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    obtain ⟨l,m,_,n⟩ := h i (mem_insert_self _ _)
    have z := lift_weight (prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => (h' j hj).1))
      (ih h') (Nat.mul_le_mul_left k m)
    have r := lift_weight l n (Nat.mul_le_mul_left k
      (prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => (h' j hj).2.2.1)))
    rw [prod_insert hi,prod_insert hi,prod_insert hi,prod_insert hi]
    linarith only [z,r]

/- Single-factor gaps at an exact cutoff control the largest exponent. -/
lemma lift_gain {a b x y c d : ℕ} (ha : x ≤ a)
    (h : x+y < a+b) (hm : d ≤ c) (hd : 0 < d) :
    c*x+d*y < c*a+d*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  rw [hu]
  linarith only [Nat.mul_lt_mul_of_pos_left h hd,Nat.mul_le_mul_left u ha]

lemma one_gap {A B X P D b s t : ℕ} (hp : 0 < P) (hd : 0 < D)
    (hl : b*A < B*P) (hu : B ≤ 2*b)
    (hq : t*(B*P) ≤ t*(b*A)+3*b*P) (hx : X*P ≤ A*D)
    (he : t*(A*D) ≤ t*(X*P)+s*(A*D)) :
    t ≤ (2*s+3)*b*D := by
  have sep : b*X < B*D := by
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    linarith only [Nat.mul_le_mul_left b hx,Nat.mul_lt_mul_of_pos_right hl hd]
  have major : b*A ≤ 2*b*P := hl.le.trans (Nat.mul_le_mul_right P hu)
  have disc := Nat.mul_le_mul_left (t*P) (show b*X+1 ≤ B*D from sep)
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [disc,Nat.mul_le_mul_right D hq,Nat.mul_le_mul_left b he,
    Nat.mul_le_mul_right (s*D) major]

lemma sorted_prefix {ι : Type*} (s : Finset ι) (v w : ι → ℕ) {k u : ℕ} (hk : 0 < k)
    (hp : ∀ i ∈ s, 0 < v i)
    (h : ∀ i ∈ s, v i < u → v i ≤ k * ∏ j ∈ s.filter (fun j => v j < v i), v j ^ w j) :
    k * (∏ i ∈ s.filter (fun i => v i < u), v i ^ w i) ≤ k ^ (∏ j ∈ s, (w j+1)) := by
  let r := s.filter (fun i => v i < u)
  have cut (i : ι) (hi : i ∈ r) :
      v i ≤ k * ∏ j ∈ r.filter (fun j => v j < v i), v j ^ w j := by
    obtain ⟨hi',lt⟩ := mem_filter.mp hi
    have same : r.filter (fun j => v j < v i) = s.filter (fun j => v j < v i) := by
      ext j
      simp only [r,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans lt⟩,a.2⟩⟩
    rw [same]
    exact h i hi' lt
  have b := sorted_bound r v w k (fun i hi => hp i (mem_filter.mp hi).1) cut
  exact b.trans (Nat.pow_le_pow_right hk
    (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => Nat.succ_pos _)))

lemma saturated_gaps {p h X Y Z H : ℕ} (hp : 3 ≤ p) (hh : p ≤ h)
    (hH : 0 < H) (hl : X*H ≤ (p-1)*Y) (hu : Y ≤ Z)
    (hnd : ¬ p ∣ 2*(p-1)*Z)
    (hz : p*(h*(p-1)-1)*(X*H) + p*(p-1)*Y = 2*(h*(p-1)^2)*(Z*H)) :
    p*X < 2*(p-1)*Z ∧ h*(2*(p-1)*Z) ≤ h*(p*X)+p*Z ∧
    X < 2*Z ∧ p*(2*Z) ≤ p*X+3*Z := by
  have hr : 0 < p-1 := by omega
  have hh' : 0 < h := by omega
  have de := Nat.sub_add_cancel (show 1 ≤ h*(p-1) from Nat.mul_pos hh' hr)
  have f : h*(p-1)*H*(2*(p-1)*Z) + p*X*H =
      h*(p-1)*H*(p*X)+p*(p-1)*Y := by
    linarith only [hz,congrArg (fun z : ℕ => p*z*(X*H)) de]
  have low : p*X < 2*(p-1)*Z := by
    apply lt_of_le_of_ne
    · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < h*(p-1)*H)
      linarith only [f,Nat.mul_le_mul_left p hl]
    intro heq
    exact hnd (heq ▸ dvd_mul_right p X)
  have hi : h*(2*(p-1)*Z) ≤ h*(p*X)+p*Z := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (p-1)*H)
    have v := hu.trans (Nat.le_mul_of_pos_right Z hH)
    linarith only [f,Nat.mul_le_mul_left (p*(p-1)) v,Nat.zero_le (p*X*H)]
  have t : 2*(p-1)*Z ≤ p*X+Z := by
    apply Nat.le_of_mul_le_mul_left _ hh'
    linarith only [hi,Nat.mul_le_mul_right Z hh]
  have j := congrArg (fun z : ℕ => 2*z*Z) (Nat.sub_add_cancel (by omega : 1 ≤ p))
  refine ⟨low,hi,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := p)
    linarith only [j,low,Nat.zero_le Z]
  · linarith only [j,t]

/- Uniform bounds on the exponents and the product. -/
lemma log_product {n s G t : ℕ} (hn : 0 < n) (hs : 0 < s) (hg : 0 < G)
    (ht : t ≤ (Nat.log 2 n+1)^s) (hu : n ≤ (3*s*t)^G) :
    Nat.log 2 n+1 ≤ 2*(Nat.log 3 (3*(s*G*2))+1)*(s*G*2) := by
  apply log_cut (Nat.mul_pos (Nat.mul_pos hs hg) (by decide : 0 < 2))
  have sq : 3^(Nat.log 2 n) ≤ (2^(Nat.log 2 n))^2 := by
    rw [← pow_mul,mul_comm (Nat.log 2 n),pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply sq.trans
  rw [pow_mul _ (s*G) 2]
  apply Nat.pow_le_pow_left
  rw [pow_mul,mul_pow]
  exact (Nat.pow_log_le_self _ hn.ne').trans (hu.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_pow (by decide : 3 ≠ 1) _) ht) _))

lemma tau_pos (m : Finset ℕ) (e : ℕ → ℕ) : 0 < ∏ i ∈ m, (e i+1) :=
  prod_pos fun _ _ => Nat.succ_pos _

lemma prod_power_pos {m : Finset ℕ} {e : ℕ → ℕ} (hp : ∀ i ∈ m, 2 ≤ i) :
    0 < ∏ i ∈ m, i^(e i) :=
  prod_pos fun i hi => by have := hp i hi; positivity

lemma partial_tau {m : Finset ℕ} {e : ℕ → ℕ} {s : ℕ}
    (hp : ∀ i ∈ m, 2 ≤ i) (hs : m.card ≤ s) :
    (∏ i ∈ m, (e i+1)) ≤ (Nat.log 2 (∏ i ∈ m, i^(e i))+1)^s := by
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  apply Nat.add_le_add_right
  have z : i^(e i) ≤ (∏ j ∈ m, j^(e j)) :=
    Nat.le_of_dvd (prod_power_pos hp) (dvd_prod_of_mem _ hi)
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left (hp i hi) _).trans z)

lemma tau_of_max {m : Finset ℕ} {e : ℕ → ℕ} {T : ℕ}
    (h : ∀ i ∈ m, e i+1 ≤ T) : (∏ i ∈ m, (e i+1)) ≤ T^m.card := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) h

/- Finiteness for solutions with a bounded number of distinct prime divisors. -/
lemma odd_factor {n : ℕ} (hn : 0 < n) (h : ¬∃ k : ℕ, n=2^k) :
    ∃ p ∈ n.primeFactors, 3 ≤ p := by
  by_contra no
  apply h
  refine ⟨∑ p ∈ n.primeFactors, n.factorization p,?_⟩
  rw [← Finset.prod_pow_eq_pow_sum]
  have z : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  apply z.symm.trans
  refine prod_congr rfl fun p hp => ?_
  have ph := (Nat.prime_of_mem_primeFactors hp).two_le
  have nh : ¬ 3 ≤ p := fun w => no ⟨p,hp,w⟩
  rw [show p=2 by omega]

-- Local bounds and errors after clearing denominators.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma local_facts :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let close (u v c t : ℕ) : Prop :=
      u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
        (p-1)*geom p (e+1) + 1 = p*p^e ∧
        (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
        0 < scale p e) ∧
    (∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e),
        scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
        (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
        (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
    (∀ {p e : ℕ} (_hp : 2 ≤ p) (_he : 0 < e) (t : ℕ),
        close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
          (moment p (e+1)*denom p e t) t ∧
        close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
          (scale p e*denom p e t) t) ∧
    (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
        (_hp : ∀ i ∈ s, 0 < p i)
        (_h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
          close (b i*d i) (y i*p i) (p i*d i) t)
        (_he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
        (_hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
        t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
        denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
    (∀ {p e t : ℕ} (_hp : 2 ≤ p) (_he : 0 < e) (_ht : t ≤ p),
        numer p e t*scale p e < moment p (e+1)*denom p e t ∧
        numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
    (∀ {p e t : ℕ} (_hp : 2 ≤ p) (_he : 0 < e)
        (_hn : ¬ (p < t ∧ t ≤ p^e)),
        numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
        numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
    (∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
        0 < denom p e t) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c

  -- The two telescoping identities also underlie LastDivisor.identities.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbad75bd9108519e917624c8a24d87c542f54638/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean
  have telescoping {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := by
    obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
    subst p
    simp only [Nat.add_sub_cancel,geom,moment,scale]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ,sum_range_succ (fun i => (q+1)^i*(i+1)),pow_succ]
      constructor
      · linarith only [ih.1]
      · linarith only [ih.2]

  have scale_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < scale p e := by
    unfold scale
    positivity

  have coarse {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) :
      scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have qa : 0 < moment p (j+1) := by
      unfold moment
      rw [sum_range_succ]
      positivity
    have qb : 0 < geom p (j+1) := by
      unfold geom
      rw [sum_range_succ]
      positivity
    have qb' : geom p (j+1+1) ≤ scale p (j+1) := by
      obtain ⟨b,_⟩ := telescoping hp (j+1)
      have h := Nat.mul_le_mul_right (p^(j+1)) (show p ≤ (p-1)*(j+1+1) by
        have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j+1+1 by omega)
        omega)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
      unfold scale
      linarith only [h,b]
    refine ⟨?_,?_,qb'⟩
    · unfold moment at *
      rw [sum_range_succ,mul_comm _ (j+1+1)]
      exact Nat.lt_add_of_pos_left qa
    · unfold geom at *
      rw [sum_range_succ]
      exact Nat.lt_add_of_pos_left qb

  have closed {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
      (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
      (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := by
    obtain ⟨b,a⟩ := telescoping hp e
    have h : 1 ≤ (e+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (show 0 < p-1 by omega)
    have he := congrArg (fun z : ℕ => p*z*p^e) (Nat.sub_add_cancel h)
    change p*((e+1)*(p-1)-1+1)*p^e = p*((e+1)*(p-1))*p^e at he
    unfold scale at a
    constructor
    · linarith only [congrArg (fun z : ℕ => (p-1)*z) a,b,he]
    · linarith only [congrArg (fun z : ℕ => (p-1)*z) b]

  have close_self {u c t : ℕ} (h : u ≤ c) : close u u c t :=
    ⟨h,h,by omega,by omega⟩

  have close_direct {u v c t : ℕ} (h : v ≤ u) (b : u ≤ c)
      (a : t*u ≤ t*v+c) : close u v c t :=
    ⟨b,h.trans b,a,by have := Nat.mul_le_mul_left t h; omega⟩

  have close_flip {u v c t : ℕ} (a : close u v c t) : close v u c t :=
    ⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩

  have tail {p t a b d c : ℕ} (hp : 2 ≤ p) (ht : t ≤ p)
      (h : (p-1)*a ≤ p*b) (ha : b ≤ a) (hc : a ≤ c) :
      close (a*d) (b*d) (c*d) t := by
    apply close_direct (Nat.mul_le_mul_right d ha) (Nat.mul_le_mul_right d hc)
    have hc' : (p-1)*a+a = p*a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ p by omega)]
    have he : t*a ≤ t*b+c := by
      have m := Nat.mul_le_mul_right (a-b) ht
      have eq := Nat.sub_add_cancel ha
      linarith only [m,h,hc,hc',congrArg (fun z : ℕ => t*z) eq,congrArg (fun z : ℕ => p*z) eq]
    linarith only [Nat.mul_le_mul_right d he]

  have approx_big {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p) :
      close (moment p (e+1)*(e+1)) ((e+1)*scale p e) (moment p (e+1)*(e+1)) t ∧
      close (geom p (e+1)*(e+1)) (scale p e) (scale p e*(e+1)) t := by
    obtain ⟨ga,gb⟩ := telescoping hp e
    obtain ⟨a,b,c⟩ := coarse hp he
    constructor
    · rw [mul_comm (e+1) (scale p e)]
      exact tail hp ht (by omega) a.le le_rfl
    · have eq : scale p e = p^e*(e+1) := by unfold scale; ring
      exact (show close (geom p (e+1)*(e+1)) (p^e*(e+1)) (scale p e*(e+1)) t from
        tail hp ht (by omega) b.le c) |> fun z => by rwa [← eq] at z

  have approx_small {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p^e) :
      close (moment p (e+1)*((e+1)*(p-1)^2)) (p*((e+1)*(p-1)-1)*scale p e)
        (moment p (e+1)*((e+1)*(p-1)^2)) t ∧
      close (geom p (e+1)*((e+1)*(p-1)^2)) (p*(p-1)*scale p e)
        (scale p e*((e+1)*(p-1)^2)) t := by
    obtain ⟨ca,cb⟩ := closed hp e
    have a := (coarse hp he).1
    have pp : 1 ≤ p-1 := by omega
    have one : 1 ≤ (e+1)*(p-1)^2 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ pp)
    have bound : p ≤ (e+1)*(p-1) := by
      have := Nat.mul_le_mul_right (p-1) (show 2 ≤ e+1 by omega)
      omega
    have bound' : p*(p-1) ≤ (e+1)*(p-1)^2 := by
      rw [pow_two,← mul_assoc]
      exact Nat.mul_le_mul_right _ bound
    constructor
    · have eq : moment p (e+1)*((e+1)*(p-1)^2) =
          p*((e+1)*(p-1)-1)*scale p e + (e+1) := by
        unfold scale
        linarith only [congrArg (fun z : ℕ => z*(e+1)) ca]
      apply close_direct (by omega) le_rfl
      have h : t*(e+1) ≤ scale p e := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
      have b := Nat.mul_le_mul_left (moment p (e+1)) one
      linarith only [a,h,b,congrArg (fun z : ℕ => t*z) eq]
    · have eq : p*(p-1)*scale p e =
          geom p (e+1)*((e+1)*(p-1)^2) + (p-1)*(e+1) := by
        unfold scale
        linarith only [congrArg (fun z : ℕ => z*(e+1)) cb]
      apply close_flip
      apply close_direct (by omega)
      · rw [mul_comm (p*(p-1))]
        exact Nat.mul_le_mul_left _ bound'
      · have h := Nat.mul_le_mul_right ((p-1)*(e+1)) ht
        have g := Nat.mul_le_mul_left (scale p e) ((show p-1 ≤ p*(p-1) from
          Nat.le_mul_of_pos_left _ (by omega)).trans bound')
        unfold scale at eq g ⊢
        linarith only [h,g,congrArg (fun z : ℕ => t*z) eq]

  have local_estimate {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ) :
      close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
        (moment p (e+1)*denom p e t) t ∧
      close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
        (scale p e*denom p e t) t := by
    unfold denom numer numerG
    by_cases ht : t ≤ p
    · simpa only [if_pos ht,one_mul] using approx_big hp he ht
    simp only [if_neg ht]
    by_cases ht' : t ≤ p^e
    · simpa only [if_pos ht'] using approx_small hp he ht'
    simp only [if_neg ht']
    exact ⟨close_self le_rfl, close_self (Nat.mul_le_mul_right _ (coarse hp he).2.2)⟩

  have product_estimate (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
      (hp : ∀ i ∈ s, 0 < p i)
      (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
        close (b i*d i) (y i*p i) (p i*d i) t)
      (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
      (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)) :
      t ≤ 3*s.card*(∏ i ∈ s, d i) := by
    have ea := two_errors s (fun i => a i*d i) (fun i => x i*p i) (fun i => a i*d i) t
      fun i hi => (h i hi).1
    have eb := two_errors s (fun i => b i*d i) (fun i => y i*p i) (fun i => p i*d i) t
      fun i hi => (h i hi).2
    simp only [prod_mul_distrib] at ea eb
    exact discrete_gap (prod_pos hp) he hne ea.1 ea.2 eb.1 eb.2

  have upper_denom {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) :
      denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := by
    have h (z : ℕ) (hz : 1 ≤ z) : 1 ≤ if z < t then z else 1 := by split <;> omega
    have p1 : 1 ≤ p^e := Nat.one_le_pow _ _ (by omega)
    unfold denom
    by_cases ht : t ≤ p
    · rw [if_pos ht,if_neg (not_lt.mpr ht),one_mul]
      exact Nat.le_mul_of_pos_right _ (h _ p1)
    rw [if_neg ht,if_pos (lt_of_not_ge ht)]
    split
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le p 1) _).trans
        (Nat.le_mul_of_pos_right _ (h _ p1)))
    · rename_i h'
      rw [if_pos (lt_of_not_ge h')]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

  have top_strict {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p) :
      numer p e t*scale p e < moment p (e+1)*denom p e t ∧
      numerG p e t*scale p e < geom p (e+1)*denom p e t := by
    simp only [numer,numerG,denom,if_pos ht,one_mul]
    have z := coarse hp he
    constructor
    · rw [mul_comm (e+1)]
      exact Nat.mul_lt_mul_of_pos_right z.1 (Nat.succ_pos _)
    · unfold scale
      rw [mul_comm (e+1)]
      exact Nat.mul_lt_mul_of_pos_right z.2.1 (Nat.succ_pos _)

  have no_middle {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
      (hn : ¬ (p < t ∧ t ≤ p^e)) :
      numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
      numerG p e t * scale p e ≤ geom p (e+1)*denom p e t := by
    by_cases ht : t ≤ p
    · have a := top_strict hp he ht
      exact ⟨a.1.le,a.2.le⟩
    have ng : ¬ t ≤ p^e := fun h => hn ⟨lt_of_not_ge ht,h⟩
    simp [numer,numerG,denom,ht,ng]

  have dm_pos {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) : 0 < denom p e t := by
    have : 0 < p-1 := by omega
    unfold denom
    split
    · exact Nat.succ_pos _
    split
    · positivity
    exact scale_pos hp _

  exact ⟨@telescoping,@scale_pos,@coarse,@closed,@local_estimate,@product_estimate,@upper_denom,@top_strict,@no_middle,@dm_pos⟩

-- Classification of a cutoff where the approximation is exact.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma exact_cut :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let _close (u v c t : ℕ) : Prop :=
      u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
    let _realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
    let _realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
    let _nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
    let _nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
    let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
        2*(∏ i ∈ s, denom i (e i) t)
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
        (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
        ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
          (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
          (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t)) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  obtain ⟨telescoping,scale_pos,coarse,closed,local_estimate,product_estimate,upper_denom,top_strict,no_middle,dm_pos⟩ :
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)*geom p (e+1) + 1 = p*p^e ∧
          (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          0 < scale p e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e),
          scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
          (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ),
          close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
            (moment p (e+1)*denom p e t) t ∧
          close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
            (scale p e*denom p e t) t) ∧
      (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
          (hp : ∀ i ∈ s, 0 < p i)
          (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
            close (b i*d i) (y i*p i) (p i*d i) t)
          (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
          (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
          t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p),
          numer p e t*scale p e < moment p (e+1)*denom p e t ∧
          numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
          (hn : ¬ (p < t ∧ t ≤ p^e)),
          numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
          numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          0 < denom p e t) := local_facts

  have ratio_real {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
      e * geom p (e+1) < moment p (e+1) := by
    obtain ⟨hb,ha⟩ := telescoping hp e
    have z : geom p (e+1) < p*p^e := by
      have := Nat.le_mul_of_pos_left (geom p (e+1)) (show 0 < p-1 by omega)
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := p-1)
    unfold scale at ha
    linarith only [ha,z,congrArg (fun u : ℕ => e*u) hb,Nat.zero_le e]

  have ratio_near {p : ℕ} (hp : 2 ≤ p) (e t : ℕ) :
      0 < numerG p e t ∧ e * numerG p e t ≤ numer p e t ∧
      (e * numerG p e t = numer p e t → p=2 ∧ p<t ∧ t≤p^e) := by
    unfold numerG numer
    split
    · simp
    rename_i h
    split
    · rename_i h'
      have zp : 0 < p-1 := by omega
      refine ⟨by positivity,?_,?_⟩
      · rw [mul_left_comm]
        apply Nat.mul_le_mul_left
        rw [add_mul,one_mul]
        omega
      rw [mul_left_comm]
      intro eq
      have z := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) eq
      rw [add_mul,one_mul] at z
      exact ⟨by omega,lt_of_not_ge h,h'⟩
    have hb := (telescoping hp e).1
    have h : 1 < p * p^e :=
      lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_right _ (by positivity))
    exact ⟨Nat.pos_of_mul_pos_left (show 0 < (p-1)*geom p (e+1) by omega),
      (ratio_real hp _).le,fun z => absurd z (ratio_real hp _).ne⟩

  have corrections {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (hm : middle e t i) :
      realW e t i = nearW e t i + (e i+1) ∧
      realG e t i + (i-1)*(e i+1) = nearG e t i := by
    obtain ⟨hw,hg⟩ := closed hi (e i)
    unfold realW nearW realG nearG
    simp only [denom,numer,numerG,scale,if_neg (not_le.mpr hm.1),if_pos hm.2]
    constructor
    · linarith only [congrArg (fun z : ℕ => z*(e i+1)) hw]
    · linarith only [congrArg (fun z : ℕ => z*(e i+1)) hg]

  have mid_geometry {e : ℕ → ℕ} {t i : ℕ} (hm : middle e t i) :
      nearW e t i = (e i+1)*i^(e i+1)*((e i+1)*(i-1)-1) ∧
      nearG e t i = (e i+1)*i^(e i+1)*(i-1) := by
    simp only [nearW,nearG,numer,numerG,scale,if_neg (not_le.mpr hm.1),if_pos hm.2,pow_succ i]
    constructor <;> ring

  have near_ratio {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) :
      0 < nearG e t i ∧ e i * nearG e t i ≤ nearW e t i ∧
      (e i * nearG e t i = nearW e t i → i=2 ∧ middle e t i) := by
    obtain ⟨hg,h,h'⟩ := ratio_near hi (e i) t
    unfold nearG nearW
    rw [← mul_assoc (e i) (numerG i (e i) t) (scale i (e i))]
    exact ⟨Nat.mul_pos hg (scale_pos hi _),Nat.mul_le_mul_right _ h,
      fun z => h' (Nat.eq_of_mul_eq_mul_right (scale_pos hi _) z)⟩

  have real_ratio {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      0 < realG e t i ∧ e i * realG e t i < realW e t i := by
    have he' := (coarse hi he).2.1
    unfold realG realW
    rw [← mul_assoc]
    exact ⟨Nat.mul_pos (lt_trans (by positivity) he') (dm_pos hi _ _),
      Nat.mul_lt_mul_of_pos_right (ratio_real hi _) (dm_pos hi _ _)⟩

  have monoW {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      nearW e t i ≤ realW e t i :=
    (local_estimate hi he t).1.2.1

  have near_le {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      nearG e t i ≤ nearW e t i :=
    le_trans (Nat.le_mul_of_pos_left _ he) (near_ratio hi).2.1

  have real_le {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      realG e t i ≤ realW e t i :=
    le_trans (Nat.le_mul_of_pos_left _ he) (real_ratio hi he).2.le

  have compensated {e : ℕ → ℕ} {t i k : ℕ} (hi : 2 ≤ i) (he : 0 < e i)
      (h : middle e t i → i-1 ≤ k) :
      k*nearW e t i+nearG e t i ≤ k*realW e t i+realG e t i := by
    by_cases hm : middle e t i
    · obtain ⟨hw,hg⟩ := corrections hi hm
      rw [hw,mul_add,← hg]
      have := Nat.mul_le_mul_right (e i+1) (h hm)
      omega
    obtain ⟨hx,hy⟩ := no_middle hi he hm
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) hy

  have compensated_prod {s : Finset ℕ} {e : ℕ → ℕ} {t k : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (h : ∀ i ∈ s, middle e t i → i-1 ≤ k) :
      k*(∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) ≤
      k*(∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i) := by
    apply chain
    intro i hi
    exact ⟨monoW (hp i hi) (he i hi),near_le (hp i hi) (he i hi),
      real_le (hp i hi) (he i hi),compensated (hp i hi) (he i hi) (h i hi)⟩

  have prod_monoW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) :
      (∏ i ∈ s, nearW e t i) ≤ ∏ i ∈ s, realW e t i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => monoW (hp i hi) (he i hi)

  have prod_strictW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (h : ∃ i ∈ s, t ≤ i^(e i)) :
      (∏ i ∈ s, nearW e t i) < ∏ i ∈ s, realW e t i := by
    refine prod_lt_prod (fun i hi => lt_of_lt_of_le (near_ratio (hp i hi)).1
      (near_le (hp i hi) (he i hi))) (fun i hi => monoW (hp i hi) (he i hi)) ?_
    obtain ⟨i,hi,hpow⟩ := h
    refine ⟨i,hi,?_⟩
    rcases le_or_gt t i with ht|ht
    · exact (top_strict (hp i hi) (he i hi) ht).1
    rw [(corrections (hp i hi) (show middle e t i from ⟨ht,hpow⟩)).1]
    omega

  have prod_dominates {s : Finset ℕ} {e : ℕ → ℕ} {t i : ℕ}
      (hp : ∀ j ∈ s, 2 ≤ j) (he : ∀ j ∈ s, 0 < e j) (hi : i ∈ s) :
      e i * (∏ j ∈ s, nearG e t j) ≤ (∏ j ∈ s, nearW e t j) ∧
      (e i * (∏ j ∈ s, nearG e t j) = (∏ j ∈ s, nearW e t j) → i=2 ∧ middle e t i) := by
    rw [← mul_prod_erase s (nearG e t) hi,← mul_prod_erase s (nearW e t) hi,← mul_assoc]
    have z : 0 < ∏ j ∈ s.erase i, nearG e t j :=
      prod_pos fun j hj => (near_ratio (hp j (mem_erase.mp hj).2)).1
    have big : (∏ j ∈ s.erase i, nearG e t j) ≤ ∏ j ∈ s.erase i, nearW e t j :=
      prod_le_prod (fun _ _ => Nat.zero_le _)
        fun j hj => near_le (hp j (mem_erase.mp hj).2) (he j (mem_erase.mp hj).2)
    obtain ⟨_,l,h⟩ := near_ratio (t := t) (e := e) (hp i hi)
    refine ⟨Nat.mul_le_mul l big,fun eq => h (le_antisymm l ?_)⟩
    apply Nat.le_of_mul_le_mul_right _ z
    exact (Nat.mul_le_mul_left _ big).trans eq.ge

  have balanced {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (eq : exactSum s e) (h : saturated s e t) :
      (∏ i ∈ s, nearW e t i)+(∏ i ∈ s, nearG e t i) =
      (∏ i ∈ s, realW e t i)+(∏ i ∈ s, realG e t i) := by
    unfold exactSum at eq
    unfold saturated at h
    simp only [nearW,nearG,realW,realG,prod_mul_distrib,← add_mul,eq,h]
    ring

  have largest {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i)
      (he : ∀ i ∈ s, 0 < e i) (h : saturated s e t) (hm : ∃ i ∈ s, middle e t i) :
      ∃ p ∈ s, ∀ i ∈ s, middle e t i → i ≤ e p+1 := by
    classical
    have hn : (s.filter (middle e t)).Nonempty := by
      obtain ⟨i,hi,hu⟩ := hm
      exact ⟨i,mem_filter.mpr ⟨hi,hu⟩⟩
    obtain ⟨q,hq,hmax⟩ := (s.filter (middle e t)).exists_max_image (fun z => z) hn
    obtain ⟨hq',hqm⟩ := mem_filter.mp hq
    have pq := pr q hq'
    have qq := hp q hq'
    by_cases q2 : q=2
    · exact ⟨q,hq',fun i hi z =>
        le_trans (hmax i (mem_filter.mpr ⟨hi,z⟩)) (show q ≤ e q+1 by have := he q hq'; omega)⟩
    have qd : q ∣ 2*(∏ i ∈ s, denom i (e i) t) := by
      unfold saturated at h
      rw [← h]
      apply dvd_add
      · refine dvd_trans (b := numer q (e q) t) ?_ (dvd_prod_of_mem _ hq')
        simp only [numer,if_neg (not_le.mpr hqm.1),if_pos hqm.2]
        exact dvd_mul_right _ _
      · refine dvd_trans (b := numerG q (e q) t) ?_ (dvd_prod_of_mem _ hq')
        simp only [numerG,if_neg (not_le.mpr hqm.1),if_pos hqm.2]
        exact dvd_mul_right _ _
    have qd' := (pq.dvd_mul.mp qd).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    obtain ⟨p,hp',hd⟩ := (pq.prime.dvd_finsetProd_iff _).mp qd'
    have qp : q ∣ e p+1 := by
      unfold denom at hd
      split at hd
      · exact hd
      rename_i np
      split at hd
      · rename_i hpow
        have j : p ≤ q := hmax p (mem_filter.mpr ⟨hp',lt_of_not_ge np,hpow⟩)
        have := hp p hp'
        apply (pq.dvd_mul.mp hd).resolve_right
        intro hx
        exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < q)
          (pq.dvd_of_dvd_pow hx)
      rename_i hpw
      apply (pq.dvd_mul.mp hd).resolve_right
      intro hx
      have ne := (Nat.prime_dvd_prime_iff_eq pq (pr p hp')).mp (pq.dvd_of_dvd_pow hx)
      exact hpw (ne ▸ hqm.2)
    exact ⟨p,hp',fun i hi hi' => le_trans (hmax i (mem_filter.mpr ⟨hi,hi'⟩))
      (Nat.le_of_dvd (Nat.succ_pos _) qp)⟩

  have some_middle {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
      ∃ i ∈ s, middle e t i := by
    by_contra hn
    have g : (∏ i ∈ s, nearG e t i) ≤ ∏ i ∈ s, realG e t i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
        (no_middle (hp i hi) (he i hi) (fun z => hn ⟨i,hi,z⟩)).2
    exact (Nat.add_lt_add_of_lt_of_le (prod_strictW hp he ht) g).ne (balanced eq h)

  have after_one {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) (h : saturated s e t) (pp : p ∈ s)
      (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1) :
      realW e t p * (∏ i ∈ s.erase p, nearW e t i) +
        realG e t p * (∏ i ∈ s.erase p, nearG e t i) ≤
      nearW e t p * (∏ i ∈ s.erase p, nearW e t i) +
        nearG e t p * (∏ i ∈ s.erase p, nearG e t i) ∧
      ((∃ i ∈ s.erase p, t ≤ i^(e i)) →
        realW e t p * (∏ i ∈ s.erase p, nearW e t i) +
          realG e t p * (∏ i ∈ s.erase p, nearG e t i) <
        nearW e t p * (∏ i ∈ s.erase p, nearW e t i) +
          nearG e t p * (∏ i ∈ s.erase p, nearG e t i)) := by
    have hp' (i : ℕ) (hi : i ∈ s.erase p) := hp i (mem_erase.mp hi).2
    have he' (i : ℕ) (hi : i ∈ s.erase p) := he i (mem_erase.mp hi).2
    have rest := compensated_prod (t := t) (k := e p) hp' he'
      (fun i hi z => by have := hm i (mem_erase.mp hi).2 z; omega)
    have local' := (real_ratio (t := t) (hp p pp) (he p pp)).2
    have b := balanced eq h
    rw [← mul_prod_erase s (nearW e t) pp,← mul_prod_erase s (nearG e t) pp,
        ← mul_prod_erase s (realW e t) pp,← mul_prod_erase s (realG e t) pp] at b
    rw [b]
    exact ⟨lift_weight (prod_monoW hp' he') rest local'.le,
      fun z => lift_strict (prod_strictW hp' he' z) rest local'⟩

  have driver_middle {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) (pp : p ∈ s)
      (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1) :
      middle e t p := by
    by_contra hn
    obtain ⟨i,hi,hmi⟩ := some_middle hp he ht eq h
    have ir : i ∈ s.erase p := mem_erase.mpr ⟨fun z => hn (z ▸ hmi),hi⟩
    have drop := (after_one hp he eq h pp hm).2 ⟨i,ir,hmi.2⟩
    obtain ⟨a,b⟩ := no_middle (hp p pp) (he p pp) hn
    exact drop.not_ge (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ b))

  have negative {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) (h : saturated s e t) (pp : p ∈ s)
      (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1) (mp : middle e t p) :
      (∏ i ∈ s.erase p, nearW e t i) ≤ (p-1) * (∏ i ∈ s.erase p, nearG e t i) ∧
      ((∏ i ∈ s.erase p, nearW e t i) = (p-1) * (∏ i ∈ s.erase p, nearG e t i) →
        ∀ i ∈ s.erase p, ¬ middle e t i) := by
    have fall := (after_one hp he eq h pp hm).1
    obtain ⟨hw,hg⟩ := corrections (hp p pp) mp
    rw [hw,← hg] at fall
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (e p))
      linarith only [fall]
    intro tie q hq mq
    have rise := (after_one hp he eq h pp hm).2 ⟨q,hq,mq.2⟩
    rw [hw,← hg,tie] at rise
    linarith only [rise]

  have driver {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ (∀ i ∈ s, middle e t i → i ≤ e p+1) ∧
        (∀ i ∈ s.erase p, e i+1 < p) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := by
    obtain ⟨p,pp,hm⟩ := largest hp pr he h (some_middle hp he ht eq h)
    have mp := driver_middle hp he ht eq h pp hm
    obtain ⟨neg,tie⟩ := negative hp he eq h pp hm mp
    have hp' (i : ℕ) (hi : i ∈ s.erase p) := hp i (mem_erase.mp hi).2
    have he' (i : ℕ) (hi : i ∈ s.erase p) := he i (mem_erase.mp hi).2
    have other (i : ℕ) (hi : i ∈ s.erase p) : e i+1 < p := by
      obtain ⟨le,exc⟩ := prod_dominates (t := t) hp' he' hi
      have d := Nat.le_of_mul_le_mul_right (le.trans neg)
        (prod_pos fun j hj => (near_ratio (hp' j hj)).1)
      have w : e i ≠ p-1 := by
        intro c
        rw [c] at le exc
        exact tie (le_antisymm neg le) i hi (exc (le_antisymm le neg)).2
      omega
    have p3 : 3 ≤ p := by
      obtain ⟨i,hi,hl⟩ := oddFactor
      by_cases h : i = p
      · exact h ▸ hl
      have := other i (mem_erase.mpr ⟨h,hi⟩)
      have := he i hi
      omega
    refine ⟨p,pp,p3,mp,hm,other,?_⟩
    · simp only [nearW,nearG,prod_mul_distrib,← mul_assoc] at neg
      exact Nat.le_of_mul_le_mul_right neg (prod_pos fun i hi => scale_pos (hp' i hi) _)

  have pair_gain {e : ℕ → ℕ} {t p q : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
      (mp : middle e t p) (mq : middle e t q) (ha : p ≤ e p+1)
      (ha' : q ≤ e p+1) (hb : e q+1 < p) :
      nearW e t p * nearW e t q + nearG e t p * nearG e t q <
      realW e t p * realW e t q + realG e t p * realG e t q := by
    obtain ⟨lp,rp⟩ := corrections (by omega : 2 ≤ p) mp
    obtain ⟨lq,rq⟩ := corrections hq mq
    rw [lp,lq]
    apply two_changes rp rq
    obtain ⟨wp,gp⟩ := mid_geometry mp
    obtain ⟨wq,gq⟩ := mid_geometry mq
    rw [wp,gp,wq,gq]
    have z := gain hp hq ha ha' hb (Nat.succ_pos _)
    linarith only [Nat.mul_lt_mul_of_pos_left z
      (by positivity : 0 < (e p+1)*(e q+1))]

  have pair_compare {s : Finset ℕ} {e : ℕ → ℕ} {t p q : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (pi : 2 ≤ p) (qi : 2 ≤ q) (ep : 0 < e p) (eq : 0 < e q)
      (hm : ∀ i ∈ s, middle e t i → i ≤ e p+1)
      (g : nearW e t p * nearW e t q + nearG e t p * nearG e t q <
        realW e t p * realW e t q + realG e t p * realG e t q) :
      nearW e t p * (nearW e t q * ∏ i ∈ s, nearW e t i) +
        nearG e t p * (nearG e t q * ∏ i ∈ s, nearG e t i) <
      realW e t p * (realW e t q * ∏ i ∈ s, realW e t i) +
        realG e t p * (realG e t q * ∏ i ∈ s, realG e t i) := by
    have rest := compensated_prod (t := t) (k := e p) hp he
      (fun i hi z => by have := hm i hi z; omega)
    have f : (∏ i ∈ s, nearG e t i) ≤ ∏ i ∈ s, nearW e t i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => near_le (hp i hi) (he i hi)
    have a := lift_gain (Nat.mul_le_mul (monoW pi ep) (monoW qi eq)) g f
      (prod_pos fun i hi => (near_ratio (hp i hi)).1)
    have b : e p*(realG e t p*realG e t q) ≤ realW e t p*realW e t q := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (real_ratio pi ep).2.le (real_le qi eq)
    have c := lift_weight (prod_monoW hp he) rest b
    linarith only [a,c]

  /- An exact cut can cross just one prime power. Its exponent is strictly largest. -/
  have unique_middle {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := by
    obtain ⟨p,pp,p3,mp,hm,hl,hr⟩ := driver hp pr he oddFactor ht eq h
    refine ⟨p,pp,p3,mp,hm p pp mp,?_,hr⟩
    intro q hq
    refine ⟨hl q hq,?_⟩
    intro mq
    have pq := (mem_erase.mp hq).2
    have rise := pair_gain p3 (hp q pq) mp mq (hm p pp mp) (hm q pq mq) (hl q hq)
    have incl (i : ℕ) (hi : i ∈ (s.erase p).erase q) := (mem_erase.mp (mem_erase.mp hi).2).2
    have z := pair_compare (fun i hi => hp i (incl i hi)) (fun i hi => he i (incl i hi))
      (hp p pp) (hp q pq) (he p pp) (he q pq) (fun i hi => hm i (incl i hi)) rise
    have b := balanced eq h
    rw [← mul_prod_erase s (nearW e t) pp,← mul_prod_erase s (nearG e t) pp,
        ← mul_prod_erase s (realW e t) pp,← mul_prod_erase s (realG e t) pp,
        ← mul_prod_erase _ (nearW e t) hq,← mul_prod_erase _ (nearG e t) hq,
        ← mul_prod_erase _ (realW e t) hq,← mul_prod_erase _ (realG e t) hq] at b
    exact z.ne b

  exact @unique_middle

-- At the first exact cutoff, bound all exponents using only the preceding powers.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma thresholds :
    let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
    let geom (p h : ℕ) := ∑ i ∈ range h, p^i
    let scale (p e : ℕ) := (e+1)*p^e
    let numer (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then p*((e+1)*(p-1)-1)
      else moment p (e+1)
    let numerG (p e t : ℕ) :=
      if t ≤ p then 1
      else if t ≤ p^e then p*(p-1)
      else geom p (e+1)
    let denom (p e t : ℕ) :=
      if t ≤ p then e+1
      else if t ≤ p^e then (e+1)*(p-1)^2
      else scale p e
    let _close (u v c t : ℕ) : Prop :=
      u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
    let _realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
    let _realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
    let _nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
    let _nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
    let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
    let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
      (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))
    let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
      (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
        2*(∏ i ∈ s, denom i (e i) t)
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (_hk : 0 < k)
        (_hp : ∀ i ∈ s, 2 ≤ i) (_h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t),
        k * (∏ i ∈ s, denom i (e i) u) ≤
          (k * ∏ i ∈ s, (e i+1))^(6^s.card) ∧
        (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
          (k * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i)
        (_eq : exactSum s e) (_h : ¬ saturated s e t),
        t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_he : ∀ i ∈ s, 0 < e i) (_hs : 0 < s.card)
        (_eq : exactSum s e) (_hr : ∀ t < u, ¬ saturated s e t),
        (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
          (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
    (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
        (_hp : ∀ i ∈ s, 2 ≤ i) (_pr : ∀ i ∈ s, Nat.Prime i) (_he : ∀ i ∈ s, 0 < e i)
        (_oddFactor : ∃ i ∈ s, 3 ≤ i) (_ht : ∃ i ∈ s, t ≤ i^(e i)) (_eq : exactSum s e) (_h : saturated s e t),
        let m := s.filter (fun i => i^(e i) < t)
        let k := 3*s.card*(∏ i ∈ m, (e i+1))
        ∃ p ∈ s, middle e t p ∧ p ≤ e p+1 ∧
          (∀ i ∈ s, e i+1 ≤ e p+1) ∧ e p+1 ≤ k^((6^s.card+1)*6^s.card)) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  obtain ⟨telescoping,scale_pos,coarse,closed,local_estimate,product_estimate,upper_denom,top_strict,no_middle,dm_pos⟩ :
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)*geom p (e+1) + 1 = p*p^e ∧
          (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          0 < scale p e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e),
          scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
          (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ),
          close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
            (moment p (e+1)*denom p e t) t ∧
          close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
            (scale p e*denom p e t) t) ∧
      (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
          (hp : ∀ i ∈ s, 0 < p i)
          (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
            close (b i*d i) (y i*p i) (p i*d i) t)
          (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
          (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
          t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p),
          numer p e t*scale p e < moment p (e+1)*denom p e t ∧
          numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
          (hn : ¬ (p < t ∧ t ≤ p^e)),
          numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
          numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          0 < denom p e t) := local_facts

  have unique_middle : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := @exact_cut

  have monoW {e : ℕ → ℕ} {t i : ℕ} (hi : 2 ≤ i) (he : 0 < e i) :
      nearW e t i ≤ realW e t i :=
    (local_estimate hi he t).1.2.1

  have prod_monoW {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) :
      (∏ i ∈ s, nearW e t i) ≤ ∏ i ∈ s, realW e t i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => monoW (hp i hi) (he i hi)

  have one_threshold {s : Finset ℕ} {e : ℕ → ℕ} {B b u : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (hl : b*(∏ i ∈ s, moment i (e i+1)) < B*(∏ i ∈ s, scale i (e i)))
      (hu : B ≤ 2*b)
      (hq : u*(B*(∏ i ∈ s, scale i (e i))) ≤
        u*(b*(∏ i ∈ s, moment i (e i+1))) + 3*b*(∏ i ∈ s, scale i (e i)))
      (t : ℕ) (ht : t ≤ u) :
      t ≤ (2*s.card+3)*b*(∏ i ∈ s, denom i (e i) t) := by
    obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le ht
    rw [rr] at hq
    have hx := prod_monoW (t := t) hp he
    simp only [nearW,realW,prod_mul_distrib] at hx
    have hz := two_errors s (realW e t) (nearW e t) (realW e t) t
      (fun i hi => (local_estimate (hp i hi) (he i hi) t).1)
    simp only [nearW,realW,prod_mul_distrib] at hz
    exact one_gap (prod_pos fun i hi => scale_pos (hp i hi) _)
      (prod_pos fun i hi => dm_pos (hp i hi) _ _) hl hu
      (by linarith only [hq,Nat.mul_le_mul_left r hl.le]) hx hz.1

  have up_to {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (hk : 0 < k)
      (hp : ∀ i ∈ s, 2 ≤ i) (h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t) :
      k * (∏ i ∈ s, denom i (e i) u) ≤
        (k * ∏ i ∈ s, (e i+1))^(6^s.card) ∧
      (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
        (k * ∏ i ∈ s, (e i+1))^(6^s.card) := by
    let r := s ×ˢ ({false,true} : Finset Bool)
    let v : ℕ × Bool → ℕ := fun i => if i.2 then i.1 ^ (e i.1) else i.1
    let w : ℕ × Bool → ℕ := fun i => if i.2 then 1 else 2
    let K := k * ∏ i ∈ s, (e i+1)
    have pos (i : ℕ × Bool) (hi : i ∈ r) : 0 < v i := by
      have := hp i.1 (mem_product.mp hi).1
      unfold v
      split <;> positivity
    have wide (t : ℕ) : k * (∏ i ∈ s, denom i (e i) t) ≤
        K * ∏ i ∈ r.filter (fun i => v i < t), v i ^ w i := by
      unfold K r
      rw [prod_filter,prod_product,mul_assoc,← prod_mul_distrib]
      apply Nat.mul_le_mul_left
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => by
        simpa [v,w] using upper_denom (hp j hj) (e j) t
    have cut (i : ℕ × Bool) (_ : i ∈ r) (le : v i < u) := (h _ le).trans (wide _)
    have pk : 0 < K := Nat.mul_pos hk (prod_pos fun _ _ => Nat.succ_pos _)
    have b := sorted_prefix r v w pk pos cut
    have right : (∏ j ∈ r, (w j+1)) = 6^s.card := by
      unfold r
      rw [prod_product]
      simp [w]
    rw [right] at b
    refine ⟨(wide u).trans b,le_trans ?_ ((Nat.le_mul_of_pos_left _ pk).trans b)⟩
    unfold r
    rw [prod_filter,prod_filter,prod_product]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro j hj
    have := hp j hj
    simp [v,w]
    split
    · split
      · exact Nat.le_mul_of_pos_left _ (by positivity)
      · exact le_rfl
    · split
      · exact Nat.one_le_pow _ _ (by omega)
      · exact le_rfl

  /- A single product never overshoots, so every smaller threshold has a strict gap. -/
  have one_product {s : Finset ℕ} {e : ℕ → ℕ} {B b u : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hb : 0 < b)
      (hl : b*(∏ i ∈ s, moment i (e i+1)) < B*(∏ i ∈ s, scale i (e i)))
      (hu : B ≤ 2*b)
      (hq : u*(B*(∏ i ∈ s, scale i (e i))) ≤
        u*(b*(∏ i ∈ s, moment i (e i+1))) + 3*b*(∏ i ∈ s, scale i (e i))) :
      u ≤ ((2*s.card+3)*b*(∏ i ∈ s, (e i+1)))^(6^s.card) := by
    have all := one_threshold hp he hl hu hq
    have z := up_to (u := u) (k := (2*s.card+3)*b) (by positivity) hp
      (fun t l => all t l.le)
    exact (all u le_rfl).trans z.1

  have ordinary {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) (h : ¬ saturated s e t) :
      t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) :=
    product_estimate s (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
      (fun i => scale i (e i)) (fun i => numer i (e i) t) (fun i => numerG i (e i) t) _
      t (fun i hi => scale_pos (hp i hi) _) (fun i hi => local_estimate (hp i hi) (he i hi) _) eq h

  have prefix_size {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
      (eq : exactSum s e) (hr : ∀ t < u, ¬ saturated s e t) :
      (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
        (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card) :=
    (up_to (u := u) (k := 3*s.card) (by positivity) hp
      (fun t lt => ordinary hp he eq (hr t lt))).2

  have indivisible {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : 3 ≤ p) (pp : Nat.Prime p)
      (pr : ∀ i ∈ s, Nat.Prime i) (hl : ∀ i ∈ s, i ≠ p ∧ e i+1 < p) :
      ¬ p ∣ 2*(p-1)*(∏ i ∈ s, scale i (e i)) := by
    intro hd
    rcases pp.dvd_mul.mp hd with d|d
    · rcases pp.dvd_mul.mp d with w|w
      · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) w
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p) w
    obtain ⟨i,hi,di⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
    obtain ⟨ne,lt⟩ := hl i hi
    rcases pp.dvd_mul.mp di with v|v
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) lt v
    exact ne ((Nat.prime_dvd_prime_iff_eq pp (pr i hi)).mp (pp.dvd_of_dvd_pow v)).symm

  have splits {s : Finset ℕ} {e : ℕ → ℕ} {t p : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (mp : middle e t p) (hr : ∀ i ∈ s.erase p, ¬ middle e t i) :
      let m := s.filter (fun i => i^(e i) < t)
      ∃ H, 0 < H ∧
        (∏ i ∈ s.erase p, numer i (e i) t) = (∏ i ∈ m, moment i (e i+1))*H ∧
        (∏ i ∈ s.erase p, numerG i (e i) t) = (∏ i ∈ m, geom i (e i+1)) ∧
        (∏ i ∈ s.erase p, denom i (e i) t) = (∏ i ∈ m, scale i (e i))*H := by
    let m := s.filter (fun i => i^(e i) < t)
    let l := (s.erase p).filter (fun i => ¬ i^(e i) < t)
    have f : (s.erase p).filter (fun i => i^(e i) < t) = m := by
      ext i
      simp only [m,mem_filter,mem_erase]
      refine ⟨fun z => ⟨z.1.2,z.2⟩,fun z => ⟨⟨?_,z.1⟩,z.2⟩⟩
      intro w
      subst i
      exact (not_lt.mpr mp.2) z.2
    have sm (i : ℕ) (hi : i ∈ m) : ¬ t ≤ i ∧ ¬ t ≤ i^(e i) := by
      obtain ⟨h,lt⟩ := mem_filter.mp hi
      have iz : i ≤ i^(e i) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < i by have := hp i h; omega)
          (show 1 ≤ e i from he i h)
      exact ⟨not_le.mpr (iz.trans_lt lt),not_le.mpr lt⟩
    have lg (i : ℕ) (hi : i ∈ l) : t ≤ i := by
      obtain ⟨h,ng⟩ := mem_filter.mp hi
      exact le_of_not_gt fun lt => hr i h ⟨lt,le_of_not_gt ng⟩
    have both (g : ℕ → ℕ) : (∏ i ∈ s.erase p, g i) = (∏ i ∈ m, g i)*(∏ i ∈ l, g i) := by
      rw [← f]
      exact (prod_filter_mul_prod_filter_not _ _ _).symm
    refine ⟨∏ i ∈ l, (e i+1),prod_pos fun _ _ => Nat.succ_pos _,?_,?_,?_⟩
    · rw [both]
      exact congrArg₂ (· * ·)
        (prod_congr rfl fun i hi => by simp [numer,(sm i hi).1,(sm i hi).2])
        (prod_congr rfl fun i hi => by simp [numer,lg i hi])
    · rw [both,prod_eq_one (s := l) (fun i hi => by simp [numerG,lg i hi]),mul_one]
      exact prod_congr rfl fun i hi => by simp [numerG,(sm i hi).1,(sm i hi).2]
    · rw [both]
      exact congrArg₂ (· * ·)
        (prod_congr rfl fun i hi => by simp [denom,(sm i hi).1,(sm i hi).2])
        (prod_congr rfl fun i hi => by simp [denom,lg i hi])

  have two_levels {m : Finset ℕ} {e : ℕ → ℕ} {p h H : ℕ}
      (hp : 3 ≤ p) (pp : Nat.Prime p) (hh : p ≤ h) (hH : 0 < H)
      (hi : ∀ i ∈ m, 2 ≤ i) (pr : ∀ i ∈ m, Nat.Prime i) (he : ∀ i ∈ m, 0 < e i)
      (hl : ∀ i ∈ m, i ≠ p ∧ e i+1 < p)
      (hneg : (∏ i ∈ m, moment i (e i+1))*H ≤ (p-1)*(∏ i ∈ m, geom i (e i+1)))
      (hs : p*(h*(p-1)-1)*((∏ i ∈ m, moment i (e i+1))*H) +
        p*(p-1)*(∏ i ∈ m, geom i (e i+1)) =
        2*(h*(p-1)^2)*((∏ i ∈ m, scale i (e i))*H)) :
      let k := (2*m.card+3)*(∏ i ∈ m, (e i+1))
      h ≤ k^((6^m.card+1)*6^m.card) := by
    let k := (2*m.card+3)*(∏ i ∈ m, (e i+1))
    have hg : (∏ i ∈ m, geom i (e i+1)) ≤ ∏ i ∈ m, scale i (e i) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i h' => (coarse (hi i h') (he i h')).2.2
    obtain ⟨hl1,hu1,hl2,hu2⟩ :=
      saturated_gaps hp hh hH hneg hg (indivisible hp pp pr hl) hs
    have hp0 : 0 < p := by omega
    have pbd : p ≤ k^(6^m.card) := by
      have z := one_product (e := e) (B := 2) (b := 1) (u := p) hi he (by decide)
        (by simpa only [one_mul] using hl2) (by decide)
        (by simpa only [one_mul,mul_one] using hu2)
      simpa only [k,mul_one] using z
    have hbd := one_product (u := h) hi he hp0 hl1
      (Nat.mul_le_mul_left 2 (Nat.sub_le p 1))
      (hu1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_left p (by decide : 0 < 3))) _))
    apply hbd.trans
    rw [pow_mul,pow_succ]
    apply Nat.pow_le_pow_left
    calc
      _ = p*k := by unfold k; ring
      _ ≤ _ := Nat.mul_le_mul_right k pbd

  have peak {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t) :
      let m := s.filter (fun i => i^(e i) < t)
      let k := 3*s.card*(∏ i ∈ m, (e i+1))
      ∃ p ∈ s, middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s, e i+1 ≤ e p+1) ∧ e p+1 ≤ k^((6^s.card+1)*6^s.card) := by
    let m := s.filter (fun i => i^(e i) < t)
    obtain ⟨p,pp,p3,mp,hl,hr,hn⟩ := unique_middle hp pr he oddFactor ht eq h
    have sm (i : ℕ) (hi : i ∈ m) : i ∈ s.erase p := by
      obtain ⟨hi',lt⟩ := mem_filter.mp hi
      refine mem_erase.mpr ⟨?_,hi'⟩
      intro w
      subst i
      exact (not_lt.mpr mp.2) lt
    have sub (i : ℕ) (hi : i ∈ m) := (mem_filter.mp hi).1
    have highest (i : ℕ) (hi : i ∈ s) : e i+1 ≤ e p+1 := by
      by_cases w : i = p
      · exact w ▸ le_rfl
      exact (hr i (mem_erase.mpr ⟨w,hi⟩)).1.le.trans hl
    obtain ⟨H,hH,x,y,d⟩ := splits hp he mp (fun i hi => (hr i hi).2)
    rw [x,y] at hn
    unfold saturated at h
    rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => numerG i (e i) t) pp,
      ← mul_prod_erase s (fun i => denom i (e i) t) pp,x,y,d] at h
    simp only [numer,numerG,denom,if_neg (not_le.mpr mp.1),if_pos mp.2] at h
    rw [← mul_assoc 2] at h
    have bd := two_levels (m := m) (e := e) p3 (pr p pp) hl hH
      (fun i hi => hp i (sub i hi)) (fun i hi => pr i (sub i hi))
      (fun i hi => he i (sub i hi)) (fun i hi => ⟨(mem_erase.mp (sm i hi)).1,(hr i (sm i hi)).1⟩)
      hn h
    have lt : m.card < s.card :=
      card_lt_card ⟨filter_subset _ _,fun f => not_lt_of_ge mp.2 (mem_filter.mp (f pp)).2⟩
    have l := Nat.pow_le_pow_right (by decide : 0 < 6) lt.le
    refine ⟨p,pp,mp,hl,highest,bd.trans ?_⟩
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (show 2*m.card+3 ≤ 3*s.card by omega)) _)
    exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (prod_pos fun _ _ => Nat.succ_pos _))
      (Nat.mul_le_mul (Nat.add_le_add_right l 1) l)

  exact ⟨@up_to,@ordinary,@prefix_size,@peak⟩

-- This bound also applies to the even solutions outside powers of two.
set_option maxRecDepth 3600 in
set_option maxHeartbeats 13000000 in
lemma general_bound : ∀ {n : ℕ}, 0 < n → (¬∃ k : ℕ, n=2^k) →
    OeisA245212.a n = (σ 1 n : ℤ) →
    let s := n.primeFactors
    let r := s.card
    let e := n.factorization
    let N := 6^r
    let E := (N+1)*N
    let D := r*((1+E*r)*N)*2
    let L := 2*(Nat.log 3 (3*D)+1)*D
    let T := (3*r*L^r)^E
    n ≤ ((3*r+T^T)*T^r)^N ∧ (∀ p ∈ s, e p+1 ≤ T) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)
  let horizon (r : ℕ) :=
    let N := 6^r
    let E := (N+1)*N
    let D := r*((1+E*r)*N)*2
    let L := 2*(Nat.log 3 (3*D)+1)*D
    (3*r*L^r)^E
  let ceilingAll (r : ℕ) :=
    let T := horizon r
    ((3*r+T^T)*T^r)^(6^r)

  obtain ⟨telescoping,scale_pos,coarse,closed,local_estimate,product_estimate,upper_denom,top_strict,no_middle,dm_pos⟩ :
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)*geom p (e+1) + 1 = p*p^e ∧
          (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          0 < scale p e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e),
          scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
          (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ),
          close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
            (moment p (e+1)*denom p e t) t ∧
          close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
            (scale p e*denom p e t) t) ∧
      (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
          (hp : ∀ i ∈ s, 0 < p i)
          (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
            close (b i*d i) (y i*p i) (p i*d i) t)
          (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
          (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
          t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p),
          numer p e t*scale p e < moment p (e+1)*denom p e t ∧
          numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
          (hn : ¬ (p < t ∧ t ≤ p^e)),
          numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
          numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          0 < denom p e t) := local_facts

  have unique_middle : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := @exact_cut

  obtain ⟨up_to,ordinary,prefix_size,peak⟩ :
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (hk : 0 < k)
          (hp : ∀ i ∈ s, 2 ≤ i) (h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t),
          k * (∏ i ∈ s, denom i (e i) u) ≤
            (k * ∏ i ∈ s, (e i+1))^(6^s.card) ∧
          (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
            (k * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
          (eq : exactSum s e) (h : ¬ saturated s e t),
          t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
          (eq : exactSum s e) (hr : ∀ t < u, ¬ saturated s e t),
          (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
            (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
          (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
          let m := s.filter (fun i => i^(e i) < t)
          let k := 3*s.card*(∏ i ∈ m, (e i+1))
          ∃ p ∈ s, middle e t p ∧ p ≤ e p+1 ∧
            (∀ i ∈ s, e i+1 ≤ e p+1) ∧ e p+1 ≤ k^((6^s.card+1)*6^s.card)) := thresholds

  have moment_product {n : ℕ} (hn : n ≠ 0) :
      (∑ d ∈ n.divisors, d * σ 0 d) =
        ∏ p ∈ n.primeFactors, moment p (n.factorization p+1) := by
    let f := ArithmeticFunction.zeta * (ArithmeticFunction.id.pmul (σ 0))
    have hm : IsMultiplicative f :=
      isMultiplicative_zeta.mul (isMultiplicative_id.pmul isMultiplicative_sigma)
    have he (m : ℕ) : f m = ∑ d ∈ m.divisors, d * σ 0 d := by
      simp only [f,zeta_mul_apply,pmul_apply,id_apply]
    rw [← he,hm.multiplicative_factorization _ hn]
    refine prod_congr n.support_factorization ?_
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    change f (p ^ n.factorization p) = ∑ i ∈ range (n.factorization p+1), p^i*(i+1)
    rw [he,Nat.divisors_prime_pow pp,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    simp [sigma_zero_apply,Nat.divisors_prime_pow pp]

  have sigma_product {n : ℕ} (hn : n ≠ 0) :
      σ 1 n = ∏ p ∈ n.primeFactors, geom p (n.factorization p+1) := by
    simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      mul_one,geom]

  -- The proper divisor split is also used in the parent reduction, a_eq_sigma_iff.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean
  have identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
        (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
        2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := by
    rw [← moment_product hn,← sigma_product hn,← tau_product hn,
      ← Nat.cons_self_properDivisors hn,Finset.sum_cons]
    unfold OeisA245212.a at ha
    have e (d : ℕ) : d.divisors.card = σ 0 d := by simp [sigma_zero_apply]
    simp_rw [e] at ha
    zify
    rw [mul_assoc]
    omega

  have product_scale {n : ℕ} (hn : n ≠ 0) :
      (∏ p ∈ n.primeFactors, scale p (n.factorization p)) = n*σ 0 n := by
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    simp only [scale,prod_mul_distrib,hn',← tau_product hn,mul_comm]

  have eventually_exact {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
      (eq : exactSum s e) : ∃ t, saturated s e t := by
    obtain ⟨j,_,hj⟩ := s.exists_max_image (fun i => i^(e i)) (card_pos.mp hs)
    let t := j^(e j)+1
    have sm (i : ℕ) (hi : i ∈ s) : ¬ t ≤ i ∧ ¬ t ≤ i^(e i) := by
      have iz : i ≤ i^(e i) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < i by have := hp i hi; omega)
          (show 1 ≤ e i from he i hi)
      have lt : i^(e i) < t := Nat.lt_succ_of_le (hj i hi)
      exact ⟨not_le.mpr (iz.trans_lt lt),not_le.mpr lt⟩
    refine ⟨t,?_⟩
    have w : (∏ i ∈ s, numer i (e i) t) = ∏ i ∈ s, moment i (e i+1) :=
      prod_congr rfl fun i hi => by simp [numer,(sm i hi).1,(sm i hi).2]
    have g : (∏ i ∈ s, numerG i (e i) t) = ∏ i ∈ s, geom i (e i+1) :=
      prod_congr rfl fun i hi => by simp [numerG,(sm i hi).1,(sm i hi).2]
    have d : (∏ i ∈ s, denom i (e i) t) = ∏ i ∈ s, scale i (e i) :=
      prod_congr rfl fun i hi => by simp [denom,(sm i hi).1,(sm i hi).2]
    unfold saturated
    rw [w,g,d]
    exact eq

  have first_exact {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) :
      ∃ m ⊆ s, (∏ i ∈ m, i^(e i)) ≤
          (3*s.card*(∏ i ∈ s, (e i+1)))^(6^s.card) ∧
        ∀ i ∈ s, e i+1 ≤ (3*s.card*(∏ j ∈ m, (e j+1)))^((6^s.card+1)*6^s.card) := by
    classical
    have ev := eventually_exact hp he hs eq
    let t := Nat.find ev
    have h : saturated s e t := Nat.find_spec ev
    refine ⟨s.filter (fun i => i^(e i) < t),filter_subset _ _,
      prefix_size hp he hs eq (fun _ lt => Nat.find_min ev lt),?_⟩
    by_cases ht : ∃ i ∈ s, t ≤ i^(e i)
    · obtain ⟨p,_,_,_,highest,bd⟩ := peak hp pr he oddFactor ht eq h
      exact fun i hi => (highest i hi).trans bd
    have full : s.filter (fun i => i^(e i) < t) = s :=
      filter_true_of_mem fun i hi => lt_of_not_ge (fun z => ht ⟨i,hi,z⟩)
    rw [full]
    intro i hi
    have hi' : e i+1 ≤ ∏ j ∈ s, (e j+1) :=
      Nat.le_of_dvd (tau_pos s e) (dvd_prod_of_mem _ hi)
    have hk : 0 < 3*s.card := by positivity
    have eh : 1 ≤ (6^s.card+1)*6^s.card := by
      exact Nat.mul_pos (Nat.succ_pos _) (by positivity)
    have pk := Nat.mul_pos hk (tau_pos s e)
    exact (hi'.trans (Nat.le_mul_of_pos_left _ hk)).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right pk eh)

  have uniform {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) :
      ∀ i ∈ s, e i+1 ≤ horizon s.card := by
    obtain ⟨m,sub,h₁,h₂⟩ := first_exact hp pr he hs oddFactor eq
    let r := s.card
    let N := 6^r
    let E := (N+1)*N
    let G := (1+E*r)*N
    let M := ∏ i ∈ m, i^(e i)
    let d := ∏ i ∈ m, (e i+1)
    let k := 3*r*d
    have hr : 0 < r := hs
    have hk : 3*r ≤ k := Nat.le_mul_of_pos_right _ (tau_pos m e)
    have hg : 0 < G := by unfold G N; positivity
    have h₃ : (∏ i ∈ s, (e i+1)) ≤ k^(E*r) := by
      rw [pow_mul]
      exact tau_of_max h₂
    have small : M ≤ k^G := by
      apply h₁.trans
      unfold G
      rw [pow_mul,pow_add,pow_one]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul hk h₃) _
    have hp' (i : ℕ) (hi : i ∈ m) := hp i (sub hi)
    have small' : d ≤ (Nat.log 2 M+1)^r := partial_tau hp' (card_le_card sub)
    have log := log_product (prod_power_pos hp') hr hg small' small
    intro i hi
    exact (h₂ i hi).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (small'.trans (Nat.pow_le_pow_left log _))) _)

  have all_cuts {s : Finset ℕ} {e : ℕ → ℕ} {T : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) (hT : ∀ i ∈ s, e i+1 ≤ T) :
      (∏ i ∈ s, i^(e i)) ≤ ((3*s.card+T^T)*T^s.card)^(6^s.card) := by
    obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => i^(e i)) (card_pos.mp hs)
    let u := j^(e j)+1
    let k := 3*s.card+T^T
    have hk : 0 < k := by unfold k; positivity
    have h (t : ℕ) (lt : t < u) : t ≤ k * ∏ i ∈ s, denom i (e i) t := by
      by_cases sat : saturated s e t
      · have ht : ∃ i ∈ s, t ≤ i^(e i) := ⟨j,hj,Nat.le_of_lt_succ lt⟩
        obtain ⟨p,pp,_,mp,hl,_⟩ := unique_middle hp pr he oddFactor ht eq sat
        have l := hT p pp
        have b : t ≤ T^T := mp.2.trans ((Nat.pow_le_pow_left (hl.trans l) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
        exact (b.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _
          (prod_pos fun i hi => dm_pos (hp i hi) _ _))
      exact (ordinary hp he eq sat).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have b := (up_to hk hp h).2
    have f : s.filter (fun i => i^(e i) < u) = s :=
      filter_true_of_mem fun i hi => Nat.lt_succ_of_le (hmax i hi)
    rw [f] at b
    exact b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left k (tau_of_max hT)) _)

  have support_bound {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 0 < s.card) (oddFactor : ∃ i ∈ s, 3 ≤ i) (eq : exactSum s e) :
      (∏ i ∈ s, i^(e i)) ≤ ceilingAll s.card :=
    all_cuts hp pr he hs oddFactor eq (uniform hp pr he hs oddFactor eq)

  /- Every solution outside the powers of two is bounded in terms of ω(n) alone. -/
  have bounds {n : ℕ} (hn : 0 < n) (h : ¬∃ k : ℕ, n=2^k)
      (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      n ≤ ceilingAll n.primeFactors.card ∧
      ∀ p ∈ n.primeFactors, n.factorization p+1 ≤ horizon n.primeFactors.card := by
    have oddFactor := odd_factor hn h
    obtain ⟨q,hq,_⟩ := odd_factor hn h
    have hs := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨q,hq⟩)
    have heq := identity hn.ne' ha
    rw [← tau_product hn.ne',mul_assoc,← product_scale hn.ne'] at heq
    have pr (i : ℕ) (hi : i ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hi
    have hp (i : ℕ) (hi : i ∈ n.primeFactors) := (pr i hi).two_le
    have he (i : ℕ) (hi : i ∈ n.primeFactors) : 0 < n.factorization i :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (show i ∈ n.factorization.support from by simpa only [Nat.support_factorization] using hi))
    have b := support_bound hp pr he hs oddFactor heq
    have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
    rw [hn'] at b
    exact ⟨b,uniform hp pr he hs oddFactor heq⟩

  intro n hn h ha
  exact bounds hn h ha

lemma last_gap {p h Q A B d x y X Y Z : ℕ} (hq : 0 < Q)
    (a : (p-1)^2*A=x*Q+1) (b : (p-1)^2*B+(p-1)=y*Q)
    (c : (p-1)*A+B=p*(h*Q)) (hd : d=h*(p-1)^2)
    (eq : A*X+B*Y=2*(h*Q*Z)) (cut : x*X+y*Y=2*(d*Z)) (hh : 0 < h) :
    p ∣ 2*(p-1)*Z := by
  rw [hd] at cut
  have tie : X=(p-1)*Y := by
    linarith only [congrArg (fun z : ℕ => z*X) a,congrArg (fun z : ℕ => z*Y) b,
      congrArg (fun z : ℕ => (p-1)^2*z) eq,congrArg (fun z : ℕ => z*Q) cut]
  have z : 2*(p-1)*Z=p*X := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hh hq)
    linarith only [congrArg (fun z : ℕ => z*X) c,congrArg (fun z : ℕ => B*z) tie,
      congrArg (fun z : ℕ => (p-1)*z) eq]
  exact ⟨X,z⟩

lemma product_omit (s : Finset ℕ) {p : ℕ} (hp : p ∈ s)
    (u v w : ℕ → ℕ) (c : ℕ) (hc : c ≤ ∏ i ∈ s.erase p, w i) (h : ∀ i ∈ s, w i*u i ≤ v i) :
    c*(∏ i ∈ s, u i)*v p ≤ u p*(∏ i ∈ s, v i) := by
  have b : (∏ i ∈ s.erase p, w i*u i) ≤ (∏ i ∈ s.erase p, v i) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => h i (mem_of_mem_erase hi)
  rw [prod_mul_distrib] at b
  have d := (Nat.mul_le_mul_right _ hc).trans b
  rw [← mul_prod_erase s u hp,← mul_prod_erase s v hp]
  linarith only [Nat.mul_le_mul_left (u p*v p) d]

lemma deficit_core {A B P r f c p z a b : ℕ} (hz : 0 < P)
    (h : A+B=2*P) (he : a+b=p*z) (h₁ : f*A*(p*z) ≤ a*(r*P))
    (h₂ : c*(f*B)*(p*z) ≤ (p-1)*b*(r*P)) :
    r*(c-(p-1))*b ≤ c*(r-2*f)*p*z := by
  by_cases hc : c ≤ p-1
  · rw [Nat.sub_eq_zero_of_le hc,mul_zero,zero_mul]
    exact Nat.zero_le _
  have g : c*(2*f)*p*z + r*(c-(p-1))*b ≤ c*r*p*z := by
    apply Nat.le_of_mul_le_mul_right _ hz
    have q := Nat.sub_add_cancel (le_of_not_ge hc)
    linarith only [Nat.mul_le_mul_left c h₁,h₂,congrArg (fun x : ℕ => c*f*(p*z)*x) h,
      congrArg (fun x : ℕ => c*(r*P)*x) he,congrArg (fun x : ℕ => (r*P)*x*b) q]
  have u := Nat.mul_le_mul_left c (show r ≤ r-2*f+2*f by omega)
  linarith only [g,Nat.mul_le_mul_right (p*z) u]

lemma deficit (s : Finset ℕ) {p : ℕ} (hp : p ∈ s) (a b z w : ℕ → ℕ)
    {c : ℕ} (hc : c ≤ ∏ i ∈ s.erase p, w i)
    (h : ∀ i ∈ s, 0 < z i ∧ (i-1)*a i+b i=i*z i ∧ w i*((i-1)*b i) ≤ i*z i)
    (e : (∏ i ∈ s, a i)+(∏ i ∈ s, b i)=2*(∏ i ∈ s, z i)) :
    (∏ i ∈ s, i)*(c-(p-1))*b p ≤
      c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*z p := by
  have left := product_omit s hp (fun i => (i-1)*a i) (fun i => i*z i) (fun _ => 1) 1 (by simp)
    fun i hi => by rw [one_mul]; have u := (h i hi).2.1; omega
  have right := product_omit s hp (fun i => (i-1)*b i) (fun i => i*z i) w c hc
    fun i hi => (h i hi).2.2
  simp only [one_mul,prod_mul_distrib] at left right
  exact deficit_core (prod_pos fun i hi => (h i hi).1) e
    (h p hp).2.1 left right

lemma narrow_69120 {n τ : ℕ} (hn : 0 < n)
    (ht : τ ≤ (Nat.log 3 n+1)^5) (hk : n ≤ (3*5*τ*69120^2)^(2^5-1)) :
    τ ≤ 2048^5 := by
  let u := Nat.log 3 n
  have a : 3*5*τ*69120^2 ≤ (3*(u+1))^25 := by
    have q : 3*5*69120^2 ≤ 3^25 := by decide
    rw [mul_pow,mul_right_comm]
    exact Nat.mul_le_mul q (ht.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  have b : 3^u ≤ (3*(u+1))^775 := by
    have j := hk.trans (Nat.pow_le_pow_left a _)
    rw [← pow_mul,show 25*(2^5-1)=775 by decide] at j
    exact (Nat.pow_log_le_self _ hn.ne').trans j
  have c : u+1 ≤ 12400 := (log_cut (by decide) b).trans (by decide +kernel)
  have f : τ ≤ 12400^5 := ht.trans (Nat.pow_le_pow_left c _)
  have g : n < 3^2048 := by
    apply lt_of_le_of_lt (hk.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (3*5) f)) _))
    decide +kernel
  have shrink (k : ℕ) (h : n < 3^k) : τ ≤ k^5 :=
    ht.trans (Nat.pow_le_pow_left (show Nat.log 3 n+1 ≤ k from Nat.log_lt_of_lt_pow hn.ne' h) _)
  exact shrink 2048 g

lemma last_five (e : ℕ → ℕ)
    (he : ∀ i ∈ ({3,11,13,17,19} : Finset ℕ), 0 < e i)
    (hd : ∀ p ∈ ({3,11,13,17,19} : Finset ℕ), ∀ c ≤
      (∏ i ∈ ({3,11,13,17,19} : Finset ℕ).erase p, (e i+1)),
      138567*(c-(p-1)) ≤ c*(138567-2*69120)*p*(e p+1))
    (h : ∃ p ∈ ({3,11,13,17,19} : Finset ℕ), p^e p ≤ 3*5*2048^5*69120^2) : False := by
  have h3 : 124 ≤ e 3+1 := by
    have a : 16 ≤ ∏ i ∈ ({3,11,13,17,19} : Finset ℕ).erase 3, (e i+1) := by
      have g : ({3,11,13,17,19} : Finset ℕ).erase 3 = {11,13,17,19} := by decide
      rw [g]
      simp only [prod_insert (by decide : (11 : ℕ) ∉ ({13,17,19} : Finset ℕ)),
        prod_insert (by decide : (13 : ℕ) ∉ ({17,19} : Finset ℕ)),
        prod_insert (by decide : (17 : ℕ) ∉ ({19} : Finset ℕ)),prod_singleton]
      exact (Nat.mul_le_mul (show 2 ≤ e 11+1 from Nat.succ_le_succ (he 11 (by decide)))
        (Nat.mul_le_mul (show 2 ≤ e 13+1 from Nat.succ_le_succ (he 13 (by decide)))
        (Nat.mul_le_mul (show 2 ≤ e 17+1 from Nat.succ_le_succ (he 17 (by decide)))
        (show 2 ≤ e 19+1 from Nat.succ_le_succ (he 19 (by decide))))))
    have t := hd 3 (by decide) _ a
    omega
  have h11 : 39 ≤ e 11+1 := by
    have a : 992 ≤ ∏ i ∈ ({3,11,13,17,19} : Finset ℕ).erase 11, (e i+1) := by
      have g : ({3,11,13,17,19} : Finset ℕ).erase 11 = {3,13,17,19} := by decide
      rw [g]
      simp only [prod_insert (by decide : (3 : ℕ) ∉ ({13,17,19} : Finset ℕ)),
        prod_insert (by decide : (13 : ℕ) ∉ ({17,19} : Finset ℕ)),
        prod_insert (by decide : (17 : ℕ) ∉ ({19} : Finset ℕ)),prod_singleton]
      exact (Nat.mul_le_mul h3
        (Nat.mul_le_mul (show 2 ≤ e 13+1 from Nat.succ_le_succ (he 13 (by decide)))
        (Nat.mul_le_mul (show 2 ≤ e 17+1 from Nat.succ_le_succ (he 17 (by decide)))
        (show 2 ≤ e 19+1 from Nat.succ_le_succ (he 19 (by decide))))))
    have t := hd 11 (by decide) _ a
    omega
  have h13 : 33 ≤ e 13+1 := by
    have a : 992 ≤ ∏ i ∈ ({3,11,13,17,19} : Finset ℕ).erase 13, (e i+1) := by
      have g : ({3,11,13,17,19} : Finset ℕ).erase 13 = {3,11,17,19} := by decide
      rw [g]
      simp only [prod_insert (by decide : (3 : ℕ) ∉ ({11,17,19} : Finset ℕ)),
        prod_insert (by decide : (11 : ℕ) ∉ ({17,19} : Finset ℕ)),
        prod_insert (by decide : (17 : ℕ) ∉ ({19} : Finset ℕ)),prod_singleton]
      exact (Nat.mul_le_mul h3
        (Nat.mul_le_mul (show 2 ≤ e 11+1 from Nat.succ_le_succ (he 11 (by decide)))
        (Nat.mul_le_mul (show 2 ≤ e 17+1 from Nat.succ_le_succ (he 17 (by decide)))
        (show 2 ≤ e 19+1 from Nat.succ_le_succ (he 19 (by decide))))))
    have t := hd 13 (by decide) _ a
    omega
  have h17 : 25 ≤ e 17+1 := by
    have a : 992 ≤ ∏ i ∈ ({3,11,13,17,19} : Finset ℕ).erase 17, (e i+1) := by
      have g : ({3,11,13,17,19} : Finset ℕ).erase 17 = {3,11,13,19} := by decide
      rw [g]
      simp only [prod_insert (by decide : (3 : ℕ) ∉ ({11,13,19} : Finset ℕ)),
        prod_insert (by decide : (11 : ℕ) ∉ ({13,19} : Finset ℕ)),
        prod_insert (by decide : (13 : ℕ) ∉ ({19} : Finset ℕ)),prod_singleton]
      exact (Nat.mul_le_mul h3
        (Nat.mul_le_mul (show 2 ≤ e 11+1 from Nat.succ_le_succ (he 11 (by decide)))
        (Nat.mul_le_mul (show 2 ≤ e 13+1 from Nat.succ_le_succ (he 13 (by decide)))
        (show 2 ≤ e 19+1 from Nat.succ_le_succ (he 19 (by decide))))))
    have t := hd 17 (by decide) _ a
    omega
  have h19 : 23 ≤ e 19+1 := by
    have a : 19344 ≤ ∏ i ∈ ({3,11,13,17,19} : Finset ℕ).erase 19, (e i+1) := by
      have g : ({3,11,13,17,19} : Finset ℕ).erase 19 = {3,11,13,17} := by decide
      rw [g]
      simp only [prod_insert (by decide : (3 : ℕ) ∉ ({11,13,17} : Finset ℕ)),
        prod_insert (by decide : (11 : ℕ) ∉ ({13,17} : Finset ℕ)),
        prod_insert (by decide : (13 : ℕ) ∉ ({17} : Finset ℕ)),prod_singleton]
      exact (Nat.mul_le_mul h3
        (Nat.mul_le_mul h11
        (Nat.mul_le_mul (show 2 ≤ e 13+1 from Nat.succ_le_succ (he 13 (by decide)))
        (show 2 ≤ e 17+1 from Nat.succ_le_succ (he 17 (by decide))))))
    have t := hd 19 (by decide) _ a
    omega
  obtain ⟨p,hp,le⟩ := h
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact (not_lt_of_ge le) (lt_of_lt_of_le (by decide +kernel : 3*5*2048^5*69120^2 < 3^123)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact (not_lt_of_ge le) (lt_of_lt_of_le (by decide +kernel : 3*5*2048^5*69120^2 < 11^38)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact (not_lt_of_ge le) (lt_of_lt_of_le (by decide +kernel : 3*5*2048^5*69120^2 < 13^32)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact (not_lt_of_ge le) (lt_of_lt_of_le (by decide +kernel : 3*5*2048^5*69120^2 < 17^24)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact (not_lt_of_ge le) (lt_of_lt_of_le (by decide +kernel : 3*5*2048^5*69120^2 < 19^22)
      (Nat.pow_le_pow_right (by decide) (by omega)))

lemma pop {s : Finset ℕ} {k : ℕ} (h : s.card = k+1) :
    ∃ (p : ℕ) (u : Finset ℕ), p ∉ u ∧ s = insert p u ∧ u.card = k ∧ ∀ q ∈ u, p < q := by
  obtain ⟨p,hp,hm⟩ := s.exists_min_image (fun x => x) (card_pos.mp (by omega))
  refine ⟨p,s.erase p,notMem_erase _ _,(insert_erase hp).symm,?_,?_⟩
  · rw [card_erase_of_mem hp,h,Nat.add_sub_cancel]
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  exact lt_of_le_of_ne (hm q mem) ne.symm

lemma ordered {s : Finset ℕ} (h : s.card = 5) :
    ∃ a b c d t : ℕ, a < b ∧ b < c ∧ c < d ∧ d < t ∧
      s = {a,b,c,d,t} ∧ (∏ i ∈ s, i) = a*(b*(c*(d*t))) ∧
      (∏ i ∈ s, (i-1)) = (a-1)*((b-1)*((c-1)*((d-1)*(t-1)))) := by
  obtain ⟨a,u,ha,rfl,hu,am⟩ := pop (k:=4) h
  obtain ⟨b,v,hb,rfl,hv,bm⟩ := pop (k:=3) hu
  obtain ⟨c,w,hc,rfl,hw,cm⟩ := pop (k:=2) hv
  obtain ⟨d,y,hd,rfl,hy,dm⟩ := pop (k:=1) hw
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hy
  refine ⟨a,b,c,d,t,am _ (mem_insert_self _ _),bm _ (mem_insert_self _ _),
    cm _ (mem_insert_self _ _),dm _ (mem_singleton_self _),rfl,?_,?_⟩ <;>
    rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_insert hd,prod_singleton]

lemma ratio_step {p q : ℕ} (h : 1 ≤ p) (e : p ≤ q) :
    (p-1)*q ≤ (q-1)*p := by
  have hh : 1 ≤ q := h.trans e
  have eq := Nat.sub_add_cancel h
  have eq' := Nat.sub_add_cancel hh
  linarith only [e,congrArg (fun z : ℕ => z*q) eq,congrArg (fun z : ℕ => z*p) eq']

lemma cannot {a b c d t : ℕ} (ha : 3 ≤ a) (hb : 11 ≤ b) (hc : 13 ≤ c)
    (hd : 17 ≤ d) (ht : 23 ≤ t) :
    a*(b*(c*(d*t))) ≤ 2*((a-1)*((b-1)*((c-1)*((d-1)*(t-1))))) := by
  have h := Nat.mul_le_mul (ratio_step (by decide) ha) (Nat.mul_le_mul (ratio_step (by decide) hb)
    (Nat.mul_le_mul (ratio_step (by decide) hc)
      (Nat.mul_le_mul (ratio_step (by decide) hd) (ratio_step (by decide) ht))))
  norm_num only [Nat.reduceSub] at h
  have h0 := Nat.zero_le ((a-1)*((b-1)*((c-1)*((d-1)*(t-1)))))
  linarith only [h,h0]

lemma restricted {s : Finset ℕ} (h : s.card = 5)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (h5 : 5 ∉ s) (h7 : 7 ∉ s)
    (hf : 2*(∏ p ∈ s, (p-1)) < (∏ p ∈ s, p)) :
    s = {3,11,13,17,19} := by
  obtain ⟨a,b,c,d,t,ab,bc,cd,dt,eq,f,g⟩ := ordered h
  rw [f,g] at hf
  have small : ∀ q : Fin 23, Nat.Prime q.val → 3 ≤ q.val → q.val ≠ 5 → q.val ≠ 7 →
      q.val = 3 ∨ q.val = 11 ∨ q.val = 13 ∨ q.val = 17 ∨ q.val = 19 := by decide
  have list (q : ℕ) (mem : q ∈ s) :
      q = 3 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ 23 ≤ q := by
    by_cases hq : 23 ≤ q
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq))))
    have l := small ⟨q,by omega⟩ (hs q mem).1 (hs q mem).2 (fun z => h5 (z ▸ mem))
      (fun z => h7 (z ▸ mem))
    dsimp only at l
    omega
  have va := list a (by rw [eq];simp)
  have vb := list b (by rw [eq];simp)
  have vc := list c (by rw [eq];simp)
  have vd := list d (by rw [eq];simp)
  have vt := list t (by rw [eq];simp)
  have a3 := (hs a (by rw [eq];simp)).2
  have ub : 11 ≤ b := by omega
  have uc : 13 ≤ c := by omega
  have ud : 17 ≤ d := by omega
  have endt : t < 23 := lt_of_not_ge (fun z => (not_lt_of_ge (cannot a3 ub uc ud z)) hf)
  rw [eq,show a = 3 by omega,show b = 11 by omega,show c = 13 by omega,
    show d = 17 by omega,show t = 19 by omega]

lemma odd_tau {m : Finset ℕ} {e : ℕ → ℕ} {s : ℕ}
    (hp : ∀ i ∈ m, 3 ≤ i) (hs : m.card ≤ s) :
    (∏ i ∈ m, (e i+1)) ≤ (Nat.log 3 (∏ i ∈ m, i^(e i))+1)^s := by
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  apply Nat.add_le_add_right
  have z : i^(e i) ≤ (∏ j ∈ m, j^(e j)) :=
    Nat.le_of_dvd (prod_power_pos fun i hi => le_trans (by decide : 2 ≤ 3) (hp i hi)) (dvd_prod_of_mem _ hi)
  exact Nat.le_log_of_pow_le (by decide : 1 < 3) ((Nat.pow_le_pow_left (hp i hi) _).trans z)

lemma next_digit {p e A B W G P : ℕ}
    (hl : (p-1)^2*A = p*((e+1)*(p-1)-1)*p^e+1)
    (hg : (p-1)^2*B+(p-1) = p*(p-1)*p^e)
    (eq : A*W+B*G=2*((e+1)*p^e*P)) :
    W ≡ (p-1)*G+2*(p-1)^2*((e+1)*p^e*P) [MOD p^(e+1)] := by
  let m := ((e+1)*(p-1)-1)*W+(p-1)*G
  have t : W+p^(e+1)*m = (p-1)*G+2*(p-1)^2*((e+1)*p^e*P) := by
    unfold m
    rw [pow_succ]
    linarith only [congrArg (fun z : ℕ => z*W) hl,congrArg (fun z : ℕ => z*G) hg,
      congrArg (fun z : ℕ => (p-1)^2*z) eq]
  rw [← t]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

-- A bound for fixed primes and a restriction on the five-prime leaves.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 3600 in
lemma support_test : ∀ {s : Finset ℕ} {e : ℕ → ℕ},
    (∀ i ∈ s, 3 ≤ i) → (∀ i ∈ s, Nat.Prime i) → (∀ i ∈ s, 0 < e i) →
    5 ≤ s.card → 3 ∈ s →
    (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
    (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) = 2*(∏ i ∈ s, (e i+1)*i^(e i)) →
    let r := ∏ p ∈ s, p
    let f := ∏ p ∈ s, (p-1)
    let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
    2*f < r ∧ (∏ i ∈ s, i^(e i)) ≤ k^(2^s.card-1) ∧ (∃ i ∈ s, i^e i ≤ k) ∧
    (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) ∧
    (s.card=5 → 5 ∈ s ∨ 7 ∈ s) ∧
    (∀ p ∈ s,
      let W := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j*(j+1)
      let G := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j
      W ≠ (p-1)*G ∧ W ≡ (p-1)*G+2*(p-1)^2*(∏ i ∈ s, (e i+1)*i^(e i)) [MOD p^(e p+1)]) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let close (u v c t : ℕ) : Prop :=
    u ≤ c ∧ v ≤ c ∧ t*u ≤ t*v + c ∧ t*v ≤ t*u + c
  let realW (e : ℕ → ℕ) (t i : ℕ) := moment i (e i+1)*denom i (e i) t
  let realG (e : ℕ → ℕ) (t i : ℕ) := geom i (e i+1)*denom i (e i) t
  let nearW (e : ℕ → ℕ) (t i : ℕ) := numer i (e i) t*scale i (e i)
  let nearG (e : ℕ → ℕ) (t i : ℕ) := numerG i (e i) t*scale i (e i)
  let middle (e : ℕ → ℕ) (t i : ℕ) := i < t ∧ t ≤ i^(e i)
  let exactSum (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
      2*(∏ i ∈ s, scale i (e i))
  let saturated (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ) : Prop :=
    (∏ i ∈ s, numer i (e i) t) + (∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t)

  obtain ⟨telescoping,scale_pos,coarse,closed,local_estimate,product_estimate,upper_denom,top_strict,no_middle,dm_pos⟩ :
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)*geom p (e+1) + 1 = p*p^e ∧
          (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          0 < scale p e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e),
          scale p e < moment p (e+1) ∧ p^e < geom p (e+1) ∧ geom p (e+1) ≤ scale p e) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e : ℕ),
          (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
          (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e) ∧
      (∀ {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) (t : ℕ),
          close (moment p (e+1)*denom p e t) (numer p e t*scale p e)
            (moment p (e+1)*denom p e t) t ∧
          close (geom p (e+1)*denom p e t) (numerG p e t*scale p e)
            (scale p e*denom p e t) t) ∧
      (∀ (s : Finset ℕ) (a b p x y d : ℕ → ℕ) (t : ℕ)
          (hp : ∀ i ∈ s, 0 < p i)
          (h : ∀ i ∈ s, close (a i*d i) (x i*p i) (a i*d i) t ∧
            close (b i*d i) (y i*p i) (p i*d i) t)
          (he : (∏ i ∈ s, a i)+(∏ i ∈ s, b i) = 2*(∏ i ∈ s, p i))
          (hne : (∏ i ∈ s, x i)+(∏ i ∈ s, y i) ≠ 2*(∏ i ∈ s, d i)),
          t ≤ 3*s.card*(∏ i ∈ s, d i)) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1))) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : t ≤ p),
          numer p e t*scale p e < moment p (e+1)*denom p e t ∧
          numerG p e t*scale p e < geom p (e+1)*denom p e t) ∧
      (∀ {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e)
          (hn : ¬ (p < t ∧ t ≤ p^e)),
          numer p e t * scale p e ≤ moment p (e+1)*denom p e t ∧
          numerG p e t * scale p e ≤ geom p (e+1)*denom p e t) ∧
      (∀ {p : ℕ} (hp : 2 ≤ p) (e t : ℕ),
          0 < denom p e t) := local_facts

  have unique_middle : ∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
      ∃ p ∈ s, 3 ≤ p ∧ middle e t p ∧ p ≤ e p+1 ∧
        (∀ i ∈ s.erase p, e i+1 < p ∧ ¬ middle e t i) ∧
        (∏ i ∈ s.erase p, numer i (e i) t) ≤ (p-1) * (∏ i ∈ s.erase p, numerG i (e i) t) := @exact_cut

  obtain ⟨up_to,ordinary,prefix_size,peak⟩ :
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {k u : ℕ} (hk : 0 < k)
          (hp : ∀ i ∈ s, 2 ≤ i) (h : ∀ t < u, t ≤ k * ∏ i ∈ s, denom i (e i) t),
          k * (∏ i ∈ s, denom i (e i) u) ≤
            (k * ∏ i ∈ s, (e i+1))^(6^s.card) ∧
          (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
            (k * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
          (eq : exactSum s e) (h : ¬ saturated s e t),
          t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i) (hs : 0 < s.card)
          (eq : exactSum s e) (hr : ∀ t < u, ¬ saturated s e t),
          (∏ i ∈ s.filter (fun i => i^(e i) < u), i^(e i)) ≤
            (3*s.card * ∏ i ∈ s, (e i+1))^(6^s.card)) ∧
      (∀ {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
          (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
          (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i)) (eq : exactSum s e) (h : saturated s e t),
          let m := s.filter (fun i => i^(e i) < t)
          let k := 3*s.card*(∏ i ∈ m, (e i+1))
          ∃ p ∈ s, middle e t p ∧ p ≤ e p+1 ∧
            (∀ i ∈ s, e i+1 ≤ e p+1) ∧ e p+1 ≤ k^((6^s.card+1)*6^s.card)) := thresholds

  have indivisible {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : 3 ≤ p) (pp : Nat.Prime p)
      (pr : ∀ i ∈ s, Nat.Prime i) (hl : ∀ i ∈ s, i ≠ p ∧ e i+1 < p) :
      ¬ p ∣ 2*(p-1)*(∏ i ∈ s, scale i (e i)) := by
    intro hd
    rcases pp.dvd_mul.mp hd with d|d
    · rcases pp.dvd_mul.mp d with w|w
      · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) w
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p) w
    obtain ⟨i,hi,di⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
    obtain ⟨ne,lt⟩ := hl i hi
    rcases pp.dvd_mul.mp di with v|v
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) lt v
    exact ne ((Nat.prime_dvd_prime_iff_eq pp (pr i hi)).mp (pp.dvd_of_dvd_pow v)).symm

  have past_support {s : Finset ℕ} {e : ℕ → ℕ} {t : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (oddFactor : ∃ i ∈ s, 3 ≤ i) (ht : ∃ i ∈ s, t ≤ i^(e i))
      (eq : exactSum s e) (past : ∀ i ∈ s, i < t) :
      ¬ saturated s e t := by
    intro h
    obtain ⟨p,pp,p3,mp,_,rest,_⟩ := unique_middle hp pr he oddFactor ht eq h
    have sub (i : ℕ) (hi : i ∈ s.erase p) := (mem_erase.mp hi).2
    have sm (i : ℕ) (hi : i ∈ s.erase p) : ¬ t ≤ i ∧ ¬ t ≤ i^(e i) :=
      ⟨not_le.mpr (past i (sub i hi)),fun z => (rest i hi).2 ⟨past i (sub i hi),z⟩⟩
    have nd := indivisible (s := s.erase p) (e := e) p3 (pr p pp)
      (fun i hi => pr i (sub i hi)) (fun i hi => ⟨(mem_erase.mp hi).1,(rest i hi).1⟩)
    have w : (∏ i ∈ s.erase p, numer i (e i) t) = ∏ i ∈ s.erase p, moment i (e i+1) :=
      prod_congr rfl fun i hi => by simp [numer,(sm i hi).1,(sm i hi).2]
    have g : (∏ i ∈ s.erase p, numerG i (e i) t) = ∏ i ∈ s.erase p, geom i (e i+1) :=
      prod_congr rfl fun i hi => by simp [numerG,(sm i hi).1,(sm i hi).2]
    have d : (∏ i ∈ s.erase p, denom i (e i) t) = ∏ i ∈ s.erase p, scale i (e i) :=
      prod_congr rfl fun i hi => by simp [denom,(sm i hi).1,(sm i hi).2]
    unfold saturated at h
    rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => numerG i (e i) t) pp,
      ← mul_prod_erase s (fun i => denom i (e i) t) pp,w,g,d] at h
    simp only [numer,numerG,denom,if_neg (not_le.mpr mp.1),if_pos mp.2] at h
    unfold exactSum at eq
    rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => geom i (e i+1)) pp,
      ← mul_prod_erase s (fun i => scale i (e i)) pp] at eq
    obtain ⟨a,b⟩ := closed (hp p pp) (e p)
    exact nd (last_gap (by positivity : 0 < p^e p) a b (telescoping (hp p pp) (e p)).2
      rfl eq h (Nat.succ_pos _))

  have smaller {p t e : ℕ} (h : 2 ≤ p) :
      denom p e t ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) := by
    have one : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
    have he : 1 ≤ if p^e < t then p^e else 1 := by
      split
      · exact Nat.one_le_pow _ _ (by omega)
      exact le_rfl
    unfold denom
    split
    · exact (Nat.le_mul_of_pos_right _ one).trans (Nat.le_mul_of_pos_right _ he)
    split
    · exact Nat.le_mul_of_pos_right _ he
    rename_i h'
    rw [if_pos (lt_of_not_ge h')]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ one)

  have prime_box (s : Finset ℕ) (e : ℕ → ℕ) (hs : s.Nonempty)
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i)
      (he : ∀ i ∈ s, 0 < e i) (oddFactor : ∃ i ∈ s, 3 ≤ i)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) :
      let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
      k*(∏ i ∈ s, i^(e i)) ≤ k^(2^s.card) ∧ (∃ i ∈ s, i^(e i) ≤ k) := by
    let k := 3*s.card*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, (i-1))^2
    have h (i : ℕ) (hi : i ∈ s) :
        i^e i ≤ k * ∏ j ∈ s.filter (fun j => j^e j < i^e i), j^e j := by
      by_cases h : ∀ j ∈ s, j < i^e i
      · have hnot := past_support hp pr he oddFactor ⟨i,hi,le_rfl⟩ eq h
        apply (ordinary hp he eq hnot).trans
        have q := Finset.prod_le_prod (s := s) (f := fun j => denom j (e j) (i^e i))
          (fun _ _ => Nat.zero_le _) fun j hj => smaller (hp j hj)
        rw [prod_mul_distrib,prod_mul_distrib,prod_pow,← prod_filter] at q
        unfold k
        rw [mul_assoc (3*s.card) (∏ i ∈ s, (e i+1)),mul_assoc (3*s.card)]
        exact Nat.mul_le_mul_left _ q
      push Not at h
      obtain ⟨j,hj,hij⟩ := h
      have z := hp j hj
      have sp : 0 < s.card := card_pos.mpr hs
      have fp : 0 < ∏ p ∈ s, (p-1) := prod_pos fun l hl => by have := hp l hl; omega
      have jm : j-1 ≤ ∏ p ∈ s, (p-1) := Nat.le_of_dvd fp (dvd_prod_of_mem _ hj)
      have pow : (∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, (p-1))^2 := by
        rw [_root_.pow_two]
        exact Nat.le_mul_of_pos_right _ fp
      have m : 2 ≤ 3*s.card*(∏ p ∈ s, (e p+1)) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (tau_pos s e))
      have top : j ≤ k := le_trans (show j ≤ 2*(j-1) by omega)
        (Nat.mul_le_mul m (jm.trans pow))
      refine hij.trans (top.trans (Nat.le_mul_of_pos_right _ ?_))
      exact prod_pos fun l hl => by have := hp l (mem_filter.mp hl).1; positivity
    have pos (i : ℕ) (hi : i ∈ s) : 0 < i^e i := pow_pos (by have := hp i hi; omega) _
    constructor
    · have u := sorted_bound s (fun i => i^e i) (fun _ => 1) k pos
        (fun i hi => by simpa only [pow_one] using h i hi)
      simpa only [pow_one,prod_const] using u
    · obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun j => j^e j) hs
      have empty : s.filter (fun j => j^e j < i^e i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj => not_lt_of_ge (hmin j hj)
      exact ⟨i,hi,by simpa only [empty,prod_empty,mul_one] using h i hi⟩

  have at_prime (s : Finset ℕ) (e : ℕ → ℕ)
      (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
      (eq : (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
        2*(∏ i ∈ s, scale i (e i))) {p c : ℕ} (hm : p ∈ s) (hc : c ≤ ∏ i ∈ s.erase p, (e i+1)) :
      (∏ i ∈ s, i)*(c-(p-1)) ≤
        c*((∏ i ∈ s, i)-2*(∏ i ∈ s, (i-1)))*p*(e p+1) := by
    have h (i : ℕ) (hi : i ∈ s) :
        0 < scale i (e i) ∧ (i-1)*moment i (e i+1)+geom i (e i+1)=i*scale i (e i) ∧
          (e i+1)*((i-1)*geom i (e i+1)) ≤ i*scale i (e i) := by
      obtain ⟨b,a⟩ := telescoping (hp i hi) (e i)
      refine ⟨scale_pos (hp i hi) _,a,?_⟩
      have m := Nat.mul_le_mul_left (e i+1) (show (i-1)*geom i (e i+1) ≤ i*i^(e i) by omega)
      unfold scale
      linarith only [m,b]
    have u := deficit s hm (fun i => moment i (e i+1)) (fun i => geom i (e i+1))
      (fun i => scale i (e i)) (fun i => e i+1) hc h eq
    have tmp := hp p hm
    have gt := (coarse tmp (show 0 < e p by have := he p hm; omega)).2.1
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^e p by positivity)
    rw [mul_assoc _ (e p+1)]
    exact (Nat.mul_le_mul_left _ gt.le).trans u

  have refined {s : Finset ℕ} {e : ℕ → ℕ}
      (hp : ∀ i ∈ s, 3 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (hs : 5 ≤ s.card) (h3 : 3 ∈ s) (eq : exactSum s e) :
      let r := ∏ p ∈ s, p
      let f := ∏ p ∈ s, (p-1)
      let k := 3*s.card*(∏ p ∈ s, (e p+1))*f^2
      2*f < r ∧ (∏ i ∈ s, i^(e i)) ≤ k^(2^s.card-1) ∧ (∃ i ∈ s, i^e i ≤ k) ∧
      (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), r*(c-(p-1)) ≤ c*(r-2*f)*p*(e p+1)) ∧
      (s.card=5 → 5 ∈ s ∨ 7 ∈ s) := by
    have two (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide) (hp i hi)
    have fpos : 0 < ∏ i ∈ s, (i-1) := prod_pos fun i hi => by have := hp i hi; omega
    have tpos := tau_pos s e
    have kp : 0 < 3*s.card*(∏ p ∈ s, (e p+1))*(∏ p ∈ s, (p-1))^2 := by positivity
    have box := prime_box s e ⟨3,h3⟩ two pr he ⟨3,h3,le_rfl⟩ eq
    dsimp only at box
    have bn := Nat.le_of_mul_le_mul_left ((box.1).trans_eq
      (show _ = 3*s.card*(∏ p ∈ s, (e p+1))*(∏ p ∈ s, (p-1))^2 *
        (3*s.card*(∏ p ∈ s, (e p+1))*(∏ p ∈ s, (p-1))^2)^(2^s.card-1) by
          rw [← pow_succ',Nat.sub_add_cancel (by positivity : 0 < 2^s.card)])) kp
    have gap (p : ℕ) (h : p ∈ s) (c : ℕ) (hl : c ≤ ∏ i ∈ s.erase p, (e i+1)) :=
      at_prime s e two he eq h hl
    have phi : 2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i) := by
      have prod : 2^(s.card-1) ≤ ∏ i ∈ s.erase 3, (e i+1) := by
        rw [← card_erase_of_mem h3,← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _)
          fun i hi => Nat.succ_le_succ (he i (mem_of_mem_erase hi))
      have z := gap 3 h3 (2^(s.card-1)) prod
      by_contra! hle
      rw [Nat.sub_eq_zero_of_le hle,mul_zero,zero_mul,zero_mul] at z
      have rpos : 0 < ∏ i ∈ s, i := prod_pos fun i h => (pr i h).pos
      have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ s.card-1 by omega)
      exact (Nat.not_le_of_lt (Nat.mul_pos rpos (by omega))) z
    refine ⟨phi,bn,box.2,gap,?_⟩
    intro hc
    by_contra! no
    have list := restricted hc (fun i hi => ⟨pr i hi,hp i hi⟩) no.1 no.2 phi
    have x : (∏ i ∈ s, i) = 138567 := by rw [list]; decide +kernel
    have y : (∏ i ∈ s, (i-1)) = 69120 := by rw [list]; decide +kernel
    have small := box.2
    rw [hc,y] at small bn
    simp only [x,y] at gap
    have ta := narrow_69120 (prod_power_pos two) (odd_tau hp hc.le) bn
    rw [list] at he gap small ta
    refine last_five e he gap ?_
    obtain ⟨p,hp',hle⟩ := small
    exact ⟨p,hp',hle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ta))⟩

  have ratio_real {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
      e * geom p (e+1) < moment p (e+1) := by
    obtain ⟨hb,ha⟩ := telescoping hp e
    have z : geom p (e+1) < p*p^e := by
      have := Nat.le_mul_of_pos_left (geom p (e+1)) (show 0 < p-1 by omega)
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := p-1)
    unfold scale at ha
    linarith only [ha,z,congrArg (fun u : ℕ => e*u) hb,Nat.zero_le e]

  have unequal {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i) (pr : ∀ i ∈ s, Nat.Prime i) (he : ∀ i ∈ s, 0 < e i)
      (eq : exactSum s e) (pp : p ∈ s) (p3 : 3 ≤ p) :
      (∏ i ∈ s.erase p, moment i (e i+1)) ≠ (p-1)*(∏ i ∈ s.erase p, geom i (e i+1)) := by
    intro tie
    have gp (i : ℕ) (hi : i ∈ s) : 0 < geom i (e i+1) :=
      lt_trans (pow_pos (pr i hi).pos _) (coarse (hp i hi) (he i hi)).2.1
    have other (i : ℕ) (hi : i ∈ s.erase p) : i ≠ p ∧ e i+1 < p := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have d : e i * (∏ j ∈ s.erase p, geom j (e j+1)) <
          ∏ j ∈ s.erase p, moment j (e j+1) := by
        rw [← mul_prod_erase _ (fun j => geom j (e j+1)) hi,
          ← mul_prod_erase _ (fun j => moment j (e j+1)) hi,← mul_assoc]
        have sub (j : ℕ) (hj : j ∈ (s.erase p).erase i) :=
          (mem_erase.mp (mem_erase.mp hj).2).2
        have z : 0 < ∏ j ∈ (s.erase p).erase i, geom j (e j+1) :=
          prod_pos fun j hj => gp j (sub j hj)
        refine (Nat.mul_lt_mul_of_pos_right (ratio_real (hp i mem) (e i)) z).trans_le ?_
        exact Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _)
          fun j hj => le_trans (Nat.le_mul_of_pos_left _ (he j (sub j hj)))
            (ratio_real (hp j (sub j hj)) _).le)
      rw [tie] at d
      have := Nat.lt_of_mul_lt_mul_right d
      exact ⟨ne,by omega⟩
    have nd := indivisible p3 (pr p pp) (fun i hi => pr i (mem_of_mem_erase hi)) other
    unfold exactSum at eq
    rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => geom i (e i+1)) pp,
      ← mul_prod_erase s (fun i => scale i (e i)) pp] at eq
    apply nd
    refine ⟨∏ i ∈ s.erase p, moment i (e i+1),?_⟩
    apply Nat.eq_of_mul_eq_mul_left (scale_pos (hp p pp) (e p))
    have a := (telescoping (hp p pp) (e p)).2
    linarith only [congrArg (fun z : ℕ => z*(∏ i ∈ s.erase p, moment i (e i+1))) a,
      congrArg (fun z : ℕ => geom p (e p+1)*z) tie,congrArg (fun z : ℕ => (p-1)*z) eq]

  intro s e hp pr he hs h3 eq
  have two (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide) (hp i hi)
  have heq : exactSum s e := eq
  obtain ⟨a,b,c,d,f⟩ := refined hp pr he hs h3 heq
  refine ⟨a,b,c,d,f,?_⟩
  intro p pp
  refine ⟨unequal two pr he heq pp (hp p pp),?_⟩
  change (∏ i ∈ s.erase p, moment i (e i+1)) ≡
    (p-1)*(∏ i ∈ s.erase p, geom i (e i+1)) +
    2*(p-1)^2*(∏ i ∈ s, scale i (e i)) [MOD p^(e p+1)]
  unfold exactSum at heq
  rw [← mul_prod_erase s _ pp,← mul_prod_erase s (fun i => geom i (e i+1)) pp,
    ← mul_prod_erase s (fun i => scale i (e i)) pp] at heq
  rw [← mul_prod_erase s (fun i => scale i (e i)) pp]
  obtain ⟨l,r⟩ := closed (two p pp) (e p)
  exact next_digit l r heq

lemma hockey (n j : ℕ) :
    (∑ i ∈ range n, Nat.choose i j) = Nat.choose n (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ]
    exact add_comm _ _

lemma sum_full (p i n : ℕ) (hi : i < n) :
    (p+1)^i = ∑ j ∈ range n, Nat.choose i j*p^j := by
  rw [add_pow]
  simp only [one_pow,mul_one,Nat.cast_id]
  rw [sum_congr rfl (fun j (_ : j ∈ range (i+1)) => mul_comm (p^j) (i.choose j))]
  exact sum_subset (range_mono hi) fun j _ hj => by
    rw [Nat.choose_eq_zero_of_lt (by simp at hj;omega),zero_mul]

lemma power_series (p n : ℕ) :
    (∑ i ∈ range n, (p+1)^i) =
      ∑ j ∈ range n, Nat.choose n (j+1)*p^j := by
  rw [sum_congr rfl (fun i (hi : i ∈ range n) => sum_full p i n (mem_range.mp hi)),sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul,hockey]

lemma weight_series (p n : ℕ) :
    (∑ i ∈ range n, (p+1)^i*(i+1)) =
      ∑ j ∈ range n, Nat.choose (n+1) (j+2)*(j+1)*p^j := by
  have aux (i : ℕ) (hi : i ∈ range n) :
      (p+1)^i*(i+1) = ∑ j ∈ range n, Nat.choose (i+1) (j+1)*(j+1)*p^j := by
    rw [sum_full p i n (mem_range.mp hi),sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [← Nat.add_one_mul_choose_eq]
    ring
  rw [sum_congr rfl aux,sum_comm]
  apply sum_congr rfl
  intro j hj
  have a := hockey (n+1) (j+1)
  rw [sum_range_succ',Nat.choose_zero_succ,add_zero] at a
  rw [← sum_mul,← sum_mul,a]

lemma coeff_tail {j : ℕ} (hj : 11 ≤ j) :
    ∃ t : ℕ, Odd t ∧ (j+1)*256 ∣ 2^j*t := by
  obtain ⟨a,t,ht,h⟩ := Nat.exists_eq_two_pow_mul_odd (show j+1 ≠ 0 by omega)
  have lower : 2^a ≤ j+1 := h ▸ Nat.le_mul_of_pos_right _ ht.pos
  have grow (q : ℕ) : q+12 < 2^(q+4) := by
    induction q with
    | zero => decide
    | succ q ih =>
      rw [show q+1+4=q+4+1 by omega,pow_succ]
      omega
  have b := grow (j-11)
  have le : a+8 ≤ j := by
    by_contra! h'
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (show j-11+4 ≤ a by omega)
    omega
  refine ⟨t,ht,?_⟩
  rw [h,mul_right_comm,show (256:ℕ) = 2^8 by decide,← pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ le) (dvd_refl t)

lemma sum_identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i*(i+1)) +
      (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i) =
      2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)

  let geom (p h : ℕ) := ∑ i ∈ range h, p^i

  have moment_product {n : ℕ} (hn : n ≠ 0) :
      (∑ d ∈ n.divisors, d * σ 0 d) =
        ∏ p ∈ n.primeFactors, moment p (n.factorization p+1) := by
    let f := ArithmeticFunction.zeta * (ArithmeticFunction.id.pmul (σ 0))
    have hm : IsMultiplicative f :=
      isMultiplicative_zeta.mul (isMultiplicative_id.pmul isMultiplicative_sigma)
    have he (m : ℕ) : f m = ∑ d ∈ m.divisors, d * σ 0 d := by
      simp only [f,zeta_mul_apply,pmul_apply,id_apply]
    rw [← he,hm.multiplicative_factorization _ hn]
    refine prod_congr n.support_factorization ?_
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    change f (p ^ n.factorization p) = ∑ i ∈ range (n.factorization p+1), p^i*(i+1)
    rw [he,Nat.divisors_prime_pow pp,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    simp [sigma_zero_apply,Nat.divisors_prime_pow pp]

  have sigma_product {n : ℕ} (hn : n ≠ 0) :
      σ 1 n = ∏ p ∈ n.primeFactors, geom p (n.factorization p+1) := by
    simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      mul_one,geom]

  -- The proper divisor split is also used in the parent reduction, a_eq_sigma_iff.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean
  have identity {n : ℕ} (hn : n ≠ 0) (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
      (∏ p ∈ n.primeFactors, moment p (n.factorization p+1)) +
        (∏ p ∈ n.primeFactors, geom p (n.factorization p+1)) =
        2*n*(∏ p ∈ n.primeFactors, (n.factorization p+1)) := by
    rw [← moment_product hn,← sigma_product hn,← tau_product hn,
      ← Nat.cons_self_properDivisors hn,Finset.sum_cons]
    unfold OeisA245212.a at ha
    have e (d : ℕ) : d.divisors.card = σ 0 d := by simp [sigma_zero_apply]
    simp_rw [e] at ha
    zify
    rw [mul_assoc]
    omega
  exact identity hn ha

lemma odd_mass (s : Finset ℕ) (e : ℕ → ℕ)
    (h : 2^s.card ∣ ∏ p ∈ s, (e p+2)) :
    2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1) := by
  let w (i : ℕ) := if Odd (e i) then e i+2 else if e i%4=2 then 1 else e i/2+1
  have wo : Odd (∏ i ∈ s, w i) := by
    refine prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
    intro i hi
    simp only [w,Nat.odd_iff]
    split_ifs <;> omega
  have fac : (∏ i ∈ s, (e i+2)) =
      (∏ i ∈ s, w i)*((∏ _i ∈ s.filter (fun p => ¬ Odd (e p)), 2)*
        (∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1))) := by
    rw [prod_filter,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    simp only [w,Nat.odd_iff]
    split_ifs <;> omega
  rw [fac,prod_const] at h
  have div := (Nat.coprime_two_left.mpr wo).pow_left s.card |>.dvd_of_dvd_mul_left h
  rw [← card_filter_add_card_filter_not (s:=s) (fun p => Odd (e p)),pow_add,mul_comm] at div
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) div

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean#L179-L197
lemma odd_exponent {n : ℕ} (hn : n ≠ 0) (hs : ¬ IsSquare n) :
    ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
  by_contra! h
  apply hs
  refine ⟨∏ p ∈ n.primeFactors, p^(n.factorization p/2),?_⟩
  have eq : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  rw [← prod_mul_distrib]
  refine eq.symm.trans (prod_congr rfl ?_)
  intro p hp
  have ne := h p hp
  rw [← pow_add]
  congr 1
  have : n.factorization p % 2 ≠ 1 := fun hm => ne (Nat.odd_iff.mpr hm)
  omega

-- Simultaneous cancellation of the powers of two in the divisor sums.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 2200 in
lemma odd_256 : ∀ {n : ℕ}, Odd n → OeisA245212.a n = (σ 1 n : ℤ) →
    let s := n.primeFactors
    let e := n.factorization
    let unitCoeff : ℕ → ℕ := fun
      | 0 => 1
      | 1 => 1
      | 2 => 172
      | 3 => 2
      | 4 => 208
      | 5 => 176
      | 6 => 192
      | 7 => 16
      | _ => 0
    let digit (q e l : ℕ) :=
      ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)
    2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
    (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
      (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*n [MOD 256] := by
  /- The quotient x/d has residue u modulo k after cancelling powers of two. -/
  let Residue (k x d u : ℕ) : Prop :=
    ∃ b : ℕ, Odd b ∧ x*b ≡ d*u*b [MOD d*k]

  have res_exact (k d u : ℕ) : Residue k (d*u) d u :=
    ⟨1,odd_one,Nat.ModEq.rfl⟩

  have res_factor {k x d u : ℕ} (h : Residue k x d u) :
      ∃ b t : ℕ, Odd b ∧ x*b = d*t ∧ t ≡ u*b [MOD k] := by
    obtain ⟨b,hb,q⟩ := h
    have a : x*b ≡ 0 [MOD d] := by
      refine (q.of_dvd (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr ?_)
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    obtain ⟨t,ht⟩ := Nat.modEq_zero_iff_dvd.mp a
    by_cases hd : d = 0
    · subst d
      exact ⟨b,u*b,hb,by simpa only [zero_mul] using ht,Nat.ModEq.rfl⟩
    refine ⟨b,t,hb,ht,?_⟩
    apply Nat.ModEq.mul_left_cancel' hd
    rw [← ht,← mul_assoc]
    exact q

  have make_residue {k x d u : ℕ} {b t : ℕ} (hb : Odd b) (h : x*b = d*t)
      (ht : t ≡ u*b [MOD k]) : Residue k x d u := by
    refine ⟨b,hb,?_⟩
    rw [h,mul_assoc d]
    exact ht.mul_left' _

  have res_mul {k x y d e u v : ℕ} (hx : Residue k x d u) (hy : Residue k y e v) :
      Residue k (x*y) (d*e) (u*v) := by
    obtain ⟨a,p,ha,ap,hp⟩ := res_factor hx
    obtain ⟨b,q,hb,bq,hq⟩ := res_factor hy
    apply make_residue (t:=p*q) (ha.mul hb)
    · rw [mul_mul_mul_comm,ap,bq,mul_mul_mul_comm]
    · rw [mul_mul_mul_comm u v a b]
      exact hp.mul hq

  have res_add {k x y d u v : ℕ} (hx : Residue k x d u) (hy : Residue k y d v) :
      Residue k (x+y) d (u+v) := by
    obtain ⟨a,p,ha,ap,hp⟩ := res_factor hx
    obtain ⟨b,q,hb,bq,hq⟩ := res_factor hy
    apply make_residue (t:=p*b+q*a) (ha.mul hb)
    · rw [add_mul,← mul_assoc,ap,mul_comm a b,← mul_assoc y,bq]
      ring
    · convert (hp.mul_right b).add (hq.mul_right a) using 1
      ring

  have res_scale {k x d u : ℕ} (h : Residue k x d u) (a : ℕ) :
      Residue k (a*x) (a*d) u := by
    simpa only [mul_one,one_mul] using res_mul (res_exact k a 1) h

  have res_cancel {k x d u : ℕ} {a : ℕ} (ha : a ≠ 0) (h : Residue k (a*x) (a*d) u) :
      Residue k x d u := by
    obtain ⟨b,hb,h⟩ := h
    refine ⟨b,hb,Nat.ModEq.mul_left_cancel' ha ?_⟩
    simpa only [mul_assoc] using h

  have res_relax {k x d e u : ℕ} (h : Residue k x (d*e) u) : Residue k x d (e*u) := by
    obtain ⟨a,p,ha,ap,hp⟩ := res_factor h
    apply make_residue (t:=e*p) ha
    · rw [ap,mul_assoc]
    · rw [mul_assoc]
      exact hp.mul_left e

  have res_times {k x d u : ℕ} (h : Residue k x d u) (a : ℕ) : Residue k (a*x) d (a*u) := by
    simpa only [one_mul] using res_mul (res_exact k 1 a) h

  /- The residues of 2^j/(j+1) modulo 256 in the 2-adic integers. -/
  let unitCoeff : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 1
    | 2 => 172
    | 3 => 2
    | 4 => 208
    | 5 => 176
    | 6 => 192
    | 7 => 16
    | _ => 0

  have unitCoeff_ok (j : ℕ) : Residue 256 (2^j) (j+1) (unitCoeff j) := by
    by_cases hj : j < 11
    · interval_cases j
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨7,by decide,by decide⟩
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨9,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨11,by decide,by decide⟩
    obtain ⟨t,ht,h⟩ := coeff_tail (by omega : 11 ≤ j)
    have z : unitCoeff j = 0 := by
      obtain ⟨q,rfl⟩ : ∃ q, j=q+8 := ⟨j-8,by omega⟩
      rfl
    refine ⟨t,ht,?_⟩
    rw [z,mul_zero,zero_mul]
    exact Nat.modEq_zero_iff_dvd.mpr h

  have residue_dvd {s x d r : ℕ} (hr : Odd r)
      (h : Residue 256 (2^s*x) d r) : 2^s ∣ d := by
    induction s generalizing d with
    | zero => simp
    | succ s ih =>
      obtain ⟨b,t,hb,eq,modt⟩ := res_factor h
      have ot : Odd t := by
        have l : t ≡ r*b [MOD 2] := modt.of_dvd (by decide)
        exact Nat.odd_iff.mpr (Eq.trans (show t%2=r*b%2 from l) (Nat.odd_iff.mp (hr.mul hb) : r*b%2 = 1))
      have ev : 2 ∣ d*t := by
        rw [← eq,pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      obtain ⟨a,rfl⟩ := (Nat.prime_two.dvd_mul.mp ev).resolve_right ot.not_two_dvd_nat
      rw [pow_succ',mul_assoc] at h
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih (res_cancel (by decide : 2 ≠ 0) h))

  have residue_end {x d r : ℕ} (hd : 0 < d) (h : Residue 256 (d*x) d r) :
      x ≡ r [MOD 256] := by
    obtain ⟨b,hb,hb'⟩ := h
    have cop : Nat.Coprime 256 b := (Nat.coprime_two_left.mpr hb).pow_left 8
    apply Nat.ModEq.cancel_right_of_coprime cop
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    simpa only [mul_assoc] using hb'

  have residue_equation {s x y t e r q a : ℕ} (ht : 0 < t)
      (hr : Odd r) (wx : Residue 256 (2^s*x) (t*e) r)
      (gy : Residue 256 y t q) (eq : x+y = t*a) :
      2^s ∣ e ∧ e/2^s*r + q ≡ a [MOD 256] := by
    obtain ⟨u,v,hu,hv,_⟩ := res_factor gy
    have dx : t ∣ x*u := by
      have h : t ∣ x*u+y*u := by
        rw [← add_mul,eq]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact (Nat.dvd_add_iff_left ⟨v,hv⟩).mpr h
    obtain ⟨z,hz⟩ := dx
    have cut : Residue 256 (2^s*z) e (u*r) := by
      apply res_cancel ht.ne'
      have h := res_times wx u
      rw [mul_left_comm u, mul_comm u x, hz, mul_left_comm] at h
      exact h
    have dd := residue_dvd (hu.mul hr) cut
    refine ⟨dd,?_⟩
    have scaled : Residue 256 x (t*(e/2^s)) r := by
      apply res_cancel (pow_ne_zero s (by decide : 2 ≠ 0))
      rw [mul_left_comm (2^s) t, Nat.mul_div_cancel' dd]
      exact wx
    have f := res_add (res_relax scaled) gy
    rw [eq] at f
    exact (residue_end ht f).symm

  have residue_sum {ι : Type} (s : Finset ι) (x u : ι → ℕ) {d : ℕ}
      (h : ∀ i ∈ s, Residue 256 (x i) d (u i)) :
      Residue 256 (∑ i ∈ s, x i) d (∑ i ∈ s, u i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using res_exact 256 d 0
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha]
      exact res_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

  have residue_prod {ι : Type} (s : Finset ι) (x d u : ι → ℕ)
      (h : ∀ i ∈ s, Residue 256 (x i) (d i) (u i)) :
      Residue 256 (∏ i ∈ s, x i) (∏ i ∈ s, d i) (∏ i ∈ s, u i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using res_exact 256 1 1
    | @insert a s ha ih =>
      rw [prod_insert ha,prod_insert ha,prod_insert ha]
      exact res_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

  have geom_term (q e j : ℕ) :
      Residue 256 (Nat.choose (e+1) (j+1)*(2*q)^j) (e+1)
        (Nat.choose e j*q^j*unitCoeff j) := by
    apply res_cancel (by omega : j+1 ≠ 0)
    have f := res_scale (res_times (unitCoeff_ok j) (Nat.choose e j*q^j)) (e+1)
    have eq : (j+1)*(Nat.choose (e+1) (j+1)*(2*q)^j) =
        (e+1)*(Nat.choose e j*q^j*2^j) := by
      rw [mul_pow,← mul_assoc,mul_comm (j+1),← Nat.add_one_mul_choose_eq]
      ring
    rw [eq,mul_comm (j+1) (e+1)]
    exact f

  have weight_term (q e j : ℕ) :
      Residue 256 (2*(Nat.choose (e+2) (j+2)*(j+1)*(2*q)^j)) ((e+1)*(e+2))
        (Nat.choose e j*q^j*unitCoeff (j+1)) := by
    apply res_cancel (by omega : j+2 ≠ 0)
    have f := res_scale (res_times (unitCoeff_ok (j+1)) (Nat.choose e j*q^j)) ((e+1)*(e+2))
    have eq : (j+2)*(2*(Nat.choose (e+2) (j+2)*(j+1)*(2*q)^j)) =
        (e+1)*(e+2)*(Nat.choose e j*q^j*2^(j+1)) := by
      rw [mul_pow,pow_succ]
      calc
        _ = 2*(Nat.choose (e+2) (j+2)*(j+2)*(j+1))*(2^j*q^j) := by ring
        _ = _ := by
          rw [← Nat.add_one_mul_choose_eq (e+1) (j+1),
            mul_assoc (e+1+1) (Nat.choose (e+1) (j+1)),← Nat.add_one_mul_choose_eq]
          ring
    rw [eq,mul_comm (j+2) ((e+1)*(e+2))]
    exact f

  let digit (q e l : ℕ) :=
    ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)

  have truncate (q e l : ℕ) :
      (∑ j ∈ range (e+1), Nat.choose e j*q^j*unitCoeff (j+l)) = digit q e l := by
    unfold digit
    rcases le_total (e+1) 8 with h|h
    · apply sum_subset (range_mono h)
      intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (by simp at hj;omega),zero_mul,zero_mul]
    · symm
      apply sum_subset (range_mono h)
      intro j _ hj
      have hz : unitCoeff (j+l) = 0 := by
        obtain ⟨i,hi⟩ : ∃ i, j+l = i+8 := ⟨j+l-8,by simp at hj;omega⟩
        rw [hi]
        rfl
      rw [hz,mul_zero]

  have odd_digit (q e : ℕ) : Odd (digit q e 1) := by
    unfold digit
    rw [show 8 = 7+1 by rfl,sum_range_succ']
    apply Even.add_odd
    · apply even_iff_two_dvd.mpr
      apply dvd_sum
      intro j hj
      apply dvd_mul_of_dvd_right
      have := mem_range.mp hj
      interval_cases j <;> decide
    · simp [unitCoeff]

  have local_pair {p : ℕ} (po : Odd p) (e : ℕ) :
      Residue 256 (2*(∑ i ∈ range (e+1), p^i*(i+1))) ((e+1)*(e+2)) (digit (p/2) e 1) ∧
      Residue 256 (∑ i ∈ range (e+1), p^i) (e+1) (digit (p/2) e 0) := by
    obtain ⟨q,rfl⟩ := po
    rw [show (2*q+1)/2 = q by omega,weight_series,power_series,mul_sum,← truncate,← truncate]
    exact ⟨residue_sum _ _ _ (fun j _ => weight_term q e j),
      residue_sum _ _ _ (fun j _ => geom_term q e j)⟩

  have normalized_mod {s : Finset ℕ} (e : ℕ → ℕ) {z : ℕ}
      (ho : ∀ i ∈ s, Odd i)
      (eq : (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i*(i+1)) +
        (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) = 2*z*(∏ p ∈ s, (e p+1))) :
      2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
      (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
        (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*z [MOD 256] := by
    have w := residue_prod s (fun p => 2*(∑ i ∈ range (e p+1), p^i*(i+1)))
      (fun p => (e p+1)*(e p+2)) (fun p => digit (p/2) (e p) 1)
      (fun p hp => (local_pair (ho p hp) _).1)
    have g := residue_prod s (fun p => ∑ i ∈ range (e p+1), p^i)
      (fun p => e p+1) (fun p => digit (p/2) (e p) 0)
      (fun p hp => (local_pair (ho p hp) _).2)
    rw [prod_mul_distrib,prod_const,prod_mul_distrib] at w
    rw [mul_comm (2*z)] at eq
    refine residue_equation (prod_pos fun p _ => Nat.succ_pos _) ?_ w g eq
    exact prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one (fun i _ => odd_digit _ _)
  intro n ho ha
  exact normalized_mod n.factorization
    (fun i hi => Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hi)) (sum_identity ho.pos.ne' ha)

lemma two_mod_four {n : ℕ} (ho : Odd n) (hs : ¬ IsSquare n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    ∃ p ∈ n.primeFactors, n.factorization p%4 = 2 := by
  obtain ⟨p,hp,op⟩ := odd_exponent ho.pos.ne' hs
  have v := odd_mass n.primeFactors n.factorization (odd_256 ho ha).1
  have c := card_pos.mpr (show (n.primeFactors.filter
    (fun p => Odd (n.factorization p))).Nonempty from ⟨p,mem_filter.mpr ⟨hp,op⟩⟩)
  by_contra! bad
  have emp : n.primeFactors.filter (fun p => n.factorization p%4=2) = ∅ := by
    exact filter_eq_empty_iff.mpr bad
  rw [emp,prod_empty] at v
  exact (not_le_of_gt (Nat.one_lt_two_pow c.ne')) (Nat.le_of_dvd (by decide) v)

lemma z3 (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = -1 := by
  revert a
  decide

lemma cast_three : ((3:ℕ) : ZMod 3) = 0 := by decide

lemma three_zero : (3:ZMod 3) = 0 := by decide

lemma two_squared : (2:ZMod 3)*2 = 1 := by decide

lemma slope {p : ℕ} (hp : (p : ZMod 3) = 1) (t : ℕ) :
    ∃ z : ℕ, p^t = 3*z+1 ∧ (z : ZMod 3) = t*((p/3 : ℕ) : ZMod 3) := by
  have pm : p % 3 = 1 := by
    have := congrArg ZMod.val hp
    simpa [ZMod.val_natCast,show (1 : ZMod 3).val = 1 by decide] using this
  have u : p = 3*(p/3)+1 := by omega
  induction t with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    refine ⟨3*z*(p/3)+z+p/3,?_,?_⟩
    · rw [pow_succ,hz]
      conv_lhs => rhs; rw [u]
      ring
    · push_cast
      rw [three_zero,hz']
      ring

-- Projective cancellation at three.
set_option maxHeartbeats 6900000 in
set_option maxRecDepth 2200 in
lemma mod_three {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n)
    (ha : OeisA245212.a n = (σ 1 n : ℤ)) :
    let s := n.primeFactors
    let e := n.factorization
    ((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
     ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) ∨
    ((∀ p ∈ s, p%3=2 → Even (e p)) ∧
      (∀ p ∈ s, p ≠ 3 →
        e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
      Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4a53dc03c295ae145c25c7babd73e7639ca159f/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.lean#L134-L506
  -- The congruence for regular factors is reused from the fourth-power case.
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)

  let geom (p h : ℕ) := ∑ i ∈ range h, p^i

  let phase (p h : ℕ) : ZMod 3 :=
    if (p : ZMod 3) = 0 then 1
    else if (p : ZMod 3) = 1 ∧ (h : ZMod 3) = 0 then 2 - ((p/3 : ℕ) : ZMod 3)
    else 2*((h : ZMod 3)+1)

  let Regular (a b m : ℕ) (u : ZMod 3) : Prop :=
    ∃ d x y : ℕ, d ∣ m ∧ a = d*x ∧ b = d*y ∧ (y : ZMod 3) ≠ 0 ∧
      (x : ZMod 3) = u*(y : ZMod 3)

  have regular_of_unit {a b m : ℕ} {u : ZMod 3} (hb : (b : ZMod 3) ≠ 0)
      (h : (a : ZMod 3) = u*(b : ZMod 3)) : Regular a b m u :=
    ⟨1,a,b,one_dvd m,(one_mul a).symm,(one_mul b).symm,hb,h⟩

  have append (p h k : ℕ) :
      geom p (h+k) = geom p h + p^h*geom p k ∧
      moment p (h+k) = moment p h + p^h*(moment p k+h*geom p k) := by
    unfold geom moment
    rw [sum_range_add,sum_range_add]
    constructor
    · rw [mul_sum]
      simp_rw [pow_add]
    · rw [mul_sum,← sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [pow_add]
      ring

  have triple (p h : ℕ) :
      geom p (3*h) = (1+p^h+(p^h)^2)*geom p h ∧
      moment p (3*h) = (1+p^h+(p^h)^2)*moment p h + h*(p^h+2*(p^h)^2)*geom p h := by
    rw [show 3*h=h+h+h by omega,(append p (h+h) h).1,(append p (h+h) h).2,
      (append p h h).1,(append p h h).2,pow_add]
    constructor <;> ring

  have zero_sum {p : ℕ} (hp : (p : ZMod 3) = 0) (t : ℕ) :
      (geom p (t+1) : ZMod 3) = 1 ∧ (moment p (t+1) : ZMod 3) = 1 := by
    rw [Nat.add_comm t 1,(append p 1 t).1,(append p 1 t).2]
    simp [geom,moment,hp]

  have one_sum {p : ℕ} (hp : (p : ZMod 3) = 1) (t : ℕ) :
      (geom p t : ZMod 3) = (t : ZMod 3) ∧
      2*(moment p t : ZMod 3) = (t : ZMod 3)*(t+1) := by
    induction t with
    | zero => simp [geom,moment]
    | succ t ih =>
      unfold geom moment at *
      rw [sum_range_succ,sum_range_succ]
      simp only [Nat.cast_add,Nat.cast_succ,Nat.cast_mul,Nat.cast_pow]
      rw [hp,one_pow]
      constructor
      · rw [ih.1]
      · rw [mul_add,ih.2]
        ring

  have neg_sum {p : ℕ} (hp : (p : ZMod 3) = -1) (t : ℕ) :
      (geom p (2*t+1) : ZMod 3) = 1 ∧
      (moment p (2*t+1) : ZMod 3) = t+1 := by
    induction t with
    | zero => simp [geom,moment]
    | succ t ih =>
      have step : 2*(t+1)+1 = (2*t+1)+2 := by omega
      rw [step,(append p (2*t+1) 2).1,(append p (2*t+1) 2).2]
      have gp : (geom p 2 : ZMod 3) = 0 := by
        simp [geom,sum_range_succ,hp]
      have mp : (moment p 2 : ZMod 3) = -1 := by
        simp [moment,sum_range_succ,hp]
        decide
      push_cast
      rw [gp,mp,hp,pow_succ,pow_mul,neg_one_sq,one_pow,ih.1,ih.2]
      constructor <;> ring

  have plain {p h : ℕ} (hp : (p : ZMod 3) ≠ 1) (odd : Odd h) :
      Regular (moment p h) (geom p h) h (phase p h) := by
    obtain ⟨t,rfl⟩ := odd
    rcases z3 p with z|z|z
    · have w := zero_sum z (2*t)
      apply regular_of_unit
      · rw [w.1]; exact one_ne_zero
      · simp [phase,z,w.1,w.2]
    · contradiction
    · have w := neg_sum z t
      apply regular_of_unit
      · rw [w.1]; exact one_ne_zero
      · rw [w.1,w.2,mul_one]
        unfold phase
        rw [if_neg (show (p : ZMod 3) ≠ 0 from z ▸ (by decide : (-1:ZMod 3) ≠ 0)),
          if_neg (fun k => hp k.1)]
        push_cast
        have hh : ∀ s : ZMod 3, s+1 = 2*(2*s+1+1) := by decide
        exact hh _

  have phase_step {p b z : ℕ} (hp : (p : ZMod 3) = 1)
      (hz : (z : ZMod 3) = b*((p/3 : ℕ) : ZMod 3)) :
      phase p b + b*(1+5*(z : ZMod 3)) = phase p (3*b) := by
    have check : ∀ a t : ZMod 3,
        (if t = 0 then 2-a else 2*(t+1)) + t*(1+5*(t*a)) = 2-a := by decide
    unfold phase
    rw [hp,hz,Nat.cast_mul,cast_three,zero_mul]
    simpa only [one_ne_zero, if_false, true_and, and_self, if_true] using
      check ((p/3 : ℕ) : ZMod 3) b

  have inflate {p b : ℕ} (hp : (p : ZMod 3) = 1)
      (h : Regular (moment p b) (geom p b) b (phase p b)) :
      Regular (moment p (3*b)) (geom p (3*b)) (3*b) (phase p (3*b)) := by
    obtain ⟨z,e,hz⟩ := slope hp b
    let c := 1+3*(z+z^2)
    let a := 1+5*z+6*z^2
    have vc : 1+p^b+(p^b)^2 = 3*c := by rw [e]; unfold c; ring
    have va : p^b+2*(p^b)^2 = 3*a := by rw [e]; unfold a; ring
    have cc : (c : ZMod 3) = 1 := by unfold c; push_cast; rw [three_zero]; ring
    have ca : (a : ZMod 3) = 1+5*(z : ZMod 3) := by
      unfold a
      push_cast
      rw [show (6:ZMod 3)=0 by decide]
      ring
    obtain ⟨d,x,y,hd,hx,hy,ny,eq⟩ := h
    refine ⟨3*d,c*x+b*a*y,c*y,mul_dvd_mul_left _ hd,?_,?_,?_,?_⟩
    · rw [(triple p b).2,vc,va,hx,hy]; ring
    · rw [(triple p b).1,vc,hy]; ring
    · rw [Nat.cast_mul,cc,one_mul]; exact ny
    · push_cast
      rw [cc,ca,eq,← phase_step hp hz]
      ring

  have normal {p h : ℕ} (hp : (p : ZMod 3) = 1) (hh : 0 < h) :
      Regular (moment p h) (geom p h) h (phase p h) := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      by_cases v : (h : ZMod 3) = 0
      · obtain ⟨b,rfl⟩ := (ZMod.natCast_eq_zero_iff h 3).mp v
        exact inflate hp (ih b (by omega) (by omega))
      · have a := one_sum hp h
        apply regular_of_unit
        · rwa [a.1]
        · simp only [phase,hp,one_ne_zero,if_false,true_and,v,a.1]
          calc
            _ = 2*(2*(moment p h : ZMod 3)) := by rw [← mul_assoc,two_squared,one_mul]
            _ = _ := by rw [a.2]; ring

  have local_control {h : ℕ} (p : ℕ) (odd : Odd h) :
      Regular (moment p h) (geom p h) h (phase p h) := by
    by_cases hp : (p : ZMod 3) = 1
    · exact normal hp odd.pos
    exact plain hp odd

  have pair_sum (p h : ℕ) :
      geom p (2*h) = (p+1)*geom (p^2) h ∧
      moment p (2*h)+geom (p^2) h = 2*(p+1)*moment (p^2) h := by
    induction h with
    | zero => simp [geom,moment]
    | succ h ih =>
      rw [show 2*(h+1) = 2*h+1+1 by omega]
      unfold geom moment at *
      simp only [sum_range_succ,pow_succ p (2*h),pow_mul] at *
      constructor
      · linarith only [ih.1]
      · linarith only [ih.2]

  have exception {p e : ℕ} (hp : p%3=2) (he : Odd e) :
      ∃ d x y : ℕ, d ∣ e+1 ∧ moment p (e+1)=d*x ∧ geom p (e+1)=d*y ∧
        (x : ZMod 3) ≠ 0 ∧ (y : ZMod 3) = 0 := by
    have pm : (p : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod p 3,hp]
      decide
    obtain ⟨k,hk⟩ : ∃ k, e+1=2*k := ⟨(e+1)/2,by have := Nat.odd_iff.mp he;omega⟩
    have px : ((p^2 : ℕ) : ZMod 3) = 1 := by rw [Nat.cast_pow,pm];decide
    obtain ⟨d,x,y,hd,hx,hy,ny,_⟩ := normal px (by omega : 0 < k)
    have pd := Nat.pos_of_dvd_of_pos hd (show 0 < k by omega)
    rw [hk]
    obtain ⟨g,f⟩ := pair_sum p k
    rw [hx,hy] at f
    have aux : d ∣ moment p (2*k) :=
      (Nat.dvd_add_iff_left (dvd_mul_right d y)).mpr
        (by rw [f];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := aux
    refine ⟨d,z,(p+1)*y,dvd_mul_of_dvd_right hd _,hz,?_,?_,?_⟩
    · rw [g,hy]
      ring
    · have eq : z+y=2*(p+1)*x := by
        apply Nat.eq_of_mul_eq_mul_left pd
        rw [mul_add,← hz,f]
        ring
      have q := congrArg (fun u : ℕ => (u : ZMod 3)) eq
      change (↑(z+y : ℕ) : ZMod 3) = ↑(2*(p+1)*x : ℕ) at q
      push_cast at q
      simp [pm] at q
      intro h
      apply ny
      simpa [h] using q
    · simp [pm]

  let front (p e : ℕ) : ZMod 3 :=
    if p%3=2 ∧ Odd e then 1
    else if (p%3=1 ∧ e%3=1) ∨ (p%9=7 ∧ e%3=2) ∨ (p%3=2 ∧ e%6=4) then 0
    else if e%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8) then -1
    else 1

  let back (p e : ℕ) : ZMod 3 := if p%3=2 ∧ Odd e then 0 else 1

  have nonexceptional {p e : ℕ} (h : ¬ (p%3=2 ∧ Odd e)) :
      Regular (moment p (e+1)) (geom p (e+1)) (e+1) (phase p (e+1)) := by
    by_cases a : (p : ZMod 3) = 1
    · exact normal a (by omega)
    by_cases b : (p : ZMod 3) = 0
    · obtain ⟨g,f⟩ := zero_sum b e
      apply regular_of_unit
      · rw [g];exact one_ne_zero
      simp [phase,b,g,f]
    have z : p%3 = 2 := by
      rcases z3 p with z|z|z
      · contradiction
      · contradiction
      have d := congrArg ZMod.val z
      simpa only [ZMod.val_natCast,show (-1:ZMod 3).val=2 by decide] using d
    have no : ¬ Odd e := fun o => h ⟨z,o⟩
    rw [Nat.odd_iff] at no
    exact local_control p (by rw [Nat.odd_iff];omega)

  have phase_table {p e : ℕ} (h : ¬ (p%3=2 ∧ Odd e)) :
      phase p (e+1) = front p e := by
    have tab : ∀ a : Fin 9, ∀ b : Fin 6, ¬ (a.val%3=2 ∧ Odd b.val) →
        phase a.val (b.val+1) = front a.val b.val := by decide
    have h3 : p%9%3=p%3 := by omega
    have h9 : p%9/3%3=p/3%3 := by omega
    have e3 : (e%6+1)%3=(e+1)%3 := by omega
    have h2 : Odd (e%6) ↔ Odd e := by simp only [Nat.odd_iff];omega
    have hf : front (p%9) (e%6) = front p e := by
      simp only [front,h3,h2,Nat.mod_mod,show e%6%3=e%3 by omega]
    have cc (x y : ℕ) (u : x%3=y%3) : (x : ZMod 3) = y := by
      rw [← ZMod.natCast_mod x 3,u,ZMod.natCast_mod]
    have g : phase (p%9) (e%6+1) = phase p (e+1) := by
      unfold phase
      rw [cc _ _ h3,cc _ _ h9,cc _ _ e3]
    rw [← g,← hf]
    exact tab ⟨p%9,by omega⟩ ⟨e%6,by omega⟩ (by simpa only [h3,h2] using h)

  let Joint (a b m : ℕ) (u v : ZMod 3) : Prop :=
    ∃ d x y : ℕ, ∃ t : ZMod 3, d ∣ m ∧ a=d*x ∧ b=d*y ∧ t≠0 ∧
      (x : ZMod 3)=u*t ∧ (y : ZMod 3)=v*t

  have local_joint (p e : ℕ) :
      Joint (moment p (e+1)) (geom p (e+1)) (e+1) (front p e) (back p e) := by
    by_cases h : p%3=2 ∧ Odd e
    · obtain ⟨d,x,y,hd,hx,hy,hz,h0⟩ := exception h.1 h.2
      exact ⟨d,x,y,x,hd,hx,hy,hz,by simp [front,h],by simp [back,h,h0]⟩
    obtain ⟨d,x,y,hd,hx,hy,hz,g⟩ := nonexceptional h
    rw [phase_table h] at g
    exact ⟨d,x,y,y,hd,hx,hy,hz,g,by simp [back,h]⟩

  have joint_mul {a b c d m n : ℕ} {u v w z : ZMod 3}
      (h : Joint a b m u v) (g : Joint c d n w z) :
      Joint (a*c) (b*d) (m*n) (u*w) (v*z) := by
    obtain ⟨k,x,y,t,hk,rfl,rfl,ht,hx,hy⟩ := h
    obtain ⟨l,r,s,j,hl,rfl,rfl,hj,hr,hs⟩ := g
    refine ⟨k*l,x*r,y*s,t*j,mul_dvd_mul hk hl,by ring,by ring,mul_ne_zero ht hj,?_,?_⟩
    · rw [Nat.cast_mul,hx,hr];ring
    · rw [Nat.cast_mul,hy,hs];ring

  have joint_prod (s : Finset ℕ) (e : ℕ → ℕ) :
      Joint (∏ p ∈ s, moment p (e p+1)) (∏ p ∈ s, geom p (e p+1))
        (∏ p ∈ s, (e p+1)) (∏ p ∈ s, front p (e p)) (∏ p ∈ s, back p (e p)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact ⟨1,1,1,1,dvd_refl _,by simp,by simp,one_ne_zero,by simp,by simp⟩
    | @insert p s hp ih =>
      simp only [prod_insert hp]
      exact joint_mul (local_joint p (e p)) ih

  have joint_zero {a b m n : ℕ} {u v : ZMod 3} (h : Joint a b m u v)
      (hm : 0 < m) (hn : 3 ∣ n) (eq : a+b=2*n*m) : u+v=0 := by
    obtain ⟨d,x,y,t,hd,rfl,rfl,ht,hx,hy⟩ := h
    have pos := Nat.pos_of_dvd_of_pos hd hm
    obtain ⟨k,rfl⟩ := hd
    have e : x+y=2*n*k := by
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [mul_add,eq];ring
    have z := congrArg (fun a : ℕ => (a : ZMod 3)) e
    change (↑(x+y : ℕ) : ZMod 3) = ↑(2*n*k : ℕ) at z
    push_cast at z
    rw [hx,hy,← add_mul,(ZMod.natCast_eq_zero_iff n 3).mpr hn,mul_zero,zero_mul] at z
    exact (mul_eq_zero.mp z).resolve_right ht

  have signs (s : Finset ℕ) (e : ℕ → ℕ)
      (h : (∏ p ∈ s, front p (e p)) + (∏ p ∈ s, back p (e p)) = 0) :
      ((∃ p ∈ s, p%3=2 ∧ Odd (e p)) ∧
       ∃ p ∈ s, (p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) ∨
      ((∀ p ∈ s, p%3=2 → Even (e p)) ∧
        (∀ p ∈ s, p ≠ 3 → p.Prime →
          e p%3 = 0 ∨ e p%3 = 2 ∧ p%9 ≠ 7) ∧
        Odd (s.filter fun p => e p%3=2 ∧ (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card) := by
    by_cases hb : ∃ p ∈ s, p%3=2 ∧ Odd (e p)
    · left
      refine ⟨hb,?_⟩
      obtain ⟨q,hq,hb⟩ := hb
      have hz := prod_eq_zero (f:=fun i => back i (e i)) hq
        (show back q (e q)=0 by simp [back,hb])
      rw [hz,add_zero] at h
      obtain ⟨p,hp,f⟩ := prod_eq_zero_iff.mp h
      refine ⟨p,hp,?_⟩
      by_contra ht
      simp only [front,if_neg ht] at f
      split_ifs at f <;> simp at f
    right
    have clean (p : ℕ) (hp : p ∈ s) : ¬ (p%3=2 ∧ Odd (e p)) := fun v => hb ⟨p,hp,v⟩
    have ry : (∏ p ∈ s, back p (e p)) = 1 :=
      prod_eq_one fun p hp => by simp [back,clean p hp]
    rw [ry] at h
    have ex := eq_neg_of_add_eq_zero_left h
    have clear (p : ℕ) (hp : p ∈ s) :
        ¬ ((p%3=1 ∧ e p%3=1) ∨ (p%9=7 ∧ e p%3=2) ∨ (p%3=2 ∧ e p%6=4)) := by
      intro ht
      have z := prod_eq_zero (f:=fun i => front i (e i)) hp
        (show front p (e p)=0 by simp [front,clean p hp,ht])
      rw [ex] at z
      exact neg_ne_zero.mpr one_ne_zero z
    have even (p : ℕ) (hp : p ∈ s) (h2 : p%3=2) : Even (e p) :=
      Nat.not_odd_iff_even.mp fun u => clean p hp ⟨h2,u⟩
    refine ⟨even,?_,?_⟩
    · intro p hp h3 pp
      have nd : p%3 ≠ 0 := by
        intro v
        exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
          (Nat.dvd_of_mod_eq_zero v)).symm
      have hh := even p hp
      simp only [Nat.even_iff] at hh
      have := clear p hp
      omega
    · have sign : (-1:ZMod 3) ^ (s.filter fun p => e p%3=2 ∧
          (p%9=1 ∨ p%9=2 ∨ p%9=5 ∨ p%9=8)).card = -1 := by
        rw [← prod_const,prod_filter]
        refine Eq.trans ?_ ex
        apply prod_congr rfl
        intro i hi
        simp only [front,if_neg (clean i hi),if_neg (clear i hi)]
      by_contra bad
      rw [(Nat.not_odd_iff_even.mp bad).neg_one_pow] at sign
      exact (by decide : (1:ZMod 3) ≠ -1) sign
  have eq := sum_identity hn ha
  have h := joint_zero (joint_prod n.primeFactors n.factorization)
    (prod_pos fun p _ => Nat.succ_pos _) h3 eq
  rcases signs _ _ h with ex | ⟨a,b,c⟩
  · exact Or.inl ex
  exact Or.inr ⟨a,fun p hp he => b p hp he (Nat.prime_of_mem_primeFactors hp),c⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 2900 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n ho h3 hs _ _ hnq _ _ ha
  have hn := ho.pos.ne'
  have no : ¬∃ k : ℕ, n=2^k := by
    rintro ⟨k,hk⟩
    rw [hk] at h3
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
  have a3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn⟩
  have z : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  have epos (i : ℕ) (hi : i ∈ n.primeFactors) : 0 < n.factorization i :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show i ∈ n.factorization.support from by simpa only [Nat.support_factorization] using hi))
  have pr (i : ℕ) (hi : i ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hi
  have po (i : ℕ) (hi : i ∈ n.primeFactors) := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hi)
  have hp (i : ℕ) (hi : i ∈ n.primeFactors) : 3 ≤ i := by
    have := (pr i hi).two_le
    have := Nat.odd_iff.mp (po i hi)
    omega
  have eq :
      (∏ i ∈ n.primeFactors, ∑ j ∈ range (n.factorization i+1), i^j*(j+1)) +
      (∏ i ∈ n.primeFactors, ∑ j ∈ range (n.factorization i+1), i^j) =
      2*(∏ i ∈ n.primeFactors, (n.factorization i+1)*i^(n.factorization i)) := by
    rw [sum_identity hn ha,prod_mul_distrib,z]
    ring
  obtain ⟨phi,box,small,gap,leaves,rem⟩ := support_test hp pr epos hs a3 eq
  have bound := general_bound ho.pos no ha
  have dig := odd_256 ho ha
  have mass := odd_mass n.primeFactors n.factorization dig.1
  let leaf (s : Finset ℕ) (e : ℕ → ℕ) : Prop :=
    (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < e p) →
    (∃ p ∈ s, Odd (e p)) →
    (∃ p ∈ s, e p%4 = 2) →
    (2^(s.filter fun p => Odd (e p)).card ∣
      ∏ p ∈ s.filter (fun p => e p%4=2), (e p/2+1)) →
    let n := ∏ p ∈ s, p^e p
    let r := s.card
    let N := 6^r
    let E := (N+1)*N
    let D := r*((1+E*r)*N)*2
    let L := 2*(Nat.log 3 (3*D)+1)*D
    let T := (3*r*L^r)^E
    (n ≤ ((3*r+T^T)*T^r)^N ∧ (∀ p ∈ s, e p+1 ≤ T)) →
    let R := ∏ p ∈ s, p
    let f := ∏ p ∈ s, (p-1)
    let k := 3*r*(∏ p ∈ s, (e p+1))*f^2
    2*f < R →
    n ≤ k^(2^r-1) →
    (∃ i ∈ s, i^e i ≤ k) →
    (∀ p ∈ s, ∀ c ≤ (∏ i ∈ s.erase p, (e i+1)), R*(c-(p-1)) ≤ c*(R-2*f)*p*(e p+1)) →
    (∀ p ∈ s,
        let W := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j*(j+1)
        let G := ∏ i ∈ s.erase p, ∑ j ∈ range (e i+1), i^j
        W ≠ (p-1)*G ∧ W ≡ (p-1)*G+2*(p-1)^2*(∏ i ∈ s, (e i+1)*i^(e i)) [MOD p^(e p+1)]) →
    let unitCoeff : ℕ → ℕ := fun
      | 0 => 1
      | 1 => 1
      | 2 => 172
      | 3 => 2
      | 4 => 208
      | 5 => 176
      | 6 => 192
      | 7 => 16
      | _ => 0
    let digit (q e l : ℕ) :=
      ∑ j ∈ range 8, Nat.choose e j*q^j*unitCoeff (j+l)
    (2^s.card ∣ ∏ p ∈ s, (e p+2) ∧
    (∏ p ∈ s, (e p+2))/2^s.card * (∏ p ∈ s, digit (p/2) (e p) 1) +
      (∏ p ∈ s, digit (p/2) (e p) 0) ≡ 2*n [MOD 256]) →
    (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1)) +
    (∏ i ∈ s, ∑ j ∈ range (e i+1), i^j) ≠ 2*(∏ i ∈ s, (e i+1)*i^(e i))
  have close_leaf : leaf n.primeFactors n.factorization → False := by
    intro w
    unfold leaf at w
    refine w (fun p h => ⟨pr p h,po p h,epos p h⟩) (odd_exponent hn hnq)
      (two_mod_four ho hnq ha) mass ?_ phi box small gap rem ?_ eq
    · rw [z]
      exact bound
    · rw [z]
      exact dig
  apply close_leaf
  have res := mod_three hn h3 ha
  by_cases h : n.primeFactors.card=5
  · rcases res with both|reg
    · exact h₂ _ n.factorization h a3 (leaves h) both
    exact h₁ _ n.factorization h a3 (leaves h) reg
  rcases res with both|reg
  · exact h₄ _ n.factorization (by omega) a3 both
  exact h₃ _ n.factorization (by omega) a3 reg

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
