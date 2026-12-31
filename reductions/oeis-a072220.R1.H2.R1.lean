import OMAReductions.R_oeis_a072220_R1

-- Reduction oeis-a072220.R1.H2.R1 of step oeis-a072220.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a072220_R1_H2_R1

open Finset
-- Write b_j for the five-valued part of a level and s_j for its sign.
-- Both tests concern ordered pairs of levels, including the diagonal.
-- The first asks for a collision rate at most 1/5 + 1/225. The second
-- permits arbitrary collision rates but tests cancellation among signs.
-- The witnessing precisions can be different. See exceptional_pairs for
-- the proportions of bad residues and from_scales for the link to digits.
-- For calculations F(5q+r) is a product of q complete blocks times at
-- most four boundary factors. Every complete block is 12 modulo 125.

def H1 : Prop :=
  ∀ k : ℕ, 2500 ≤ k →
  let L := min (k/2) (256*Nat.log 2 k)
  ∃ m : ℕ, 2*L ≤ 3*m ∧ 6*m ≤ 5*L ∧
  let F := fun j : ℕ =>
    (∏ t ∈ range (j/5), let b := t*(t+1)/2; 12+250*b*(5*b+1)) *
    ∏ i ∈ range (j%5), (5*(j/5)+i+1)
  let c := (5^m+1)/2
  let w := (c^m * ∏ r ∈ range (Nat.log 5 k + 1), F (k/5^r)) % 5^m
  let b := fun j : ℕ => (2^(m-(j+1))*w % 5^(j+1))/5^j
  225 * (∑ i ∈ range m, ∑ j ∈ range m, if b i=b j then (1:ℤ) else 0) ≤ 46 * (m:ℤ)^2

def H2 : Prop :=
  ∀ k : ℕ, 2500 ≤ k →
  let L := min (k/2) (256*Nat.log 2 k)
  ∃ m : ℕ, 5*L ≤ 6*m ∧ m ≤ L ∧
  let F := fun j : ℕ =>
    (∏ t ∈ range (j/5), let b := t*(t+1)/2; 12+250*b*(5*b+1)) *
    ∏ i ∈ range (j%5), (5*(j/5)+i+1)
  let c := (5^m+1)/2
  let w := (c^m * ∏ r ∈ range (Nat.log 5 k + 1), F (k/5^r)) % 5^m
  let b := fun j : ℕ => (2^(m-(j+1))*w % 5^(j+1))/5^j
  let s := fun j : ℕ => if (2^(m-j)*w % 5^j)%2 = 0 then (1:ℤ) else -1
  225 * (∑ i ∈ range m, ∑ j ∈ range m, if b i=b j then s i*s j else 0) ≤ (m:ℤ)^2

lemma first_step (x : ℕ) :
    (Nat.digits 10 x).count 9 =
      (Nat.digits 10 (x/10)).count 9 + (if x%10 = 9 then 1 else 0) := by
  by_cases h : x = 0
  · subst x; simp
  · rw [Nat.digits_eq_cons_digits_div (by decide) h,List.count_cons]
    simp

lemma strip (t x : ℕ) :
    (Nat.digits 10 (10^t*x)).count 9 = (Nat.digits 10 x).count 9 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, first_step]
    simp [ih]

lemma cut (t x : ℕ) : (Nat.digits 10 x).count 9 =
    (Nat.digits 10 (x%10^t)).count 9 + (Nat.digits 10 (x/10^t)).count 9 := by
  induction t generalizing x with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [first_step x, first_step (x%10^(t+1)),pow_succ',Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod,ih (x/10), Nat.div_div_eq_div_mul]
    omega

lemma bottom (x t : ℕ) :
    (Nat.digits 10 (x%10^t)).count 9 ≤ (Nat.digits 10 x).count 9 := by
  exact (Nat.le_add_right _ _).trans (cut t x).ge

lemma block (x t w : ℕ) :
    (Nat.digits 10 (x/10^t%10^w)).count 9 ≤ (Nat.digits 10 x).count 9 := by
  exact (bottom _ _).trans ((Nat.le_add_left _ _).trans (cut t x).ge)

-- The private good/sound pattern in proofs/oeis-a072220.R1.H1.lean
-- (2b01440ad327bb932201782f111f117a0d1d4803) suggested a check
-- with a digit budget. Here the scan certifies a lower bound and ignores
-- any unexamined digits, including a whole chunk at either end.
lemma scan_ok (m x c : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ c => c == 0)
        (fun _ prev x c => if c = 0 then true else
          prev (x/10) (c - (if x%10 = 9 then 1 else 0)))) m x c = true) :
    c ≤ (Nat.digits 10 x).count 9 := by
  induction m generalizing x c with
  | zero =>
    change (c == 0) = true at h
    simp at h
    omega
  | succ m ih =>
    by_cases hc : c = 0
    · omega
    simp only [if_neg hc] at h
    have step := ih _ _ h
    rw [first_step]
    omega

lemma window_ok (a t : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
          (fun _ _ => true)
          (fun _ prev k x =>
            (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ c => c == 0)
        (fun _ prev x c => if c = 0 then true else
          prev (x/10) (c - (if x%10 = 9 then 1 else 0)))) 300 ((x/10^(k/4))%10^300) 12 &&
            prev (k+1) ((k+1)*x))) t a a.factorial = true) :
    ∀ k : ℕ, a ≤ k → k < a+t → 12 ≤ (Nat.digits 10 (k.factorial / 10^(k/4) % 10^300)).count 9 := by
  induction t generalizing a with
  | zero => omega
  | succ t ih =>
    intro k hk hkt
    have h' := Bool.and_eq_true_iff.mp h
    by_cases hka : a=k
    · subst k
      exact scan_ok 300 _ 12 h'.1
    · apply ih (a+1) _ k (by omega) (by omega)
      rw [Nat.factorial_succ]
      exact h'.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
lemma verify_500_2000 : ∀ k : ℕ, 500 ≤ k → k < 2500 → 12 ≤ (Nat.digits 10 (k.factorial / 10^(k/4) % 10^300)).count 9 := by
  apply window_ok 500 2000
  decide +kernel

lemma v2_fold (n : ℕ) :
    n/2 + (n/2).factorial.factorization 2 ≤ n.factorial.factorization 2 := by
  have hdiv := Nat.factorial_dvd_factorial (Nat.mul_div_le n 2)
  have hle := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hdiv
  have hf := hle 2
  rw [Nat.factorization_factorial_mul Nat.prime_two,add_comm] at hf
  exact hf

lemma big_twos (k : ℕ) (hk : 500 ≤ k) :
    2^(k/4+300) ∣ k.factorial := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)]
  have h1 := v2_fold k
  have h2 := v2_fold (k/2)
  have h3 := v2_fold (k/2/2)
  omega

lemma remove_tens (k : ℕ) :
    ∃ e u : ℕ, k.factorial = 10^e * u ∧ ¬5 ∣ u := by
  let e := k.factorial.factorization 5
  have h5 : 5^e ∣ k.factorial := Nat.ordProj_dvd _ _
  have he : e ≤ k/4 := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 5) k
  have h2 : 2^e ∣ k.factorial := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)]
    have := v2_fold k
    omega
  have hc : Nat.Coprime (2^e) (5^e) := (show Nat.Coprime 2 5 by decide).pow _ _
  have hd := hc.mul_dvd_of_dvd_of_dvd h2 h5
  rw [← mul_pow, show 2*5=10 by decide] at hd
  obtain ⟨u,hu⟩ := hd
  refine ⟨e,u,hu,?_⟩
  rintro ⟨v,hv⟩
  have hd' : 5^(e+1) ∣ k.factorial := by
    refine ⟨2^e*v,?_⟩
    rw [hu,hv,show (10:ℕ) = 2*5 by decide, mul_pow,pow_succ]
    ring
  have hbad : e+1 ≤ e :=
    ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hd'
  omega

lemma prod_shift (x y m : ℕ) (hx : m ∣ x) :
    ∃ P : ℕ, (x+y).factorial = x.factorial*P ∧ P ≡ y.factorial [MOD m] := by
  induction y with
  | zero => exact ⟨1,by simp, by simp [Nat.ModEq]⟩
  | succ y ih =>
    obtain ⟨P,hp,hq⟩ := ih
    refine ⟨(x+(y+1))*P, ?_, ?_⟩
    · rw [← add_assoc,Nat.factorial_succ,hp]
      ring
    · have h0 : x ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hx
      have h1 : x+(y+1) ≡ y+1 [MOD m] := by simpa using h0.add_right (y+1)
      rw [Nat.factorial_succ]
      exact h1.mul hq

lemma glue (x y e f u v M : ℕ)
    (hx : x.factorial = 10^e*u) (hy : y.factorial = 10^f*v)
    (h : 10^(f+M) ∣ x) :
    ∃ t : ℕ, (x+y).factorial = 10^(e+f)*t ∧ t ≡ u*v [MOD 10^M] := by
  rw [pow_add] at h
  obtain ⟨P,hP,hQ⟩ := prod_shift _ y _ h
  rw [hy] at hQ
  have hdf : 10^f ∣ P := (hQ.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  obtain ⟨w,hw⟩ := hdf
  rw [hw] at hQ
  have eq : w ≡ v [MOD 10^M] := Nat.ModEq.mul_left_cancel' (by positivity) hQ
  refine ⟨u*w,?_,eq.mul_left u⟩
  rw [hP,hx,hw,pow_add]
  ring

lemma compose (M r : ℕ)
    (hr : ∀ d : ℕ, ∃ x e u : ℕ, 10^d ∣ x ∧ x.factorial = 10^e*u ∧ u ≡ r [MOD 5^M])
    (a d : ℕ) :
    ∃ y f v : ℕ, 10^d ∣ y ∧ y.factorial = 10^f*v ∧ v ≡ r^a [MOD 5^M] := by
  induction a with
  | zero => exact ⟨0,0,1,dvd_zero _,by simp,by simp [Nat.ModEq]⟩
  | succ a ih =>
    obtain ⟨y,f,v,yd,hf,hv⟩ := ih
    obtain ⟨x,e,u,xd,he,hu⟩ := hr (f+M+d)
    have x1 : 10^d ∣ x := (Nat.pow_dvd_pow 10 (by omega : d ≤ f+M+d)).trans xd
    have x2 : 10^(f+M) ∣ x := (Nat.pow_dvd_pow 10 (by omega : f+M ≤ f+M+d)).trans xd
    obtain ⟨t,ht,ht'⟩ := glue x y e f u v M he hf x2
    refine ⟨x+y,e+f,t,dvd_add x1 yd,ht,?_⟩
    rw [pow_succ']
    exact (ht'.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) M)).trans (hu.mul hv)

-- A unit residue that recurs on arbitrarily high multiples of ten
-- can be cancelled by a single offset. Otherwise its class disappears.
lemma reset_class (M r : ℕ) :
    ∃ d y : ℕ, ∀ x e u : ℕ, 10^d ∣ x →
      x.factorial = 10^e*u → ¬5 ∣ u → u ≡ r [MOD 5^M] →
      10^M ∣ x+y ∧ ∃ b z : ℕ, (x+y).factorial = 10^b*z ∧ z ≡ 1 [MOD 5^M] := by
  by_cases hr : ∀ d : ℕ, ∃ x e u : ℕ, 10^d ∣ x ∧ x.factorial = 10^e*u ∧ u ≡ r [MOD 5^M]
  · obtain ⟨y,f,v,hy,hf,hv⟩ := compose M r hr ((5^M).totient-1) M
    refine ⟨f+M,y,?_⟩
    intro x e u hx he hu hur
    have hxM : 10^M ∣ x := (Nat.pow_dvd_pow 10 (by omega : M ≤ f+M)).trans hx
    obtain ⟨t,ht,ht'⟩ := glue x y e f u v M he hf hx
    refine ⟨dvd_add hxM hy,e+f,t,ht,?_⟩
    have hc : Nat.Coprime u (5^M) := by
      exact (Nat.Coprime.symm ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hu)).pow_right M
    have hv' := hv.trans (hur.symm.pow ((5^M).totient-1))
    have step := (ht'.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) M)).trans (hv'.mul_left u)
    have hp : 0 < (5^M).totient := Nat.totient_pos.mpr (by positivity)
    rw [← pow_succ', Nat.sub_add_cancel hp] at step
    exact step.trans (Nat.ModEq.pow_totient hc)
  · push Not at hr
    obtain ⟨d,hd⟩ := hr
    refine ⟨d,0,?_⟩
    intro x e u hx he _ hur
    exact False.elim (hd x e u hx he hur)

lemma resetting_period (M : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ a : ℕ, ∃ y : ℕ, y < L ∧
      10^M ∣ L*a+y ∧ ∃ b z : ℕ, (L*a+y).factorial = 10^b*z ∧ z ≡ 1 [MOD 5^M] := by
  classical
  choose d y rule using (fun r : Fin (5^M) => reset_class M r.val)
  let D := ∑ r : Fin (5^M), (d r + y r)
  let L : ℕ := 10^D
  have bound (r : Fin (5^M)) : d r + y r ≤ D :=
    single_le_sum (s:=univ) (f:=fun j => d j+y j) (fun _ _ => Nat.zero_le _) (mem_univ r)
  refine ⟨L,by unfold L; positivity,?_⟩
  intro a
  obtain ⟨e,u,he,hu⟩ := remove_tens (L*a)
  let r : Fin (5^M) := ⟨u%5^M,Nat.mod_lt _ (by positivity)⟩
  have hb := bound r
  have hd : 10^(d r) ∣ L := Nat.pow_dvd_pow 10 (by omega : d r ≤ D)
  have hur : u ≡ r.val [MOD 5^M] := by
    change u%5^M = (u%5^M)%5^M
    rw [Nat.mod_mod]
  have hl : D < L := Nat.lt_pow_self (by decide : (1:ℕ) < 10)
  exact ⟨y r,by omega,rule r (L*a) e u (dvd_mul_of_dvd_left hd _) he hu hur⟩

lemma transfer_window (n b z M k : ℕ) (hn : 10^M ∣ n)
    (hf : n.factorial = 10^b*z) (hz : z ≡ 1 [MOD 5^M])
    (hk : 500 ≤ k) (hM : k/4 + 300 ≤ M) :
    (Nat.digits 10 (k.factorial / 10^(k/4) % 10^300)).count 9 ≤
      (Nat.digits 10 (n+k).factorial).count 9 := by
  let j := k/4+300
  obtain ⟨P,hP,hQ⟩ := prod_shift n k _ hn
  rw [hP,hf,mul_assoc,strip]
  have h5 : z*k.factorial ≡ k.factorial [MOD 5^j] := by
    have he := (hz.of_dvd (Nat.pow_dvd_pow 5 hM)).mul_right k.factorial
    simpa only [one_mul] using he
  have h2 : z*k.factorial ≡ k.factorial [MOD 2^j] := by
    have hw : k.factorial ≡ 0 [MOD 2^j] := Nat.modEq_zero_iff_dvd.mpr (big_twos k hk)
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (big_twos k hk) _)).trans hw.symm
  have h10 := (Nat.modEq_and_modEq_iff_modEq_mul
    ((show Nat.Coprime 2 5 by decide).pow j j)).mp ⟨h2,h5⟩
  rw [← mul_pow,show (2:ℕ)*5=10 by decide] at h10
  have eq := ((hQ.of_dvd (Nat.pow_dvd_pow 10 hM)).mul_left z).trans h10
  have eq' : z * P % (10^(k/4)*10^300) = k.factorial % (10^(k/4)*10^300) := by
    rw [← pow_add]
    exact eq
  have hh := congrArg (· / 10^(k/4)) eq'
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at hh
  rw [← hh]
  exact block _ _ _

-- Beyond the finite certificate we can also transplant whole runs.
-- These two unconditional results do not need either collision estimate.
lemma syndetic_runs :
    ∃ L : ℕ, 0 < L ∧ ∀ a : ℕ, ∃ y : ℕ, y < L ∧
      ∀ k : ℕ, 500 ≤ k → k < 2500 →
      12 ≤ (Nat.digits 10 (L*a+y+k).factorial).count 9 := by
  obtain ⟨L,hL,rule⟩ := resetting_period 925
  refine ⟨L,hL,?_⟩
  intro a
  obtain ⟨y,hy,hn,b,z,hf,hz⟩ := rule a
  refine ⟨y,hy,?_⟩
  intro k hk hk'
  exact (verify_500_2000 k hk hk').trans
    (transfer_window (L*a+y) b z 925 k hn hf hz hk (by omega))

lemma arbitrarily_far_runs :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ i : ℕ, i < 2000 → 12 ≤ (Nat.digits 10 (n+i).factorial).count 9 := by
  obtain ⟨L,hL,H⟩ := syndetic_runs
  intro N
  obtain ⟨y,hy,hr⟩ := H N
  have h : N ≤ L*N := Nat.le_mul_of_pos_left _ hL
  refine ⟨L*N+y+500,by omega,?_⟩
  intro i hi
  rw [add_assoc]
  exact hr (500+i) (by omega) (by omega)

-- The product used in the hypotheses can be evaluated by grouping
-- consecutive factors in fives at each quotient by a power of five.
-- This also proves that the one-digit remainders introduce no extra
-- powers of five, which is needed for the normalization.

lemma group_units (k : ℕ) :
    let A := ∏ i ∈ range k, if 5 ∣ i+1 then 1 else i+1
    k.factorial = 5^(k/5) * (k/5).factorial * A ∧ ¬5 ∣ A := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [prod_range_succ,Nat.factorial_succ,ih.1]
    split
    next hd =>
      have hq : (k+1)/5=k/5+1 := by omega
      rw [mul_one,hq,Nat.factorial_succ,pow_succ]
      constructor
      · conv => lhs; lhs; rw [show k+1=5*(k/5+1) by omega]
        ring
      · exact ih.2
    next hn =>
      have hq : (k+1)/5=k/5 := by omega
      rw [hq]
      constructor
      · ring
      · rw [(show Nat.Prime 5 by decide).dvd_mul]
        exact not_or_intro ih.2 hn

lemma group_levels (n k : ℕ) (hk : k < 5^n) :
    let A := ∏ r ∈ range n, ∏ i ∈ range (k/5^r), if 5 ∣ i+1 then 1 else i+1
    k.factorial = 5^(∑ r ∈ range n, k/5^(r+1)) * A ∧ ¬5 ∣ A := by
  induction n generalizing k with
  | zero => have : k=0 := by simpa using hk
            subst k
            simp
  | succ n ih =>
    have hn : k/5 < 5^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hk
    have h := ih (k/5) hn
    have h₀ := group_units k
    dsimp only at h h₀ ⊢
    rw [prod_range_succ',sum_range_succ']
    simp only [pow_zero, Nat.div_one, pow_succ' (5:ℕ),
      ← Nat.div_div_eq_div_mul, mul_one] at h ⊢
    constructor
    · rw [h₀.1,h.1,pow_add]
      ring
    · rw [(show Nat.Prime 5 by decide).dvd_mul]
      exact not_or_intro h.2 h₀.2

lemma layers (k : ℕ) :
    let n := Nat.log 5 k + 1
    let P := ∏ r ∈ range n, ∏ i ∈ range (k/5^r), if 5 ∣ i+1 then 1 else i+1
    k.factorial.factorization 5 = ∑ r ∈ range n, k/5^(r+1) ∧
      5^(k.factorial.factorization 5) * P = k.factorial := by
  intro n P
  have h := group_levels n k (Nat.lt_pow_succ_log_self (by decide) _)
  have hn : P ≠ 0 := fun h0 => h.2 (show 5 ∣ P by rw [h0];exact dvd_zero _)
  have h1 : k.factorial.factorization 5 = ∑ r ∈ range n, k/5^(r+1) := by
    rw [h.1,Nat.factorization_mul (by positivity) hn,Finsupp.add_apply,
      Nat.factorization_pow_self (by decide),Nat.factorization_eq_zero_of_not_dvd h.2,add_zero]
  exact ⟨h1,by rw [h1]; exact h.1.symm⟩

lemma four_terms (t : ℕ) :
    (5*t+1)*(5*t+2)*(5*t+3)*(5*t+4) =
      2*(let b := t*(t+1)/2; 12+250*b*(5*b+1)) := by
  let b := t*(t+1)/2
  have h : t*(t+1) = 2*b := (Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd).symm
  calc
    _ = 24 + 250*(t*(t+1)) + 625*(t*(t+1))^2 := by ring
    _ = 2*(12+250*b*(5*b+1)) := by rw [h]; ring

lemma whole_groups (n : ℕ) :
    (∏ i ∈ range (5*n), if 5 ∣ i+1 then 1 else i+1) =
      2^n * ∏ t ∈ range n, (let b := t*(t+1)/2; 12+250*b*(5*b+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,prod_range_add,ih,pow_succ]
    have h : (∏ i ∈ range 5, if 5 ∣ 5*n+i+1 then 1 else 5*n+i+1) =
        2*(let b := n*(n+1)/2; 12+250*b*(5*b+1)) := by
      rw [← four_terms]
      norm_num [prod_range_succ,show ¬5 ∣ 5*n+1 by omega,show ¬5 ∣ 5*n+2 by omega,
        show ¬5 ∣ 5*n+3 by omega,show ¬5 ∣ 5*n+4 by omega,show 5 ∣ 5*n+5 by omega]
    rw [h,prod_range_succ]
    ring

lemma regroup (j : ℕ) :
    let F := fun j : ℕ =>
    (∏ t ∈ range (j/5), let b := t*(t+1)/2; 12+250*b*(5*b+1)) *
    ∏ i ∈ range (j%5), (5*(j/5)+i+1)
    (∏ i ∈ range j, if 5 ∣ i+1 then 1 else i+1) = 2^(j/5)*F j := by
  intro F
  have hj : 5*(j/5)+j%5=j := by omega
  conv => lhs; enter [1,1]; rw [← hj]
  rw [prod_range_add,whole_groups,mul_assoc]
  unfold F
  congr 2
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [if_neg (show ¬5 ∣ 5*(j/5)+i+1 by omega)]

lemma many_twos (k : ℕ) :
    ∃ X : ℕ, k.factorial = 10^(k.factorial.factorization 5) * (2^(k/2)*X) := by
  let e := k.factorial.factorization 5
  have he : e ≤ k/4 := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 5) k
  have h2 : 2^(e+k/2) ∣ k.factorial := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)]
    have := v2_fold k
    have := v2_fold (k/2)
    omega
  have hc : Nat.Coprime (5^e) (2^(e+k/2)) := (show Nat.Coprime 5 2 by decide).pow _ _
  obtain ⟨X,hX⟩ := hc.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd _ _) h2
  refine ⟨X,?_⟩
  rw [show (10:ℕ)=5*2 by decide,mul_pow,← mul_assoc]
  rw [pow_add,← mul_assoc (5^e)] at hX
  exact hX

lemma inv_two (m : ℕ) :
    2*((5^m+1)/2) ≡ 1 [MOD 5^m] := by
  have h : 5^m % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hd : 2 ∣ 5^m+1 := by omega
  rw [Nat.mul_div_cancel' hd]
  simpa only [mul_one] using (Nat.ModEq.modulus_mul_add (m:=5^m) (a:=1) (b:=1))

lemma scaled_layers (k : ℕ) :
    let F := fun j : ℕ =>
    (∏ t ∈ range (j/5), let b := t*(t+1)/2; 12+250*b*(5*b+1)) *
    ∏ i ∈ range (j%5), (5*(j/5)+i+1)
    k.factorial = 10^(k.factorial.factorization 5) *
      ∏ r ∈ range (Nat.log 5 k + 1), F (k/5^r) := by
  intro F
  have h := (layers k).2
  have hr (j : ℕ) : (∏ i ∈ range j, if 5 ∣ i+1 then 1 else i+1) = 2^(j/5)*F j :=
    regroup j
  simp_rw [hr,prod_mul_distrib,prod_pow_eq_pow_sum,Nat.div_div_eq_div_mul,← pow_succ] at h
  rw [← (layers k).1,← mul_assoc,← mul_pow] at h
  exact h.symm

lemma seed_eq (k m X : ℕ)
    (h : k.factorial = 10^(k.factorial.factorization 5) * (2^m*X)) :
    let F := fun j : ℕ =>
    (∏ t ∈ range (j/5), let b := t*(t+1)/2; 12+250*b*(5*b+1)) *
    ∏ i ∈ range (j%5), (5*(j/5)+i+1)
    let c := (5^m+1)/2
    let w := (c^m * ∏ r ∈ range (Nat.log 5 k + 1), F (k/5^r)) % 5^m
    X ≡ w [MOD 5^m] := by
  intro F c w
  have hp : (∏ r ∈ range (Nat.log 5 k + 1), F (k/5^r)) = 2^m*X := by
    apply Nat.mul_left_cancel (n:=10^(k.factorial.factorization 5)) (by positivity)
    exact (scaled_layers k).symm.trans h
  have hi := ((inv_two m).pow m).mul_right X
  rw [mul_pow,one_pow,one_mul,mul_comm (2^m), mul_assoc] at hi
  unfold w
  rw [hp]
  change X%5^m = _ % (5^m) % (5^m)
  rw [Nat.mod_mod]
  exact hi.symm

lemma residue_level (m j X w : ℕ) (h : X ≡ w [MOD 5^m]) (hj : j ≤ m) :
    (2^m*X) % 10^j = 2^j*((2^(m-j)*w)%5^j) := by
  have hm := (h.of_dvd (Nat.pow_dvd_pow 5 hj)).mul_left (2^(m-j))
  change (2^(m-j)*X)%5^j = (2^(m-j)*w)%5^j at hm
  rw [← hm,← Nat.mul_mod_mul_left,← mul_assoc,← pow_add,Nat.add_sub_of_le hj,
    ← mul_pow, show (2:ℕ)*5 = 10 by decide]

lemma link_level (m j X w : ℕ) (h : X ≡ w [MOD 5^m]) (hj : j < m) :
    let r := fun i : ℕ => (2^(m-i)*w)%5^i
    2*r (j+1) = r j + 5^j * (2^m*X/10^j%10) := by
  intro r
  have h1 := residue_level m j X w h hj.le
  have h2 := residue_level m (j+1) X w h hj
  rw [Nat.mod_pow_succ, h1,pow_succ,show (10:ℕ)=2*5 by decide, mul_pow] at h2
  apply Nat.mul_left_cancel (n:=2^j) (by positivity)
  change 2^j * (2 * ((2^(m-(j+1))*w)%5^(j+1))) =
    2^j * (((2^(m-j)*w)%5^j) + 5^j * (2^m*X/10^j%10))
  rw [← mul_assoc,← h2,mul_add]
  simp only [show (10:ℕ)^j=2^j*5^j by rw [← mul_pow]; rfl,show (2:ℕ)*5 = 10 by decide,mul_assoc]

lemma read_one (j x y d : ℕ) (h : 2*y = x + 5^j*d) (hx : x < 5^j) :
    d = 2*(y / 5^j) + x%2 := by
  have h0 : 2*y/5^j = d := by
    rw [h, Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx, zero_add]
  have h1 : d/2 = y / 5^j := by
    rw [← h0,Nat.div_div_eq_div_mul,mul_comm (5^j), Nat.mul_div_mul_left _ _ (by decide)]
  have h2 : 5^j % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h3 : (5^j*d)%2=d%2 := by rw [Nat.mul_mod,h2,one_mul,Nat.mod_mod]
  omega

lemma read_word (m X w : ℕ) (h : X ≡ w [MOD 5^m]) :
    let r := fun i : ℕ => (2^(m-i)*w)%5^i
    ∀ j < m, (2^m*X / 10^j)%10 = 2*(r (j+1)/5^j) + r j%2 := by
  intro r j hj
  exact read_one j (r j) (r (j+1)) _ (link_level m j X w h hj) (Nat.mod_lt _ (by positivity))

lemma digit_count (n m : ℕ) :
    (∑ i ∈ range m, if (n / 10^i)%10 = 9 then 1 else 0) +
    (Nat.digits 10 (n / 10^m)).count 9 = (Nat.digits 10 n).count 9 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [first_step (n / 10^m), Nat.div_div_eq_div_mul,← pow_succ] at ih
    rw [sum_range_succ]
    omega

lemma digit_recovery (C : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ m z a, C m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0) (m X w : ℕ) (h : X ≡ w [MOD 5^m]) :
    (m:ℤ) + C m w 4 - 5*D m w 4 =
      10*∑ j ∈ range m, if (2^m*X / 10^j)%10 = 9 then (1:ℤ) else 0 := by
  rw [hc,hd,mul_sum,mul_sum,show (m:ℤ) = ∑ _ ∈ range m, (1:ℤ) by simp,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have he := read_word m X w h j (mem_range.mp hj)
  change 2^m*X / 10^j % 10 =
    2*((2^(m-(j+1))*w % 5^(j+1))/5^j) + 2^(m-j)*w % 5^j % 2 at he
  split_ifs <;> omega

lemma prefix_mono (C : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ m z a, C m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1) (n m t v w : ℕ)
    (h : m ≤ t)
    (hv : ∃ X : ℕ, n = 2^m*X ∧ X ≡ v [MOD 5^m])
    (hw : ∃ Y : ℕ, n = 2^t*Y ∧ Y ≡ w [MOD 5^t]) :
    (m:ℤ) + C m v 4 ≤ (t:ℤ) + C t w 4 := by
  have hp (l z : ℕ) (hl : ∃ X : ℕ, n=2^l*X ∧ X ≡ z [MOD 5^l]) :
      (l:ℤ) + C l z 4 =
      ∑ j ∈ range l, if (n/10^j%10)/2=4 then (5:ℤ) else 0 := by
    obtain ⟨X,he,hX⟩ := hl
    rw [hc,show (l:ℤ) = ∑ _ ∈ range l, (1:ℤ) by simp,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hr := read_word l X z hX j (mem_range.mp hj)
    change 2^l*X / 10^j % 10 =
      2*((2^(l-(j+1))*z % 5^(j+1))/5^j) + 2^(l-j)*z % 5^j % 2 at hr
    rw [he]
    split_ifs <;> omega
  rw [hp m v hv, hp t w hw]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; split <;> norm_num)

lemma enough (m n : ℕ) (hc : ℤ) (hd : ℤ)
    (h1 : -(m:ℤ) ≤ 3*hc) (h2 : 15*hd ≤ (n:ℤ))
    (hm : 2*n ≤ 3*m)
    (hw : 2500 ≤ 3*m) :
    110 < (m:ℤ)+hc-5*hd := by omega

lemma quadratic (m : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ a ∈ range 5, (∑ i ∈ range m, f i a)^2) =
    ∑ i ∈ range m, ∑ j ∈ range m, ∑ a ∈ range 5, f i a*f j a := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma centered_dot (x y : ℕ) (hx : x ∈ range 5) (hy : y ∈ range 5) :
    (∑ a ∈ range 5, (if x=a then (4:ℤ) else -1) * (if y=a then 4 else -1)) =
      25*(if x=y then (1:ℤ) else 0) - 5 := by
  have h (a : ℕ) : (if x=a then (4:ℤ) else -1) * (if y=a then 4 else -1) =
      (if x=a then (if y=a then 25 else 0) else 0) - (if x=a then 5 else 0) -
      (if y=a then 5 else 0) + 1 := by split_ifs <;> decide
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_ite_eq,if_pos hx,
    sum_ite_eq,if_pos hx,sum_ite_eq,if_pos hy,sum_const,card_range]
  by_cases he : x=y
  · subst x; norm_num
  · simp [he,Ne.symm he]

lemma signed_dot (x y : ℕ) (hx : x ∈ range 5) (u v : ℤ) :
    (∑ a ∈ range 5, (if x=a then u else 0) * (if y=a then v else 0)) =
      if x=y then u*v else 0 := by
  simp_rw [ite_mul,zero_mul]
  rw [sum_ite_eq,if_pos hx]
  by_cases he : x=y
  · subst x; simp
  · simp [he,Ne.symm he]

lemma centered_pairs (m : ℕ) (b : ℕ → ℕ) (hb : ∀ i, b i ∈ range 5) :
    (∑ a ∈ range 5, (∑ i ∈ range m, if b i=a then (4:ℤ) else -1)^2) =
      25*(∑ i ∈ range m, ∑ j ∈ range m, if b i=b j then (1:ℤ) else 0) - 5*(m:ℤ)^2 := by
  rw [quadratic m (fun i a => if b i=a then 4 else -1)]
  simp_rw [centered_dot _ _ (hb _) (hb _),sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  ring

lemma signed_pairs (m : ℕ) (b : ℕ → ℕ) (hb : ∀ i, b i ∈ range 5) (s : ℕ → ℤ) :
    (∑ a ∈ range 5, (∑ i ∈ range m, if b i=a then s i else 0)^2) =
      ∑ i ∈ range m, ∑ j ∈ range m, if b i=b j then s i*s j else 0 := by
  rw [quadratic m (fun i a => if b i=a then s i else 0)]
  simp_rw [signed_dot _ _ (hb _)]

lemma bin_range (m w j : ℕ) : (2^(m-(j+1))*w % 5^(j+1))/5^j ∈ range 5 := by
  rw [mem_range,Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
  exact Nat.mod_lt _ (by positivity)

lemma C_bound (C : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ m z a, C m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1) (m w : ℕ)
    (h : let b := fun j : ℕ => (2^(m-(j+1))*w % 5^(j+1))/5^j
         225 * (∑ i ∈ range m, ∑ j ∈ range m, if b i=b j then (1:ℤ) else 0) ≤ 46 * (m:ℤ)^2) :
    -(m:ℤ) ≤ 3 * C m w 4 := by
  have h4 : C m w 4 ^ 2 ≤ ∑ a ∈ range 5, (C m w a)^2 :=
    single_le_sum (f:=fun a => (C m w a)^2) (fun _ _ => sq_nonneg _) (by decide : 4 ∈ range 5)
  have hq : 9 * (C m w 4)^2 ≤ (m:ℤ)^2 := by
    conv at h4 => rhs; simp only [hc]
    rw [centered_pairs _ _ (bin_range m w)] at h4
    dsimp only at h
    linarith only [h4,h]
  by_contra! hn
  have hm : (0:ℤ) ≤ m := by positivity
  nlinarith only [hq,sq_nonneg (C m w 4),mul_neg_of_neg_of_pos
    (show 3*C m w 4 + m < 0 by linarith) (show 0 < (m:ℤ)-3*C m w 4 by linarith)]

lemma D_bound (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0) (m w : ℕ)
    (h : let b := fun j : ℕ => (2^(m-(j+1))*w % 5^(j+1))/5^j
         let s := fun j : ℕ => if (2^(m-j)*w % 5^j)%2 = 0 then (1:ℤ) else -1
         225 * (∑ i ∈ range m, ∑ j ∈ range m, if b i=b j then s i*s j else 0) ≤ (m:ℤ)^2) :
    15 * D m w 4 ≤ (m:ℤ) := by
  have h4 : D m w 4 ^ 2 ≤ ∑ a ∈ range 5, (D m w a)^2 :=
    single_le_sum (f:=fun a => (D m w a)^2) (fun _ _ => sq_nonneg _) (by decide : 4 ∈ range 5)
  have hm : (0:ℤ) ≤ m := by positivity
  have hq : 225 * (D m w 4)^2 ≤ (m:ℤ)^2 := by
    conv at h4 => rhs; simp only [hd]
    rw [signed_pairs _ _ (bin_range m w) (fun j => if (2^(m-j)*w % 5^j)%2 = 0 then 1 else -1)] at h4
    exact (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℤ) ≤ 225)).trans h
  by_contra! hn
  nlinarith only [hq,mul_pos (show 0 < 15*D m w 4 - m by linarith)
    (show 0 < 15*D m w 4 + m by linarith)]

-- Quantitative information on the remaining estimates. Splitting a
-- uniform seed z into z/5^m and 2*z modulo 5^m produces a uniform pair.
-- For the signed statistic the mixed term need not vanish. Summing
-- alternating signs on the shorter periods bounds it by a geometric sum.

lemma split_period (d n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (d*n), f i) = ∑ x ∈ range d, ∑ y ∈ range n, f (x+d*y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ, sum_add_distrib]
    apply congrArg (_ + ·)
    exact sum_congr rfl (fun i _ => by rw [add_comm])

lemma permute_double (m : ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ range (5^m), f (2*x%5^m)) = ∑ x ∈ range (5^m), f x := by
  have h0 : 0 < 5^m := by positivity
  let a := (5^m+1)/2
  have left (x : ℕ) (hx : x ∈ range (5^m)) : a*(2*x%5^m)%5^m = x := by
    have h : a*(2*x%5^m) ≡ x [MOD 5^m] := by
      refine ((Nat.mod_modEq _ _).mul_left a).trans ?_
      rw [← mul_assoc,mul_comm a]
      simpa only [one_mul] using (inv_two m).mul_right x
    exact ((Nat.mod_modEq _ _).trans h).eq_of_lt_of_lt (Nat.mod_lt _ h0) (mem_range.mp hx)
  have right (x : ℕ) (hx : x ∈ range (5^m)) : 2*(a*x%5^m)%5^m = x := by
    have h : 2*(a*x%5^m) ≡ x [MOD 5^m] := by
      refine ((Nat.mod_modEq _ _).mul_left 2).trans ?_
      rw [← mul_assoc]
      simpa only [one_mul] using (inv_two m).mul_right x
    exact ((Nat.mod_modEq _ _).trans h).eq_of_lt_of_lt (Nat.mod_lt _ h0) (mem_range.mp hx)
  exact sum_bij' (fun x _ => 2*x%5^m) (fun x _ => a*x%5^m)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ h0))
    (fun x _ => mem_range.mpr (Nat.mod_lt _ h0)) left right (fun _ _ => rfl)

lemma project_five (m : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ z ∈ range (5^(m+1)), f (2*z%5^m) (z/5^m)) =
      ∑ x ∈ range (5^m), ∑ a ∈ range 5, f x a := by
  rw [pow_succ,split_period,← permute_double m (fun x => ∑ a ∈ range 5, f x a)]
  refine sum_congr rfl fun x hx => sum_congr rfl fun a _ => ?_
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (mem_range.mp hx),zero_add]
  have he : x+5^m*a ≡ x [MOD 5^m] := by rw [add_comm]; exact Nat.ModEq.modulus_mul_add
  rw [show 2*(x+5^m*a)%5^m = 2*x%5^m from he.mul_left 2]

lemma project_lower (m x j : ℕ) (hj : j ≤ m) :
    2^(m+1-j)*x % 5^j = 2^(m-j)*(2*x % 5^m) % 5^j := by
  rw [show m+1-j=m-j+1 by omega,pow_succ,mul_assoc]
  exact (((Nat.mod_modEq _ _).of_dvd (Nat.pow_dvd_pow 5 hj)).mul_left _).symm

lemma update_C (C : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ m z a, C m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1)
    (m z a : ℕ) (hz : z < 5^(m+1)) :
    C (m+1) z a = C m (2*z%5^m) a + (if z/5^m = a then 4 else -1) := by
  rw [hc, hc m, sum_range_succ]
  simp only [Nat.sub_self,pow_zero,one_mul,Nat.mod_eq_of_lt hz]
  refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
  rw [project_lower m z (j+1) (mem_range.mp hj)]

lemma update_D (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0)
    (m z a : ℕ) (hz : z < 5^(m+1)) :
    D (m+1) z a = D m (2*z%5^m) a +
      (if z/5^m = a then (if (2*z%5^m)%2=0 then 1 else -1) else 0) := by
  rw [hd, hd m, sum_range_succ]
  simp only [Nat.sub_self,pow_zero,one_mul,Nat.mod_eq_of_lt hz,
    show m+1-m=1 by omega,pow_one]
  refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
  rw [project_lower m z (j+1) (mem_range.mp hj),project_lower m z j (mem_range.mp hj).le]

lemma total_D (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0) (m z : ℕ) :
    (∑ a ∈ range 5, D m z a) = ∑ j ∈ range m,
      if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1 := by
  simp_rw [hd]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h : (2^(m-(j+1))*z % 5^(j+1))/5^j ∈ range 5 := by
    rw [mem_range,Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  rw [sum_ite_eq, if_pos h]

lemma add_C (a : ℕ) (ha : a ∈ range 5) (x : ℤ) :
    (∑ q ∈ range 5, (x+(if q=a then 4 else -1))^2) = 5*x^2+20 := by
  have e (q : ℕ) : (x+(if q=a then 4 else -1))^2 =
      (x-1)^2 + if q=a then 10*x+15 else 0 := by split <;> ring
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq',if_pos ha,sum_const,card_range,nsmul_eq_mul]
  norm_num
  ring

lemma add_D (a : ℕ) (ha : a ∈ range 5) (x s : ℤ) (hs : s^2=1) :
    (∑ q ∈ range 5, (x+(if q=a then s else 0))^2) = 5*x^2+2*s*x+1 := by
  have e (q : ℕ) : (x+(if q=a then s else 0))^2 =
      x^2 + if q=a then 2*s*x+1 else 0 := by
    split
    · linear_combination hs
    · ring
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq',if_pos ha,sum_const,card_range,nsmul_eq_mul]
  norm_num
  ring

lemma step_C (C : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ m z a, C m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1) (m : ℕ) :
    (∑ z ∈ range (5^(m+1)), ∑ a ∈ range 5, (C (m+1) z a)^2) =
      5*(∑ x ∈ range (5^m), ∑ a ∈ range 5, (C m x a)^2) + 100*(5:ℤ)^m := by
  let f (x q : ℕ) := ∑ a ∈ range 5, (C m x a+(if q=a then 4 else -1))^2
  have h : (∑ z ∈ range (5^(m+1)), ∑ a ∈ range 5, (C (m+1) z a)^2) =
      ∑ x ∈ range (5^m), ∑ q ∈ range 5, f x q := by
    rw [← project_five m f]
    refine sum_congr rfl fun z hz => sum_congr rfl fun a _ => ?_
    rw [update_C C hc m z a (mem_range.mp hz)]
  have hp (x : ℕ) : (∑ q ∈ range 5, f x q) =
      5*(∑ a ∈ range 5, (C m x a)^2) + 100 := by
    unfold f
    rw [sum_comm]
    trans ∑ a ∈ range 5, (5*(C m x a)^2+20)
    · exact sum_congr rfl fun a ha => add_C a ha _
    rw [sum_add_distrib, ← mul_sum, sum_const,card_range,nsmul_eq_mul]
    norm_num
  rw [h]
  simp_rw [hp]
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

lemma step_D (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0) (m : ℕ) :
    (∑ z ∈ range (5^(m+1)), ∑ a ∈ range 5, (D (m+1) z a)^2) =
      5*(∑ x ∈ range (5^m), ∑ a ∈ range 5, (D m x a)^2) + 5*(5:ℤ)^m +
      2*(∑ x ∈ range (5^m), (if x%2=0 then (1:ℤ) else -1)*(∑ a ∈ range 5, D m x a)) := by
  let s (x : ℕ) : ℤ := if x%2=0 then 1 else -1
  let f (x q : ℕ) := ∑ a ∈ range 5, (D m x a+(if q=a then s x else 0))^2
  have h : (∑ z ∈ range (5^(m+1)), ∑ a ∈ range 5, (D (m+1) z a)^2) =
      ∑ x ∈ range (5^m), ∑ q ∈ range 5, f x q := by
    rw [← project_five m f]
    refine sum_congr rfl fun z hz => sum_congr rfl fun a _ => ?_
    rw [update_D D hd m z a (mem_range.mp hz)]
  have hp (x : ℕ) : (∑ q ∈ range 5, f x q) =
      5*(∑ a ∈ range 5, (D m x a)^2) + 5 + 2*(s x * ∑ a ∈ range 5, D m x a) := by
    unfold f
    rw [sum_comm]
    trans ∑ a ∈ range 5, (5*(D m x a)^2+2*s x*D m x a+1)
    · exact sum_congr rfl fun a ha => add_D a ha _ _ (by unfold s;split <;> norm_num)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  rw [h]
  simp_rw [hp]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  unfold s
  ring

lemma alt_unit (x d n : ℕ) (hd : d%2=1) :
    |∑ y ∈ range n, (if (x+d*y)%2=0 then (1:ℤ) else -1)| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => rw [sum_range_one]; split <;> norm_num
    | k+2 =>
      have he : x+d*(k+1) = x+d*k+d := by ring
      rw [sum_range_succ,sum_range_succ,he]
      have h := ih k (by omega)
      by_cases hx : (x+d*k)%2=0
      · rw [if_pos hx,if_neg (by omega)]
        simpa only [add_neg_cancel_right] using h
      · rw [if_neg hx,if_pos (by omega)]
        simpa only [neg_add_cancel_right] using h

lemma alt_bound (m j : ℕ) (hj : j ≤ m) :
    |∑ x ∈ range (5^m), (if x%2=0 then (1:ℤ) else -1) *
      (if (2^(m-j)*x % 5^j)%2=0 then (1:ℤ) else -1)| ≤ (5:ℤ)^j := by
  have he : 5^m = 5^j * 5^(m-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
  rw [he, split_period]
  apply le_trans (abs_sum_le_sum_abs _ _)
  trans ∑ _ ∈ range (5^j), (1:ℤ)
  · apply sum_le_sum
    intro x _
    have hh (y : ℕ) : 2^(m-j)*(x+5^j*y)%5^j = 2^(m-j)*x%5^j :=
      Nat.ModEq.mul_left _ (show x+5^j*y ≡ x [MOD 5^j] by rw [add_comm];exact Nat.ModEq.modulus_mul_add)
    simp_rw [hh]
    rw [← sum_mul]
    have ho : 5^j%2=1 := by rw [Nat.pow_mod];norm_num
    have hc := alt_unit x (5^j) (5^(m-j)) ho
    rw [abs_mul]
    split <;> simpa using hc
  · simp

lemma total_cross (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0) (m : ℕ) :
    2*|∑ x ∈ range (5^m), (if x%2=0 then (1:ℤ) else -1)*(∑ a ∈ range 5, D m x a)| ≤
      (5:ℤ)^m := by
  have geom (n : ℕ) : 2*(∑ j ∈ range n, (5:ℤ)^j) ≤ (5:ℤ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith [show (0:ℤ) ≤ 5^n by positivity]
  simp_rw [total_D D hd]
  have expand (x : ℕ) : (if x%2=0 then (1:ℤ) else -1) * (∑ j ∈ range m,
      if (2^(m-j)*x % 5^j)%2=0 then (1:ℤ) else -1) =
      ∑ j ∈ range m, (if x%2=0 then (1:ℤ) else -1) *
        (if (2^(m-j)*x % 5^j)%2=0 then (1:ℤ) else -1) := by rw [mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  exact le_trans (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj =>
    alt_bound m j (mem_range.mp hj).le))) (by norm_num : (0:ℤ) ≤ 2)) (geom m)

lemma mean_C (C : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ m z a, C m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1) (m : ℕ) :
    (∑ z ∈ range (5^m), ∑ a ∈ range 5, (C m z a)^2) = 20*m*(5:ℤ)^m := by
  induction m with
  | zero => simp [hc]
  | succ m ih =>
    rw [step_C C hc,ih,pow_succ]
    push_cast
    ring

lemma mean_D (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0) (m : ℕ) :
    5*(∑ z ∈ range (5^m), ∑ a ∈ range 5, (D m z a)^2) ≤ 6*m*(5:ℤ)^m := by
  induction m with
  | zero => simp [hd]
  | succ m ih =>
    rw [step_D D hd,pow_succ]
    push_cast
    have h := total_cross D hd m
    have h' := mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 2) |>.trans h
    linarith only [ih,h']

lemma mean_D_lower (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0) (m : ℕ) :
    5*(∑ z ∈ range (5^m), ∑ a ∈ range 5, (D m z a)^2) ≥ 4*m*(5:ℤ)^m := by
  induction m with
  | zero => simp [hd]
  | succ m ih =>
    rw [step_D D hd,pow_succ]
    push_cast
    have h := total_cross D hd m
    have h' := mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 2) |>.trans h
    linarith only [ih,h']

lemma exceptional {m c : ℕ} (E : ℕ → ℤ) (hE : ∀ w, 0 ≤ E w)
    (hmean : ∑ w ∈ range (5^m), E w ≤ c * (m:ℤ) * 5^m)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ w, P w → (m:ℤ)^2 ≤ E w) :
    m * ((range (5^m)).filter P).card ≤ c * 5^m := by
  by_cases hm : m = 0
  · subst m; simp
  let B := (range (5^m)).filter P
  have hsub : B ⊆ range (5^m) := filter_subset _ _
  have ha : ((m:ℤ) * B.card) * m ≤ (c*(5:ℤ)^m) * m := calc
    _ = ∑ _w ∈ B, (m:ℤ)^2 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ w ∈ B, E w := sum_le_sum (fun w hw => hP w (mem_filter.mp hw).2)
    _ ≤ ∑ w ∈ range (5^m), E w := sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hE z)
    _ ≤ c * (m:ℤ) * 5^m := hmean
    _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right ha (show (0:ℤ) < m by omega))

-- These proportions are for the entire residue space. The two hypotheses
-- ask for escape from the respective exceptional sets by a particular orbit.
lemma exceptional_pairs (m : ℕ) :
    let b := fun w j : ℕ => (2^(m-(j+1))*w % 5^(j+1))/5^j
    let s := fun w j : ℕ => if (2^(m-j)*w % 5^j)%2 = 0 then (1:ℤ) else -1
    m * ((range (5^m)).filter fun w =>
      46 * (m:ℤ)^2 < 225 * ∑ i ∈ range m, ∑ j ∈ range m,
        if b w i=b w j then (1:ℤ) else 0).card ≤ 180 * 5^m ∧
    m * ((range (5^m)).filter fun w =>
      (m:ℤ)^2 < 225 * ∑ i ∈ range m, ∑ j ∈ range m,
        if b w i=b w j then s w i*s w j else 0).card ≤ 270 * 5^m := by
  intro b s
  let C := fun t z a : ℕ => ∑ j ∈ range t,
      if (2^(t-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1
  let D := fun t z a : ℕ => ∑ j ∈ range t,
      if (2^(t-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(t-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0
  constructor
  · apply exceptional (fun w => 9*∑ a ∈ range 5, (C m w a)^2)
    · intro w; positivity
    · rw [← mul_sum,mean_C C (fun _ _ _ => rfl)]
      push_cast
      exact le_of_eq (by ring)
    · intro w hw
      change (m:ℤ)^2 ≤ 9 * ∑ a ∈ range 5, (∑ i ∈ range m, if b w i=a then (4:ℤ) else -1)^2
      rw [centered_pairs m (b w) (bin_range m w)]
      linarith only [hw]
  · apply exceptional (fun w => 225*∑ a ∈ range 5, (D m w a)^2)
    · intro w; positivity
    · rw [← mul_sum]
      push_cast
      linarith only [mean_D D (fun _ _ _ => rfl) m]
    · intro w hw
      change (m:ℤ)^2 ≤ 225 * ∑ a ∈ range 5, (∑ i ∈ range m, if b w i=a then s w i else 0)^2
      rw [signed_pairs m (b w) (bin_range m w) (s w)]
      exact hw.le

lemma precision (k : ℕ) (hk : 2500 ≤ k) :
    1250 ≤ min (k/2) (256*Nat.log 2 k) := by
  have hlog : 10 ≤ Nat.log 2 k :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  omega

lemma polynomial_size {k m : ℕ} (hk : 2500 ≤ k) (h : m ≤ min (k/2) (256*Nat.log 2 k)) :
    5^m ≤ k^768 := by
  calc
    5^m ≤ ((2:ℕ)^3)^(256*Nat.log 2 k) :=
      (Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (2^Nat.log 2 k)^768 := by rw [← pow_mul, ← pow_mul];congr 1; ring
    _ ≤ _ := by
      have hA (n : ℕ) : (2^Nat.log 2 k)^n ≤ k^n :=
        Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : k ≠ 0)) n
      exact hA 768

lemma from_scales
    (C : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ m z a, C m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ m z a, D m z a = ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0)
    (m t X Y v w : ℕ) (hv : X ≡ v [MOD 5^m]) (hw : Y ≡ w [MOD 5^t])
    (he : 2^m*X = 2^t*Y) (hmt : m ≤ t) (hlo : 2500 ≤ 3*m)
    (hhi : 2*t ≤ 3*m)
    (hC : -(m:ℤ) ≤ 3*C m v 4) (hD : 15*D t w 4 ≤ (t:ℤ)) :
    12 ≤ (Nat.digits 10 (2^t*Y)).count 9 := by
  have hs := enough m t _ _ hC hD hhi hlo
  have hp := prefix_mono C hc (2^t*Y) m t v w hmt ⟨X,he.symm,hv⟩ ⟨Y,rfl,hw⟩
  have hn : 110 < (t:ℤ)+C t w 4-5*D t w 4 := by omega
  rw [digit_recovery C hc D hd t Y w hw] at hn
  have hx : (∑ j ∈ range t, if (2^t*Y / 10^j)%10 = 9 then (1:ℤ) else 0) =
      ↑(∑ j ∈ range t, if (2^t*Y / 10^j)%10 = 9 then (1:ℕ) else 0) := by
    push_cast
    rfl
  rw [hx] at hn
  have h := digit_count (2^t*Y) t
  omega

set_option maxHeartbeats 650000 in
lemma long_range (hA : H1) (hB : H2) (k : ℕ) (hk : 2500 ≤ k) :
    12 ≤ (Nat.digits 10 k.factorial).count 9 := by
  let C := fun m z a : ℕ => ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then (4:ℤ) else -1
  let D := fun m z a : ℕ => ∑ j ∈ range m,
      if (2^(m-(j+1))*z % 5^(j+1))/5^j = a then
        (if (2^(m-j)*z % 5^j)%2 = 0 then (1:ℤ) else -1) else 0
  let F := fun j : ℕ =>
    (∏ t ∈ range (j/5), let b := t*(t+1)/2; 12+250*b*(5*b+1)) *
    ∏ i ∈ range (j%5), (5*(j/5)+i+1)
  let seed := fun m : ℕ =>
    let c := (5^m+1)/2
    (c^m * ∏ r ∈ range (Nat.log 5 k + 1), F (k/5^r)) % 5^m
  obtain ⟨m,hm,hm',ha⟩ := hA k hk
  obtain ⟨t,ht,ht',hb⟩ := hB k hk
  have hprec := precision k hk
  have hC := C_bound C (fun _ _ _ => rfl) m (seed m) ha
  have hD := D_bound D (fun _ _ _ => rfl) t (seed t) hb
  obtain ⟨Z,hZ⟩ := many_twos k
  let X := 2^(k/2-m)*Z
  let Y := 2^(k/2-t)*Z
  have h1 : 2^m*X = 2^(k/2)*Z := by
    unfold X
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : m ≤ k/2)]
  have h2 : 2^t*Y = 2^(k/2)*Z := by
    unfold Y
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : t ≤ k/2)]
  have hv : X ≡ seed m [MOD 5^m] := seed_eq k m X (by rw [h1]; exact hZ)
  have hw : Y ≡ seed t [MOD 5^t] := seed_eq k t Y (by rw [h2]; exact hZ)
  rw [hZ,strip,← h2]
  exact from_scales C (fun _ _ _ => rfl) D (fun _ _ _ => rfl) m t X Y (seed m) (seed t)
    hv hw (h1.trans h2.symm) (by omega) (by omega) (by omega) hC hD

theorem main : H1 → H2 → OMA.R_oeis_a072220_R1.H2 := by
  intro hA hB k hk
  have h : 12 ≤ (Nat.digits 10 k.factorial).count 9 := by
    by_cases hc : k < 2500
    · exact (verify_500_2000 k hk hc).trans (block _ _ _)
    · exact long_range hA hB k (by omega)
  omega

end OMA.R_oeis_a072220_R1_H2_R1

