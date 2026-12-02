import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-! A uniform density-zero bound for the exceptions in OEIS A329203. -/

namespace PrimeRemainderSieve

def Exceptional (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 < m → m*m < n → ¬ (n % m^2).Prime

/-- The nonprime residues for the test with modulus `p²`. -/
def allowed (p : Nat.Primes) : Finset ℕ :=
  (Finset.range (p.val^2)).filter fun j => ¬ j.Prime

def period (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val^2
def capacity (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, (allowed p).card

lemma period_pos (s : Finset Nat.Primes) : 0 < period s :=
  Finset.prod_pos fun p _ => pow_pos p.prop.pos _

lemma parts (p : Nat.Primes) : (allowed p).card + (p.val^2).primeCounting' = p.val^2 := by
  change _ + Nat.count Nat.Prime (p.val^2) = _
  rw [Nat.count_eq_card_filter_range]
  simpa [allowed, Nat.add_comm] using
    Finset.card_filter_add_card_filter_not (s := Finset.range (p.val^2)) (p := Nat.Prime)

theorem local_lower (p : Nat.Primes) : p.val ≤ 16*(p.val^2).primeCounting' := by
  let k := p.val
  have hk : 2 ≤ k := p.prop.two_le
  have hnn : ¬ (k^2).Prime := by simp [sq, Nat.prime_mul_iff, k, p.prop.ne_one]
  have equalCount : (k^2).primeCounting = (k^2).primeCounting' := by
    change Nat.count Nat.Prime (k^2+1) = Nat.count Nat.Prime (k^2)
    simp [Nat.count_succ, hnn]
  by_cases small : k < 16
  · have pc : 0 < (k^2).primeCounting' := by
      by_contra! h
      have := Nat.primeCounting'_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      nlinarith
    change k ≤ 16*(k^2).primeCounting'
    omega
  have hkr : (16:ℝ) ≤ k := by exact_mod_cast le_of_not_gt small
  have lnroot (x : ℝ) (hx : 0 ≤ x) : Real.log x ≤ 2*Real.sqrt x := by
    have H := Real.log_le_rpow_div hx (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow] at H
    linarith
  have lnx : Real.log ((k:ℝ)^2) ≤ 2*k := by
    have h := lnroot _ (sq_nonneg (k:ℝ))
    rw [Real.sqrt_sq (Nat.cast_nonneg k)] at h
    exact h
  have lnx1 : Real.log ((k:ℝ)^2+1) ≤ 2*((k:ℝ)+1) := by
    have hs : Real.sqrt ((k:ℝ)^2+1) ≤ k+1 := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    exact (lnroot _ (by positivity)).trans (by linarith)
  have psi := (Chebyshev.psi_ge (k^2)).trans (Chebyshev.psi_le_primeCounting_mul_log (k^2))
  rw [equalCount] at psi
  push_cast at psi
  have H := mul_le_mul_of_nonneg_left lnx (Nat.cast_nonneg ((k^2).primeCounting'))
  have half : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have halfk := mul_le_mul_of_nonneg_left half (sq_nonneg (k:ℝ))
  have positive : 0 < (k:ℝ) := by positivity
  change k ≤ 16*(k^2).primeCounting'
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  by_contra! h
  nlinarith only [psi,H,lnx1,halfk,mul_lt_mul_of_pos_right h positive,
    mul_nonneg (sub_nonneg.mpr hkr) (show (0:ℝ)≤k by positivity), hkr]

theorem modEq_period {s : Finset Nat.Primes} {x y : ℕ}
    (h : ∀ p ∈ s, x ≡ y [MOD p.val^2]) : x ≡ y [MOD period s] := by
  induction s using Finset.induction_on with
  | empty => simp [period, Nat.ModEq, Nat.mod_one]
  | @insert p s hp ih =>
    rw [period, Finset.prod_insert hp]
    have cop : p.val.Coprime (∏ q ∈ s, q.val^2) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      ((Nat.coprime_primes p.prop q.prop).mpr (fun e => hp (Subtype.ext e ▸ hq))).pow_right _
    apply (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_left 2)).mp
    exact ⟨h p (Finset.mem_insert_self _ _), ih (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

noncomputable def count (a n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => Exceptional (a+i)).card

theorem window (s : Finset Nat.Primes) (a : ℕ) (ha : period s < a) :
    count a (period s) ≤ capacity s := by
  classical
  let V := (Finset.range (period s)).filter fun i => Exceptional (a+i)
  let f (i : V) (p : s) : ↑(allowed p.val) :=
    ⟨(a+i.val) % p.val.val^2, by
      have pd := Nat.le_of_dvd (period_pos s) (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val^2) p.property)
      have hi := (Finset.mem_filter.mp i.property).2
      have hbad := hi.2 p.val.val p.val.prop.one_lt (by rw [← sq]; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos p.val.prop.pos _)),hbad⟩⟩
  have inj : Function.Injective f := by
    intro i j hij
    have residues : ∀ p ∈ s, a+i.val ≡ a+j.val [MOD p.val^2] := fun p hp =>
      congrArg Subtype.val (congrFun hij ⟨p,hp⟩)
    have hmod := (Nat.ModEq.refl a).add_left_cancel (modEq_period residues)
    apply Subtype.ext
    apply hmod.eq_of_lt_of_lt
    · exact Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
    · exact Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
  have bound := Fintype.card_le_of_injective f inj
  simpa [count, V, capacity, Fintype.card_pi, Finset.prod_attach s (fun p => (allowed p).card)] using bound

lemma prime_product_bound (s : Finset Nat.Primes) :
    (capacity s : ℝ) / period s ≤ Real.exp (-(∑ p ∈ s, (1/(p.val:ℝ)))/16) := by
  have factor (p : Nat.Primes) :
      ((allowed p).card : ℝ)/(p.val:ℝ)^2 ≤ Real.exp (-(1/(p.val:ℝ))/16) := by
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
    have count_eq : ((allowed p).card:ℝ) + (p.val^2).primeCounting' = (p.val:ℝ)^2 := by
      exact_mod_cast parts p
    have hd : (p.val:ℝ) ≤ 16*((p.val^2).primeCounting':ℝ) := by exact_mod_cast local_lower p
    calc ((allowed p).card:ℝ)/(p.val:ℝ)^2 ≤ 1 - (1/(p.val:ℝ))/16 := by
           apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
           have e : (1 - (1/(p.val:ℝ))/16)*(p.val:ℝ)^2 = (p.val:ℝ)^2 - p.val/16 := by
             field_simp
           rw [e]
           linarith
         _ ≤ _ := by linarith only [Real.add_one_le_exp (-(1/(p.val:ℝ))/16)]
  unfold capacity period
  push_cast
  rw [← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  exact Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => factor p)

lemma period_ratio_small (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset Nat.Primes, (capacity s : ℝ) ≤ ε * period s := by
  have big (B : ℝ) : ∃ s : Finset Nat.Primes, B < ∑ p ∈ s, (1/(p.val:ℝ)) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  obtain ⟨s,hs⟩ := big (-16*Real.log ε)
  have he : Real.exp (-(∑ p ∈ s, (1/(p.val:ℝ)))/16) ≤ ε := by
    rw [← Real.exp_log hε]
    apply Real.exp_le_exp.mpr
    linarith only [hs]
  exact ⟨s,(div_le_iff₀ (by exact_mod_cast period_pos s : 0 < (period s:ℝ))).mp
    ((prime_product_bound s).trans he)⟩

lemma countAdd (a m n : ℕ) : count a (m+n) = count a m + count (a+m) n := by
  classical
  simp only [count, Finset.card_filter, Finset.sum_range_add, Nat.add_assoc]

lemma countMono (a : ℕ) {m n : ℕ} (hmn : m ≤ n) : count a m ≤ count a n := by
  classical
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono hmn)

lemma countLE (a n : ℕ) : count a n ≤ n := by
  classical
  simpa [count] using Finset.card_filter_le (Finset.range n) (fun j => Exceptional (a+j))

lemma blocks (a q : ℕ) (s : Finset Nat.Primes) (ha : period s < a) :
    count a (q * period s) ≤ q * capacity s := by
  induction q with
  | zero => classical simp [count]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul, countAdd]
    exact Nat.add_le_add ih (window s (a+q*period s) (by omega))

theorem allWindows (a n : ℕ) (s : Finset Nat.Primes) :
    count a n ≤ period s + 1 + (n/period s+1)*capacity s := by
  let Q := period s
  have hrem := Nat.mod_lt n (period_pos s)
  have hdiv := Nat.mod_add_div n Q
  have cover : n ≤ Q+1+(n/Q+1)*Q := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n/Q) Q]
    change n%Q < Q at hrem
    omega
  calc count a n ≤ count a (Q+1+(n/Q+1)*Q) := countMono _ cover
       _ = count a (Q+1) + count (a+(Q+1)) ((n/Q+1)*Q) := countAdd .. 
       _ ≤ _ := Nat.add_le_add (countLE ..) (blocks _ _ s (by dsimp [Q]; omega))

/-- The upper Banach density of the exceptional set is zero. -/
theorem uniformDensityZero (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : ℕ, (count a n : ℝ) ≤ ε*n := by
  obtain ⟨s,hs⟩ := period_ratio_small (ε/2) (by positivity)
  let Q := period s
  let B := capacity s
  have hB : (B:ℝ) ≤ ε/2*Q := hs
  obtain ⟨N,hN⟩ := exists_nat_gt (((Q+1+B:ℕ):ℝ)*2/ε)
  refine ⟨N,?_⟩
  intro n hn a
  have hbig := (div_lt_iff₀ hε).mp hN
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hbase : (((Q+1+B:ℕ):ℝ)) ≤ ε/2*n := by
    nlinarith [mul_le_mul_of_nonneg_right hNn hε.le]
  have hquot : ((n/Q:ℕ):ℝ)*Q ≤ n := by exact_mod_cast Nat.div_mul_le_self n Q
  have hwindow : (count a n:ℝ) ≤ ((Q:ℝ)+1) + (((n/Q:ℕ):ℝ)+1)*B := by
    exact_mod_cast allWindows a n s
  have hq := mul_le_mul_of_nonneg_left hB (show 0 ≤ ((n/Q:ℕ):ℝ) by positivity)
  have hn' := mul_le_mul_of_nonneg_left hquot (show 0 ≤ ε/2 by positivity)
  push_cast at hbase
  nlinarith

end PrimeRemainderSieve

namespace PrimeRemainderSieve

/-- Probability of a prime residue modulo `p²` for a uniformly chosen residue. -/
noncomputable def hitRate (p : Nat.Primes) : ℝ := ((p.val^2).primeCounting' : ℝ)/(p.val:ℝ)^2

noncomputable def centered (p : Nat.Primes) (n : ℕ) : ℝ :=
  (if (n % p.val^2).Prime then 1 else 0) - hitRate p

lemma rate_bounds (p : Nat.Primes) : 0 ≤ hitRate p ∧ hitRate p ≤ 1 := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  refine ⟨by dsimp [hitRate]; positivity,?_⟩
  apply (div_le_one (sq_pos_of_pos hp)).mpr
  exact_mod_cast (show (p.val^2).primeCounting' ≤ p.val^2 by have := parts p; omega)

lemma centered_abs (p : Nat.Primes) (n : ℕ) : |centered p n| ≤ 1 := by
  obtain ⟨h0,h1⟩ := rate_bounds p
  unfold centered
  split <;> apply abs_le.mpr <;> constructor <;> linarith

lemma centered_sum (p : Nat.Primes) :
    ∑ i : Fin (p.val^2), centered p i.val = 0 := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  let I := Finset.range (p.val^2)
  have hc : ∑ j ∈ I, (if j.Prime then (1:ℝ) else 0) = (p.val^2).primeCounting' := by
    change _ = (Nat.count Nat.Prime (p.val^2):ℝ)
    rw [Nat.count_eq_card_filter_range, Finset.card_filter]
    push_cast
    rfl
  have simpOn (i : Fin (p.val^2)) : centered p i.val =
      (if i.val.Prime then (1:ℝ) else 0)-hitRate p := by simp [centered,Nat.mod_eq_of_lt i.isLt]
  simp_rw [simpOn]
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j.Prime then (1:ℝ) else 0)-hitRate p)]
  change ∑ j ∈ I, ((if j.Prime then (1:ℝ) else 0)-hitRate p) = 0
  rw [Finset.sum_sub_distrib,hc]
  simp [I,hitRate]
  field_simp
  ring

/-- Distinct prime tests are independent over any complete product period. -/
theorem pair_centered_sum (p q : Nat.Primes) (hpq : p ≠ q) (a : ℕ) :
    ∑ i ∈ Finset.range (p.val^2*q.val^2), centered p (a+i)*centered q (a+i) = 0 := by
  let m := p.val^2
  let n := q.val^2
  have hm : 0 < m := pow_pos p.prop.pos _
  have hn : 0 < n := pow_pos q.prop.pos _
  have cop : m.Coprime n := ((Nat.coprime_primes p.prop q.prop).mpr (fun e => hpq (Subtype.ext e))).pow 2 2
  let f (z : Fin (m*n)) : Fin m × Fin n :=
    (⟨(a+z.val)%m,Nat.mod_lt _ hm⟩, ⟨(a+z.val)%n,Nat.mod_lt _ hn⟩)
  have hf : Function.Injective f := by
    intro x y he
    have h1 : a+x.val ≡ a+y.val [MOD m] := congrArg (fun z : Fin m × Fin n => z.1.val) he
    have h2 : a+x.val ≡ a+y.val [MOD n] := congrArg (fun z : Fin m × Fin n => z.2.val) he
    have h := (Nat.ModEq.refl a).add_left_cancel ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h1,h2⟩)
    exact Fin.ext (h.eq_of_lt_of_lt x.isLt y.isLt)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp⟩)
  let g (z : Fin m × Fin n) := centered p z.1.val * centered q z.2.val
  have transfer : ∀ i : Fin (m*n), g (e i) = centered p (a+i.val)*centered q (a+i.val) := by
    intro i
    change centered p ((a+i.val)%m)*centered q ((a+i.val)%n)=_
    simp [centered,m,n]
  rw [← Fin.sum_univ_eq_sum_range (fun j => centered p (a+j)*centered q (a+j))]
  change ∑ i : Fin (m*n), centered p (a+i.val)*centered q (a+i.val)=0
  simp_rw [← transfer]
  rw [e.sum_comp g,Fintype.sum_prod_type]
  simp only [g, ← Finset.mul_sum]
  have hz : (∑ j : Fin n, centered q j.val) = 0 := centered_sum q
  simp [hz]

lemma window_sum_add (f : ℕ → ℝ) (a n k : ℕ) :
    ∑ i ∈ Finset.range (n+k), f (a+i) =
      (∑ i ∈ Finset.range n, f (a+i)) + ∑ i ∈ Finset.range k, f (a+n+i) := by
  simp only [Finset.sum_range_add,Nat.add_assoc]

lemma bounded_remainder (f : ℕ → ℝ) (d : ℕ) (hd : 0<d)
    (periodSum : ∀ a, ∑ i ∈ Finset.range d, f (a+i)=0) (upper : ∀ n, f n ≤ 1)
    (a N : ℕ) : ∑ i ∈ Finset.range N, f (a+i) ≤ d := by
  have blocks (t : ℕ) : ∑ i ∈ Finset.range (t*d), f (a+i) = 0 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul,window_sum_add,ih,periodSum,add_zero]
  let r := N%d
  have div : N/d*d + r = N := by simpa [r,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div N d
  calc _ = ∑ i ∈ Finset.range (N/d*d+r), f (a+i) := by rw [div]
       _ = ∑ i ∈ Finset.range r, f (a+N/d*d+i) := by rw [window_sum_add,blocks,zero_add]
       _ ≤ ∑ _i ∈ Finset.range r, (1:ℝ) := Finset.sum_le_sum fun i _ => upper _
       _ ≤ d := by simpa using (show (r:ℝ) ≤ d by exact_mod_cast (Nat.mod_lt N hd).le)

theorem covariance_bound {p q : Nat.Primes} (hpq : p≠q) (a N : ℕ) :
    ∑ i ∈ Finset.range N, centered p (a+i)*centered q (a+i) ≤ (p.val^2*q.val^2:ℕ) := by
  apply bounded_remainder (fun n => centered p n*centered q n) _ (mul_pos (pow_pos p.prop.pos _) (pow_pos q.prop.pos _))
    (pair_centered_sum p q hpq)
  intro n
  calc centered p n*centered q n ≤ |centered p n*centered q n| := le_abs_self _
       _ = |centered p n| * |centered q n| := abs_mul _ _
       _ ≤ 1*1 := mul_le_mul (centered_abs p n) (centered_abs q n) (abs_nonneg _) zero_le_one
       _ = 1 := one_mul _

/-- A second-moment bound for any finite collection of prime tests. -/
theorem secondMoment (s : Finset Nat.Primes) (R a N : ℕ) (hr : ∀ p ∈ s, p.val ≤ R)
    (ha : R^2 < a) :
    (count a N:ℝ)*(∑ p ∈ s, hitRate p)^2 ≤ (s.card:ℝ)*N + (s.card:ℝ)^2*R^4 := by
  classical
  let μ := ∑ p ∈ s, hitRate p
  let G := fun n => ∑ p ∈ s, centered p n
  let E := (Finset.range N).filter fun i => Exceptional (a+i)
  have exceptional_sum (i : ℕ) (hi : i ∈ E) : G (a+i) = -μ := by
    have hex := (Finset.mem_filter.mp hi).2
    change (∑ p ∈ s, centered p (a+i)) = -∑ p ∈ s, hitRate p
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hsq := Nat.pow_le_pow_left (hr p hp) 2
    have bad := hex.2 p.val p.prop.one_lt (by rw [← sq]; omega)
    simp [centered,bad]
  have lower : (count a N:ℝ)*μ^2 ≤ ∑ i ∈ Finset.range N, G (a+i)^2 := by
    calc _ = ∑ _i ∈ E, μ^2 := by simp [E,count]
         _ = ∑ i ∈ E, G (a+i)^2 := by
               apply Finset.sum_congr rfl
               intro i hi
               rw [exceptional_sum i hi, neg_sq]
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have pairBound (p : Nat.Primes) (hp : p ∈ s) (q : Nat.Primes) (hq : q ∈ s) :
      ∑ i ∈ Finset.range N, centered p (a+i)*centered q (a+i) ≤
        (if p=q then (N:ℝ) else 0) + (R:ℝ)^4 := by
    by_cases eq : p=q
    · subst q
      simp only [ite_true, eq_self]
      have h := Finset.sum_le_sum (s:=Finset.range N) (fun i _ =>
        (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (centered_abs p (a+i)))
      simp only [sq_abs,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
      simpa only [← sq,if_true] using h.trans (le_add_of_nonneg_right (by positivity : 0≤(R:ℝ)^4))
    · rw [if_neg eq,zero_add]
      apply (covariance_bound eq a N).trans
      have hb : (p.val^2*q.val^2) ≤ R^4 := by
        calc p.val^2*q.val^2 ≤ R^2*R^2 :=
               Nat.mul_le_mul (Nat.pow_le_pow_left (hr p hp) 2) (Nat.pow_le_pow_left (hr q hq) 2)
             _ = R^4 := by ring
      exact_mod_cast hb
  calc _ ≤ ∑ i ∈ Finset.range N, G (a+i)^2 := lower
       _ = ∑ p ∈ s, ∑ q ∈ s, ∑ i ∈ Finset.range N, centered p (a+i)*centered q (a+i) := by
             simp only [G,sq,Finset.sum_mul,Finset.mul_sum]
             rw [Finset.sum_comm]
             apply Finset.sum_congr rfl
             intro p _
             rw [Finset.sum_comm]
             simp_rw [mul_comm (centered _ _) (centered p _)]
       _ ≤ ∑ p ∈ s, ∑ q ∈ s, ((if p=q then (N:ℝ) else 0) + (R:ℝ)^4) :=
             Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => pairBound p hp q hq
       _ = _ := by
             simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
             ring

/-- Chebyshev's explicit lower bound in a form used for the sample size. -/
lemma large_pi (k : ℕ) (hk : 128 ≤ k) :
    (k:ℝ) ≤ 4*(k.primeCounting:ℝ)*Real.log k := by
  have h : (128:ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have small : Real.sqrt ((k:ℝ)+1) ≤ (k:ℝ)/8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hx, h]
  have logbound := Real.log_le_rpow_div (by positivity : 0 ≤ (k:ℝ)+1) (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at logbound
  have psi := (Chebyshev.psi_ge k).trans (Chebyshev.psi_le_primeCounting_mul_log k)
  have hlo : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have := mul_le_mul_of_nonneg_left hlo hx
  linarith

def primesThrough (R : ℕ) : Finset Nat.Primes := R.primesLE.subtype Nat.Prime

lemma primesThrough_card (R : ℕ) : (primesThrough R).card = R.primeCounting := by
  have eq : R.primesLE.filter Nat.Prime = R.primesLE := by
    ext p
    simp [Nat.mem_primesLE]
  exact (Finset.card_subtype Nat.Prime R.primesLE).trans ((congrArg Finset.card eq).trans (Nat.primesLE_card_eq_primeCounting R))

lemma sample_size (t : ℕ) (ht : 2 ≤ t) :
    (t:ℝ)^7 ≤ 32*((primesThrough (t^8)).card:ℝ) := by
  rw [primesThrough_card]
  have hpos : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have lower := large_pi (t^8) ((by norm_num : 128≤2^8).trans (Nat.pow_le_pow_left ht 8))
  push_cast at lower
  rw [Real.log_pow] at lower
  norm_num at lower
  have log : Real.log t ≤ t := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have mul := mul_le_mul_of_nonneg_left log (show 0 ≤ 32*((t^8).primeCounting:ℝ) by positivity)
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [lower,mul]

lemma sample_rate (t : ℕ) (ht : 2 ≤ t) (p : Nat.Primes) (hp : p.val ≤ t^8) :
    1/(256*(t:ℝ)) ≤ hitRate p := by
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have pc := (Nat.cast_nonneg ((p.val^2).primeCounting') : 0≤((p.val^2).primeCounting':ℝ))
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos pp)).mpr
  rw [one_mul]
  have tf : (1:ℝ) ≤ t := by exact_mod_cast (show 1≤t by omega)
  by_cases small : p.val < 16
  · have pg : (p.val:ℝ) ≤ 16 := by exact_mod_cast small.le
    have low : (p.val:ℝ) ≤ 16*((p.val^2).primeCounting':ℝ) := by exact_mod_cast local_lower p
    nlinarith only [mul_le_mul_of_nonneg_right pg pp.le,
      mul_le_mul_of_nonneg_right tf pc, low]
  · have hsq : 128 ≤ p.val^2 := (by norm_num : 128≤16^2).trans (Nat.pow_le_pow_left (le_of_not_gt small) 2)
    have lower := large_pi _ hsq
    have hnn : ¬ (p.val^2).Prime := by simp [sq,Nat.prime_mul_iff,p.prop.ne_one]
    have eq : (p.val^2).primeCounting = (p.val^2).primeCounting' := by
      change Nat.count Nat.Prime (p.val^2+1) = Nat.count Nat.Prime (p.val^2)
      simp [Nat.count_succ, hnn]
    rw [eq] at lower
    push_cast at lower
    have pt : (p.val:ℝ) ≤ (t:ℝ)^8 := by exact_mod_cast hp
    have log : Real.log ((p.val:ℝ)^2) ≤ 16*t := by
      rw [Real.log_pow]
      have h := Real.log_le_log pp pt
      rw [Real.log_pow] at h
      push_cast at h ⊢
      linarith [Real.log_le_sub_one_of_pos tp]
    nlinarith only [lower,mul_le_mul_of_nonneg_right log pc,mul_nonneg pc tp.le]

/-- Complete windows of length `t^40` admit a uniform power saving. -/
theorem powerWindow (t a : ℕ) (ht : 2 ≤ t) :
    count a (t^40) ≤ 3000000*t^35 := by
  let S := primesThrough (t^8)
  let c : ℝ := S.card
  let μ : ℝ := ∑ p ∈ S, hitRate p
  let T : ℝ := t
  have tpos : 0 < T := by dsimp [T]; exact_mod_cast (show 0<t by omega)
  have tone : 1 ≤ T := by dsimp [T]; exact_mod_cast (show 1≤t by omega)
  have size : T^7 ≤ 32*c := sample_size t ht
  have cpos : 0<c := by nlinarith only [size,pow_pos tpos 7]
  have hr (p : Nat.Primes) (hp : p ∈ S) : p.val ≤ t^8 :=
    (Nat.mem_primesLE.mp (Finset.mem_subtype.mp hp)).1
  have mean : c/(256*T) ≤ μ := by
    calc c/(256*T) = ∑ _p ∈ S, 1/(256*T) := by simp [c,div_eq_mul_inv]
         _ ≤ μ := Finset.sum_le_sum fun p hp => sample_rate t ht p (hr p hp)
  have avgpos : 0 < c/(256*T) := by positivity
  have mu2 := pow_le_pow_left₀ avgpos.le mean 2
  have scale : T^40 / c ≤ 32*T^33 := by
    apply (div_le_iff₀ cpos).mpr
    calc T^40 = T^7*T^33 := by ring
         _ ≤ (32*c)*T^33 := mul_le_mul_of_nonneg_right size (pow_nonneg tpos.le _)
         _ = _ := by ring
  have block (b : ℕ) (hb : (t^8)^2 < b) : (count b (t^40):ℝ) ≤ 2162688*T^35 := by
    have variance := secondMoment S (t^8) b (t^40) hr hb
    change (count b (t^40):ℝ)*μ^2 ≤ c*(t^40:ℕ)+c^2*(t^8:ℕ)^ (4:ℕ) at variance
    push_cast at variance
    have v : (count b (t^40):ℝ)*μ^2 ≤ c*T^40 + c^2*T^32 := by
      convert variance using 1 <;> dsimp [T] <;> ring
    calc (count b (t^40):ℝ) ≤ (c*T^40 + c^2*T^32)/(c/(256*T))^2 := by
           apply (le_div_iff₀ (sq_pos_of_pos avgpos)).mpr
           exact (mul_le_mul_of_nonneg_left mu2 (by positivity)).trans v
         _ = (256*T)^2*(T^40/c+T^32) := by field_simp
         _ ≤ (256*T)^2*(32*T^33+T^33) := by
           gcongr
           decide
         _ = 2162688*T^35 := by ring
  let shift := (t^8)^2+1
  have H := block (a+shift) (by dsimp [shift]; omega)
  have nr : count a (t^40) ≤ shift + count (a+shift) (t^40) := by
    calc count a (t^40) ≤ count a (shift+t^40) := countMono _ (Nat.le_add_left _ _)
         _ = count a shift + count (a+shift) (t^40) := countAdd ..
         _ ≤ _ := Nat.add_le_add_right (countLE a shift) _
  have Hs : (shift:ℝ) ≤ 2*T^35 := by
    dsimp [shift]
    push_cast
    change (T^8)^2+1 ≤ 2*T^35
    rw [← pow_mul]
    change T^16+1 ≤ 2*T^35
    have h16 : T^16 ≤ T^35 := pow_le_pow_right₀ tone (by decide)
    nlinarith only [h16,(one_le_pow₀ tone : 1 ≤ T^35)]
  have R : (count a (t^40):ℝ) ≤ (shift:ℝ) + (count (a+shift) (t^40):ℝ) := by exact_mod_cast nr
  have done : (count a (t^40):ℝ) ≤ 3000000*T^35 := by linarith [pow_nonneg tpos.le 35]
  dsimp [T] at done
  exact_mod_cast done

/-- A uniform O(N^(7/8)) upper bound for the number of exceptions in any interval.
The eighth-power formulation gives an all-integer inequality for every window. -/
theorem powerSaving (a N : ℕ) :
    (count a N)^8 ≤ (3000000*2^35)^8 * N^7 := by
  by_cases small : N ≤ 1
  · have hc := countLE a N
    interval_cases N
    · simp [Nat.eq_zero_of_le_zero hc]
    · have h8 : (count a 1)^8 ≤ 1 := by simpa using Nat.pow_le_pow_left hc 8
      exact h8.trans (by norm_num)
  have ex : ∃ t : ℕ, N ≤ t^40 := ⟨N+1,by
    calc N ≤ N+1 := Nat.le_succ _
         _ ≤ (N+1)^40 := Nat.le_self_pow (by decide) _⟩
  let t := Nat.find ex
  have hN : N ≤ t^40 := Nat.find_spec ex
  have ht : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all <;> omega
  have prev : (t-1)^40 < N := by
    apply lt_of_not_ge
    exact Nat.find_min ex (show t-1<t by omega)
  have hc : count a N ≤ 3000000*t^35 := (countMono _ hN).trans (powerWindow t a ht)
  have ht2 : t ≤ 2*(t-1) := by omega
  calc (count a N)^8 ≤ (3000000*t^35)^8 := Nat.pow_le_pow_left hc 8
       _ ≤ (3000000*(2*(t-1))^35)^8 :=
         Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht2 35)) 8
       _ = (3000000*2^35)^8*((t-1)^40)^7 := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prev.le 7)

end PrimeRemainderSieve

#print axioms PrimeRemainderSieve.powerSaving
