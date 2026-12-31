import OMAReductions.R_mo_376777_R2
import Mathlib

/-!
Source: Zhi-Wei Sun, https://mathoverflow.net/questions/376777.
Credit: @JeremyDevs for the formal statement. Justin Dehorty's Number Rosette
method uses the entire geometric sum at a prime power to locate a return,
then uses the very same length in the arithmetic estimates.
-/
namespace FirstReturn
open ArithmeticFunction Finset
def S (n : ℕ) := sigma 1 (n^2)
def D (n : ℕ) := (n^2).totient
def R (n : ℕ) := (S n : ℚ) / D n

lemma s_prime {p : ℕ} (pp : p.Prime) : S p = p^2+p+1 := by
  rw [S,sigma_one_apply_prime_pow pp]
  change (∑ j ∈ range 3,p^j)=_
  rw [Finset.sum_range_succ _ 2,Finset.sum_range_succ _ 1,Finset.sum_range_succ _ 0]
  simp;ring

lemma d_prime {p : ℕ} (pp : p.Prime) : D p = p*(p-1) := by
  rw [D,Nat.totient_prime_pow pp (by decide),show 2-1=1 by decide,pow_one]

lemma d_power {p a : ℕ} (pp : p.Prime) (ha : 0 < a) :
    D (p^a)=p^(2*a-1)*(p-1) := by
  rw [D,←pow_mul,mul_comm a 2,Nat.totient_prime_pow pp (by omega)]

lemma sum_identity {p a : ℕ} (pp : p.Prime) :
    (p-1)*S (p^a)+1=p^(2*a+1) := by
  rw [S,←pow_mul,mul_comm a 2,sigma_one_apply_prime_pow pp,mul_comm (p-1),
    geom_sum_mul_of_one_le pp.one_le]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ p pp.pos)

lemma dpos {n : ℕ} (hn : 0 < n) : 0 < D n :=
  Nat.totient_pos.mpr (pow_pos hn 2)

lemma d_factor {n : ℕ} (hn : 0 < n) :
    D n = ∏ p ∈ n.primeFactors, p^(2*n.factorization p-1)*(p-1) := by
  rw [D,Nat.totient_eq_prod_factorization (pow_ne_zero 2 hn.ne'),
    Finsupp.prod,Nat.support_factorization,Nat.primeFactors_pow _ (by decide)]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

lemma hit {q r a : ℕ} (rp : r.Prime) (hd : q ∣ S (r^a)) :
    (r : ZMod q)^(2*a+1)=1 := by
  have dv : q ∣ r^(2*a+1)-1 := by
    rw [← sum_identity rp,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right hd _
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ rp.pos)).mpr dv
  rw [←Nat.cast_pow,← Nat.cast_one (R:=ZMod q), ZMod.natCast_eq_natCast_iff']
  exact h.symm

lemma hit_square {q r a : ℕ} (rp : r.Prime) (hd : q ∣ S (r^a)) :
    IsSquare (r : ZMod q) := by
  refine ⟨(r : ZMod q)^(a+1),?_⟩
  rw [←pow_add,show a+1+(a+1)=2*a+1+1 by omega,pow_succ,hit rp hd,one_mul]

lemma no_self {q a : ℕ} (qp : q.Prime) : ¬ q ∣ S (q^a) := by
  intro h
  have : Fact q.Prime := ⟨qp⟩
  have hd := hit qp h
  rw [(ZMod.natCast_eq_zero_iff _ q).mpr (dvd_refl q), zero_pow (by omega : 2*a+1 ≠ 0)] at hd
  exact zero_ne_one hd

end FirstReturn
namespace FirstReturn
open ArithmeticFunction Finset
noncomputable section
variable {p q n a : ℕ}
abbrev val (x : ℕ) := x.factorization 2
lemma S_pos (hn : 0 < n) : 0 < S n := sigma_pos 1 _ (pow_ne_zero _ hn.ne')

def shape (p a : ℕ) : ℚ := R (p^a) * (↑(p-1) / (p:ℚ))^2

lemma shape_id {p a : ℕ} (pp : p.Prime) (ha : 0 < a) :
    (p:ℚ)^(2*a+1) * (1-shape p a)=1 := by
  have hp : (0:ℚ) < p := by exact_mod_cast pp.pos
  have h1 : (0:ℚ)<↑(p-1) := by exact_mod_cast (show 0 < p-1 from Nat.sub_pos_of_lt pp.one_lt)
  have t : (↑(p-1):ℚ)*S (p^a)+1=(p:ℚ)^(2*a+1) := by exact_mod_cast sum_identity (a:=a) pp
  have e : (p:ℚ)^(2*a+1)=(p:ℚ)^(2*a-1)*(p:ℚ)^2 := by
    rw [←pow_add,show 2*a-1+2=2*a+1 by omega]
  rw [shape,R,d_power pp ha,Nat.cast_mul,Nat.cast_pow,e]
  rw [e] at t
  field_simp
  linarith only [t]

def ceilingR (p : ℕ) : ℚ := (p:ℚ)^2/(↑(p-1):ℚ)^2

lemma r_ceiling (pp : p.Prime) (ha : 0 < a) :
    R (p^a)=ceilingR p*(1-((p:ℚ)^(2*a+1))⁻¹) := by
  have pos := pp.pos
  have pos1 := Nat.sub_pos_of_lt pp.one_lt
  have part : 1-shape p a = ((p:ℚ)^(2*a+1))⁻¹ := by
    apply mul_left_cancel₀ (by positivity : (p:ℚ)^(2*a+1) ≠ 0)
    rw [shape_id pp ha,mul_inv_cancel₀ (by positivity)]
  rw [←part,sub_sub_cancel,shape,ceilingR]
  field_simp

lemma two_prod {n q r : ℕ} (hn : 0 < n) (qr : q ≠ r)
    (h : n.primeFactors = {q,r}) :
    n = q^(n.factorization q)*r^(n.factorization r) := by
  have t := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [h,prod_insert (by simpa using qr : q ∉ ({r}:Finset ℕ)),prod_singleton] at t
  exact t

end
end FirstReturn

namespace SunTowers
open ArithmeticFunction FirstReturn
open Finset hiding val
variable {q n p : ℕ}

lemma ceiling_pos (pp : p.Prime) : 0 < ceilingR p := by
  have := pp.pos
  have := Nat.sub_pos_of_lt pp.one_lt
  unfold ceilingR;positivity

lemma s_factor (hn : 0 < n) :
    S n = ∏ p ∈ n.primeFactors, S (p^n.factorization p) := by
  rw [S,sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hn.ne'),
    Nat.primeFactors_pow _ (by decide)]
  refine prod_congr rfl fun p hp => ?_
  rw [S,←pow_mul,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_one,mul_comm]

lemma den_factor (hn : 0 < n) :
    D n = ∏ p ∈ n.primeFactors, D (p^n.factorization p) := by
  rw [d_factor hn]
  refine prod_congr rfl fun p h => ?_
  have pp := Nat.prime_of_mem_primeFactors h
  exact (d_power pp (pp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors h))).symm

end SunTowers

/-!
# MO 376777. One prime input for the product, and a larger prime power

Source: Zhi-Wei Sun, https://mathoverflow.net/questions/376777.
Credit: @JeremyDevs (statement), @minimumnz (factorW, adapted below),
@walterreade (the earlier split at 300), @Qianfanshuihe (local obstruction,
Vieta descent and the stronger computer-assisted product result for ap with
a through 10000, discussed in the public work notes on December 12).
No priority claim. Here the prime case has a direct Lean proof. The repeated
block case uses a congruence modulo b-1 instead of the large coefficient
classification, and the mutual order-three case uses the bound on n/b.

Justin Dehorty's Number Rosette approach in MO 461219 tracks where each
prime can occur within another prime's geometric block. When p is prime
and the smaller input, some exact prime power b^e in n must supply p.
Its whole block has to divide p(p^3-1). We use that second divisibility to
rule out each possible length. Only p through 300 needs the finite table.
-/

namespace SunBlocks
open Finset ArithmeticFunction

def piece (p e : ℕ) := p ^ (2*e-1) * (p ^ (2*e+1)-1)

def W (n : ℕ) := ∏ p ∈ n.primeFactors, piece p (n.factorization p)

theorem piece_bound {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) :
    piece p e ≤ (p^e)^4 ∧ (p+1)*(p-1)*(p^e)^4 ≤ p*p*piece p e := by
  let z := p^(2*e-1)
  have hz : z*p^(2*e+1)=(p^e)^4 := by
    unfold z
    rw [← pow_add,← pow_mul]
    congr 1
    omega
  have id : piece p e + z = (p^e)^4 := by
    have hl : 1 ≤ p^(2*e+1) := pow_pos (by omega : 0 < p) _
    change z*(p^(2*e+1)-1) + z = _
    rw [← Nat.mul_succ,show (p^(2*e+1)-1).succ=p^(2*e+1) by omega]
    exact hz
  have he' : p*p*z ≤ (p^e)^4 := by
    rw [←hz, mul_comm _ z,←pow_two]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨by omega,?_⟩
  have inc : (p+1)*(p-1)+1=p*p := by
    rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
    have : 0 < p*p := by positivity
    omega
  have hd : (p+1)*(p-1)*(p^e)^4 + (p^e)^4 =
      p*p*piece p e + p*p*z := by
    rw [← Nat.succ_mul,show ((p+1)*(p-1)).succ=p*p from inc, ←mul_add,id]
  omega

theorem factor {t : ℕ} (ht : 0 < t) :
    Nat.totient (t ^ 2) * sigma 1 (t ^ 2) = W t := by
  have nz := pow_ne_zero 2 ht.ne'
  rw [Nat.totient_eq_prod_factorization nz, Finsupp.prod, Nat.support_factorization,
    sigma_one_apply, Nat.sum_divisors nz, ← prod_mul_distrib, Nat.primeFactors_pow t (by decide)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  refine prod_congr rfl ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [piece, mul_assoc, mul_comm (p - 1)]
  congr 1
  exact geom_sum_mul_of_one_le pp.one_le _

theorem square_block {t : ℕ} (ht : Squarefree t) :
    W t = ∏ p ∈ t.primeFactors,p*(p^3-1) := by
  unfold W
  refine prod_congr rfl ?_
  intro p hp
  obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree ht h hd]
  simp [piece]

theorem advance {p a b x y : ℕ} (hp : 0 < p)
    (h : (p+1)*(p-1)*a ≤ p*p*b) (prev : p*x ≤ 2*(p-1)*y) :
    (p+1)*(a*x) ≤ 2*p*(b*y) := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p*((p+1)*(a*x)) = (p+1)*a*(p*x) := by ring
    _ ≤ (p+1)*a*(2*(p-1)*y) := Nat.mul_le_mul_left _ prev
    _ = 2*((p+1)*(p-1)*a)*y := by ring
    _ ≤ 2*(p*p*b)*y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)
    _ = _ := by ring

theorem telescope (e : ℕ → ℕ) (k : ℕ) (hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ k ∧ 0 < e p) :
    (k+1)*(∏ p ∈ S,(p^(e p))^4) ≤ 2*k*(∏ p ∈ S,piece p (e p)) := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k=0
    · subst k
      have he : S=∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        have := hS p hp
        omega
      simp [he]
    by_cases h : k+1 ∈ S
    · have prev := ih (by omega) (S.erase (k+1)) (by
        intro p hp
        obtain ⟨hne,hs⟩ := mem_erase.mp hp
        have := hS p hs
        omega)
      rw [←mul_prod_erase _ _ h,←mul_prod_erase _ (fun p => piece p (e p)) h]
      obtain ⟨hp,_,he⟩ := hS (k+1) h
      exact advance (by omega) (piece_bound hp he).2 prev
    · have prev := ih (by omega) S (by
        intro p hp
        have hn : p ≠ k+1 := fun he => h (he ▸ hp)
        have := hS p hp
        omega)
      have lower : (k+1+1)*(k+1-1)*1 ≤ (k+1)*(k+1)*1 := by
        rw [Nat.add_sub_cancel]; nlinarith
      simpa only [one_mul] using advance (by omega : 0 < k+1) lower prev

theorem bounds {t : ℕ} (ht : 0 < t) :
    t^4 < 2 * W t ∧ W t ≤ t^4 := by
  have hS (p : ℕ) (h : p ∈ t.primeFactors) : 2 ≤ p ∧ p ≤ t ∧ 0 < t.factorization p := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨hp.two_le,Nat.le_of_dvd ht hd,hp.factorization_pos_of_dvd ht.ne' hd⟩
  have prod_id : (∏ p ∈ t.primeFactors,(p^(t.factorization p))^4) = t^4 := by
    rw [prod_pow,← Nat.prod_primeFactors_pow_factorization ht.ne']
  constructor
  · have h := telescope (fun p => t.factorization p) t ht t.primeFactors hS
    rw [prod_id] at h
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    calc
      t*t^4 < (t+1)*t^4 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2*t*W t := h
      _ = t*(2*W t) := by ring
  · rw [← prod_id]
    exact Finset.prod_le_prod' fun p hp => (piece_bound (hS p hp).1 (hS p hp).2.2).1

theorem distinct {m n : ℕ} (tab : Function.Injective (fun i : Fin 356 => W (i.val+1)))
    (hm : 0 < m) (hs : m ≤ 300) (hl : m < n) :
    W m ≠ W n := by
  intro he
  have hn : 0 < n := by omega
  have hsmall : n^4 < 357^4 := by
    calc
      n^4 < 2 * W n := (bounds hn).1
      _ = 2 * W m := by rw [he]
      _ ≤ 2 * m^4 := Nat.mul_le_mul_left _ (bounds hm).2
      _ ≤ 2 * 300^4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 4)
      _ < _ := by decide
  have lt : n < 357 := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hsmall
  let i : Fin 356 := ⟨m-1,by omega⟩
  let j : Fin 356 := ⟨n-1,by omega⟩
  have hmi : i.val+1=m := Nat.sub_add_cancel hm
  have hnj : j.val+1=n := Nat.sub_add_cancel hn
  have eq : i=j := tab (show W (i.val+1) = W (j.val+1) by rw [hmi,hnj,he])
  rw [eq] at hmi
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem table :
    (List.ofFn fun i : Fin 356 => W (i.val+1)).Nodup := by decide +kernel

theorem no_product_collision {m n : ℕ} (hm : 0 < m) (hs : m ≤ 300) (hl : m < n) :
    Nat.totient (m^2) * sigma 1 (m^2) ≠ Nat.totient (n^2) * sigma 1 (n^2) := by
  rw [factor hm,factor (hm.trans hl)]
  exact distinct (List.nodup_ofFn.mp table) hm hs hl

theorem no_squarefree_collision {m n : ℕ} (hm : 0 < m) (hs : m ≤ 300)
    (hl : m < n) (sm : Squarefree m) (sn : Squarefree n) :
    (∏ p ∈ m.primeFactors,p*(p^3-1)) ≠ ∏ p ∈ n.primeFactors,p*(p^3-1) := by
  rw [←square_block sm,←square_block sn]
  exact distinct (List.nodup_ofFn.mp table) hm hs hl

-- Replace the larger argument y with (x²+x+1)/y.
theorem jump {x y k : ℕ} (hx : 0 < x) (lt : x < y)
    (h : x^2+x+y^2+y+1=k*x*y) : k=5 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    have hd : y ∣ x^2+x+1 := by
      apply (Nat.dvd_add_iff_right (dvd_add (dvd_pow_self y (by decide : 2 ≠ 0)) (dvd_refl y))).mpr
      rw [show y^2+y+(x^2+x+1)=k*x*y by rw [←h];ring]
      exact Nat.dvd_mul_left _ _
    by_cases h1 : x = 1
    · subst x
      norm_num at hd h
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      have hy3 : y=3 := by
        have hn : y ≠ 2 := by intro he;subst y;norm_num at hd
        omega
      subst y
      norm_num at h
      omega
    obtain ⟨z,hz⟩ := hd
    have hzpos : 0 < z := by
      by_contra! hz0
      rw [show z=0 by omega,mul_zero] at hz
      omega
    have hzlt : z < x := by
      by_contra! hn
      have hne : z ≠ x := by
        rintro rfl
        have a : z ∣ z^2+z+1 := hz.symm ▸ Nat.dvd_mul_left z y
        have b := (Nat.dvd_add_iff_right (dvd_add (dvd_pow_self z (by decide : 2 ≠ 0))
          (dvd_refl z))).mpr a
        exact h1 (Nat.eq_one_of_dvd_one b)
      have m := Nat.mul_le_mul (show x+1 ≤ y by omega) (show x+1 ≤ z by omega)
      nlinarith
    have hs : y+1+z=k*x := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < y by omega)
      nlinarith only [h,hz]
    apply ih x lt hzpos hzlt
    calc
      z^2+z+x^2+x+1 = z*(y+1+z) := by nlinarith only [hz]
      _ = k*z*x := by rw [hs];ring

theorem reciprocal {p b : ℕ} (pp : p.Prime) (bp : b.Prime)
    (h : b < p) (hb : p ∣ b^2+b+1) (hp : b ∣ p^2+p+1) :
    b^2+b+p^2+p+1=5*b*p := by
  have co : b.Coprime p := Nat.coprime_primes bp pp |>.mpr h.ne
  have hd : b*p ∣ b^2+b+p^2+p+1 := by
    apply co.mul_dvd_of_dvd_of_dvd
    · rw [show b^2+b+p^2+p+1 = b*(b+1)+(p^2+p+1) by ring]
      exact dvd_add (Nat.dvd_mul_right _ _) hp
    · rw [show b^2+b+p^2+p+1 = (b^2+b+1)+(p+1)*p by ring]
      exact dvd_add hb (Nat.dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm (b*p),← mul_assoc] at hk
  rwa [jump bp.pos h hk] at hk

theorem geom_three {x : ℕ} (hx : 0 < x) :
    x^3-1 = (x-1)*(x^2+x+1) := by
  have h : 1 ≤ x := hx
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
  rw [hj,show 1+j-1=j by omega]
  apply Nat.sub_eq_of_eq_add
  ring

-- No large prime-power modulus can live entirely in the predecessor.
theorem one_block {p Y s : ℕ} (hp : 1 < p) (hb : 0 < Y) (h : Y < s)
    (d : s ∣ p-1) (hd : p ∣ Y*s-1) : False := by
  obtain ⟨k,hk⟩ := d
  have hk0 : 1 ≤ k := by
    by_contra! h0
    rw [show k=0 by omega,mul_zero] at hk
    omega
  have sy : 1 ≤ Y*s := by exact Nat.mul_pos hb (by omega)
  have h₀ : p ∣ Y*p-k*(Y*s-1) :=
    Nat.dvd_sub (Nat.dvd_mul_left _ _) (dvd_mul_of_dvd_right hd k)
  have h₁ : Y*p=k*(Y*s-1)+(Y+k) := by
    calc
      _ = Y*(s*k+1) := by rw [←hk,Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ = k*(Y*s)+Y := by ring
      _ = _ := by
        conv_lhs => rw [show Y*s = Y*s-1+1 by omega]
        rw [mul_add,mul_one];omega
  rw [h₁,Nat.add_sub_cancel_left] at h₀
  have le := Nat.le_of_dvd (by omega : 0 < Y+k) h₀
  have bound' := Nat.mul_le_mul_left Y hk0
  have bound'' := Nat.mul_le_mul_right k (show Y+1 ≤ s by omega)
  rw [mul_one] at bound'
  rw [add_mul, one_mul] at bound''
  omega

theorem cubic_transfer {p b e : ℕ} (pp : p.Prime) (hp : 300 < p)
    (bp : b.Prime) (he : 2 ≤ e) (d : p ∣ b^(2*e+1)-1)
    (dp : b^(2*e-1) ∣ p^3-1) :
    b^(2*e-1) ∣ p^2+p+1 := by
  rw [geom_three pp.pos] at dp
  have hpow : b^2 * b^(2*e-1)=b^(2*e+1) := by rw [←pow_add,show 2+(2*e-1)=2*e+1 by omega]
  have hb := bp.two_le
  have hlt : b^2 < b^(2*e-1) := (Nat.pow_lt_pow_iff_right bp.one_lt).mpr (by omega)
  by_cases first : b ∣ p-1
  · by_cases both : b ∣ p^2+p+1
    · have hx := ((Nat.modEq_iff_dvd' pp.one_le).mpr first).symm
      have hk : p^2+p+1 ≡ 3 [MOD b] := ((hx.pow 2).add hx).add_right 1
      have hb3 : b ∣ 3 := Nat.modEq_zero_iff_dvd.mp (hk.symm.trans (Nat.modEq_zero_iff_dvd.mpr both))
      have eq : b=3 := (Nat.prime_dvd_prime_iff_eq bp (by decide)).mp hb3
      subst b
      obtain ⟨w,hw⟩ := first
      have hw' : p=3*w+1 := by omega
      have poly : p^2+p+1=3*(3*(w^2+w)+1) := by rw [hw'];ring
      rw [poly,←mul_assoc] at dp
      have hc : Nat.Coprime 3 (3*(w^2+w)+1) := by simp
      have hh := (hc.pow_left (2*e-1)).dvd_of_dvd_mul_right dp
      have hp3 : 2 < e := by
        by_contra! e2
        rw [show e=2 by omega] at d
        have := Nat.le_of_dvd (by decide : 0 < 3^(2*2+1)-1) d
        norm_num at this;omega
      have hs : 27 < 3^(2*e-2) := by
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr (by omega : 3 < 2*e-2)
      have ss : 3^(2*e-1)=3^(2*e-2)*3 := by rw [←pow_succ,show 2*e-2+1=2*e-1 by omega]
      rw [ss] at hh
      have hsub := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 3) hh
      have hpp : 27*3^(2*e-2)=3^(2*e+1) := by
        rw [show 27 = (3:ℕ)^3 by decide,←pow_add,show 3+(2*e-2)=2*e+1 by omega]
      rw [←hpp] at d
      exact (one_block pp.one_lt (by decide) hs hsub d).elim
    · have hsub := ((bp.coprime_iff_not_dvd.mpr both).pow_left (2*e-1)).dvd_of_dvd_mul_right dp
      rw [←hpow] at d
      exact (one_block pp.one_lt (pow_pos bp.pos 2) hlt hsub d).elim
  · exact ((bp.coprime_iff_not_dvd.mpr first).pow_left (2*e-1)).dvd_of_dvd_mul_left dp

theorem inverse_gap {p b B t : ℕ}
    (hp : b^2 < p) (hb : 2 ≤ b) (hB : 0 < B) (ht : 0 < t)
    (h : p*t+1=b^2*B) (hd : B ∣ p^2+p+1) (hn : t ∣ p^3-1)
    (hc : Nat.Coprime B p) :
    ∃ k : ℕ, 0 < k ∧ p+1=t+B*k := by
  have hu : t < B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    have := Nat.mul_lt_mul_of_pos_right hp hB
    omega
  have he : B ∣ p+1-t := by
    apply hc.dvd_of_dvd_mul_left
    have hh : B ∣ p*t+1 := h.symm ▸ Nat.dvd_mul_left _ _
    have hz := Nat.dvd_sub hd hh
    rw [Nat.mul_sub_left_distrib,mul_add,mul_one,←pow_two]
    rwa [Nat.add_sub_add_right] at hz
  have lt : t ≤ p+1 := by
    by_contra! large
    have hh : B ∣ p*t+1 := h.symm ▸ Nat.dvd_mul_left _ _
    have hz := Nat.dvd_sub hh hd
    rw [Nat.add_sub_add_right] at hz
    have hzero : B ∣ t-(p+1) := by
      apply hc.dvd_of_dvd_mul_left
      rwa [Nat.mul_sub_left_distrib,mul_add,mul_one,←pow_two]
    have := Nat.le_of_dvd (by omega : 0 < t-(p+1)) hzero
    omega
  obtain ⟨k,hk⟩ := he
  refine ⟨k,?_,by omega⟩
  by_contra! h0
  rw [show k=0 by omega,mul_zero] at hk
  have ht' : t=p+1 := by omega
  have hd' : t ∣ p^3+1 := by
    have le : p ≤ p^2 := by nlinarith
    rw [show p^3+1 = t*(p^2-p+1) by
      rw [ht',Nat.mul_add,Nat.mul_sub_left_distrib]
      have hy := Nat.mul_le_mul_left (p+1) le
      have hadd := Nat.sub_add_cancel hy
      nlinarith only [hadd]]
    exact Nat.dvd_mul_right _ _
  have hh := Nat.dvd_sub hd' hn
  have hp1 : 1 ≤ p^3 := pow_pos (by omega : 0 < p) _
  rw [show p^3+1-(p^3-1)=2 by omega] at hh
  have := Nat.le_of_dvd (by decide : 0 < 2) hh
  have := Nat.pow_le_pow_left hb 2
  omega

-- A positive shift forces a multiplier c ≡ 1 modulo b-1 with c strictly below b.
theorem impossible_tail {p b e B t k : ℕ} (hb : 2 ≤ b)
    (ht : 0 < t) (hk : 0 < k) (hB : b^3 ≤ B)
    (h : p*t+1=b^2*B) (h₂ : p+1=t+B*k)
    (hd : b-1 ∣ t) (h₅ : t ∣ b^(2*e+1)-1) : False := by
  have b2 : 1 < b^2 := by have := Nat.pow_le_pow_left hb 2;omega
  have b3 : b^2 < b^3 := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mpr (by decide)
  have posB : 0 < B := by omega
  have id : B*(k*t)+t^2+1=B*b^2+t := by
    calc
      _ = (t+B*k)*t + 1 := by ring
      _ = (p+1)*t + 1 := by rw [←h₂]
      _ = p*t+1+t := by ring
      _ = _ := by rw [h,mul_comm (b^2) B]
  have sq : t ≤ t^2 := by nlinarith
  have le : k*t < b^2 := Nat.lt_of_mul_lt_mul_left (a:=B) (by omega)
  have tk := Nat.mul_le_mul_right t (show 1 ≤ k from hk)
  rw [one_mul] at tk
  let c := b^2-k*t
  have hc : 0 < c := Nat.sub_pos_of_lt le
  have hsum : k*t+c=b^2 := Nat.add_sub_of_le le.le
  have hcid : B*c+t=t^2+1 := by
    rw [←hsum,mul_add] at id
    omega
  have hcb : c < b := by
    have hh := Nat.pow_lt_pow_left (tk.trans_lt le) (by decide : 2 ≠ 0)
    have hm := Nat.mul_le_mul_right b hB
    rw [← pow_mul, show (2:ℕ)*2=4 by decide] at hh
    rw [← pow_succ,show (3:ℕ)+1=4 by decide] at hm
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    omega
  have hmod : c ≡ 1 [MOD b-1] := by
    have hct := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd k)
    have h₀ : b ≡ 1 [MOD b-1] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b)).mpr (dvd_refl _)).symm
    have h₁ : b^2 ≡ 1 [MOD b-1] := by simpa using h₀.pow 2
    rw [←hsum] at h₁
    have := (hct.add_right c).symm.trans h₁
    simpa using this
  have ce : c=1 := by
    by_contra he
    have dv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ c)).mp hmod.symm
    have := Nat.le_of_dvd (by omega : 0 < c-1) dv
    omega
  rw [ce, mul_one] at hcid
  rw [ce] at hsum
  have ht₂ : b^2 ≡ 1 [MOD t] := by
    rw [←hsum]
    simp
  have ht₅ : 1 ≡ b^(2*e+1) [MOD t] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < b))).mpr h₅
  have ht' := (ht₂.pow e).mul_right b
  rw [←pow_mul,←pow_succ,one_pow,one_mul] at ht'
  have hu : t ∣ b-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ b)).mp (ht₅.trans ht')
  have htlt := Nat.le_of_dvd (by omega : 0 < b-1) hu
  have := Nat.pow_le_pow_left (show t ≤ b by omega) 2
  omega

theorem repeated_block {p b e : ℕ} (pp : p.Prime) (hp : 300 < p)
    (bp : b.Prime) (he : 2 ≤ e) (hbp : b^2 < p) (d : p ∣ b^(2*e+1)-1)
    (dw : piece b e ∣ p*(p^3-1)) : False := by
  let B := b^(2*e-1)
  have hB : b^3 ≤ B := Nat.pow_le_pow_right bp.pos (by omega)
  have ht' : 1 < b^(2*e+1) := one_lt_pow₀ bp.one_lt (by omega)
  obtain ⟨t,ht⟩ := d
  have hpos : 0 < t := by
    by_contra! bad
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have hb := bp.two_le
  have neq : b ≠ p := by nlinarith
  have hc : B.Coprime p := ((Nat.coprime_primes bp pp).mpr neq).pow_left _
  change B*(b^(2*e+1)-1) ∣ _ at dw
  rw [ht,mul_left_comm] at dw
  have hd := Nat.dvd_of_mul_dvd_mul_left pp.pos dw
  have hdB := (Nat.dvd_mul_right B t).trans hd
  have hdt := (Nat.dvd_mul_left t B).trans hd
  have qdiv : B ∣ p^2+p+1 := cubic_transfer pp hp bp he ⟨t,ht⟩ hdB
  have h : p*t+1=b^2*B := by
    rw [←ht,Nat.sub_add_cancel ht'.le]
    unfold B
    rw [←pow_add,show 2+(2*e-1)=2*e+1 by omega]
  obtain ⟨k,hk,h₂⟩ := inverse_gap hbp hb (pow_pos bp.pos _) hpos h qdiv hdt hc
  have sub : b-1 ∣ p*t := by
    rw [←ht]
    simpa using Nat.sub_dvd_pow_sub_pow b 1 (2*e+1)
  have hcop : (b-1).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro d
    have := Nat.le_of_dvd (by omega : 0 < b-1) d
    have : b ≤ b^2 := by nlinarith
    omega)).symm
  exact impossible_tail hb hpos hk hB h h₂ (hcop.dvd_of_dvd_mul_left sub)
    (show t ∣ b^(2*e+1)-1 by rw [ht];exact Nat.dvd_mul_left _ _)

theorem first_order {p b : ℕ} (pp : p.Prime) (hp : 300 < p)
    (bp : b.Prime) (h : b < p) (d : p ∣ b^2+b+1) (dp : b ∣ p-1)
    (d₁ : b-1 ∣ p*(p^3-1)) : False := by
  have hb := bp.two_le
  obtain ⟨t,he⟩ := d
  have ht : 0 < t := by
    by_contra! h0
    rw [show t=0 by omega,mul_zero] at he
    omega
  have htb : t ≤ b := by
    by_contra! bad
    have := Nat.mul_le_mul (show b+1 ≤ p by omega) (show b+1 ≤ t by omega)
    nlinarith
  have tm : t ≡ 1 [MOD b] := by
    have pm := ((Nat.modEq_iff_dvd' pp.one_le).mpr dp).symm
    have em : b^2+b+1 ≡ 1 [MOD b] := by
      symm
      apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ b^2+b+1)).mpr
      rw [Nat.add_sub_cancel]
      exact dvd_add (dvd_pow_self b (by decide)) (dvd_refl b)
    rw [he] at em
    simpa using (pm.mul_right t).symm.trans em
  have ht1 : t=1 := by
    by_contra ne
    have dd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ t)).mp tm.symm
    have := Nat.le_of_dvd (by omega : 0 < t-1) dd
    omega
  rw [ht1,mul_one] at he
  have bbig : 17 ≤ b := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show b ≤ 16 by omega) 2
    norm_num at this;omega
  have co : (b-1).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro hh; have := Nat.le_of_dvd (by omega : 0 < b-1) hh;omega)).symm
  have dd := co.dvd_of_dvd_mul_left d₁
  have pm : p ≡ 3 [MOD b-1] := by
    have hb₁ := ((Nat.modEq_iff_dvd' bp.one_le).mpr (dvd_refl (b-1))).symm
    rw [←he]
    exact ((hb₁.pow 2).add hb₁).add_right _
  have p3 : p^3 ≡ 1 [MOD b-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 _ pp.pos)).mpr dd).symm
  have h26 : b-1 ∣ 26 :=
    (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3^3)).mp (p3.symm.trans (pm.pow 3))
  have := Nat.eq_of_dvd_of_lt_two_mul (by decide : 26 ≠ 0) h26 (by omega)
  rw [show b=27 by omega] at bp
  exact (by decide : ¬ Nat.Prime 27) bp

theorem simple_product {b : ℕ} (bp : b.Prime) (big : 5 < b) :
    W (5*b)=620*(b*(b^3-1)) := by
  have p5 : Nat.Prime 5 := by decide
  have co := (Nat.coprime_primes p5 bp).mpr big.ne
  have sf : Squarefree (5*b) := (Nat.squarefree_mul co).mpr ⟨p5.squarefree,bp.squarefree⟩
  rw [square_block sf,Nat.primeFactors_mul p5.ne_zero bp.ne_zero,p5.primeFactors,bp.primeFactors]
  simp [big.ne]

-- The Vieta identity squeezes n/b to exactly five.
theorem third_order {p b n : ℕ} (pp : p.Prime) (hp : 300 < p)
    (bp : b.Prime) (h : b < p) (d : p ∣ b^2+b+1) (dp : b ∣ p^2+p+1)
    (hb : b ∣ n) (lt : p < n) (lt' : n^4 < 2 * p^4) (wh : W n ≤ p^4) : False := by
  have eq := reciprocal pp bp h d dp
  have b2 := bp.two_le
  have h₁ : 4*b < p := by
    by_contra! bad
    have b3 : 3 ≤ b := by omega
    zify at eq h bad b3
    have m := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr bad)
    nlinarith
  have h₂ : 5*p < 24*b := by
    by_contra! bad
    have hh : b ≤ 5*p := by omega
    zify at eq hh bad
    have m := mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr hh)
    nlinarith only [m,eq,show 0 < (p:ℤ) by exact_mod_cast pp.pos,
      show 0 < (b:ℤ) by exact_mod_cast bp.pos,sq_nonneg (b:ℤ)]
  have hp5 : p < 5*b := by omega
  have hn : n < 6*b := by
    have h' := Nat.pow_lt_pow_left hp5 (by decide : 4 ≠ 0)
    rw [mul_pow] at h'
    apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [mul_pow]
    norm_num at *
    omega
  obtain ⟨k,hk⟩ := hb
  have hk₁ : 4 < k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    rw [mul_comm k b,←hk]
    omega
  have hk₂ : k < 6 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    rw [mul_comm k b,←hk]
    omega
  have hs : 5 < b := by omega
  rw [hk,show k=5 by omega,mul_comm b 5,simple_product bp hs] at wh
  have h' := Nat.pow_lt_pow_left h₂ (by decide : 4 ≠ 0)
  rw [mul_pow,mul_pow] at h'
  have bulk : 10*b ≤ b^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 10 ≤ 5^3).trans (Nat.pow_le_pow_left hs.le 3))
  have h4 : b*(b^3-1)+b=b^4 := by
    rw [Nat.mul_sub_left_distrib,mul_one,←pow_succ',show (3:ℕ)+1=4 by decide]
    omega
  norm_num at h'
  omega

theorem power_eq {q r : ℕ} (hq : q.Prime) (hr : 0 < r) :
    W (q^r) + q^(2*r-1) = (q^r)^4 := by
  have hfr : (q^r).factorization q = r := by
    simp [Nat.factorization_pow,hq.factorization_self]
  rw [W,Nat.primeFactors_pow _ hr.ne', hq.primeFactors,Finset.prod_singleton,hfr,piece]
  have hl : 1 ≤ q^(2*r+1) := pow_pos hq.pos _
  rw [←Nat.mul_succ,show (q^(2*r+1)-1).succ=q^(2*r+1) by omega,←pow_add,←pow_mul]
  congr 1
  omega

theorem bigger_weight {m n q r : ℕ} (hm : 0 < m) (lt : m < n) (hq : q.Prime)
    (hr : 0 < r) (hn : n=q^r) : W m < W n := by
  have h₁ := power_eq hq hr
  have h₂ : q^(2*r-1) ≤ (q^r)^2 := by
    rw [←pow_mul]; exact Nat.pow_le_pow_right hq.pos (by omega)
  rw [←hn] at h₁ h₂
  have sq := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
  have h : m^4+n^2 < n^4 := by
    have a := Nat.mul_lt_mul_of_pos_right sq (by positivity : 0 < m^2)
    have b := Nat.mul_le_mul_left (n^2) (show m^2+1 ≤ n^2 from sq)
    nlinarith only [a,b]
  have := (bounds hm).2
  omega

theorem larger_prime_power {m n q r : ℕ} (hm : 0 < m) (lt : m < n) (hq : q.Prime)
    (hr : 0 < r) (hn : n=q^r) :
    Nat.totient (m^2)*sigma 1 (m^2) < Nat.totient (n^2)*sigma 1 (n^2) := by
  rw [factor hm,factor (hm.trans lt)]
  exact bigger_weight hm lt hq hr hn

theorem no_big_factor {p n q r : ℕ} (pp : p.Prime) (lt : p < n)
    (he : W p = W n) (lim : n^4 < 2*p^4) (hq : q.Prime) (hr : 0 < r) (d : q^r ∣ n) :
    q^r < p := by
  by_contra! bad
  have small : n < 2*p := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [mul_pow];norm_num;omega
  have hn := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) d (by omega)
  exact (bigger_weight pp.pos lt hq hr hn).ne he

theorem large_prime_case {p n : ℕ} (pp : p.Prime) (hp : 300 < p) (lt : p < n) :
    Nat.totient (p^2)*sigma 1 (p^2) ≠ Nat.totient (n^2)*sigma 1 (n^2) := by
  rw [factor pp.pos, factor (pp.pos.trans lt)]
  intro he
  have wh : W n ≤ p^4 := he ▸ (bounds pp.pos).2
  have lim : n^4 < 2*p^4 :=
    (bounds (pp.pos.trans lt)).1.trans_le (Nat.mul_le_mul_left 2 wh)
  have wp : W n=p*(p^3-1) := by
    rw [←he,square_block pp.squarefree,pp.primeFactors,prod_singleton]
  have hit : p ∣ W n := wp.symm ▸ Nat.dvd_mul_right p _
  rw [W,(Nat.prime_iff.mp pp).dvd_finsetProd_iff] at hit
  obtain ⟨b,mem,source⟩ := hit
  obtain ⟨bp,bd,nz⟩ := Nat.mem_primeFactors.mp mem
  let e := n.factorization b
  have ep : 0 < e := bp.factorization_pos_of_dvd nz bd
  have bpe : b^e < p := no_big_factor pp lt he lim bp ep (Nat.ordProj_dvd _ _)
  have blt : b < p := lt_of_le_of_lt (by
    simpa only [pow_one] using Nat.pow_le_pow_right bp.pos (show 1 ≤ e from ep)) bpe
  have pay : piece b e ∣ p*(p^3-1) := by
    rw [←wp]
    exact dvd_prod_of_mem (fun t => piece t (n.factorization t)) mem
  have src : p ∣ b^(2*e+1)-1 := by
    rcases pp.dvd_mul.mp source with h|h
    · exact (blt.not_ge (Nat.le_of_dvd bp.pos (pp.dvd_of_dvd_pow h))).elim
    · exact h
  by_cases rep : 2 ≤ e
  · have hbp : b^2 < p := (Nat.pow_le_pow_right bp.pos rep).trans_lt bpe
    exact repeated_block pp hp bp rep hbp src pay
  have e1 : e=1 := by omega
  rw [e1,show (2:ℕ)*1+1=3 by decide,geom_three bp.pos] at src
  rw [e1,piece,show (2:ℕ)*1-1=1 by decide,pow_one,show (2:ℕ)*1+1=3 by decide,
    geom_three bp.pos] at pay
  have d : p ∣ b^2+b+1 := (pp.dvd_mul.mp src).resolve_left (by
    intro h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt bp.one_lt) h
    omega)
  have db : b ∣ p^3-1 :=
    (Nat.coprime_primes bp pp |>.mpr blt.ne).dvd_of_dvd_mul_left
      ((Nat.dvd_mul_right _ _).trans pay)
  rw [geom_three pp.pos] at db
  rcases bp.dvd_mul.mp db with h|h
  · have d₁ : b-1 ∣ p*(p^3-1) :=
      (dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) b).trans pay
    exact first_order pp hp bp blt d h d₁
  · exact third_order pp hp bp blt d h bd lt lim wh

/-- A prime input cannot collide with any other positive input. -/
theorem product_at_prime {p n : ℕ} (pp : p.Prime) (hn : 0 < n)
    (he : Nat.totient (p^2) * sigma 1 (p^2) = Nat.totient (n^2) * sigma 1 (n^2)) :
    p = n := by
  rcases lt_trichotomy p n with h|h|h
  · by_cases hp : p ≤ 300
    · exact (no_product_collision pp.pos hp h he).elim
    · exact (large_prime_case pp (by omega) h he).elim
  · exact h
  · exact (larger_prime_power hn h pp (by decide : 0 < 1) (pow_one p).symm).ne he.symm |>.elim

end SunBlocks

/-!
# A large local contribution is necessary in a product collision

The entire p-part is kept on the same prime-power component, following the
block transfers in Justin Dehorty's Number Rosette project for MO 461219.
-/
namespace SunBlocks
open Finset ArithmeticFunction
variable {p q n a e : ℕ}

theorem piece_pos (qp : q.Prime) (he : 0 < e) : 0 < piece q e := by
  unfold piece
  exact Nat.mul_pos (pow_pos qp.pos _) (Nat.sub_pos_of_lt (one_lt_pow₀ qp.one_lt (by omega)))

theorem total_pos (hn : 0 < n) : 0 < W n := by
  rw [←factor hn]
  exact Nat.mul_pos (Nat.totient_pos.mpr (pow_pos hn _)) (sigma_pos _ _ (pow_ne_zero _ hn.ne'))

theorem atom (pp : p.Prime) (ha : 0 < a) : W (p^a) = piece p a := by
  rw [W,Nat.primeFactors_pow _ ha.ne',pp.primeFactors,prod_singleton]
  simp [Nat.factorization_pow,pp.factorization_self]

theorem pred_not_dvd (pp : p.Prime) {d : ℕ} (hd : 0 < d) : ¬ p ∣ p^d-1 := by
  intro h
  have t := Nat.dvd_sub (dvd_pow_self p hd.ne') h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ p pp.pos)] at t
  exact pp.not_dvd_one t

theorem cost_self (pp : p.Prime) (ha : 0 < a) :
    (piece p a).factorization p = 2*a-1 := by
  have lt : 1 < p^(2*a+1) := one_lt_pow₀ pp.one_lt (by omega)
  rw [piece,Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (by omega),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (pred_not_dvd pp (by omega))]
  simp [Nat.factorization_pow,pp.factorization_self]

theorem cost_other (pp : p.Prime) (qp : q.Prime) (pq : p ≠ q) (he : 0 < e) :
    (piece q e).factorization p = (q^(2*e+1)-1).factorization p := by
  have lt : 1 < q^(2*e+1) := one_lt_pow₀ qp.one_lt (by omega)
  have nd : ¬p ∣ q^(2*e-1) := by
    intro h
    exact pq ((Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow h))
  rw [piece,Nat.factorization_mul (pow_ne_zero _ qp.ne_zero) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,zero_add]

theorem near (hm : 0 < a) (he : W a = W n) (hn : 0 < n) : n < 2*a := by
  by_contra! h
  have top := (bounds hn).1
  rw [←he] at top
  have ht := (bounds hm).2
  have t := Nat.pow_le_pow_left h 4
  rw [mul_pow] at t
  linarith only [top,t,ht,Nat.zero_le (a^4)]

theorem local_surplus (pp : p.Prime) (ha : 2 ≤ a) (lt : p^a < n)
    (eq : W (p^a) = W n) :
    ∃ q ∈ n.primeFactors, p ≠ q ∧
      q^(n.factorization q) < p^((q^(2*n.factorization q+1)-1).factorization p) := by
  have hp := pp.two_le
  have hn := (pow_pos pp.pos a).trans lt
  have high := near (pow_pos pp.pos a) eq hn
  have deficit : n.factorization p < a := by
    by_contra! full
    have dv := (pp.pow_dvd_iff_le_factorization hn.ne').mpr full
    obtain ⟨j,hj⟩ := dv
    have big : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> simp_all
    have := Nat.mul_le_mul_left (p^a) big
    linarith
  by_contra! no
  let e := n.factorization
  let gift := fun q : ℕ => p^((piece q (e q)).factorization p)
  have pos (q) (h : q ∈ n.primeFactors) : 0 < e q :=
    (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors h)
  have value : (∏ q ∈ n.primeFactors, gift q) = p^(2*a-1) := by
    have sum : (W n).factorization p = 2*a-1 := by
      rw [←eq,atom pp (by omega),cost_self pp (by omega)]
    rw [W,Nat.factorization_prod (fun q h => (piece_pos (Nat.prime_of_mem_primeFactors h) (pos q h)).ne'),
       Finsupp.finsetSum_apply] at sum
    unfold gift
    rw [Finset.prod_pow_eq_pow_sum]
    exact congrArg (p^·) sum
  have small (q) (hq : q ∈ n.primeFactors) (ne : p ≠ q) : gift q ≤ q^e q := by
    unfold gift
    rw [cost_other pp (Nat.prime_of_mem_primeFactors hq) ne (pos q hq)]
    exact no q hq ne
  have bound : p^(2*a-1) ≤ p^(a-2)*n := by
    rw [←value]
    have id : (∏ q ∈ n.primeFactors, q^e q) = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    calc
      _ ≤ p^(a-2)*(∏ q ∈ n.primeFactors, q^e q) := by
        by_cases mem : p ∈ n.primeFactors
        · rw [←Finset.mul_prod_erase _ gift mem,←Finset.mul_prod_erase _ (fun q => q^e q) mem,
            ←mul_assoc]
          apply Nat.mul_le_mul
          · unfold gift
            rw [cost_self pp (pos p mem),←pow_add]
            apply Nat.pow_le_pow_right pp.pos
            unfold e;omega
          · exact Finset.prod_le_prod' fun q h =>
              small q (mem_of_mem_erase h) (mem_erase.mp h).1.symm
        · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (pow_pos pp.pos (a-2)))
          exact Finset.prod_le_prod' fun q h => small q h (fun a => mem (a ▸ h))
      _ = _ := by rw [id]
  have b : p^a*p ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pp.pos (a-2))
    rw [←pow_succ,←pow_add,show a-2+(a+1)=2*a-1 by omega]
    exact bound
  have := Nat.mul_le_mul_left (p^a) hp
  linarith

end SunBlocks

/-!
# Surplus requires a first return

Use the order and exponent-lifting mechanism of MO461219/Order.lean and
MO461219/Lengths/Transfer.lean. Unlike the pure-block case, the prime
is not assumed to account for the entire geometric sum.
-/
namespace SunBlocks
variable {p q e t x d : ℕ}

lemma pay_le (hp : p.Prime) (hx : 0 < x) : p^(x.factorization p) ≤ x :=
  Nat.le_of_dvd hx ((hp.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl)

lemma times_five (hx : 5 ≤ x) (u : ℕ) (hu : 1 ≤ u) : 2*u+3 ≤ x^u := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : u=0
    · subst u; simpa
    rw [pow_succ]
    have := Nat.mul_le_mul (ih (by omega)) hx
    nlinarith

lemma early_bound (hp : p.Prime) (op : Odd p) (hp5 : 5 ≤ p)
    (hx : 1 < x) (div : p ∣ x-1) (nd : ¬p ∣ x)
    (ht : 3 ≤ t) (od : Odd t) :
    p^((x^t-1).factorization p) ≤ x^(1+(t-3)/2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv := padicValNat.pow_sub_pow op hx div nd (show t ≠ 0 by omega)
  rw [one_pow,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
    ←Nat.factorization_def _ hp] at hv
  rw [hv,pow_add,pow_add,pow_one]
  apply Nat.mul_le_mul ((pay_le hp (show 0 < x-1 by omega)).trans (Nat.sub_le _ _))
  by_cases ht3 : t=3
  · subst t
    have no : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    rw [Nat.factorization_eq_zero_of_not_dvd no]
    simp
  have := Nat.odd_iff.mp od
  have h1 := Nat.le_of_dvd (by omega : 0 < x-1) div
  have alt := times_five (x:=x) (by omega) ((t-3)/2) (by omega)
  exact (pay_le hp (by omega : 0 < t)).trans (by omega)

lemma long_only (pp : p.Prime) (hp : 5 ≤ p) (qp : q.Prime) (ne : p ≠ q) (_he : 0 < e)
    (large : q^e < p^((q^(2*e+1)-1).factorization p)) :
    orderOf (q : ZMod p) = 2*e+1 ∧ 2*e+1 ∣ p-1 := by
  have : Fact p.Prime := ⟨pp⟩
  have nd : ¬p ∣ q := fun h => ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h)
  have div : p ∣ q^(2*e+1)-1 := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h,pow_zero] at large
    exact large.not_ge (Nat.one_le_pow _ _ qp.pos)
  have cast : (q : ZMod p)^(2*e+1)=1 := by
    rw [←Nat.cast_pow,← Nat.cast_one (R:=ZMod p), ZMod.natCast_eq_natCast_iff']
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ qp.pos)).mpr div).symm
  let d := orderOf (q : ZMod p)
  have dv : d ∣ 2*e+1 := orderOf_dvd_of_pow_eq_one cast
  have dc : d ∣ p-1 := ZMod.orderOf_dvd_card_sub_one
    (show (q:ZMod p) ≠ 0 from fun h => nd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  suffices eq : d = 2*e+1 from ⟨eq,eq ▸ dc⟩
  by_contra bad
  obtain ⟨t,et⟩ := dv
  have dp : 0 < d := Nat.pos_of_dvd_of_pos dc (by omega)
  have tp : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < d*t)
  have odd : Odd t := (show Odd (2*e+1) from ⟨e,rfl⟩).of_dvd_nat ⟨d,by rw [et,mul_comm]⟩
  have t3 : 3 ≤ t := by
    have := Nat.odd_iff.mp odd
    by_contra! miss
    rw [show t=1 by omega,mul_one] at et
    omega
  have xd : p ∣ q^d-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ qp.pos)).mp
    symm
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp; rw [Nat.cast_pow,Nat.cast_one]
    exact pow_orderOf_eq_one _
  have cut := early_bound pp (pp.odd_of_ne_two (by omega)) hp
    (one_lt_pow₀ qp.one_lt dp.ne') xd
    (fun h => nd (pp.dvd_of_dvd_pow h)) t3 odd
  rw [et] at large
  rw [←pow_mul,←pow_mul] at cut
  have out : d*(1+(t-3)/2) ≤ e := by
    have := Nat.mul_le_mul_left d (show 2*(1+(t-3)/2)+1 ≤ t by omega)
    nlinarith only [dp,this,et]
  exact large.not_ge (cut.trans (Nat.pow_le_pow_right qp.pos out))

end SunBlocks

namespace SunBlocks
open Finset ArithmeticFunction
variable {p q a n e : ℕ}

lemma odd_part_sum (oq : Odd q) (e : ℕ) :
    Odd (∑ j ∈ range (2*e+1), q^j) := by
  have h : (∑ j ∈ range (2*e+1), (q:ZMod 2)^j) = 1 := by
    have cast : (q:ZMod 2) = 1 := by
      rw [← Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff']
      exact Nat.odd_iff.mp oq
    simp [cast,show (2:ZMod 2)=0 by decide]
  rw [←Nat.not_even_iff_odd]
  intro ev
  have dv := even_iff_two_dvd.mp ev
  have h0 := (ZMod.natCast_eq_zero_iff _ 2).mpr dv
  push_cast at h0
  exact zero_ne_one (h0.symm.trans h)

lemma two_small (qp : q.Prime) (gt : 2 < q) (he : 0 < e) :
    2^((q^(2*e+1)-1).factorization 2) ≤ q^e := by
  let u := ∑ j ∈ range (2*e+1), q^j
  have hu : Odd u := odd_part_sum (qp.odd_of_ne_two gt.ne') e
  have h : q^(2*e+1)-1=u*(q-1) := (geom_sum_mul_of_one_le qp.one_le _).symm
  rw [h,Nat.factorization_mul (by exact hu.pos.ne') (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat,zero_add]
  exact (pay_le Nat.prime_two (by omega : 0 < q-1)).trans
    ((Nat.sub_le q _).trans (by simpa using Nat.pow_le_pow_right qp.pos he))

theorem not_two (ha : 2 ≤ a) (lt : 2^a < n) (eq : W (2^a)=W n) : False := by
  obtain ⟨q,hq,ne,high⟩ := local_surplus Nat.prime_two ha lt eq
  have qp := Nat.prime_of_mem_primeFactors hq
  have hn := (pow_pos (by decide : 0 < 2) a).trans lt
  have he := qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
  exact high.not_ge (two_small qp (lt_of_le_of_ne qp.two_le ne) he)

lemma even_atom (qp : q.Prime) (he : 0 < e) : 2 ∣ piece q e := by
  unfold piece
  rcases qp.eq_two_or_odd' with eq|ho
  · subst q
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · have := Nat.odd_iff.mp (ho.pow (n:=2*e+1))
    exact dvd_mul_of_dvd_right (by omega) _

theorem power_cost (hn : 0 < n) : 2^n.primeFactors.card ∣ W n := by
  unfold W
  rw [←prod_const]
  refine prod_dvd_prod_of_dvd _ _ ?_
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  exact even_atom qp (qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq))

lemma odd_remove (pp : p.Prime) (op : Odd p) (ha : 0 < a)
    (e : ℕ) (h : 2^e ∣ W (p^a)) : 2^e ∣ p-1 := by
  have eq : p^(2*a+1)-1=(∑ j ∈ range (2*a+1),p^j)*(p-1) :=
    (geom_sum_mul_of_one_le pp.one_le _).symm
  rw [atom pp ha,piece,eq] at h
  have h1 := ((op.pow (n:=2*a-1)).coprime_two_left.pow_left e).dvd_of_dvd_mul_left h
  exact ((odd_part_sum op a).coprime_two_left.pow_left e).dvd_of_dvd_mul_left h1

theorem min_count (pp : p.Prime) (ha : 0 < a) (lt : p^a < n)
    (eq : W (p^a)=W n) : 2 ≤ n.primeFactors.card := by
  have hn := (pow_pos pp.pos a).trans lt
  have pos := Nat.one_lt_pow ha.ne' pp.one_lt
  by_contra! small
  have sz : n.primeFactors.card=1 := by
    have := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (show 1 < n by omega))
    omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp sz
  have mem : q ∈ n.primeFactors := by simp [hq]
  have qp := Nat.prime_of_mem_primeFactors mem
  have id := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [hq,prod_singleton] at id
  exact (bigger_weight (pow_pos pp.pos a) lt qp
    (qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mem)) id).ne eq

theorem four_dvd (pp : p.Prime) (op : Odd p) (ha : 0 < a) (lt : p^a < n)
    (eq : W (p^a)=W n) : 4 ∣ p-1 := by
  have cost := power_cost ((pow_pos pp.pos a).trans lt)
  rw [←eq] at cost
  exact odd_remove pp op ha 2 ((pow_dvd_pow 2 (min_count pp ha lt eq)).trans cost)

end SunBlocks

namespace SunBlocks
open ArithmeticFunction Finset
variable {p a n : ℕ}

/-- A collision for a prime power forces a complete, not shortened,
turn. The whole length divides the predecessor of the smaller base. -/
theorem product_witness (pp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (bad : p^a ≠ n) (eq : W (p^a)=W n) :
    p^a < n ∧ 2 ≤ a ∧ 4∣p-1 ∧ 2^n.primeFactors.card ∣ p-1 ∧
    ∃ q ∈ n.primeFactors, p ≠ q ∧
      let e := n.factorization q
      orderOf (q:ZMod p) = 2*e+1 ∧ 2*e+1 ∣ p-1 ∧
      q^e < p^((q^(2*e+1)-1).factorization p) ∧
      q^(2*e-1) ∣ p^(2*a+1)-1 := by
  have lt : p^a < n := (lt_or_gt_of_ne bad).resolve_right fun h =>
    (bigger_weight hn h pp ha rfl).ne eq.symm
  have ha2 : 2 ≤ a := by
    by_contra! h
    have ans := product_at_prime pp hn (by rw [factor pp.pos,factor hn];simpa [show a=1 by omega] using eq)
    rw [show a=1 by omega,pow_one] at bad
    exact bad ans
  have op := pp.eq_two_or_odd'.resolve_left fun pt =>
    not_two ha2 (pt ▸ lt) (pt ▸ eq)
  have four := four_dvd pp op ha lt eq
  have up : 5 ≤ p := by have := pp.two_le;omega
  have dc := power_cost hn
  rw [←eq] at dc
  refine ⟨lt,ha2,four,odd_remove pp op ha _ dc,?_⟩
  obtain ⟨q,hq,neq,hg⟩ := local_surplus pp ha2 lt eq
  have qp := Nat.prime_of_mem_primeFactors hq
  have he := qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨od,dv⟩ := long_only pp up qp neq he hg
  refine ⟨q,hq,neq,od,dv,hg,?_⟩
  have cover : piece q (n.factorization q) ∣ W (p^a) := by
    rw [eq]
    exact Finset.dvd_prod_of_mem (fun q => piece q (n.factorization q)) hq
  rw [atom pp ha] at cover
  have cop := ((Nat.coprime_primes qp pp).mpr neq.symm).pow_left (2*n.factorization q-1)
      |>.pow_right (2*a-1)
  exact cop.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans cover)

/-- This covers every positive power of 2, every positive power of a
prime 3 modulo 4, and every positive power of any Fermat prime. -/
theorem product_power {p n a : ℕ} (pp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (base : p%4 ≠ 1 ∨ ∃ t : ℕ, p-1=2^t)
    (eq : Nat.totient ((p^a)^2)*sigma 1 ((p^a)^2) = Nat.totient (n^2)*sigma 1 (n^2)) :
    p^a=n := by
  by_contra bad
  rw [factor (pow_pos pp.pos a),factor hn] at eq
  obtain ⟨-, -,four, -,q,hq,-, -,dv,_⟩ := product_witness pp ha hn bad eq
  rcases base with h|⟨t,ht⟩
  · have := pp.two_le
    omega
  rw [ht] at dv
  have ho : Odd (2*n.factorization q+1) := ⟨_,rfl⟩
  have he := ((Nat.coprime_two_right.mpr ho).pow_right t).eq_one_of_dvd dv
  have := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hq)
  omega

end SunBlocks

/-!
# The radical of an odd input limits the opposite support
-/
namespace SunBlocks
open Finset ArithmeticFunction
variable {m n : ℕ}

def kernelRad (x : ℕ) := ∏ p ∈ x.primeFactors, p
def tail (x : ℕ) := ∏ p ∈ x.primeFactors, (p^(2*x.factorization p+1)-1)

lemma rad_positive (x : ℕ) : 0 < kernelRad x :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

lemma relation (hm : 0 < m) : kernelRad m * W m = m^2 * tail m := by
  have id : m^2=∏ p ∈ m.primeFactors,(p^(m.factorization p))^2 := by
    rw [Finset.prod_pow,←Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [id,kernelRad,W,tail,←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl ?_
  intro p mem
  have hp := (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd hm.ne'
    (Nat.dvd_of_mem_primeFactors mem)
  rw [piece,←mul_assoc,←pow_succ',←pow_mul,show 2*m.factorization p-1+1=m.factorization p*2 by omega]

lemma dyadic_cost (_hm : 0 < m) (ho : Odd m) (k : ℕ) (cost : 2^k ∣ W m) :
    2^k ≤ kernelRad m := by
  let e := m.factorization
  let f := fun p : ℕ => p^(2*e p-1)*(∑ j ∈ range (2*e p+1),p^j)
  have id : W m = (∏ p ∈ m.primeFactors,f p)*(∏ p ∈ m.primeFactors,(p-1)) := by
    rw [W,←prod_mul_distrib]
    refine prod_congr rfl fun p h => ?_
    have pp := Nat.prime_of_mem_primeFactors h
    unfold f e
    rw [piece,mul_assoc,geom_sum_mul_of_one_le pp.one_le]
  have co : Nat.Coprime 2 (∏ p ∈ m.primeFactors,f p) := by
    refine Nat.Coprime.prod_right fun p h => ?_
    have odd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    exact (odd.pow.mul (odd_part_sum odd _)).coprime_two_left
  rw [id] at cost
  have pos : 0 < ∏ p ∈ m.primeFactors,(p-1) :=
    prod_pos fun p h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  exact (Nat.le_of_dvd pos ((co.pow_left k).dvd_of_dvd_mul_left cost)).trans
    (Finset.prod_le_prod' fun p _ => Nat.sub_le _ _)

lemma outside_dvd (hm : 0 < m) (hn : 0 < n) (eq : W m=W n) :
    (m / Nat.gcd m n)^2 ∣ kernelRad m * tail n := by
  let g := Nat.gcd m n
  let x := m/g
  let y := n/g
  have hg := Nat.gcd_pos_of_pos_left n hm
  have xm : g*x=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have yn : g*y=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have c : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have t : m^2 ∣ n^2*(kernelRad m * tail n) := by
    have h : kernelRad m*W m * kernelRad n = n^2*(kernelRad m * tail n) := by
      rw [eq,mul_assoc,mul_comm (W n),relation hn]; ring
    rw [←h,relation hm]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [←xm,←yn,mul_pow,mul_pow,mul_assoc,xm,yn] at t
  exact (c.pow 2 2).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos hg 2) t)

lemma odd_support (hm : 0 < m) (hn : 0 < n) (ho : Odd m) (eq : W m=W n) :
    2^n.primeFactors.card ≤ kernelRad m :=
  dyadic_cost hm ho _ (eq.symm ▸ power_cost hn)

lemma disjoint_power (pp : Nat.Prime m) (op : Odd m) {a : ℕ} (ha : 0 < a) (hn : 0 < n)
    (eq : W (m^a)=W n) (ne : m^a ≠ n) : Nat.Coprime (m^a) n := by
  have hlt := (product_witness pp ha hn ne eq).1
  apply Nat.Coprime.pow_left
  apply pp.coprime_iff_not_dvd.mpr
  intro hd
  have mem := Nat.mem_primeFactors.mpr ⟨pp,hd,hn.ne'⟩
  let t := n.primeFactors.erase m
  have nt : t.Nonempty := by
    have h2 := min_count pp ha hlt eq
    apply Finset.card_pos.mp
    unfold t
    rw [card_erase_of_mem mem];omega
  obtain ⟨q,hq⟩ := nt
  let f := fun p => piece p (n.factorization p)
  have even : 2 ∣ ∏ p ∈ t, f p := by
    have mq := mem_of_mem_erase hq
    have qp := Nat.prime_of_mem_primeFactors mq
    exact (even_atom qp (qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mq))).trans
      (dvd_prod_of_mem f hq)
  have extra : (m-1)*2 ∣ W n := by
    change _ ∣ ∏ p ∈ n.primeFactors, f p
    rw [←Finset.mul_prod_erase _ f mem]
    apply Nat.mul_dvd_mul _ even
    apply dvd_mul_of_dvd_right
    rw [←geom_sum_mul_of_one_le pp.one_le]
    exact dvd_mul_left _ _
  rw [←eq,atom pp ha,piece,←geom_sum_mul_of_one_le pp.one_le] at extra
  have pay := Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt pp.one_lt)
    (show (m-1)*2 ∣ (m-1)*(m^(2*a-1)*(∑ j ∈ range (2*a+1),m^j)) from
      extra.trans (dvd_of_eq (by ring)))
  exact (op.pow.mul (odd_part_sum op a)).not_two_dvd_nat pay

end SunBlocks


/-!
# An integer gap for two distinct primes

If the smaller prime is b then the two-prime input bc is unusually
close to any smaller competing input. A first congruence modulo c
makes the gap at least b when the competing input divides c²+c+1.
-/
namespace PairGap
open SunBlocks ArithmeticFunction
variable {b c M d p a : ℕ}

def atom (b : ℕ) := b*(b^3-1)
def tri (b : ℕ) := b^2+b+1

lemma split_three (h : 1 < b) : b^3-1=(b-1)*tri b := by
  have : b^3=(b-1)*tri b+1 := by
    unfold tri
    zify [h.le]
    ring
  omega

end PairGap
namespace PairGap
open SunBlocks
variable {p a b : ℕ}
lemma no_both (_pp : p.Prime) (large : 5 ≤ p) (bp : 1 < b)
    (db : p∣tri b) : ¬p∣b-1 := by
  intro hd
  have sub : p∣(b-1)*(b+2) := dvd_mul_of_dvd_left hd _
  have d3 : p∣3 := by
    have id : tri b = 3+(b-1)*(b+2) := by
      unfold tri
      zify [bp.le];ring
    rw [id] at db
    exact (Nat.dvd_add_iff_left sub).mpr db
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) d3

lemma split_power (pp : p.Prime) (large : 5 ≤ p) (bp : 1 < b)
    (dv : p^a∣b^3-1) : p^a∣b-1 ∨ p^a∣tri b := by
  rw [split_three bp] at dv
  by_cases b1 : p∣tri b
  · exact .inr (((pp.coprime_iff_not_dvd.mpr (no_both pp large bp b1)).pow_left a).dvd_of_dvd_mul_left dv)
  exact .inl (((pp.coprime_iff_not_dvd.mpr b1).pow_left a).dvd_of_dvd_mul_right dv)

lemma shift_power {u v i j d : ℕ} (pp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (both : p^d ∣ u*v) (miss : ¬p^i∣u) (size : j+i ≤ d+1) : p^j∣v := by
  rw [pp.pow_dvd_iff_le_factorization hu.ne'] at miss
  rw [pp.pow_dvd_iff_le_factorization (Nat.mul_pos hu hv).ne',Nat.factorization_mul hu.ne' hv.ne',
    Finsupp.add_apply] at both
  rw [pp.pow_dvd_iff_le_factorization hv.ne']
  omega

end PairGap

/-!
# The gap for two blocks of arbitrary odd lengths

M is the prime power and N is the competing input. Order the two blocks
by the size E,F of the powers before subtracting one. No ordering of
their bases or exponents would give the needed bounds by itself.
-/
namespace SunLong
open SunBlocks
variable {p a M N d E F W' : ℕ}

lemma scaled (p a : ℕ) (hp : 1 < p) (ha : 0 < a) :
    piece p a * (p*(p^a)^2) = (p^a)^4 * (p*(p^a)^2-1) ∧
    piece p a + (p^a)^2 ≥ (p^a)^4 ∧ piece p a ≤ (p^a)^4 := by
  have id : p*(p^a)^2 = p^(2*a+1) := by rw [←pow_mul,mul_comm a 2,pow_succ']
  have same : p^(2*a-1)*p^(2*a+1)=(p^a)^4 := by
    rw [←pow_add,←pow_mul,show 2*a-1+(2*a+1)=a*4 by omega]
  rw [id]
  have sum : piece p a + p^(2*a-1)=(p^a)^4 := by
    rw [piece,←same,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  refine ⟨by rw [piece,←same];ring,?_,by omega⟩
  have : p^(2*a-1) ≤ (p^a)^2 := by
    rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma short (m : 0 < M) (d0 : 0 < d) (eq : M+d=N)
    (e : 1 < E) (ef : E ≤ F) (h : W' ≤ M^4)
    (link : W'*E*F=N^4*(E-1)*(F-1)) : E*d < N := by
  have n := m.trans_le (show M ≤ N by omega)
  have small : (E-1)*F ≤ (F-1)*E := by
    zify [e.le,show 1 ≤ F by omega];linarith
  have bound : (E-1)*N^2 ≤ E*M^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < F)
    have z := Nat.mul_le_mul_left (N^4*(E-1)) small
    have t := Nat.mul_le_mul_right (E*E*F) h
    linarith only [z,t,congrArg (· * E) link]
  have u : E*d*(N+M) ≤ N*N := by
    rw [Nat.sub_mul,one_mul] at bound
    have a := Nat.le_mul_of_pos_left (N^2) (show 0 < E by omega)
    have b : E*N^2 ≤ E*M^2 + N^2 := by omega
    rw [←eq] at b ⊢
    linarith only [b]
  apply Nat.lt_of_mul_lt_mul_right (a:=N)
  linarith only [u,Nat.mul_pos (Nat.mul_pos (show 0 < E by omega) d0) m]

lemma first_order (m : 0 < M) (d0 : 0 < d) (eq : M+d=N)
    (e : 1 < E) (ef : E ≤ F) (h : W' ≤ M^4) (hh : M^4 ≤ W'+M^2)
    (link : W'*E*F=N^4*(E-1)*(F-1)) :
    E*d < N ∧ N ≤ 4*E*d ∧ 4*d*(E-1)*(F-1) ≤ M*(E+F-1) := by
  have shr := short m d0 eq e ef h link
  have n := m.trans_le (show M ≤ N by omega)
  have eN := (Nat.le_mul_of_pos_right E d0).trans_lt shr
  have u : W'*E ≤ N^4*(E-1) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < F)
    rw [link];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  refine ⟨shr,?_,?_⟩
  · have t := Nat.mul_le_mul_right E hh
    have x : N^4 < M^4+4*d*N^3 := by
      rw [←eq]
      linarith only [Nat.mul_pos m (pow_pos d0 3),Nat.mul_pos (pow_pos m 2) (pow_pos d0 2),
        pow_pos d0 4]
    have z := Nat.mul_lt_mul_of_pos_right x (show 0 < E by omega)
    have v := Nat.mul_lt_mul_of_pos_right eN (pow_pos m 2)
    have b := Nat.mul_le_mul_left N (Nat.pow_le_pow_left (show M ≤ N by omega) 2)
    rw [Nat.mul_sub_left_distrib,mul_one] at u
    have aux := Nat.le_mul_of_pos_right (N^4) (show 0 < E by omega)
    have u' : W'*E+N^4 ≤ N^4*E := by omega
    have test : N < 4*E*d+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=N^3)
      linarith only [t,z,v,b,u']
    omega
  · have x : M^4+4*d*M^3 ≤ N^4 := by
      rw [←eq]
      linarith only [Nat.zero_le (M*d^3), Nat.zero_le (M^2*d^2), Nat.zero_le (d^4)]
    have z := Nat.mul_le_mul_right ((E-1)*(F-1)) x
    have t := Nat.mul_le_mul_right (E*F) h
    apply Nat.le_of_mul_le_mul_right _ (pow_pos m 3)
    zify [e.le,show 1 ≤ F by omega,show 1 ≤ E+F by omega] at link z t ⊢
    linarith only [link,z,t]

end SunLong

/-! # Why the longer block must supply one extra copy of the prime -/
namespace SunLong
open SunBlocks
variable {p a q r Q R M d E F : ℕ}

lemma separated (rp : r.Prime) (off : ¬r∣Q)
    (_q0 : 0 < Q) (q2 : Q^2 < E) (d0 : 0 < d) (e : 1 < E)
    (gap : M+d=Q*R) (shorter : E*d < Q*R) (form : F=r*R^2)
    (paid : M∣F-1) (f : 1 < F) : E^2 < F := by
  have large : E ≤ M := by
    have x := Nat.mul_le_mul_right (d-1) e.le
    rw [one_mul,Nat.mul_sub_left_distrib,mul_one] at x
    have := Nat.le_mul_of_pos_right E d0
    omega
  have dv : d ≡ Q*R [MOD M] := (Nat.modEq_iff_dvd' (show d ≤ Q*R by omega)).mpr
    (by rw [←gap,Nat.add_sub_cancel])
  have modF : F ≡ 1 [MOD M] := ((Nat.modEq_iff_dvd' f.le).mpr paid).symm
  have cong : r*d^2 ≡ Q^2 [MOD M] := by
    refine ((dv.pow 2).mul_left r).trans ?_
    rw [show r*(Q*R)^2=F*Q^2 by rw [form];ring]
    simpa only [one_mul] using modF.mul_right (Q^2)
  have high : M ≤ r*d^2 := by
    by_contra! low
    have id := cong.eq_of_lt_of_lt low (q2.trans_le large)
    exact off (rp.dvd_of_dvd_pow (show r∣Q^2 by rw [←id];exact dvd_mul_right _ _))
  apply Nat.lt_of_mul_lt_mul_right (a:=Q^2)
  have grow := Nat.mul_le_mul_left (E^2) ((q2.le.trans large).trans high)
  have stronger := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left shorter (by decide : 2 ≠ 0)) rp.pos
  rw [form]
  linarith only [grow,stronger]

lemma miss_one (pp : p.Prime) (odd : Odd p) (ha : 2 ≤ a) (e : 1 < E)
    (dist : E^2 < F) (low : p^a < 4*E*d) (hi : 4*d*(E-1)*(F-1) ≤ p^a*(E+F-1)) :
    ¬p^(a-1)∣E-1 := by
  intro hit
  let L := p^(a-1)
  have l0 : 0 < L := pow_pos pp.pos _
  have id : p^a = L*p := by unfold L;rw [←pow_succ,show a-1+1=a by omega]
  have ep : p < E := by
    have d1 : p ∣ E-1 := (dvd_pow_self _ (by omega : a-1 ≠ 0)).trans hit
    have := Nat.le_of_dvd (by omega : 0 < E-1) d1
    omega
  have price : p*E < F-1 := by
    have v := Nat.mul_lt_mul_of_pos_right ep (by omega : 0 < E)
    rw [pow_two] at dist
    omega
  have dv : L ∣ 4*d*(E-1) := dvd_mul_of_dvd_right hit _
  obtain ⟨j,t⟩ := dv
  have above : p ≤ j := by
    have s := Nat.mul_lt_mul_of_pos_right low (by omega : 0 < E-1)
    have u : p*(E-1) < j*E := by
      apply Nat.lt_of_mul_lt_mul_left (a:=L)
      rw [id] at s
      linarith only [s,congrArg (· * E) t]
    rw [Nat.mul_sub_left_distrib,mul_one] at u
    by_contra! h
    have := Nat.mul_le_mul_right E (show j+1 ≤ p by omega)
    rw [add_mul,one_mul] at this; omega
  have below : j ≤ p := by
    have bound : j*(F-1) ≤ p*(E+F-1) := by
      rw [t,id,mul_assoc,mul_assoc] at hi
      exact Nat.le_of_mul_le_mul_left hi l0
    by_contra! h
    have u := Nat.mul_le_mul_right (F-1) (show p+1 ≤ j by omega)
    rw [show E+F-1=E+(F-1) by omega,mul_add] at bound
    rw [add_mul,one_mul] at u
    omega
  have z : 4*d*(E-1) = p^a := by rw [t,le_antisymm below above,←id]
  apply (odd.pow (n:=a)).not_two_dvd_nat
  rw [←z]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2∣4) _) _

lemma force_extra (pp : p.Prime) (odd : Odd p) (ha : 2 ≤ a)
    (rp : r.Prime) (off : ¬r∣Q) (q0 : 0 < Q) (q2 : Q^2 < E) (d0 : 0 < d)
    (e : 1 < E) (ef : E ≤ F) (gap : p^a+d=Q*R) (shorter : E*d < Q*R)
    (form : F=r*R^2) (total : p^(2*a-1) ∣ (E-1)*(F-1))
    (low : Q*R ≤ 4*E*d) (hi : 4*d*(E-1)*(F-1) ≤ p^a*(E+F-1)) :
    p*p^a∣F-1 := by
  have big : E ≤ p^a := by
    have x := Nat.mul_le_mul_right (d-1) e.le
    rw [one_mul,Nat.mul_sub_left_distrib,mul_one] at x
    have := Nat.le_mul_of_pos_right E d0
    omega
  have f := e.trans_le ef
  have start := PairGap.shift_power (i:=a) (j:=a) pp (Nat.sub_pos_of_lt e)
    (Nat.sub_pos_of_lt f) total (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt e) (by omega)) (by omega)
  have dist := separated rp off q0 q2 d0 e gap shorter form start f
  have miss := miss_one pp odd ha e dist (by omega) hi
  rw [←pow_succ']
  exact PairGap.shift_power pp (Nat.sub_pos_of_lt e) (Nat.sub_pos_of_lt f) total miss (by omega)

end SunLong

namespace SunLong
open SunBlocks
variable {p a r Q R M d t Y F : ℕ}

lemma bounce (m : 0 < M) (pp : 0 < p) (eq : F-1=p*M*t) (f : 1 < F)
    {L : ℕ} (h : L∣p*M^2-1) (div : L∣F) : L∣M+t := by
  have first : p*M^2=(p*M^2-1)+1 := (Nat.sub_add_cancel (Nat.mul_pos pp (pow_pos m 2))).symm
  have u : F=p*M*t+1 := by omega
  have w : M*F=(M+t)+(p*M^2-1)*t := by
    rw [u];linarith only [congrArg (· * t) first]
  have paid := dvd_mul_of_dvd_right div M
  rw [w] at paid
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h t)).mpr paid

lemma repeated (high : 5 ≤ p) (q2 : 2 ≤ Q) (r2 : 2 ≤ r) (off : ¬r∣Q)
    (d0 : 0 < d) (small : 2*d < R) (gap : M+d=Q*R)
    (_form : R=Y*r) (higher : r ≤ Y) (yd : r∣Y)
    (eq : r*R^2-1=p*M*t) (back : Y*R∣M+t) : False := by
  have qbig := Nat.mul_le_mul_right R q2
  have pr : 0 < R := by omega
  have size : r*R^2=p*M*t+1 := by
    have := Nat.mul_pos (show 0 < r by omega) (pow_pos pr 2);omega
  have fine : 2*Q*t < r*R := by
    have u := Nat.mul_le_mul_right M high
    have v : 2*(Q*R) ≤ p*M := by omega
    apply Nat.lt_of_mul_lt_mul_right (a:=R)
    linarith only [Nat.mul_le_mul_right t v,size]
  have bound : t < R := by
    have z := Nat.le_of_dvd (by omega : 0 < M+t) back
    have u := Nat.mul_le_mul_right R higher
    have v := Nat.mul_le_mul_right t q2
    by_contra! bad
    linarith only [fine,z,u,v,gap,Nat.mul_le_mul_left Q bad,Nat.zero_le d]
  have e : t=d := by
    have hv := (dvd_mul_left R Y).trans back
    have hz : R∣M+d := by rw [gap];exact dvd_mul_left _ _
    have mt : M+t ≡ M+d [MOD R] := (Nat.modEq_zero_iff_dvd.mpr hv).trans
      (Nat.modEq_zero_iff_dvd.mpr hz).symm
    exact (Nat.ModEq.add_left_cancel' M mt).eq_of_lt_of_lt bound (by omega)
  rw [e,gap] at back
  exact off (yd.trans (Nat.dvd_of_mul_dvd_mul_right pr back))

lemma single (pp : p.Prime) (high : 5 ≤ p) (q2 : 2 ≤ Q) (r2 : 2 ≤ r)
    (d0 : 0 < d) (small : 2*d < r) (gap : p^a+d=Q*r)
    (force : p*p^a∣r*r^2-1) (back : r∣p*(p^a)^2-1) : False := by
  have rm : r < p^a := by have := Nat.mul_le_mul_right r q2;omega
  rw [←pow_succ',←pow_succ'] at force
  have good := (PairGap.split_power pp high (by omega : 1 < r) force).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < r-1) (by rw [pow_succ'];have := Nat.le_mul_of_pos_left (p^a) pp.pos;omega))
  rw [pow_succ'] at good
  obtain ⟨h,eh⟩ := good
  have size : 2*h < r := by
    have v := Nat.mul_le_mul high rm.le
    apply Nat.lt_of_mul_lt_mul_right (a:=r)
    unfold PairGap.tri at eh
    nlinarith only [eh,Nat.mul_le_mul_right h v,
      Nat.mul_le_mul_left r (show 3 ≤ r by omega),show 3 ≤ r by omega]
  have pay : r∣p^a+(r-1)*h := by
    apply bounce (F:=r^3) (pow_pos pp.pos a) pp.pos _ (one_lt_pow₀ (by omega) (by decide))
      back (dvd_pow_self _ (by decide))
    rw [PairGap.split_three (by omega),eh];ring
  have rest : r∣d+h := by
    have u : p^a+(r-1)*h+(d+h) = r*(Q+h) := by
      zify [show 1 ≤ r by omega] at gap ⊢
      linarith only [gap]
    exact (Nat.dvd_add_iff_right pay).mpr (by rw [u];exact dvd_mul_right _ _)
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < d+h) (by omega) rest

end SunLong

/-!
# The same two odd lengths govern both directions of divisibility
-/
namespace SunLong
open SunBlocks ArithmeticFunction
variable {p q r a e f : ℕ}

lemma source (hp : p.Prime) (ha : 0 < a) (hq : q.Prime) (he : 0 < e)
    (hr : r.Prime) (hf : 0 < f) (qr : q ≠ r) (eq : W (p^a)=W (q^e*r^f)) :
    piece p a = piece q e * piece r f := by
  have co := ((Nat.coprime_primes hq hr).mpr qr).pow e f
  rw [atom hp ha,←factor (Nat.mul_pos (pow_pos hq.pos e) (pow_pos hr.pos f)),
    mul_pow,Nat.totient_mul (co.pow 2 2),isMultiplicative_sigma.map_mul_of_coprime (co.pow 2 2)] at eq
  rw [←atom hq he,←atom hr hf,←factor (pow_pos hq.pos e),←factor (pow_pos hr.pos f)]
  exact eq.trans (by ring)

lemma reverse_pay (hp : p.Prime) (hr : r.Prime) (pr : p ≠ r)
    (src : piece p a = piece q e * piece r f) (_hf : 0 < f) :
    r^(2*f-1) ∣ p*(p^a)^2-1 := by
  rw [show p*(p^a)^2=p^(2*a+1) by rw [←pow_mul,mul_comm a 2,pow_succ']]
  apply (((Nat.coprime_primes hr hp).mpr pr.symm).pow (2*f-1) (2*a-1)).dvd_of_dvd_mul_left
  change r^(2*f-1) ∣ piece p a
  rw [src]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma forward_pay (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (src : piece p a = piece q e * piece r f) :
    p^(2*a-1) ∣ (q*(q^e)^2-1)*(r*(r^f)^2-1) := by
  have co := ((Nat.coprime_primes hp hq).mpr pq).pow_right (2*e-1)
  have co' := ((Nat.coprime_primes hp hr).mpr pr).pow_right (2*f-1)
  apply ((co.mul_right co').pow_left (2*a-1)).dvd_of_dvd_mul_left
  rw [show q*(q^e)^2=q^(2*e+1) by rw [←pow_mul,mul_comm e 2,pow_succ'],
    show r*(r^f)^2=r^(2*f+1) by rw [←pow_mul,mul_comm f 2,pow_succ']]
  rw [mul_mul_mul_comm]
  change p^(2*a-1) ∣ piece q e * piece r f
  rw [←src]
  exact dvd_mul_right _ _

set_option maxHeartbeats 1200000 in
lemma ordered (hp : p.Prime) (ha : 0 < a) (hq : q.Prime) (he : 0 < e)
    (hr : r.Prime) (hf : 0 < f) (qr : q ≠ r) (eq : W (p^a)=W (q^e*r^f))
    (lt : q*(q^e)^2 ≤ r*(r^f)^2) (ne : p^a ≠ q^e*r^f) : False := by
  let Q := q^e
  let R := r^f
  let E := q*Q^2
  let F := r*R^2
  have q2 : 2 ≤ Q := one_lt_pow₀ hq.one_lt he.ne'
  have r2 : 2 ≤ R := one_lt_pow₀ hr.one_lt hf.ne'
  have q0 : 0 < Q := by omega
  have r0 : 0 < R := by omega
  have qd : Q^2 < E := lt_mul_of_one_lt_left (pow_pos q0 2) hq.one_lt
  have e1 : 1 < E := (one_lt_pow₀ q2 (by decide : 2 ≠ 0)).trans qd
  have ef : E ≤ F := lt
  have np := Nat.mul_pos q0 r0
  obtain ⟨less,two,four,-⟩ := product_witness hp ha np ne eq
  have high : 5 ≤ p := by have := hp.two_le; omega
  have odd := hp.odd_of_ne_two (by omega)
  have cp := disjoint_power hp odd ha np eq ne
  have miss := hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff ha p _).mp cp)
  have pq : p ≠ q := fun h => miss (dvd_mul_of_dvd_left (h ▸ dvd_pow_self _ he.ne' : p∣q^e) _)
  have pr : p ≠ r := fun h => miss (dvd_mul_of_dvd_right (h ▸ dvd_pow_self _ hf.ne' : p∣r^f) _)
  have off : ¬r∣Q := fun h => qr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)).symm
  have src := source hp ha hq he hr hf qr eq
  have qv := (scaled q e hq.one_lt he).1
  have rv := (scaled r f hr.one_lt hf).1
  have data := scaled p a hp.one_lt ha
  have link : piece p a * E * F = (Q*R)^4 * (E-1)*(F-1) := by
    rw [src,mul_pow]
    calc
      _ = (piece q e * E)*(piece r f*F) := by ring
      _ = (Q^4*(E-1))*(R^4*(F-1)) := congrArg₂ (· * ·) qv rv
      _ = _ := by ring
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le less.le
  have gap : p^a+d=Q*R := hd.symm
  have d0 : 0 < d := by omega
  have mp := pow_pos hp.pos a
  obtain ⟨shr,lo,hi⟩ := first_order mp d0 gap e1 ef data.2.2 data.2.1 link
  have small : 2*d < R := by
    have e2 : 2*Q ≤ E := by nlinarith only [q2,qd]
    apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    linarith only [shr,Nat.mul_le_mul_right d e2]
  have extra : p*p^a ∣ F-1 := force_extra hp odd two hr off q0 qd d0 e1 ef gap shr
    rfl (forward_pay hp hq hr pq pr src) lo hi
  have back := reverse_pay hp hr pr src hf
  by_cases f1 : f=1
  · subst f
    simp only [R,F,pow_one,show (2:ℕ)*1-1=1 by decide] at gap extra small back
    exact single hp high q2 hr.two_le d0 small gap extra back
  let Y := r^(f-1)
  have yd : r∣Y := dvd_pow_self _ (by omega)
  have yh := Nat.le_of_dvd (pow_pos hr.pos (f-1)) yd
  have re : R=Y*r := by unfold R Y;rw [←pow_succ,show f-1+1=f by omega]
  have be : Y*R=r^(2*f-1) := by unfold Y R;rw [←pow_add,show f-1+f=2*f-1 by omega]
  rw [←be] at back
  obtain ⟨t,ht⟩ := extra
  have dv : Y*R∣F := by
    rw [show F=r*R^2 from rfl,pow_two,←mul_assoc]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (by rw [re];exact dvd_mul_right _ _) _) (dvd_refl _)
  have got := bounce mp hp.pos ht (e1.trans_le ef) back dv
  exact repeated high q2 hr.two_le off d0 small gap re yh yd ht got

theorem power_blocks (hp : p.Prime) (ha : 0 < a) (hq : q.Prime) (he : 0 < e)
    (hr : r.Prime) (hf : 0 < f) (qr : q ≠ r) (eq : W (p^a)=W (q^e*r^f)) : p^a=q^e*r^f := by
  by_contra ne
  rcases le_total (q*(q^e)^2) (r*(r^f)^2) with h|h
  · exact ordered hp ha hq he hr hf qr eq h ne
  rw [mul_comm (q^e)] at eq ne
  exact ordered hp ha hr hf hq he qr.symm eq h ne

end SunLong

/-! # Both of Sun's assertions with one prime power and two arbitrary bases -/
namespace SunLong
open SunBlocks ArithmeticFunction FirstReturn
variable {p a n : ℕ}

def P (t : ℕ) := Nat.totient (t^2)*sigma 1 (t^2)

theorem product_two (hp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (small : n.primeFactors.card ≤ 2) (eq : P (p^a) = P n) : p^a=n := by
  by_contra bad
  rw [P,P,factor (pow_pos hp.pos a),factor hn] at eq
  have lt := (product_witness hp ha hn bad eq).1
  have card := le_antisymm small (min_count hp ha lt eq)
  obtain ⟨q,r,qr,h⟩ := Finset.card_eq_two.mp card
  have mq : q ∈ n.primeFactors := by simp [h]
  have mr : r ∈ n.primeFactors := by simp [h]
  have hq := Nat.prime_of_mem_primeFactors mq
  have hr := Nat.prime_of_mem_primeFactors mr
  have he := hq.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mq)
  have hf := hr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mr)
  have b := two_prod hn qr h
  exact bad ((power_blocks hp ha hq he hr hf qr (eq.trans (congrArg W b))).trans b.symm)

theorem product_eight (hp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (off : p%8 ≠ 1) (eq : P (p^a)=P n) : p^a=n := by
  by_contra bad
  have z := eq
  rw [P,P,factor (pow_pos hp.pos a),factor hn] at z
  obtain ⟨-,-,-,dv,-⟩ := product_witness hp ha hn bad z
  have small : n.primeFactors.card ≤ 2 := by
    by_contra! high
    have : 8 ∣ p-1 := (pow_dvd_pow 2 (show 3 ≤ n.primeFactors.card by omega)).trans dv
    have := hp.two_le
    omega
  exact bad (product_two hp ha hn small eq)

end SunLong

/-!
# A missing divisor in a product collision with shifted exponents

For Sun MO 376777. We use the same whole odd block twice, as in the
Number Rosette transfer argument. A prime power on the shrinking side
would force an integer strictly between two consecutive integers.
-/

namespace SunShift
open FirstReturn SunLong ArithmeticFunction Finset
variable {v x p a b X Y T A B q i j : ℕ}

lemma scaled_sigma (hv : 0 < v) (hx : 0 < x) : x^2*S v ≤ S (v*x) := by
  rw [S,S,sigma_one_apply,sigma_one_apply,mul_pow,Finset.mul_sum]
  let f (u : ℕ) := x^2*u
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hx 2) h
  have sub : (v^2).divisors.image f ⊆ (v^2*x^2).divisors := by
    intro d md
    obtain ⟨u,mu,rfl⟩ := Finset.mem_image.mp md
    exact Nat.mem_divisors.mpr ⟨by
      rw [mul_comm (v^2)]
      exact Nat.mul_dvd_mul (dvd_refl _) (Nat.dvd_of_mem_divisors mu),
      (Nat.mul_pos (pow_pos hv 2) (pow_pos hx 2)).ne'⟩
  have le := Finset.sum_le_sum_of_subset sub (f:=fun d => d)
  rw [Finset.sum_image inj.injOn] at le
  exact le

lemma scaled_phi (hv : 0 < v) (hx : 0 < x) (sub : x.primeFactors ⊆ v.primeFactors) :
    D (v*x) = x^2 * D v := by
  have same : (v*x).primeFactors = v.primeFactors := by
    rw [Nat.primeFactors_mul hv.ne' hx.ne',Finset.union_eq_left.mpr sub]
  have a := Nat.totient_mul_prod_primeFactors ((v*x)^2)
  have b := Nat.totient_mul_prod_primeFactors (v^2)
  rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),same,mul_pow] at a
  rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at b
  have pos : 0< ∏ q ∈ v.primeFactors,q :=
    Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [D,D,mul_pow, a,mul_assoc (x^2),b]
  ring

lemma mul_prod {u v : ℕ} (co : u.Coprime v) : P (u*v) = P u * P v := by
  simp only [P,mul_pow,Nat.totient_mul (co.pow 2 2),
    isMultiplicative_sigma.map_mul_of_coprime (co.pow 2 2)]
  ring

lemma p_piece (hp : p.Prime) (ha : 0 < a) :
    P (p^a)=p^(2*a-1)*(p^(2*a+1)-1) := by
  rw [P,SunBlocks.factor (pow_pos hp.pos _),SunBlocks.atom hp ha]
  rfl

lemma consecutive (ty : 1 < T) (y0 : 0 < Y) (yx : Y < X) (bp : 0 < B) (grow : X*B ≤ A)
    (cop : X.Coprime (Y*B))
    (eq : X*A*(T-1)=Y*B*(T*Y-1)) : False := by
  have x0 := y0.trans yx
  have div : X∣T*Y-1 := by
    apply cop.dvd_of_dvd_mul_left
    rw [←eq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨k,hk⟩ := div
  have kt : k < T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=X)
    rw [←hk]
    exact (Nat.sub_le _ _).trans_lt ((Nat.mul_lt_mul_of_pos_left yx (by omega : 0 < T)).trans_eq
      (Nat.mul_comm T X))
  have h : Y*B < A := (Nat.mul_lt_mul_of_pos_right yx bp).trans_le grow
  have t := Nat.mul_lt_mul_of_pos_right h (Nat.sub_pos_of_lt ty)
  have claim := (Nat.mul_le_mul_left (Y*B) (by omega : k ≤ T-1)).trans_lt t
  rw [hk] at eq
  exact (Nat.mul_lt_mul_of_pos_left claim x0).ne (by linarith only [eq])

theorem shift (hp : p.Prime) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (px : p.Coprime (v*x)) (sub : x.primeFactors ⊆ v.primeFactors)
    (size : p^b < x) (free : x.Coprime (S v)) :
    P ((v*x)*p^a) ≠ P (v*p^(a+b)) := by
  intro eq
  have hx := (pow_pos hp.pos b).trans size
  have pv : p.Coprime v := (Nat.coprime_mul_iff_right.mp px).1
  have xp : x.Coprime p := (Nat.coprime_mul_iff_right.mp px).2.symm
  rw [mul_prod (px.symm.pow_right _),mul_prod (pv.symm.pow_right _),
    p_piece hp ha,p_piece hp (by omega : 0 < a+b)] at eq
  have prod (t : ℕ) : P t=D t*S t := rfl
  rw [prod (v*x),prod v,scaled_phi hv hx sub,
    show 2*(a+b)-1=2*a-1+2*b by omega,show 2*(a+b)+1=2*a+1+2*b by omega,
    pow_add p (2*a-1),pow_add p (2*a+1)] at eq
  have yx := Nat.pow_lt_pow_left size (by decide : 2 ≠ 0)
  rw [←pow_mul,mul_comm b] at yx
  have unit := Nat.mul_pos (dpos hv) (pow_pos hp.pos (2*a-1))
  apply consecutive (one_lt_pow₀ hp.one_lt (by omega : 2*a+1 ≠ 0))
    (pow_pos hp.pos _) yx (S_pos hv) (scaled_sigma hv hx)
    (((xp.pow_right _).mul_right free).pow_left 2)
  apply Nat.eq_of_mul_eq_mul_left unit
  linarith only [eq]

end SunShift

/-! # Product injectivity on any two fixed prime bases, including all exponents -/
namespace SunShift
open FirstReturn SunLong SunBlocks ArithmeticFunction Finset
variable {q p a b i j m n u d : ℕ}

lemma strict_div (hm : 0 < m) (hd : 1 < d) : P m < P (m*d) := by
  have mt : D m ≤ D (m*d) := Nat.le_of_dvd (dpos (Nat.mul_pos hm (by omega)))
    (Nat.totient_dvd_of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _))
  have sm : S m < S (m*d) := lt_of_lt_of_le
    (lt_mul_of_one_lt_left (S_pos hm) (one_lt_pow₀ hd (by decide : 2 ≠ 0)))
    (scaled_sigma hm (by omega))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left sm (dpos hm))
    (Nat.mul_le_mul_right _ mt)

lemma monotone (hq : q.Prime) (hp : p.Prime) (ij : i ≤ j) (ab : a ≤ b)
    (eq : P (q^i*p^a)=P (q^j*p^b)) : q^i*p^a=q^j*p^b := by
  have hm := Nat.mul_pos (pow_pos hq.pos i) (pow_pos hp.pos a)
  have hn := Nat.mul_pos (pow_pos hq.pos j) (pow_pos hp.pos b)
  obtain ⟨t,ht⟩ := Nat.mul_dvd_mul (pow_dvd_pow q ij) (pow_dvd_pow p ab)
  rw [ht] at hn eq ⊢
  have pos := Nat.pos_of_mul_pos_left hn
  by_cases one : t=1
  · rw [one,mul_one]
  exact ((strict_div hm (show 1 < t by omega)).ne eq).elim

lemma cross_dir (hq : q.Prime) (hp : p.Prime) (diff : q ≠ p)
    (hj : 0 < j) (ha : 0 < a) (hd : 0 < d) (size : p^d < q^u) :
    P (q^(j+u)*p^a) ≠ P (q^j*p^(a+d)) := by
  rw [pow_add q j u]
  have c := (Nat.coprime_primes hp hq).mpr diff.symm
  have cp := (c.pow_right j).mul_right (c.pow_right u)
  have sub : (q^u).primeFactors⊆(q^j).primeFactors := by
    have hu : u ≠ 0 := by
      intro hz
      rw [hz,pow_zero] at size
      exact (Nat.one_le_pow _ p hp.pos).not_gt size
    rw [Nat.primeFactors_pow _ hu,Nat.primeFactors_pow _ hj.ne']
  exact shift hp (pow_pos hq.pos j) ha hd cp sub size
    ((hq.coprime_iff_not_dvd.mpr (no_self (a:=j) hq)).pow_left _)

lemma cross_both (hq : q.Prime) (hp : p.Prime) (diff : q ≠ p)
    (hj : 0 < j) (ha : 0 < a) (ji : j < i) (ab : a < b)
    (eq : P (q^i*p^a)=P (q^j*p^b)) : False := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ji.le
  have hu : 0 < u := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab.le
  have hd : 0 < d := by omega
  rcases lt_trichotomy (p^d) (q^u) with l|l|l
  · exact cross_dir hq hp diff hj ha hd l eq
  · have cp := ((Nat.coprime_primes hp hq).mpr diff.symm).pow d u
    rw [l,Nat.coprime_self] at cp
    exact (one_lt_pow₀ hq.one_lt hu.ne').ne cp.symm
  · exact cross_dir hp hq diff.symm ha hj hu l
      (by rw [mul_comm (p^(a+d)),mul_comm (p^a)];exact eq.symm)

theorem same_primes (hq : q.Prime) (hp : p.Prime) (diff : q ≠ p)
    (hi : 0 < i) (hj : 0 < j) (ha : 0 < a) (hb : 0 < b)
    (eq : P (q^i*p^a)=P (q^j*p^b)) : q^i*p^a=q^j*p^b := by
  rcases lt_trichotomy i j with h|h|h
  · rcases le_or_gt a b with l|l
    · exact monotone hq hp h.le l eq
    exact (cross_both hq hp diff hi hb h l eq.symm).elim
  · subst j
    rcases le_total a b with l|l
    · exact monotone hq hp le_rfl l eq
    exact (monotone hq hp le_rfl l eq.symm).symm
  · rcases le_or_gt b a with l|l
    · exact (monotone hq hp h.le l eq.symm).symm
    exact (cross_both hq hp diff hj ha h l eq).elim

lemma one_side (hm : 0 < m) (hn : 0 < n) (hm1 : m.primeFactors.card ≤ 1) (hn2 : n.primeFactors.card ≤ 2)
    (eq : P m=P n) : m=n := by
  have t := Nat.prod_primeFactors_pow_factorization hm.ne'
  rcases lt_or_eq_of_le hm1 with h|h
  · rw [card_eq_zero.mp (by omega : m.primeFactors.card=0),prod_empty] at t
    rw [t] at eq ⊢
    by_contra bad
    exact no_product_collision (by decide : 0 < 1) (by decide) (by omega : 1 < n) eq
  obtain ⟨p,hp⟩ := card_eq_one.mp h
  have mem : p∈m.primeFactors := by simp [hp]
  have Pp := Nat.prime_of_mem_primeFactors mem
  have pos := Pp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors mem)
  rw [hp,prod_singleton] at t
  exact t.trans (product_two Pp pos hn hn2 (by rw [←t];exact eq))

/-- Both inputs together may use at most two distinct primes. -/
theorem product_union (hm : 0 < m) (hn : 0 < n) (few : (m*n).primeFactors.card ≤ 2)
    (eq : (m^2).totient*sigma 1 (m^2)=(n^2).totient*sigma 1 (n^2)) : m=n := by
  have ms := Nat.primeFactors_mono (dvd_mul_right m n) (Nat.mul_pos hm hn).ne'
  have ns := Nat.primeFactors_mono (dvd_mul_left n m) (Nat.mul_pos hm hn).ne'
  have mx := (card_le_card ms).trans few
  have nx := (card_le_card ns).trans few
  rcases lt_or_eq_of_le mx with h|h
  · exact one_side hm hn (by omega) nx eq
  rcases lt_or_eq_of_le nx with k|k
  · exact (one_side hn hm (by omega) mx eq.symm).symm
  have s := Finset.eq_of_subset_of_card_le ms (by omega)
  have r := Finset.eq_of_subset_of_card_le ns (by omega)
  obtain ⟨q,p,diff,mp⟩ := card_eq_two.mp h
  have np := r.trans (s.symm.trans mp)
  have mq : q∈m.primeFactors := by simp [mp]
  have mp' : p∈m.primeFactors := by simp [mp]
  have nq : q∈n.primeFactors := by simp [np]
  have np' : p∈n.primeFactors := by simp [np]
  have hq := Nat.prime_of_mem_primeFactors mq
  have hp := Nat.prime_of_mem_primeFactors mp'
  have h1 := hq.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors mq)
  have h2 := hq.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors nq)
  have h3 := hp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors mp')
  have h4 := hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors np')
  rw [two_prod hm diff mp,two_prod hn diff np] at eq ⊢
  exact same_primes hq hp diff h1 h2 h3 h4 eq

end SunShift

/-!
# A second condition on the *same* first return

Sun, MO 376777. For an odd prime p congruent to one modulo eight,
every divisor of the product at p^a is a square modulo p. In particular
the predecessor of a large returning component must pass that test.
-/
namespace SunReturn
open SunLong SunBlocks SunShift ArithmeticFunction
variable {p q a n d s : ℕ}

lemma divisor_square (pp : p.Prime) (mod8 : p%8=1) (ha : 0 < a)
    (dvd : n ∣ P (p^a)) : IsSquare (n : ZMod p) := by
  have : Fact p.Prime := ⟨pp⟩
  have not2 : p ≠ 2 := by omega
  have aux (q : ℕ) (qp : q.Prime) (hit : q∣P (p^a)) : IsSquare (q:ZMod p) := by
    have : Fact q.Prime := ⟨qp⟩
    by_cases two : q=2
    · rw [two,Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff not2).mpr (.inl mod8)
    rw [p_piece pp ha] at hit
    rcases qp.dvd_mul.mp hit with h|h
    · have eq := (Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow h)
      rw [eq,ZMod.natCast_self]
      exact ⟨0,by simp⟩
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) two).mpr
    have e : (p:ZMod q)^(2*a+1)=1 := by
      rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod q)]
      exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pp.pos)).mpr h).symm
    exact ⟨(p:ZMod q)^(a+1),by rw [←pow_add,show a+1+(a+1)=2*a+1+1 by omega,
      pow_succ,e,one_mul]⟩
  revert dvd
  refine induction_on_primes (motive:=fun t => t ∣ P (p^a) → IsSquare (t:ZMod p)) ?_ ?_ ?_ n
  · intro _;exact ⟨0,by simp⟩
  · intro _;exact ⟨1,by simp⟩
  · intro r t rp ih h
    rw [Nat.cast_mul]
    exact (aux r rp ((dvd_mul_right r t).trans h)).mul (ih ((dvd_mul_left t r).trans h))

lemma witness (pp : p.Prime) (mod8 : p%8=1) (ha : 0 < a) (hn : 0 < n)
    (bad : p^a ≠ n) (eq : P (p^a)=P n) :
    ∃ x : ZMod p, x ≠ 1 ∧ IsSquare (x-1) ∧
      ∃ e : ℕ, 0 < e ∧ orderOf x=2*e+1 ∧ 2*e+1∣p-1 := by
  have w := eq
  rw [P,P,factor (pow_pos pp.pos a),factor hn] at w
  obtain ⟨-,-,-,-,q,hq,_,orq,dv,-⟩ := product_witness pp ha hn bad w
  have qp := Nat.prime_of_mem_primeFactors hq
  have he := qp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hit : q-1 ∣ P (p^a) := by
    rw [eq,P,factor hn]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun r => piece r (n.factorization r)) hq)
    apply dvd_mul_of_dvd_right
    simpa using Nat.sub_dvd_pow_sub_pow q 1 (2*n.factorization q+1)
  have sq := divisor_square pp mod8 ha hit
  rw [Nat.cast_sub qp.one_lt.le,Nat.cast_one] at sq
  refine ⟨(q:ZMod p),?_,sq,_,he,orq,dv⟩
  intro h
  rw [orderOf_eq_one_iff.mpr h] at orq
  omega

def NoPredecessor (p d : ℕ) : Prop :=
  ∀ x : ZMod p, x^d=1 → IsSquare (x-1) → x=1

theorem product_filter (pp : p.Prime) (mod8 : p%8=1) (ha : 0 < a) (hn : 0 < n)
    (shape : p-1=d*2^s) (test : NoPredecessor p d) (eq : P (p^a)=P n) : p^a=n := by
  by_contra bad
  obtain ⟨x,ne,sq,e,_,ord,dv⟩ := witness pp mod8 ha hn bad eq
  rw [shape] at dv
  have co : Nat.Coprime (2*e+1) 2 := Nat.coprime_two_right.mpr (by exact ⟨e,rfl⟩)
  have ret := (co.pow_right s).dvd_of_dvd_mul_right dv
  exact ne (test x (orderOf_dvd_iff_pow_eq_one.mp (by rw [ord];exact ret)) sq)

lemma cubic (pp : p.Prime) {t : ℕ} (shape : p-1=12*t)
    (fail : (-3 : ZMod p)^(3*t) ≠ 1) : NoPredecessor p 3 := by
  have : Fact p.Prime := ⟨pp⟩
  intro x rot sq
  by_contra ne
  have cyclo : x^2+x+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination rot
  have identity : (x-1)^2=(-3)*x := by linear_combination cyclo
  obtain ⟨z,hz⟩ := sq
  have nz : z ≠ 0 := fun e => sub_ne_zero.mpr ne (by rw [hz,e,zero_mul])
  have eq : ((x-1)^2)^(3*t)=1 := by
    rw [hz,←pow_two,←pow_mul,←pow_mul,show 2*(2*(3*t))=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one nz
  rw [identity,mul_pow,pow_mul x,rot,one_pow,mul_one] at eq
  exact fail eq

theorem product_97 (ha : 0 < a) (hn : 0 < n)
    (eq : ((97^a)^2).totient * sigma 1 ((97^a)^2) = (n^2).totient * sigma 1 (n^2)) :
    97^a=n := by
  have pp : Nat.Prime 97 := by decide
  exact product_filter pp (by decide) ha hn (s:=5) (d:=3) (by decide)
    (cubic pp (t:=8) (by decide) (by decide)) eq

end SunReturn

/-!
# How many copies of p can occur in the totient of a product competitor?

For a collision P(p^a) = P(n), the p-part of φ(n²) is at most p.
The key is to save one factor of 2 precisely on the blocks which put
any p into the totient. All other blocks use the geometric sum bound.
-/
namespace SunReserve
open SunBlocks FirstReturn SunTowers SunLong SunShift
open Finset hiding val
variable {p q e a n : ℕ}

def fee (p t : ℕ) := if p∣D t then 1 else 2

lemma prime_exp (hn : 0 < n) (h : q∈n.primeFactors) : 0 < n.factorization q :=
  (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors h)

lemma prime_sigma (hq : q.Prime) (e : ℕ) : S (q^e) ≤ 2*(q^e)^2 := by
  have h := sum_identity (a:=e) hq
  rw [pow_succ,show 2*e=e*2 by omega,pow_mul] at h
  have t : (q^e)^2*q ≤ (q-1)*(2*(q^e)^2) := by
    have hq' := hq.two_le
    linarith only [Nat.mul_le_mul_left ((q^e)^2) (show q ≤ 2*(q-1) by omega)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hq.one_lt)
  omega

lemma block (hp : p.Prime) (high : 5 ≤ p) (hq : q.Prime) (ne : p ≠ q) (he : 0 < e) :
    ordProj[p] (piece q e) * ordProj[p] (D (q^e)) ≤ fee p (q^e) * (q^e)^2 := by
  have de := (dpos (pow_pos hq.pos e)).ne'
  have se := (S_pos (pow_pos hq.pos e)).ne'
  have local_eq : piece q e = D (q^e)*S (q^e) := (p_piece hq he).symm
  have combined : ordProj[p] (piece q e) =
      ordProj[p] (D (q^e)) * ordProj[p] (S (q^e)) := by
    rw [local_eq,Nat.ordProj_mul p de se]
  unfold fee
  split_ifs with hit
  · have small : ordProj[p] (piece q e) ≤ q^e := by
      by_contra! large
      change q^e < p^((piece q e).factorization p) at large
      rw [cost_other hp hq ne he] at large
      have ret := (long_only hp high hq ne he large).1
      rw [d_power hq he] at hit
      have h : p∣q-1 := (hp.dvd_mul.mp hit).resolve_left (fun h =>
        ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)))
      have one : (q:ZMod p)=1 := by
        rw [←Nat.cast_one (R:=ZMod p)]
        exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr h).symm
      rw [orderOf_eq_one_iff.mpr one] at ret
      omega
    have h := (Nat.le_mul_of_pos_right (ordProj[p] (D (q^e))) (Nat.ordProj_pos (S (q^e)) p))
    rw [←combined] at h
    rw [one_mul,pow_two]
    exact Nat.mul_le_mul small (h.trans small)
  · have one : ordProj[p] (D (q^e))=1 := by
      rw [Nat.factorization_eq_zero_of_not_dvd hit,pow_zero]
    rw [combined,one,one_mul,mul_one]
    exact (Nat.ordProj_le p se).trans (prime_sigma hq e)

lemma prod_proj {s : Finset ℕ} {f : ℕ → ℕ} (p : ℕ) (h : ∀ q ∈ s, 0 < f q) :
    ordProj[p] (∏ q ∈ s,f q) = ∏ q ∈ s,ordProj[p] (f q) := by
  rw [Nat.factorization_prod (fun q m => (h q m).ne'),Finsupp.finsetSum_apply,
    Finset.prod_pow_eq_pow_sum]

lemma costs (hp : p.Prime) (hn : 0 < n) (paid : p∣D n) :
    2*(∏ q ∈ n.primeFactors,fee p (q^n.factorization q)) ≤ 2^n.primeFactors.card := by
  rw [den_factor hn] at paid
  obtain ⟨r,hr,hit⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp paid
  have t : ∏ q ∈ n.primeFactors.erase r,fee p (q^n.factorization q) ≤
      ∏ _q ∈ n.primeFactors.erase r, (2:ℕ) := by
    apply prod_le_prod' ; intro q _
    unfold fee;split <;> decide
  have u := Nat.mul_le_mul_left 2 t
  rw [←Finset.mul_prod_erase _ (fun q => fee p (q^n.factorization q)) hr]
  have one : fee p (r^n.factorization r)=1 := if_pos hit
  rw [one,one_mul]
  rw [←Finset.prod_const (s:=n.primeFactors),←Finset.mul_prod_erase _ (fun _ => (2:ℕ)) hr]
  exact u

lemma budget (hp : p.Prime) (high : 5 ≤ p) (ha : 0 < a) (hn : 0 < n) (ne : p^a ≠ n)
    (eq : W (p^a)=W n) : (D n).factorization p ≤ 1 := by
  have cop := disjoint_power hp (hp.odd_of_ne_two (by omega)) ha hn eq ne
  have miss := hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff ha p n).mp cop)
  by_cases paid : p∣D n
  · let V := ordProj[p] (D n)
    let G := p^(2*a-1)
    let F := ∏ q ∈ n.primeFactors, fee p (q^n.factorization q)
    have pressure : G*V ≤ F*n^2 := by
      have g : ordProj[p] (W n)=G := by
        rw [←eq,atom hp ha,cost_self hp ha]
      have cover (q) (h : q ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors h
      have pos (q) (h : q ∈ n.primeFactors) :=
        piece_pos (cover q h) (prime_exp hn h)
      have den (q) (h : q ∈ n.primeFactors) :=
        dpos (pow_pos (cover q h).pos (n.factorization q))
      have total : n^2=∏ q ∈ n.primeFactors,(q^n.factorization q)^2 := by
        rw [prod_pow,←Nat.prod_primeFactors_pow_factorization hn.ne']
      unfold V F
      rw [←g,W,den_factor hn,prod_proj p pos,prod_proj p den,←prod_mul_distrib,
        total,←prod_mul_distrib]
      apply Finset.prod_le_prod'
      intro q mq
      have diff : p ≠ q := fun e => miss (e ▸ Nat.dvd_of_mem_primeFactors mq)
      exact block hp high (cover _ mq) diff (prime_exp hn mq)
    have k := (product_witness hp ha hn ne eq).2.2.2.1
    have cost : 2*F < p := (costs hp hn paid).trans_lt
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) k).trans_lt (by omega))
    have sq : n^2 < 2*(p^a)^2 := by
      have a1 := (bounds hn).1
      rw [←eq] at a1
      have a2 := (bounds (pow_pos hp.pos a)).2
      apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      linarith only [a1,a2,Nat.zero_le ((p^a)^4)]
    have H : F*n^2 < p*(p^a)^2 := by
      linarith only [Nat.mul_le_mul_left F sq.le,Nat.mul_lt_mul_of_pos_right cost (pow_pos (pow_pos hp.pos a) 2)]
    have relation : p*(p^a)^2 = G*p^2 := by
      unfold G;rw [←pow_mul,←pow_succ',←pow_add,show a*2+1=2*a-1+2 by omega]
    rw [relation] at H
    have bound := Nat.lt_of_mul_lt_mul_left (pressure.trans_lt H)
    have z := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      (show p^((D n).factorization p) < p^2 from bound)
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd paid];omega

end SunReserve

/-!
# Two inverse factors per base, with an exact denominator bound

Adapted from the earlier Number Rosette ratio count (Steps and Count).
Here a size q contributes (q-1)^2/q^2 and size q^(2e+1) contributes
q^(2e+1)/(q^(2e+1)-1). Numerator charges are now counted at p.
-/
namespace SunReserve
open FirstReturn SunTowers
open Finset hiding val
noncomputable section

structure Step where
  size : ℕ
  base : Bool

namespace Step
def A (t : Step) := if t.base then (t.size-1)^2 else t.size
def B (t : Step) := if t.base then t.size^2 else t.size-1
def jump (t : Step) := if t.base then 3 else 2
def value (t : Step) : ℚ := (t.A:ℚ)/t.B

def valid (t : Step) : Prop := 1 < t.size

variable {t : Step}

lemma apos (v : valid t) : 0 < t.A := by
  unfold A; unfold valid at v; split
  · exact pow_pos (by omega) _
  omega
lemma bpos (v : valid t) : 0 < t.B := by
  unfold B; unfold valid at v; split
  · exact pow_pos (by omega) _
  omega
lemma pos (v : valid t) : 0 < t.value :=
  div_pos (by exact_mod_cast apos v) (by exact_mod_cast bpos v)

lemma value_bounds (v : valid t) :
    (t.size:ℚ)*(1-t.value) ≤ 2 ∧ (t.size:ℚ)*(1-t.value⁻¹) ≤ 2 := by
  have h : (0:ℚ) < t.A := by exact_mod_cast apos v
  have k : (0:ℚ) < t.B := by exact_mod_cast bpos v
  have d : t.size*t.B ≤ t.size*t.A+2*t.B ∧ t.size*t.A ≤ t.size*t.B+2*t.A := by
    have m : 1 ≤ t.size := v.le
    unfold A B
    split
    · zify [m]
      constructor <;> nlinarith [show (1:ℤ) < t.size by exact_mod_cast (show 1 < t.size from v),
        sq_nonneg ((t.size:ℤ)-1)]
    · zify [m];constructor <;> linarith
  have f : (t.size:ℚ)*t.B ≤ (t.size:ℚ)*t.A+2*t.B := by exact_mod_cast d.1
  have g : (t.size:ℚ)*t.A ≤ (t.size:ℚ)*t.B+2*t.A := by exact_mod_cast d.2
  unfold value
  rw [inv_div]
  constructor <;> field_simp <;> linarith only [f,g]

lemma bounds {Z : ℕ} (v : valid t) (small : Z < t.size) :
    (Z:ℚ)*(1-t.value) ≤ 2 ∧ (Z:ℚ)*(1-t.value⁻¹) ≤ 2 := by
  have rule (x : ℚ) (h : (t.size:ℚ)*x ≤ 2) : (Z:ℚ)*x ≤ 2 := by
    by_cases hx : 0 ≤ x
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast small.le) hx).trans h
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg Z) (le_of_not_ge hx)).trans (by norm_num)
  exact ⟨rule _ (value_bounds v).1,rule _ (value_bounds v).2⟩

lemma height {h Z : ℕ} (_v : valid t) (_hz : 0 < Z) (small : t.size ≤ Z*h) :
    Z*(h*max t.A t.B) ≤ (Z*h)^t.jump := by
  rw [←mul_assoc]
  unfold A B jump
  split
  · rw [show (3:ℕ)=2+1 by decide,pow_succ' (Z*h) 2]
    apply Nat.mul_le_mul_left
    exact max_le (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left small _)
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (by omega)

end Step

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {C : ℕ}

lemma fall {f : ι → ℚ}
    (pos : ∀ i ∈ s,0 < f i) (h : ∀ i ∈ s,(C:ℚ)*(1-f i) ≤ 2) :
    (C:ℚ)*(1-∏ i ∈ s,f i) ≤ 2*(s.card:ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s miss ih =>
    have low := ih (fun j hj => pos j (mem_insert_of_mem hj))
      (fun j hj => h j (mem_insert_of_mem hj))
    have first := h i (mem_insert_self _ _)
    have x := pos i (mem_insert_self _ _)
    rw [prod_insert miss,card_insert_of_notMem miss,Nat.cast_add,Nat.cast_one]
    by_cases le : f i ≤ 1
    · nlinarith only [first,mul_le_mul_of_nonneg_left low x.le,
        mul_le_mul_of_nonneg_right le (show 0 ≤ 2*(s.card:ℚ) by positivity)]
    have ge : 1 ≤ f i := by linarith
    have prod := Finset.prod_nonneg (s:=s) (f:=f)
      (fun j hj => (pos j (mem_insert_of_mem hj)).le)
    linarith only [low,mul_le_mul_of_nonneg_left (le_mul_of_one_le_left prod ge) (Nat.cast_nonneg C)]

end
end SunReserve

/-!
# A quantitative test on both sides of a rational target

If every remaining division is too small to move the product, the gap
between distinct fractions of bounded height cannot be filled.
-/
namespace SunReserve
open FirstReturn
open Finset hiding val
noncomputable section

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {t : ι → Step} {p A B Z T L : ℕ}

lemma last_gap (valid : ∀ i ∈ s, Step.valid (t i))
    (_a : 0 < A) (b : 0 < B) (ne : A ≠ B) (bl : B+1 ≤ L)
    (z : 2*s.card+2 ≤ Z) (tall : Z*L < T)
    (eq : (A:ℚ)/B * ∏ i ∈ s,(t i).value = 1-(T:ℚ)⁻¹) :
    ∃ i ∈ s, (t i).size ≤ Z*L := by
  by_contra! all
  let X : ℚ := ∏ i ∈ s,(t i).value
  let C : ℕ := Z*L
  have cp : 0 < (C:ℚ) := by
    have l : 0 < L := by omega
    have zz : 0 < Z := by omega
    unfold C;positivity
  have bt : (C:ℚ) < T := by exact_mod_cast tall
  have tp := cp.trans bt
  have bp : (0:ℚ) < B := by exact_mod_cast b
  have xp : 0 < X := prod_pos fun i h => Step.pos (valid i h)
  have c1 : (C:ℚ)*(T:ℚ)⁻¹ < 1 := by rw [←div_eq_mul_inv,div_lt_one tp];exact bt
  have e : (A:ℚ)*X=B*(1-(T:ℚ)⁻¹) := by
    rw [div_mul_eq_mul_div,div_eq_iff bp.ne'] at eq
    exact eq.trans (mul_comm _ _)
  have allowance (x : ℕ) (hx : x ≤ L) : (1+2*(s.card:ℚ))*x < C := by
    have hz : 1+2*s.card < Z := by omega
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left _ hx)
      (Nat.mul_lt_mul_of_pos_right hz (show 0 < L by omega))
  rcases lt_or_gt_of_ne ne with lt|gt
  · have bd : (C:ℚ)*(1-X⁻¹) ≤ 2*s.card := by
      unfold X
      rw [←Finset.prod_inv_distrib]
      exact fall (fun i h => inv_pos.mpr (Step.pos (valid i h)))
        (fun i h => (Step.bounds (valid i h) (all i h)).2)
    have da : (A:ℚ)+1 ≤ B := by exact_mod_cast lt
    have pos : (0:ℚ) ≤ 1-(T:ℚ)⁻¹ := by
      have one : (1:ℚ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ one)
    have d : (C:ℚ)*(B-A) ≤ (1+2*(s.card:ℚ))*B := by
      have be := mul_le_mul_of_nonneg_left bd pos
      have l' := mul_le_of_le_one_left (show (0:ℚ) ≤ 2*s.card by positivity)
        (show 1-(T:ℚ)⁻¹ ≤ 1 by exact sub_le_self _ (by positivity))
      have bb : (C:ℚ)*(1-(A:ℚ)/B) ≤ 1+2*s.card := by
        have r : (A:ℚ)/B=(1-(T:ℚ)⁻¹)*X⁻¹ := by
          rw [←div_eq_mul_inv,div_eq_div_iff bp.ne' xp.ne']
          exact e.trans (mul_comm _ _)
        rw [r]
        linarith only [be,l',c1]
      field_simp at bb
      linarith only [bb]
    linarith only [d,allowance B (by omega),mul_le_mul_of_nonneg_left da cp.le]
  · have bd : (C:ℚ)*(1-X) ≤ 2*s.card :=
      fall (fun i h => Step.pos (valid i h)) (fun i h => (Step.bounds (valid i h) (all i h)).1)
    have da : (B:ℚ)+1 ≤ A := by exact_mod_cast gt
    have r : (A:ℚ)*X ≤ B := e.trans_le (mul_le_of_le_one_right bp.le (sub_le_self _ (by positivity)))
    have low := mul_le_mul_of_nonneg_right da xp.le
    have lo : (1:ℚ) ≤ (B+1)*(1-X) := by linarith only [r,low]
    have pay := allowance (B+1) bl
    push_cast at pay
    have pos : (0:ℚ) < (B:ℚ)+1 := by positivity
    linarith only [mul_le_mul_of_nonneg_left bd pos.le,
      mul_le_mul_of_nonneg_left lo cp.le,pay,pos]

theorem count (valid : ∀ i ∈ s, Step.valid (t i))
    (a : 0 < A) (b : 0 < B) (bl : B+1 ≤ L) (z : 2*s.card+2 ≤ Z)
    (fees : A.factorization p + (∑ i ∈ s, (t i).A.factorization p) < B.factorization p)
    (eq : (A:ℚ)/B * ∏ i ∈ s,(t i).value = 1-(T:ℚ)⁻¹) :
    T ≤ (Z*L)^(∏ i ∈ s,(t i).jump) := by
  induction s using Finset.strongInductionOn generalizing A B L with
  | _ s ih =>
    have le : 0 < ∏ i ∈ s,(t i).jump :=
      prod_pos fun i _ => by unfold Step.jump;split <;> decide
    have lp : 0 < L := by omega
    have zp : 0 < Z := by omega
    by_cases done : T ≤ Z*L
    · exact done.trans (by simpa using Nat.pow_le_pow_right (Nat.mul_pos zp lp) (Nat.succ_le_of_lt le))
    have ne : A ≠ B := by
      rintro rfl
      omega
    obtain ⟨i,mem,small⟩ := last_gap valid a b ne bl z (by omega : Z*L < T) eq
    let l := L*max (t i).A (t i).B
    have va := valid i mem
    have ap := Step.apos va
    have bp := Step.bpos va
    rw [←Finset.add_sum_erase _ _ mem] at fees
    have zz : 2*(s.erase i).card+2 ≤ Z := by rw [card_erase_of_mem mem];omega
    have tag : (A*(t i).A).factorization p +
        (∑ j ∈ s.erase i,(t j).A.factorization p) < (B*(t i).B).factorization p := by
      rw [Nat.factorization_mul a.ne' ap.ne',Nat.factorization_mul b.ne' bp.ne',
        Finsupp.add_apply,Finsupp.add_apply]
      omega
    have hl : B*(t i).B+1 ≤ l := by
      exact (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right (show B < L by omega) bp)).trans
        (Nat.mul_le_mul_left _ (le_max_right _ _))
    have next : (↑(A*(t i).A:ℕ):ℚ)/↑(B*(t i).B:ℕ) *
        (∏ j ∈ s.erase i,(t j).value)=1-(T:ℚ)⁻¹ := by
      rw [←Finset.mul_prod_erase _ _ mem,←mul_assoc] at eq
      rw [Nat.cast_mul,Nat.cast_mul,←div_mul_div_comm]
      exact eq
    have less := ih (s.erase i) (erase_ssubset mem)
      (fun _ h => valid _ (mem_of_mem_erase h)) (Nat.mul_pos a ap) (Nat.mul_pos b bp)
      hl zz tag next
    rw [←Finset.mul_prod_erase s _ mem,pow_mul]
    exact less.trans (Nat.pow_le_pow_left (Step.height va zp small) _)

end
end SunReserve

/-! # The product and height of the two inverse multipliers at each prime -/
namespace SunReserve
open SunBlocks FirstReturn SunTowers SunLong SunShift
open Finset hiding val
noncomputable section

def grid (n : ℕ) := n.primeFactors ×ˢ ({true,false} : Finset Bool)
def entry (n : ℕ) (c : ℕ × Bool) : Step :=
  if c.2 then ⟨c.1,true⟩ else ⟨c.1^(2*n.factorization c.1+1),false⟩

variable {p q n a : ℕ}

lemma grid_size (n : ℕ) : (grid n).card = n.primeFactors.card*2 := by
  simp [grid,Finset.card_product]

lemma grid_gain (n : ℕ) : ∏ i ∈ grid n,(entry n i).jump=6^n.primeFactors.card := by
  rw [grid,Finset.prod_product]
  simp [entry,Step.jump]

lemma grid_valid (n : ℕ) : ∀ i ∈ grid n, Step.valid (entry n i) := by
  rintro ⟨q,b⟩ m
  have hq := (Nat.prime_of_mem_primeFactors (mem_product.mp m).1).one_lt
  cases b
  · exact one_lt_pow₀ hq (by omega : 2*n.factorization q+1 ≠ 0)
  · exact hq

lemma full_value (hn : 0 < n) (hq : q ∈ n.primeFactors) :
    (entry n (q,true)).value*(entry n (q,false)).value=(R (q^n.factorization q))⁻¹ := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have big := qp.pos
  have pos := prime_exp hn hq
  rw [r_ceiling qp pos]
  simp only [entry,Step.value,Step.A,Step.B,if_true,if_false,Bool.false_eq_true,
    Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow (2*n.factorization q+1) q big),Nat.cast_one,
    ceilingR,mul_inv,inv_div]
  congr 1
  rw [inv_eq_one_div]
  have e : 0 < (q:ℚ)^(2*n.factorization q+1)-1 := sub_pos.mpr
    (one_lt_pow₀ (show (1:ℚ) < q by exact_mod_cast qp.one_lt) (by omega))
  field_simp

lemma grid_value (hn : 0 < n) : ∏ i ∈ grid n,(entry n i).value=(R n)⁻¹ := by
  have rr : R n=∏ q ∈ n.primeFactors,R (q^n.factorization q) := by
    rw [R,s_factor hn,den_factor hn,Nat.cast_prod,Nat.cast_prod,← Finset.prod_div_distrib]
    rfl
  rw [grid,Finset.prod_product,rr,←Finset.prod_inv_distrib]
  refine prod_congr rfl fun q hq => ?_
  rw [prod_insert (by decide : true ∉ ({false}:Finset Bool)),prod_singleton]
  exact full_value hn hq

lemma grid_cost (hp : p.Prime) (hn : 0 < n) (miss : ¬p∣n) :
    ∑ i ∈ grid n,(entry n i).A.factorization p=2*(D n).factorization p := by
  rw [grid,Finset.sum_product,den_factor hn]
  have h : ∀ q ∈ n.primeFactors, D (q^n.factorization q) ≠ 0 :=
    fun _ hq => (dpos (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)).ne'
  rw [Nat.factorization_prod h,Finsupp.finsetSum_apply,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have qp := Nat.prime_of_mem_primeFactors hq
  have off : ¬p∣q := fun d => miss (d.trans (Nat.dvd_of_mem_primeFactors hq))
  have zero (d : ℕ) : (q^d).factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun v => off (hp.dvd_of_dvd_pow v)
  rw [sum_insert (by decide : true ∉ ({false}:Finset Bool)),sum_singleton,
    d_power qp (prime_exp hn hq)]
  change ((q-1)^2).factorization p+(q^(2*n.factorization q+1)).factorization p=
    2*(q^(2*n.factorization q-1)*(q-1)).factorization p
  rw [zero,Nat.factorization_mul (pow_pos qp.pos _).ne' (Nat.sub_pos_of_lt qp.one_lt).ne',
    Finsupp.add_apply,zero,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,add_zero,zero_add]

end
end SunReserve

/-!
# An elementary exponent bound for the product in Sun MO 376777

Only one factor p can occur in φ(n²). Use that fact to reserve a
factor p in the denominator of every partial product at the two
Number Rosette scales q and q^(2e+1). No analytic input is required.
-/
namespace SunReserve
open SunBlocks FirstReturn SunTowers SunLong SunShift ArithmeticFunction
open Finset hiding val

variable {p n a : ℕ}

lemma count_power (k : ℕ) : 2*k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases k0 : k=0
    · subst k;decide
    rw [pow_succ];omega

lemma balance (hp : p.Prime) (ha : 0 < a) (hn : 0 < n) (eq : W (p^a)=W n) :
    S n * ordProj[p] (D n) = ordCompl[p] (S n) * p^(2*a-1) := by
  have z : D n*S n=piece p a := by
    change (n^2).totient * sigma 1 (n^2) = _
    rw [factor hn,←eq,atom hp ha]
  have h : ordProj[p] (D n)*ordProj[p] (S n)=p^(2*a-1) := by
    rw [←Nat.ordProj_mul p (dpos hn).ne' (S_pos hn).ne',z,cost_self hp ha]
  rw [←h,mul_comm (ordProj[p] (D n)),←mul_assoc,
    mul_comm (ordCompl[p] (S n)),Nat.ordProj_mul_ordCompl_eq_self]

lemma normalized (hp : p.Prime) (ha : 0 < a) (hn : 0 < n) (eq : W (p^a)=W n) :
    (↑((ordCompl[p] (S n))^2 : ℕ):ℚ)/↑((p*ordProj[p] (D n))^2:ℕ) *
      ∏ i ∈ grid n, (entry n i).value = 1-(↑(p^(2*a+1):ℕ):ℚ)⁻¹ := by
  rw [grid_value hn]
  let V := ordProj[p] (D n)
  let C := ordCompl[p] (S n)
  let G := p^(2*a-1)
  have vp : 0 < V := Nat.ordProj_pos _ _
  have gp : 0 < G := pow_pos hp.pos _
  have pp := hp.pos
  have sp := S_pos hn
  have dp := dpos hn
  have bal : (S n:ℚ)*V=C*G := by exact_mod_cast balance hp ha hn eq
  have total : D n*S n=G*(p^(2*a+1)-1) := by
    change (n^2).totient * sigma 1 (n^2) = _
    rw [factor hn,←eq,atom hp ha];rfl
  have t : (D n:ℚ)*S n=(G:ℚ)*((p:ℚ)^(2*a+1)-1) := by
    have u := congrArg (Nat.cast (R:=ℚ)) total
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ pp),Nat.cast_pow p (2*a+1),Nat.cast_one] at u
    exact u
  have rel : (p:ℚ)^2*G=(p:ℚ)^(2*a+1) := by
    unfold G;rw [Nat.cast_pow,←pow_add,show 2+(2*a-1)=2*a+1 by omega]
  change (↑(C^2:ℕ):ℚ)/↑((p*V)^2:ℕ) * (R n)⁻¹ = _
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow]
  calc
    _ = (D n:ℚ)*S n / ((p:ℚ)*G)^2 := by
      rw [R,inv_div]
      field_simp
      unfold V at bal
      rw [Nat.cast_pow] at bal
      linarith only [congrArg (· ^2) bal]
    _ = _ := by
      rw [t,mul_pow,pow_two (G:ℚ),←mul_assoc ((p:ℚ)^2),rel]
      push_cast
      field_simp

lemma reserve (hp : p.Prime) (hn : 0 < n) (miss : ¬p∣n) :
    ((ordCompl[p] (S n))^2).factorization p +
      (∑ i ∈ grid n,(entry n i).A.factorization p) <
        ((p*ordProj[p] (D n))^2).factorization p := by
  have zero := Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hp (S_pos hn).ne')
  rw [grid_cost hp hn miss,Nat.factorization_pow,Nat.factorization_pow,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,zero,
    Nat.factorization_mul hp.ne_zero (Nat.ordProj_pos _ _).ne',
    Finsupp.add_apply,hp.factorization_self,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,hp.factorization_self]
  omega

theorem bound_by_count (hp : p.Prime) (ha : 0 < a) (hn : 0 < n)
    (eq : P (p^a)=P n) (ne : p^a ≠ n) :
    a < 3*6^n.primeFactors.card ∧ n.primeFactors.card ≤ (p-1).factorization 2 := by
  rw [P,P,factor (pow_pos hp.pos a),factor hn] at eq
  obtain ⟨-,-,four,weight,-⟩ := product_witness hp ha hn ne eq
  have high : 5 ≤ p := by have := hp.two_le;omega
  have cop := disjoint_power hp (hp.odd_of_ne_two (by omega)) ha hn eq ne
  have miss := hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff ha p n).mp cop)
  have k := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hp.one_lt).ne').mp weight
  have V := budget hp high ha hn ne eq
  have small : (p*ordProj[p] (D n))^2 + 1 ≤ 2*p^4 := by
    have price := Nat.pow_le_pow_right hp.pos V
    rw [pow_one] at price
    have h := Nat.pow_le_pow_left (Nat.mul_le_mul_left p price) 2
    rw [←pow_two,←pow_mul,show (2:ℕ)*2=4 by decide] at h
    have pos : 0 < p^4 := pow_pos hp.pos _
    omega
  have count_le := (count_power _).trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) weight)
  have z : 2*(grid n).card+2 ≤ 2*p := by rw [grid_size];omega
  have A := pow_pos (Nat.ordCompl_pos p (S_pos hn).ne') 2
  have B := pow_pos (Nat.mul_pos hp.pos (Nat.ordProj_pos (D n) p)) 2
  have cert := count (grid_valid n) A B small z (reserve hp hn miss) (normalized hp ha hn eq)
  rw [grid_gain] at cert
  have size : 2*p*(2*p^4) ≤ p^6 := by
    nlinarith only [Nat.mul_le_mul_right (p^5) (show 4 ≤ p by omega)]
  have f := cert.trans (Nat.pow_le_pow_left size _)
  rw [←pow_mul] at f
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp f
  exact ⟨by omega,k⟩

theorem cutoff (hp : p.Prime) (hn : 0 < n) (big : 3*6^((p-1).factorization 2) ≤ a)
    (eq : ((p^a)^2).totient*sigma 1 ((p^a)^2)=(n^2).totient*sigma 1 (n^2)) : p^a=n := by
  by_contra ne
  have ha : 0 < a := lt_of_lt_of_le (by positivity) big
  obtain ⟨small,charge⟩ := bound_by_count hp ha hn eq ne
  exact small.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) charge)).trans big)

end SunReserve


open SunBlocks SunShift SunLong FirstReturn
theorem OMA.solution : OMA.R_mo_376777_R2.H1 := by
  intro m n hm lt eq
  have hn := hm.trans lt
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h
    exact no_product_collision hm h lt eq
  · exact fun mp => lt.ne (product_at_prime mp hn eq)
  · intro p a hp ha en
    exact (larger_prime_power hm lt hp ha en).ne eq
  · by_contra! h
    exact lt.ne (product_union hm hn (by omega) eq)
  intro p a hp ha em
  subst m
  have mod8 : p%8=1 := by
    by_contra h
    exact lt.ne (product_eight hp ha hn h eq)
  have high : 5 ≤ p := by have := hp.two_le;omega
  have off : p ≠ 97 := by
    rintro rfl
    exact lt.ne (SunReturn.product_97 ha hn eq)
  have no (t : ℕ) (et : p-1=2^t) : False := lt.ne (product_power hp ha hn (.inr ⟨t,et⟩) eq)
  have count : 3 ≤ n.primeFactors.card := by
    by_contra! h
    exact lt.ne (product_two hp ha hn (by omega) eq)
  have b := SunReserve.bound_by_count hp ha hn eq lt.ne
  have w := SunReturn.witness hp mod8 ha hn lt.ne eq
  rw [factor (pow_pos hp.pos _),factor hn] at eq
  exact ⟨mod8,off,no,count,b.2,b.1,SunReserve.budget hp high ha hn lt.ne eq,w⟩
