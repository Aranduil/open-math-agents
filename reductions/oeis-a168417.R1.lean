import OMAStatements.S_oeis_a168417
import Mathlib

/-!
# A growing lower sieve for A168417

Use q in [X,2X) with X a power of 10. Then q cubed has exactly
3 log₁₀ X + 1 digits. Both factors are sieved at the same time.

The unconditional result `almost_prime` bounds the number of prime factors
of the product, with repetitions, along an infinite sequence. The main
ingredients are `transition` (truncated removal of residue classes),
`band` (a factorial bound for the loss on a single band of primes) and
`H2_holds` (iteration, doubling log z at each step). At depth j we request
64 + 512*j bits of relative accuracy from the sieve. The extra 512 bits
pay for the 480-bit bound on the ratio W/V within one band.

The remaining H3 concerns larger prime factors. No distributional
hypothesis is used in the bounded-multiplicity result.

Source: https://oeis.org/A168417
-/

namespace OMA.R_oeis_a168417_R1

open Finset OMA.S_oeis_a168417
open scoped Classical
noncomputable section

private def cube (X q : ℕ) := 10*X^3 + q^3
private def pair (X q : ℕ) := q * cube X q
private def bad (X p : ℕ) :=
  (range p).filter fun b => p ∣ pair X b
private def rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
private def V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
private def W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
private def allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
  ∀ p ∈ P, ¬ p ∣ pair X q
private def sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
  ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
private def scale (n : ℕ) := 2^(2^n)
private def prec (j : ℕ) := 512*j+64
private def den (j : ℕ) := (2:ℝ)^prec j
private def height (j : ℕ) := 2560*j+113*33
private def exponent (n : ℕ) := 10 * (113 * 2^n)
private def base (n : ℕ) := 10^exponent n
private def primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
private def removed (X z : ℕ) :=
  (range X).filter fun i => allowed X (primes z) (X+i) ∧
    (∃ p : ℕ, p.Prime ∧ z < p ∧
      ((p ∣ X+i ∧ p^2 ≤ X+i) ∨ (p ∣ cube X (X+i) ∧ p^2 ≤ cube X (X+i))))

/-- The forbidden-class count for the linear and cubic factors together. -/
def H1 : Prop := ∀ X p : ℕ, p.Prime → (bad X p).card ≤ 4 ∧ (bad X p).card < p

/-- A power-level lower and upper sieve uniform in the coefficient X,
the shift b and every step d coprime to the sieving primes. -/
def H2 : Prop := ∀ X n j : ℕ, ∀ P : Finset ℕ, P ⊆ primes (scale n) →
  ∀ b d N : ℕ, (∀ p ∈ P, Nat.Coprime p d) → scale n ^ height j ≤ N →
    |sift X P b d N - N * V X P| ≤ N * V X P / den j

/-- The large prime divisor loss must leave a small part of the local
model on an unbounded sequence of windows. -/
def H3 : Prop := ∀ B : ℕ, ∃ n : ℕ, B < n ∧
  let X := base n
  let z := scale n
  ((removed X z).card : ℝ) ≤ (1 - 2/den 0) * X * V X (primes z)

section Local

private lemma congr_pair {p X Y a b : ℕ} (e : X ≡ Y [MOD p]) (f : a ≡ b [MOD p]) :
    p ∣ pair X a ↔ p ∣ pair Y b := by
  exact (f.mul (((e.pow 3).mul_left 10).add (f.pow 3))).dvd_iff (dvd_refl p)

private lemma small (X p : ℕ) (hp : p.Prime) (le : p ≤ 4) : (bad X p).card < p := by
  have e : bad X p = bad (X%p) p := by
    unfold bad
    exact filter_congr fun _ _ => congr_pair (Nat.mod_mod _ _).symm Nat.ModEq.rfl
  rw [e]
  have h := Nat.mod_lt X hp.pos
  generalize X%p = b at *
  have := hp.two_le
  interval_cases p <;> interval_cases b <;> decide

open Polynomial in
theorem H1_holds : H1 := by
  intro x p hp
  let : Fact p.Prime := ⟨hp⟩
  let F : Polynomial (ZMod p) := (X : Polynomial (ZMod p)) * (C ((10*x^3 : ℕ) : ZMod p) + X^3)
  have deg : F.natDegree = 4 := by
    unfold F
    have u : (C ((10*x^3 : ℕ) : ZMod p) + X^3).natDegree = 3 := by
      rw [add_comm,natDegree_add_C]; simp
    have h : (C ((10*x^3 : ℕ) : ZMod p) + X^3) ≠ 0 := by intro e; rw [e] at u; simp at u
    rw [natDegree_X_mul h,u]
  have nz : F ≠ 0 := by intro h; simp [h] at deg
  have sub : (bad x p).image (fun i : ℕ => (i : ZMod p)) ⊆ F.roots.toFinset := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have e := (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hi).2
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    simpa [F,pair,cube] using e
  have inj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (↑(bad x p) : Set ℕ) := by
    intro i hi j hj h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] using congrArg ZMod.val h
  have h := (card_le_card sub).trans (F.roots.toFinset_card_le.trans (card_roots' F))
  rw [card_image_of_injOn inj,deg] at h
  exact ⟨h,if u : p ≤ 4 then small x p hp u else by omega⟩

private lemma loc {X p : ℕ} (hp : p.Prime) :
    0 ≤ rho X p ∧ rho X p < 1 := by
  have v : (0:ℝ) < p := by exact_mod_cast hp.pos
  exact ⟨by unfold rho; positivity,(div_lt_one v).mpr (by exact_mod_cast (H1_holds X p hp).2)⟩

private lemma v_range (X : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < V X P ∧ V X P ≤ 1 := by
  have h (p : ℕ) (m : p ∈ P) := loc (X := X) (hp p m)
  exact ⟨prod_pos fun p m => sub_pos.mpr (h p m).2,
    prod_le_one (fun p m => sub_nonneg.mpr (h p m).2.le)
      (fun p m => sub_le_self _ (h p m).1)⟩

private lemma w_pos (X : ℕ) (P : Finset ℕ) : 0 < W X P := by
  unfold W rho
  exact prod_pos (by intros; positivity)

private lemma classes (X b d : ℕ) {p : ℕ} (hp : p.Prime) (co : p.Coprime d) :
    ((range p).filter fun j => p ∣ pair X (b+d*j)).card = (bad X p).card := by
  let F := fun i => (b+d*i)%p
  have inj : Set.InjOn F (↑(range p) : Set ℕ) := by
    intro i hi j hj h
    have e : b+d*i ≡ b+d*j [MOD p] := h
    have r := (e.add_left_cancel' b).cancel_left_of_coprime co
    unfold Nat.ModEq at r
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at r
  have eq : (range p).image F = range p := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn inj])
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  unfold bad
  conv => rhs; rw [← eq,filter_image]
  rw [card_image_of_injOn (inj.mono (by exact_mod_cast filter_subset _ _))]
  congr 1
  exact filter_congr fun i _ => congr_pair Nat.ModEq.rfl (Nat.mod_mod _ _).symm

private lemma blocks (p Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℝ) :
    (∑ i ∈ range (p*Q), f i) = ∑ j ∈ range Q, ∑ i ∈ range p, f (j+Q*i) := by
  rw [← sum_product']
  refine sum_bij' (fun n _ => (n%Q,n/Q)) (fun z _ => z.1+Q*z.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQ),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ).mpr (mem_range.mp hn))⟩
  · rintro ⟨j,i⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    have h1 := mem_range.mp a
    have h2 := Nat.mul_le_mul_right Q (mem_range.mp b)
    dsimp at *
    rw [Nat.succ_mul] at h2
    rw [mem_range,mul_comm Q i]
    omega
  · intro n _; exact Nat.mod_add_div _ _
  · rintro ⟨j,i⟩ h
    have a : j < Q := mem_range.mp (mem_product.mp h).1
    simp [Nat.add_mul_div_left _ _ hQ,Nat.mod_eq_of_lt a,Nat.div_eq_of_lt a]
  · intro n _; simp only [Nat.mod_add_div]

private def kill (X p : ℕ) (P : Finset ℕ) (q : ℕ) : ℝ :=
  if p ∣ pair X q then (if allowed X P q then 1 else 0) else 0

private lemma split_sift (X p : ℕ) (P : Finset ℕ) (b d N : ℕ) :
    sift X (insert p P) b d N =
    sift X P b d N - ∑ i ∈ range N, kill X p P (b+d*i) := by
  unfold sift
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : allowed X (insert p P) (b+d*i) ↔ ¬ p ∣ pair X (b+d*i) ∧ allowed X P (b+d*i) := by
    simp only [allowed,forall_mem_insert]
  by_cases h : p ∣ pair X (b+d*i)
  · rw [if_neg (fun u => (e.mp u).1 h),kill,if_pos h,sub_self]
  · have r := e.trans (and_iff_right h)
    simp only [kill,if_neg h,sub_zero,r]

private lemma killed_full (X : ℕ) {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (b d M : ℕ) :
    (∑ i ∈ range (M*p), kill X p P (b+d*i)) =
    ∑ j ∈ range p with p ∣ pair X (b+d*j), sift X P (b+d*j) (d*p) M := by
  rw [blocks M p hp.pos, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  have e (i : ℕ) : b+d*(j+p*i) = b+d*j+d*p*i := by ring
  have f (i : ℕ) : p ∣ pair X (b+d*j+d*p*i) ↔ p ∣ pair X (b+d*j) := by
    apply congr_pair Nat.ModEq.rfl
    exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left p d) i))).trans (by rw [add_zero])
  simp_rw [e,kill,f]
  split <;> simp_all only [sum_const_zero,sift]

private lemma remove_est {X z p b d N : ℕ} {P : Finset ℕ} {E : ℝ}
    (hp : p.Prime) (pz : p ≤ z) (co : p.Coprime d) (sub : ∀ q ∈ P, Nat.Prime q)
    (h : ∀ j : ℕ, |sift X P (b+d*j) (d*p) (N/p) - ((N/p : ℕ) : ℝ) * V X P| ≤ E) :
    |(∑ i ∈ range N, kill X p P (b+d*i)) - N * rho X p * V X P| ≤
      (bad X p).card * E + z := by
  let M := N/p
  let J := (range p).filter fun j => p ∣ pair X (b+d*j)
  have size : J.card = (bad X p).card := classes X b d hp co
  have a : |(∑ i ∈ range (M*p), kill X p P (b+d*i)) -
      (M:ℝ)*p*rho X p*V X P| ≤ (bad X p).card * E := by
    rw [killed_full X hp]
    have eq : (M:ℝ)*p*rho X p*V X P = ∑ _j ∈ J, (M:ℝ)*V X P := by
      have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
      rw [sum_const,size,nsmul_eq_mul,rho]
      field_simp
    rw [eq,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h j)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by rw [show ((range p).filter fun j => p ∣ pair X (b+d*j)).card =
      (bad X p).card from size])
  let T := ∑ i ∈ range (N%p), kill X p P (b+d*(M*p+i))
  have t : 0 ≤ T := sum_nonneg (by intros; unfold kill; split_ifs <;> norm_num)
  have u : T ≤ (N%p : ℕ) := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (by intros; unfold kill; split_ifs <;> norm_num)).trans ?_
    simp
  have e : N = M*p+N%p := (Nat.div_add_mod' N p).symm
  have eq : (N:ℝ) = (M:ℝ)*p+(N%p : ℕ) := by exact_mod_cast e
  conv => lhs; arg 1; lhs; rw [e,sum_range_add]
  rw [eq]
  have vv := v_range X sub
  have hh := loc (X := X) hp
  have le : ((N%p : ℕ):ℝ) ≤ z := by exact_mod_cast (Nat.mod_lt N hp.pos).le.trans pz
  have ub := mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg (N%p)) hh.1) vv.2
  have lo := mul_nonneg (mul_nonneg (Nat.cast_nonneg (N%p)) hh.1) vv.1.le
  have us := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (N%p)) hh.2.le
  rw [abs_le] at a ⊢
  unfold T at t u
  constructor <;> linarith

private lemma grow (z K r : ℕ) (hk : 1 ≤ K) :
    2*(z:ℝ)*K^(r+1)+4*(2*z*K^r) + z ≤ 2*z*((K:ℝ)+5)^(r+1) := by
  have k : (1:ℝ) ≤ K := by exact_mod_cast hk
  have a := one_le_pow₀ (n := r) k
  have b : (K:ℝ)^r ≤ ((K:ℝ)+5)^r :=
    pow_le_pow_left₀ (by positivity) (by linarith) r
  rw [pow_succ,pow_succ]
  have h := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2*z*(K+5) by positivity)
  nlinarith [mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ z by positivity)]

private def error (X z : ℕ) (P : Finset ℕ) (N r : ℕ) (v e : ℝ) :=
  N * (W X P * v) * (1 / 2^r + e) + 2*(z:ℝ)*(1+5*P.card:ℝ)^r

private lemma advance (P : Finset ℕ) {p : ℕ} (hn : p ∉ P) (hp : p.Prime)
    (X z N r : ℕ) {v e : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e) :
    error X z P N (r+1) v e +
      ((bad X p).card * error X z P (N/p) r v e + z) ≤
      error X z (insert p P) N (r+1) v e := by
  have w := w_pos X P
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have eq : W X (insert p P) = (1+2*rho X p)*W X P := prod_insert hn
  have u : ((N/p : ℕ) : ℝ) ≤ (N:ℝ)/p :=
    (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
  have f : (1:ℝ) / 2^r + e ≤ 2 * (1 / 2^(r+1) + e) := by
    rw [pow_succ]
    field_simp
    nlinarith [show (0:ℝ) ≤ 2^r * e by positivity]
  have a : (bad X p).card * (((N/p : ℕ) : ℝ) * (W X P * v) * (1/2^r+e)) ≤
      (bad X p).card * ((N/p:ℝ) * (W X P * v) * (2*(1/2^(r+1)+e))) := by gcongr
  have b := mul_le_mul_of_nonneg_right
    (show ((bad X p).card:ℝ) ≤ 4 by exact_mod_cast (H1_holds X p hp).1)
    (show (0:ℝ) ≤ 2*z*(1+5*P.card:ℝ)^r by positivity)
  have c := grow z (1+5*P.card) r (by omega)
  push_cast at c
  have d : N * (W X (insert p P) * v) * (1/2^(r+1)+e) =
      N * (W X P * v) * (1/2^(r+1)+e) +
      (bad X p).card * ((N/p:ℝ)*(W X P * v)*(2*(1/2^(r+1)+e))) := by
    rw [eq,rho]
    ring
  unfold error
  rw [d,card_insert_of_notMem hn]
  push_cast
  rw [show 1+5*((P.card:ℝ)+1) = 1+5*P.card+5 by ring]
  linarith only [a,b,c]

private lemma W_one (X : ℕ) (P : Finset ℕ) : 1 ≤ W X P := by
  unfold W rho
  exact one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)

private lemma mono_sift (X b d N : ℕ) {A P : Finset ℕ} (h : A ⊆ P) :
    sift X P b d N ≤ sift X A b d N := by
  unfold sift
  apply sum_le_sum
  intro i _
  by_cases u : allowed X P (b+d*i)
  · have t : allowed X A (b+d*i) := fun p m => u p (h m)
    simp only [u,t,if_true,le_refl]
  · rw [if_neg u]; split <;> norm_num

private lemma transition (X z L : ℕ) (hz : 2 ≤ z) (A : Finset ℕ)
    (pa : ∀ p ∈ A, Nat.Prime p) (e : ℝ) (he : 0 ≤ e)
    (prev : ∀ b d N : ℕ, (∀ p ∈ A, Nat.Coprime p d) → L ≤ N →
      |sift X A b d N - N * V X A| ≤ N * V X A * e)
    (P : Finset ℕ) (sub : P ⊆ primes z) (dis : Disjoint P A) :
    ∀ b d N r : ℕ, (∀ q ∈ P ∪ A, Nat.Coprime q d) → z^r * L ≤ N →
      |sift X (P ∪ A) b d N - N * V X (P ∪ A)| ≤ error X z P N r (V X A) e := by
  have v := v_range X pa
  induction P using Finset.induction_on with
  | empty =>
    intro b d N r co size
    rw [empty_union] at co ⊢
    have big : L ≤ N := (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < z) r)).trans size
    refine (prev b d N co big).trans ?_
    simp only [error,W,prod_empty,one_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (mul_nonneg (by positivity) v.1.le)) (by positivity)
  | @insert p P hn ih =>
    intro b d N r co size
    rw [insert_union] at co ⊢
    have pp := (mem_filter.mp (sub (mem_insert_self p P))).2
    have pz := (mem_Icc.mp (mem_filter.mp (sub (mem_insert_self p P))).1).2
    have sp : P ⊆ primes z := Subset.trans (subset_insert _ _) sub
    have pr : ∀ q ∈ P ∪ A, Nat.Prime q := fun q h =>
      (mem_union.mp h).elim (fun m => (mem_filter.mp (sp m)).2) (pa q)
    obtain ⟨np,da⟩ := disjoint_insert_left.mp dis
    have n : p ∉ P ∪ A := by simp [hn,np]
    have cd : ∀ q ∈ P ∪ A, Nat.Coprime q d := fun q h => co q (mem_insert_of_mem h)
    have ih' := ih sp da
    cases r with
    | zero =>
      have big : L ≤ N := by simpa using size
      have t := (abs_le.mp (prev b d N (fun q h => cd q (mem_union_right _ h)) big)).2
      have sm := mono_sift X b d N (show A ⊆ insert p (P ∪ A) from
        fun q h => mem_insert_of_mem (mem_union_right _ h))
      have u : V X (insert p (P ∪ A)) ≤ V X A := by
        rw [← insert_union]
        unfold V
        rw [prod_union dis]
        exact mul_le_of_le_one_left v.1.le (v_range X (fun q h => (mem_filter.mp (sub h)).2)).2
      have a : 0 ≤ sift X (insert p (P ∪ A)) b d N := sum_nonneg (by intros; split <;> norm_num)
      have vv := (v_range X (P := insert p (P ∪ A))
        (fun q h => (mem_insert.mp h).elim (fun eq => eq.symm ▸ pp) (pr q))).1
      have dom : N * V X A * (1+e) ≤ error X z (insert p P) N 0 (V X A) e := by
        unfold error
        simp only [pow_zero,div_one]
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left v.1.le (W_one _ _))
          (by positivity)) (by positivity)
      apply le_trans _ dom
      rw [abs_le]
      have nn := Nat.cast_nonneg (α := ℝ) N
      constructor <;> linarith only [a,t,sm,mul_nonneg (mul_nonneg nn v.1.le) he,
        mul_le_mul_of_nonneg_left u nn,mul_nonneg nn vv.le]
    | succ r =>
      have step (q : ℕ) (h : q ∈ P ∪ A) : q.Coprime (d*p) :=
        (cd q h).mul_right ((Nat.coprime_primes (pr q h) pp).mpr (by rintro rfl; contradiction))
      have a := ih' b d N (r+1) cd size
      have tiny : z^r*L ≤ N/p := by
        rw [Nat.le_div_iff_mul_le pp.pos]
        rw [pow_succ,mul_right_comm] at size
        exact (Nat.mul_le_mul_left _ pz).trans size
      have c := remove_est (X := X) (b := b) (N := N) pp pz (co p (mem_insert_self _ _))
        pr (fun j => ih' (b+d*j) (d*p) (N/p) r step tiny)
      have w : V X (insert p (P ∪ A)) = (1-rho X p)*V X (P ∪ A) := prod_insert n
      rw [split_sift,w]
      refine le_trans ?_ (advance P hn pp X z N r v.1.le he)
      rw [abs_le] at a c ⊢
      constructor <;> linarith only [a,c]

end Local

section Density

private def factor (p : ℕ) : ℝ := 1 + 60/(p:ℝ)

private lemma fac_bound {N h p : ℕ} (hp : p.Prime) (le : p ≤ N)
    (high : 2^h ≤ p) :
    (factor p ^ N)^h ≤ ((p:ℝ) ^ N.factorial.factorization p)^240 := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have half : N ≤ 2*(N/p)*p := by
    have h := Nat.lt_mul_div_succ N hp.pos
    have t := Nat.mul_le_mul_left p (Nat.div_pos le hp.pos)
    nlinarith
  have low : N/p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p N + 2) (by omega)]
    simpa using (single_le_sum (f := fun i => N / p^i) (s := Ico 1 (Nat.log p N + 2))
      (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp))
  have e : (N : ℝ) ≤ 2*((N/p : ℕ) : ℝ)*p := by exact_mod_cast half
  have base : Real.exp 1 ≤ (2:ℝ)^2 := by linarith [Real.exp_one_lt_d9]
  have top : Real.exp (h:ℝ) ≤ (p:ℝ)^2 := by
    rw [← mul_one (h:ℝ),Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le base h).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast high) _
  have f : factor p ≤ Real.exp (60/(p:ℝ)) := by
    rw [factor, add_comm]
    exact Real.add_one_le_exp _
  have f0 : 0 ≤ factor p := by unfold factor; positivity
  calc
    _ ≤ (Real.exp (60/(p:ℝ)) ^ N)^h :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ f0 f N) h
    _ ≤ Real.exp (h:ℝ) ^ (120*(N/p)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) h)]
    _ ≤ ((p:ℝ)^2) ^ (120*(N/p)) := pow_le_pow_left₀ (by positivity) top _
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

/-- A uniform bound over one interval (2^h, 2^(2h)]. -/
private lemma band (N h : ℕ) (hn : 0 < N) (hh : 0 < h) (eq : N = 2^(2*h))
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ N ∧ 2^h ≤ p) :
    ∏ p ∈ P, factor p ≤ (2:ℝ)^480 := by
  have sub : P ⊆ N.factorial.primeFactors := by
    intro p m
    exact Nat.mem_primeFactors.mpr ⟨(hp p m).1,Nat.dvd_factorial (hp p m).1.pos
      (hp p m).2.1, N.factorial_ne_zero⟩
  have b : (∏ p ∈ P, (p:ℝ)^N.factorial.factorization p) ≤ (N:ℝ)^N := by
    calc
      _ ≤ ∏ p ∈ N.factorial.primeFactors, (p:ℝ)^N.factorial.factorization p := by
        refine prod_le_prod_of_subset_of_one_le sub (by intros; positivity) ?_
        intro p t _
        exact one_le_pow₀ (by exact_mod_cast (Nat.mem_primeFactors.mp t).1.one_lt.le)
      _ = (N.factorial : ℝ) := by
        have e := congrArg (fun n : ℕ => (n:ℝ))
          (Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero)
        simpa only [Nat.cast_prod,Nat.cast_pow] using e.symm
      _ ≤ _ := by exact_mod_cast Nat.factorial_le_pow N
  have f (p : ℕ) : 0 ≤ factor p := by unfold factor; positivity
  have nn : 0 ≤ ∏ p ∈ P, factor p := prod_nonneg fun p _ => f p
  apply (pow_le_pow_iff_left₀ nn (by positivity) hn.ne').mp
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hh.ne').mp
  calc
    _ = ∏ p ∈ P, (factor p ^ N)^h := by rw [prod_pow,prod_pow]
    _ ≤ ∏ p ∈ P, ((p:ℝ)^N.factorial.factorization p)^240 :=
      prod_le_prod (fun p _ => pow_nonneg (pow_nonneg (f p) _) _) fun p m =>
        fac_bound (hp p m).1 (hp p m).2.1 (hp p m).2.2
    _ ≤ ((N:ℝ)^N)^240 := by
      rw [prod_pow]
      exact pow_le_pow_left₀ (prod_nonneg (by intros; positivity)) b _
    _ = _ := by
      rw [show (N:ℝ) = (2:ℝ)^(2*h) by exact_mod_cast eq]
      simp only [← pow_mul]
      congr 1
      ring

private lemma factor_prod (n : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n)) :
    ∏ p ∈ P, factor p ≤ (2:ℝ)^(480*(n+1)) := by
  have f (p : ℕ) : 1 ≤ factor p := by unfold factor; exact le_add_of_nonneg_right (by positivity)
  induction n generalizing P with
  | zero =>
    have sub : P ⊆ {2} := by
      intro p m
      have a := mem_Icc.mp (mem_filter.mp (hp m)).1
      have h : scale 0 = 2 := by decide
      exact mem_singleton.mpr (by omega)
    refine (prod_le_prod_of_subset_of_one_le sub (fun p _ => zero_le_one.trans (f p))
      (fun p _ _ => f p)).trans ?_
    rw [prod_singleton]
    exact le_trans (show factor 2 ≤ (2:ℝ)^5 by norm_num [factor])
      (pow_le_pow_right₀ (by norm_num) (by omega))
  | succ n ih =>
    let A := P ∩ primes (scale n)
    have sub : A ⊆ P := inter_subset_left
    have eq : scale (n+1) = 2^(2*2^n) := by unfold scale; rw [pow_succ 2 n,mul_comm]
    have h (p : ℕ) (m : p ∈ P \ A) : p.Prime ∧ p ≤ scale (n+1) ∧ 2^2^n ≤ p := by
      obtain ⟨t,u⟩ := mem_sdiff.mp m
      obtain ⟨r,pr⟩ := mem_filter.mp (hp t)
      refine ⟨pr,(mem_Icc.mp r).2,le_of_not_gt fun g => u ?_⟩
      exact mem_inter.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,g.le⟩,pr⟩⟩
    rw [← prod_sdiff sub,show 480*(n+1+1) = 480+480*(n+1) by omega,pow_add]
    exact mul_le_mul (band _ _ (by unfold scale; positivity) (by positivity) eq _ h)
      (ih A inter_subset_right) (prod_nonneg fun p _ => zero_le_one.trans (f p)) (by positivity)

private lemma ratio (h : H1) {X p : ℕ} (hp : p.Prime) :
    1 + 2 * rho X p ≤ factor p * (1 - rho X p) := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨l,u⟩ := h X p hp
  have lo : ((bad X p).card:ℝ) ≤ 4 := by exact_mod_cast l
  have hi : 5*((bad X p).card:ℝ) ≤ 4*p := by
    exact_mod_cast (show 5*(bad X p).card ≤ 4*p by omega)
  unfold rho factor
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right lo pos.le]

theorem local_product (h : H1) (X n : ℕ) :
    W X (primes (scale n)) ≤ (2:ℝ)^(480*(n+1)) * V X (primes (scale n)) := by
  let P := primes (scale n)
  have hp (p : ℕ) (m : p ∈ P) := (mem_filter.mp m).2
  have cmp : W X P ≤ ∏ p ∈ P, factor p * (1-rho X p) :=
    prod_le_prod (fun p m => by have := (loc (X := X) (hp p m)).1; positivity)
      fun p m => ratio h (hp p m)
  rw [prod_mul_distrib] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_right (factor_prod n P (Subset.rfl)) (v_range X hp).1.le)

private lemma pow_scale (n : ℕ) : 2 ≤ scale n := by
  unfold scale
  exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero (by positivity)))

private lemma ratio_band (X : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (f : ∏ p ∈ P, factor p ≤ (2:ℝ)^480) :
    W X P ≤ (2:ℝ)^480 * V X P := by
  have cmp : W X P ≤ ∏ p ∈ P, factor p * (1-rho X p) :=
    prod_le_prod (fun p m => by have := (loc (X := X) (hp p m)).1; positivity)
      fun p m => ratio H1_holds (hp p m)
  rw [prod_mul_distrib] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_right f (v_range X hp).1.le)

private lemma real_error (w v m a b c : ℝ) (hw : w ≤ a*v)
    (hv : 0 ≤ v) (hm : 0 ≤ m) (hb : 0 < b) (hc : 0 < c) (u : a*2*2 ≤ b) :
    m*w*(2/(c*b)) ≤ m*v/(2*c) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ m*(a*v)*2*(2*c) := by gcongr
    _ = m*v*c*(a*2*2) := by ac_rfl
    _ ≤ m*v*c*b := by gcongr
    _ = _ := by ac_rfl

private lemma main_error (j : ℕ) {w v m : ℝ} (hw : w ≤ 2^480*v)
    (hv : 0 ≤ v) (hm : 0 ≤ m) :
    m*w*(1/2^(prec (j+1)) + 1/den (j+1)) ≤ m*v / (2*den j) := by
  have hd : 0 < den j := by unfold den; positivity
  have a : den (j+1) = den j * 2^512 := by
    unfold den
    rw [← pow_add,show prec (j+1) = prec j + 512 by unfold prec;omega]
  change m*w*(1/den (j+1) + 1/den (j+1)) ≤ _
  rw [a,← two_mul, mul_one_div]
  have u : (2:ℝ)^480*2*2 ≤ 2^512 := by
    rw [← pow_succ, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact real_error _ _ _ _ _ _ hw hv hm (pow_pos (by norm_num) _) hd u

private lemma V_bound (X n : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n)) :
    1 ≤ (scale n : ℝ)^480 * V X P := by
  have pr : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp (hp h)).2
  have cmp : W X P ≤ ∏ p ∈ P, factor p * (1-rho X p) :=
    prod_le_prod (fun p m => by have := (loc (X := X) (pr p m)).1; positivity)
      fun p m => ratio H1_holds (pr p m)
  rw [prod_mul_distrib] at cmp
  refine (W_one X P).trans (cmp.trans (mul_le_mul_of_nonneg_right ?_ (v_range X pr).1.le))
  refine (factor_prod n P hp).trans ?_
  unfold scale
  push_cast
  rw [← pow_mul,mul_comm (2^n) 480]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self))

private lemma overhead_nat (z j M : ℕ) (hz : 2 ≤ z) (hc : M ≤ z) :
    2*z*(1+5*M)^prec (j+1)*(2*2^prec j)*z^480 ≤ z^height j := by
  have l : 1+5*M ≤ z^4 := by
    have a : 8 ≤ z^3 := Nat.pow_le_pow_left hz 3
    rw [pow_succ]
    nlinarith
  calc
    _ ≤ z*z*(z^4)^prec (j+1)*(z*z^prec j)*z^480 := by gcongr
    _ = z^(2+4*prec (j+1)+(prec j+1)+480) := by
      rw [← pow_two,← pow_mul,← pow_add,← pow_succ',← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold height prec;omega)

private lemma overhead (X n j N M : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n))
    (hc : M ≤ scale n) (hn : scale n ^ height j ≤ N) :
    2 * (scale n:ℝ) * (1 + 5 * M : ℝ)^prec (j+1) ≤ N * V X P / (2*den j) := by
  have b : 2 * (scale n:ℝ) * (1+5*M:ℝ)^prec (j+1) * (2*den j) *
      (scale n:ℝ)^480 ≤ N := by
    unfold den
    exact_mod_cast (overhead_nat _ j M (pow_scale n) hc).trans hn
  have hv := (v_range X (P := P) (fun p t => (mem_filter.mp (hp t)).2)).1
  apply (le_div_iff₀ (by unfold den; positivity)).mpr
  refine (le_mul_of_one_le_right (by unfold den; positivity) (V_bound X n P hp)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b hv.le

private lemma layer (X n j : ℕ) (A P : Finset ℕ) (L : ℕ)
    (sub : P ∪ A ⊆ primes (scale n)) (dis : Disjoint P A)
    (f : ∏ p ∈ P, factor p ≤ (2:ℝ)^480)
    (size : scale n^prec (j+1) * L ≤ scale n^height j)
    (prev : ∀ b d N : ℕ, (∀ p ∈ A, Nat.Coprime p d) → L ≤ N →
      |sift X A b d N - N * V X A| ≤ N * V X A / den (j+1))
    (b d N : ℕ) (co : ∀ p ∈ P ∪ A, Nat.Coprime p d) (big : scale n^height j ≤ N) :
    |sift X (P ∪ A) b d N - N * V X (P ∪ A)| ≤ N * V X (P ∪ A) / den j := by
  have sp : P ⊆ primes (scale n) := Subset.trans subset_union_left sub
  have pa : ∀ p ∈ A, Nat.Prime p := fun p h => (mem_filter.mp (sub (mem_union_right _ h))).2
  have pp : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp (sp h)).2
  have app := transition X (scale n) L (pow_scale n) A pa (1/den (j+1))
    (by unfold den; positivity) (by
      intro u v w h t
      rw [mul_one_div]
      exact prev u v w h t) P sp dis b d N (prec (j+1)) co (size.trans big)
  refine app.trans ?_
  have hc : P.card ≤ scale n :=
    (card_le_card sp).trans ((card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc];omega))
  have ov := overhead X n j N P.card (P ∪ A) sub hc big
  have eq : V X (P ∪ A) = V X P * V X A := prod_union dis
  have lead := main_error j (ratio_band X pp f) (v_range X pp).1.le
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (v_range X pa).1.le)
  unfold error
  rw [eq] at ov ⊢
  rw [show (N:ℝ) * (W X P * V X A) = N * V X A * W X P by ring]
  refine (add_le_add lead ov).trans ?_
  have pos : 0 < den j := by unfold den; positivity
  field_simp
  linarith

private lemma heights (n j : ℕ) :
    scale (n+1)^prec (j+1) * scale n^height (j+1) ≤ scale (n+1)^height j := by
  have eq : scale (n+1) = scale n ^ 2 := by unfold scale; rw [pow_succ 2 n,pow_mul]
  rw [eq,← pow_mul (scale n) 2 (prec (j+1)),← pow_add,← pow_mul (scale n) 2 (height j)]
  exact Nat.pow_le_pow_right (by have := pow_scale n;omega) (by simp only [height,prec];omega)

theorem H2_holds : H2 := by
  intro X n
  induction n with
  | zero =>
    intro j P sub b d N co big
    have f : ∏ p ∈ P, factor p ≤ (2:ℝ)^480 := by
      simpa only [Nat.zero_add,mul_one] using factor_prod 0 P sub
    have t := layer X 0 j ∅ P 0 (by simpa) (by simp) f (by simp)
      (by intros; simp [sift,allowed,V]; unfold den; positivity)
      b d N (by simpa) big
    simpa using t
  | succ n ih =>
    intro j P sub b d N co big
    let A := P ∩ primes (scale n)
    let B := P \ A
    have le : A ⊆ P := inter_subset_left
    have eq : B ∪ A = P := sdiff_union_of_subset le
    have f : ∏ p ∈ B, factor p ≤ (2:ℝ)^480 := by
      have eq' : scale (n+1) = 2^(2*2^n) := by unfold scale; rw [pow_succ 2 n,mul_comm]
      apply band _ _ (by have := pow_scale (n+1);omega) (by positivity) eq'
      intro p h
      obtain ⟨m,u⟩ := mem_sdiff.mp h
      obtain ⟨r,pr⟩ := mem_filter.mp (sub m)
      refine ⟨pr,(mem_Icc.mp r).2,le_of_not_gt fun g => u ?_⟩
      exact mem_inter.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,g.le⟩,pr⟩⟩
    have t := layer X (n+1) j A B (scale n ^ height (j+1))
      (by rwa [eq]) sdiff_disjoint f (heights n j) (ih (j+1) A inter_subset_right)
      b d N (by rwa [eq]) big
    rwa [eq] at t

end Density

section Decimal

theorem prefix_formula {k q : ℕ} (l : 10^k ≤ q) (u : q < 2*10^k) :
    prefixOne (q^3) = cube (10^k) q := by
  have low : 3*k < (Nat.digits 10 (q^3)).length := by
    rw [Nat.lt_digits_length_iff (by decide),mul_comm, pow_mul]
    exact Nat.pow_le_pow_left l 3
  have high : (Nat.digits 10 (q^3)).length ≤ 3*k+1 := by
    rw [Nat.digits_length_le_iff (by decide),pow_succ 10 (3*k),mul_comm 3 k,pow_mul]
    have t := Nat.pow_lt_pow_left u (by decide : 3 ≠ 0)
    rw [mul_pow] at t
    exact t.trans_le (by rw [mul_comm (((10:ℕ)^k)^3)]; exact Nat.mul_le_mul_right _ (by decide : (2:ℕ)^3 ≤ 10))
  unfold prefixOne cube
  rw [show (Nat.digits 10 (q^3)).length = 3*k+1 by omega,pow_succ',mul_comm 3 k,pow_mul]

private lemma long_enough (n : ℕ) : scale n ^ height 0 ≤ base n := by
  have t := Nat.pow_le_pow_left (by decide : (2:ℕ)^33 ≤ 10^10) (113*2^n)
  unfold scale base exponent
  rw [← pow_mul,show 2^n*height 0 = 33*(113*2^n) by unfold height;ring,pow_mul 2 33,
    pow_mul 10 10]
  exact t

private lemma size_cap (n : ℕ) : base n ≤ scale n ^ (113*34) := by
  unfold scale base exponent
  rw [← pow_mul,show 2^n*(113*34) = 34*(113*2^n) by ring,pow_mul 2 34,pow_mul 10 10]
  exact Nat.pow_le_pow_left (by decide : 10^10 ≤ (2:ℕ)^34) _

private lemma lower (h : H2) (n : ℕ) :
    let X := base n
    let P := primes (scale n)
    (1 - 1/den 0)*X*V X P ≤ sift X P X 1 X := by
  have a := (abs_le.mp (h (base n) n 0 _ (Subset.rfl) (base n) 1 (base n)
    (by simp) (long_enough n))).1
  dsimp only
  rw [sub_mul,sub_mul,one_mul,one_div,inv_mul_eq_div,div_mul_eq_mul_div]
  linarith only [a]

private lemma picked (X z : ℕ) (h : ((removed X z).card : ℝ) <
    sift X (primes z) X 1 X) :
    ∃ i < X, allowed X (primes z) (X+i) ∧ i ∉ removed X z := by
  let S := (range X).filter fun i => allowed X (primes z) (X+i)
  have eq : sift X (primes z) X 1 X = (S.card : ℝ) := by
    unfold sift S
    simp
  rw [eq] at h
  by_contra! no
  apply h.not_ge
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  obtain ⟨hi,ok⟩ := mem_filter.mp hi
  exact no i (mem_range.mp hi) ok

private lemma survivor {X z i : ℕ} (x : 1 < X) (hi : i < X)
    (ok : allowed X (primes z) (X+i)) (no : i ∉ removed X z) :
    Nat.Prime (X+i) ∧ Nat.Prime (cube X (X+i)) := by
  have t : 1 < cube X (X+i) := by
    have := Nat.pow_le_pow_left (show 2 ≤ X by omega) 3
    unfold cube; omega
  have chk (p : ℕ) (hp : p.Prime) (hd : p ∣ pair X (X+i)) : z < p := by
    by_contra! h
    exact ok p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,h⟩,hp⟩) hd
  constructor
  · by_contra bad
    have pr := Nat.minFac_prime (show X+i ≠ 1 by omega)
    have d := Nat.minFac_dvd (X+i)
    exact no (mem_filter.mpr ⟨mem_range.mpr hi,ok,_,pr,
      chk _ pr (dvd_mul_of_dvd_left d _),Or.inl ⟨d,Nat.minFac_sq_le_self (by omega) bad⟩⟩)
  · by_contra bad
    have pr := Nat.minFac_prime t.ne'
    have d := Nat.minFac_dvd (cube X (X+i))
    exact no (mem_filter.mpr ⟨mem_range.mpr hi,ok,_,pr,
      chk _ pr (dvd_mul_of_dvd_right d _),Or.inr ⟨d,Nat.minFac_sq_le_self (by omega) bad⟩⟩)

private lemma margin (h1 : H1) (n : ℕ) :
    let X := base n
    let P := primes (scale n)
    (1 - 2/den 0)*X*V X P < (1 - 1/den 0)*X*V X P := by
  let X := base n
  let P := primes (scale n)
  have b := (W_one X P).trans (local_product h1 X n)
  have v : 0 < V X P := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one b) (by positivity)
  have x : (0:ℝ) < X := by unfold X base; positivity
  have dd : 0 < den 0 := by unfold den;positivity
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num : (1:ℝ)<2) dd) _) x) v

private lemma list_bound (z : ℕ) (L : List ℕ) (h : ∀ p ∈ L,z ≤ p) :
    z^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q m => h _ (List.mem_cons_of_mem _ m)))

private lemma bound_by_powers {z a b i j : ℕ} (hz : 1 < z)
    (l : z^i ≤ a) (u : a ≤ b) (h : b ≤ z^j) : i ≤ j := by
  exact (Nat.pow_le_pow_iff_right hz).mp ((l.trans u).trans h)

private lemma factor_count {z X q : ℕ} (hz : 2 ≤ z) (x : 0 < X)
    (cap : X ≤ z^(113*34)) (l : X ≤ q) (u : q < 2*X) (ok : allowed X (primes z) q) :
    (pair X q).primeFactorsList.length ≤ 15374 := by
  have lb : z^(pair X q).primeFactorsList.length ≤ pair X q := by
    have pq : 0 < q := x.trans_le l
    have pp : 0 < pair X q := by unfold pair cube; positivity
    apply le_trans _ (Nat.prod_primeFactorsList pp.ne').le
    apply list_bound
    intro p m
    have pr := Nat.prime_of_mem_primeFactorsList m
    by_contra! h
    exact ok p (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,h.le⟩,pr⟩)
      ((Nat.mem_primeFactorsList_iff_dvd pp.ne' pr).mp m)
  have up : pair X q ≤ 36*X^4 := calc
    _ ≤ (2*X)*(10*X^3+(2*X)^3) :=
      Nat.mul_le_mul u.le (Nat.add_le_add_left (Nat.pow_le_pow_left u.le 3) _)
    _ = _ := by ring
  have hh : 36 ≤ z^6 := le_trans (show 36 ≤ (2:ℕ)^6 by decide) (Nat.pow_le_pow_left hz _)
  have bound : 36*X^4 ≤ z^15374 := by
    refine (Nat.mul_le_mul hh (Nat.pow_le_pow_left cap 4)).trans ?_
    rw [← pow_mul,← pow_add]
  exact bound_by_powers hz lb up bound

private lemma growth (n : ℕ) : n < base n := by
  have u : n < 2^n := Nat.lt_two_pow_self
  have v := Nat.lt_two_pow_self (n := 2^n)
  have le : scale n ≤ scale n ^ height 0 := Nat.le_self_pow (by decide) _
  exact (u.trans v).trans_le (le.trans (long_enough n))

/-- An unconditional bounded-multiplicity version of the question. -/
theorem almost_prime :
    {q : ℕ | 1 < q ∧ (q * prefixOne (q^3)).primeFactorsList.length ≤ 15374}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let n := B+1
  let X := base n
  let z := scale n
  let P := primes z
  have big : B+1 < X := growth n
  have v : 0 < V X P := (v_range X (P := P) fun p m => (mem_filter.mp m).2).1
  have x : 0 < X := by omega
  have dd : 1 < den 0 := one_lt_pow₀ (by norm_num) (by decide : prec 0 ≠ 0)
  have pos : 0 < 1 - 1 / den 0 :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans dd)).mpr dd)
  have count : 0 < sift X P X 1 X :=
    lt_of_lt_of_le (mul_pos (mul_pos pos (Nat.cast_pos.mpr x)) v) (lower H2_holds n)
  let S := (range X).filter fun i => allowed X P (X+i)
  have eq : sift X P X 1 X = (S.card : ℝ) := by unfold sift S; simp
  rw [eq] at count
  obtain ⟨i,m⟩ := card_pos.mp (Nat.cast_pos.mp count)
  obtain ⟨m,ok⟩ := mem_filter.mp m
  have u : X+i < 2*X := by have := mem_range.mp m; omega
  refine ⟨X+i,⟨by omega,?_⟩,by omega⟩
  rw [prefix_formula (k := exponent n) (q := X+i) (Nat.le_add_right _ _) u]
  exact factor_count (pow_scale n) x (size_cap n) (Nat.le_add_right X i) u ok

end Decimal
end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a168417.main := by
  intro h1 h2 h3
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hn,loss⟩ := h3 (B+1)
  have big := growth n
  obtain ⟨i,hi,ok,no⟩ := picked (base n) (scale n) ((lt_of_le_of_lt loss (margin h1 n)).trans_le (lower h2 n))
  obtain ⟨p,q⟩ := survivor (by omega : 1 < base n) hi ok no
  refine ⟨base n+i,⟨p,?_⟩,by omega⟩
  rw [prefix_formula (k := exponent n) (q := base n+i) (Nat.le_add_right _ _) (by change base n+i < 2*base n; omega)]
  exact q

end OMA.R_oeis_a168417_R1
