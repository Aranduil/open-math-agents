import OMAStatements.S_oeis_a020495_c2
import Mathlib

/-!
# A lower sieve and a prime-power criterion for Conjecture H

Source: https://oeis.org/A020495
Credit: @kumagi

This concerns the finiteness question only. The sieve below adapts the
progression argument from my A168417 reduction (PR 420407) to the
roots of T² - X. Two forbidden classes allow a smaller loss per band.
We prove H1 and H2, then count the surviving almost primes uniformly
in X. A short chord determines its initial point on a quadrant of the
circle, giving a bound for the square contamination. Higher powers
are controlled by their bases and exponents.

H3, a lower bound for von Mangoldt mass relative to the sample size,
is open. The sum in H3 runs over the full interval.
-/

namespace OMA.R_oeis_a020495_c2_R1
open Finset OMA.S_oeis_a020495_c2
open scoped Classical
noncomputable section

private def hit (X p q : ℕ) : Prop := X ≡ q^2 [MOD p]
private def bad (X p : ℕ) :=
  (range p).filter fun b => hit X p b
private def rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
private def V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
private def W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
private def allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
  ∀ p ∈ P, ¬ hit X p q
private def sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
  ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
private def scale (n : ℕ) := 2^(2^n)
private def prec (j : ℕ) := 150*j+8
private def den (j : ℕ) := (2:ℝ)^prec j
private def height (j : ℕ) := 750*j+1080
private def primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
private def sample (X M z : ℕ) :=
  (range (M^3)).filter fun k => allowed X (primes z) k
private def powers (X M : ℕ) :=
  (range (M^3)).filter fun k => ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ k^2 + p^a = X

/-- Local root count and absence of a fixed prime factor. -/
def H1 : Prop := ∀ X p : ℕ, p.Prime → (bad X p).card ≤ 2 ∧ (bad X p).card < p

/-- A power-level lower and upper sieve uniform in the coefficient X,
the shift b and every step d coprime to the sieving primes. -/
def H2 : Prop := ∀ X n j : ℕ, ∀ P : Finset ℕ, P ⊆ primes (scale n) →
  ∀ b d N : ℕ, (∀ p ∈ P, Nat.Coprime p d) → scale n ^ height j ≤ N →
    |sift X P b d N - N * V X P| ≤ N * V X P / den j

/-- A lower bound on von Mangoldt mass relative to the rough count. The sixth-root windows
partition the targets, and the scale is determined by the window. -/
def H3 : Prop := ∃ B : ℕ, ∀ X M n : ℕ, B ≤ X → ¬ IsSquare X →
    M^6 < X → X ≤ (M+1)^6 →
    scale n ^ 360 ≤ M → M < scale (n+1) ^ 360 →
    (sample X M (scale n)).card * Real.log X ≤
      (scale n : ℝ) ^ 209 * ∑ k ∈ range (M^3), ArithmeticFunction.vonMangoldt (X-k^2)

section Local

private lemma congr_pair {p X Y a b : ℕ} (e : X ≡ Y [MOD p]) (f : a ≡ b [MOD p]) :
    hit X p a ↔ hit Y p b := by
  exact ⟨fun h => e.symm.trans (h.trans (f.pow 2)),
    fun h => e.trans (h.trans (f.pow 2).symm)⟩

private lemma small (X p : ℕ) (hp : p.Prime) (le : p ≤ 2) : (bad X p).card < p := by
  have e : bad X p = bad (X%p) p := by
    unfold bad
    exact filter_congr fun _ _ => congr_pair (Nat.mod_mod _ _).symm Nat.ModEq.rfl
  rw [e]
  have h := Nat.mod_lt X hp.pos
  generalize X%p = b at *
  have := hp.two_le
  have ep : p = 2 := by omega
  subst p
  have hs : bad b 2 ⊆ {b} := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    unfold hit Nat.ModEq at e
    simp only [mem_singleton]
    interval_cases i <;> interval_cases b <;> norm_num at *
  exact lt_of_le_of_lt (card_le_card hs) (by simp)

open Polynomial in
theorem H1_holds : H1 := by
  intro x p hp
  let : Fact p.Prime := ⟨hp⟩
  let F : Polynomial (ZMod p) := X^2 - C (x : ZMod p)
  have deg : F.natDegree = 2 := by unfold F; rw [natDegree_sub_C]; simp
  have nz : F ≠ 0 := by intro h; simp [h] at deg
  have sub : (bad x p).image (fun i : ℕ => (i : ZMod p)) ⊆ F.roots.toFinset := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have e := (ZMod.natCast_eq_natCast_iff x (i^2) p).mpr (mem_filter.mp hi).2
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    simpa [F, sub_eq_zero] using e.symm
  have inj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (↑(bad x p) : Set ℕ) := by
    intro i hi j hj h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] using congrArg ZMod.val h
  have h := (card_le_card sub).trans (F.roots.toFinset_card_le.trans (card_roots' F))
  rw [card_image_of_injOn inj,deg] at h
  exact ⟨h,if u : p ≤ 2 then small x p hp u else by omega⟩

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
    ((range p).filter fun j => hit X p (b+d*j)).card = (bad X p).card := by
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
  if hit X p q then (if allowed X P q then 1 else 0) else 0

private lemma split_sift (X p : ℕ) (P : Finset ℕ) (b d N : ℕ) :
    sift X (insert p P) b d N =
    sift X P b d N - ∑ i ∈ range N, kill X p P (b+d*i) := by
  unfold sift
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : allowed X (insert p P) (b+d*i) ↔ ¬ hit X p (b+d*i) ∧ allowed X P (b+d*i) := by
    simp only [allowed,forall_mem_insert]
  by_cases h : hit X p (b+d*i)
  · rw [if_neg (fun u => (e.mp u).1 h),kill,if_pos h,sub_self]
  · have r := e.trans (and_iff_right h)
    simp only [kill,if_neg h,sub_zero,r]

private lemma killed_full (X : ℕ) {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (b d M : ℕ) :
    (∑ i ∈ range (M*p), kill X p P (b+d*i)) =
    ∑ j ∈ range p with hit X p (b+d*j), sift X P (b+d*j) (d*p) M := by
  rw [blocks M p hp.pos, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  have e (i : ℕ) : b+d*(j+p*i) = b+d*j+d*p*i := by ring
  have f (i : ℕ) : hit X p (b+d*j+d*p*i) ↔ hit X p (b+d*j) := by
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
  let J := (range p).filter fun j => hit X p (b+d*j)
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
    exact le_of_eq (by rw [show ((range p).filter fun j => hit X p (b+d*j)).card =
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
    (show ((bad X p).card:ℝ) ≤ 4 by
      have hh := (H1_holds X p hp).1
      exact_mod_cast (show (bad X p).card ≤ 4 by omega))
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

private def factor (p : ℕ) : ℝ := 1 + 18/(p:ℝ)

private lemma fac_bound {N h p : ℕ} (hp : p.Prime) (le : p ≤ N)
    (high : 2^h ≤ p) :
    (factor p ^ N)^h ≤ ((p:ℝ) ^ N.factorial.factorization p)^72 := by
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
  have f : factor p ≤ Real.exp (18/(p:ℝ)) := by
    rw [factor, add_comm]
    exact Real.add_one_le_exp _
  have f0 : 0 ≤ factor p := by unfold factor; positivity
  calc
    _ ≤ (Real.exp (18/(p:ℝ)) ^ N)^h :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ f0 f N) h
    _ ≤ Real.exp (h:ℝ) ^ (36*(N/p)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) h)]
    _ ≤ ((p:ℝ)^2) ^ (36*(N/p)) := pow_le_pow_left₀ (by positivity) top _
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

/-- A uniform bound over one interval (2^h, 2^(2h)]. -/
private lemma band (N h : ℕ) (hn : 0 < N) (hh : 0 < h) (eq : N = 2^(2*h))
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ N ∧ 2^h ≤ p) :
    ∏ p ∈ P, factor p ≤ (2:ℝ)^144 := by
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
    _ ≤ ∏ p ∈ P, ((p:ℝ)^N.factorial.factorization p)^72 :=
      prod_le_prod (fun p _ => pow_nonneg (pow_nonneg (f p) _) _) fun p m =>
        fac_bound (hp p m).1 (hp p m).2.1 (hp p m).2.2
    _ ≤ ((N:ℝ)^N)^72 := by
      rw [prod_pow]
      exact pow_le_pow_left₀ (prod_nonneg (by intros; positivity)) b _
    _ = _ := by
      rw [show (N:ℝ) = (2:ℝ)^(2*h) by exact_mod_cast eq]
      simp only [← pow_mul]
      congr 1
      ring

private lemma factor_prod (n : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n)) :
    ∏ p ∈ P, factor p ≤ (2:ℝ)^(144*(n+1)) := by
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
    rw [← prod_sdiff sub,show 144*(n+1+1) = 144+144*(n+1) by omega,pow_add]
    exact mul_le_mul (band _ _ (by unfold scale; positivity) (by positivity) eq _ h)
      (ih A inter_subset_right) (prod_nonneg fun p _ => zero_le_one.trans (f p)) (by positivity)

private lemma ratio (h : H1) {X p : ℕ} (hp : p.Prime) :
    1 + 2 * rho X p ≤ factor p * (1 - rho X p) := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨l,u⟩ := h X p hp
  have lo : ((bad X p).card:ℝ) ≤ 2 := by exact_mod_cast l
  have hi : 3*((bad X p).card:ℝ) ≤ 2*p := by
    exact_mod_cast (show 3*(bad X p).card ≤ 2*p by omega)
  unfold rho factor
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right lo pos.le]

theorem local_product (h : H1) (X n : ℕ) :
    W X (primes (scale n)) ≤ (2:ℝ)^(144*(n+1)) * V X (primes (scale n)) := by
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
    (f : ∏ p ∈ P, factor p ≤ (2:ℝ)^144) :
    W X P ≤ (2:ℝ)^144 * V X P := by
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

private lemma main_error (j : ℕ) {w v m : ℝ} (hw : w ≤ 2^144*v)
    (hv : 0 ≤ v) (hm : 0 ≤ m) :
    m*w*(1/2^(prec (j+1)) + 1/den (j+1)) ≤ m*v / (2*den j) := by
  have hd : 0 < den j := by unfold den; positivity
  have a : den (j+1) = den j * 2^150 := by
    unfold den
    rw [← pow_add,show prec (j+1) = prec j + 150 by unfold prec;omega]
  change m*w*(1/den (j+1) + 1/den (j+1)) ≤ _
  rw [a,← two_mul, mul_one_div]
  have u : (2:ℝ)^144*2*2 ≤ 2^150 := by
    rw [← pow_succ, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact real_error _ _ _ _ _ _ hw hv hm (pow_pos (by norm_num) _) hd u

private lemma V_bound (X n : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n)) :
    1 ≤ (scale n : ℝ)^144 * V X P := by
  have pr : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp (hp h)).2
  have cmp : W X P ≤ ∏ p ∈ P, factor p * (1-rho X p) :=
    prod_le_prod (fun p m => by have := (loc (X := X) (pr p m)).1; positivity)
      fun p m => ratio H1_holds (pr p m)
  rw [prod_mul_distrib] at cmp
  refine (W_one X P).trans (cmp.trans (mul_le_mul_of_nonneg_right ?_ (v_range X pr).1.le))
  refine (factor_prod n P hp).trans ?_
  unfold scale
  push_cast
  rw [← pow_mul,mul_comm (2^n) 144]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self))

private lemma overhead_nat (z j M : ℕ) (hz : 2 ≤ z) (hc : M ≤ z) :
    2*z*(1+5*M)^prec (j+1)*(2*2^prec j)*z^144 ≤ z^height j := by
  have l : 1+5*M ≤ z^4 := by
    have a : 8 ≤ z^3 := Nat.pow_le_pow_left hz 3
    rw [pow_succ]
    nlinarith
  calc
    _ ≤ z*z*(z^4)^prec (j+1)*(z*z^prec j)*z^144 := by gcongr
    _ = z^(2+4*prec (j+1)+(prec j+1)+144) := by
      rw [← pow_two,← pow_mul,← pow_add,← pow_succ',← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold height prec;omega)

private lemma overhead (X n j N M : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n))
    (hc : M ≤ scale n) (hn : scale n ^ height j ≤ N) :
    2 * (scale n:ℝ) * (1 + 5 * M : ℝ)^prec (j+1) ≤ N * V X P / (2*den j) := by
  have b : 2 * (scale n:ℝ) * (1+5*M:ℝ)^prec (j+1) * (2*den j) *
      (scale n:ℝ)^144 ≤ N := by
    unfold den
    exact_mod_cast (overhead_nat _ j M (pow_scale n) hc).trans hn
  have hv := (v_range X (P := P) (fun p t => (mem_filter.mp (hp t)).2)).1
  apply (le_div_iff₀ (by unfold den; positivity)).mpr
  refine (le_mul_of_one_le_right (by unfold den; positivity) (V_bound X n P hp)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b hv.le

private lemma layer (X n j : ℕ) (A P : Finset ℕ) (L : ℕ)
    (sub : P ∪ A ⊆ primes (scale n)) (dis : Disjoint P A)
    (f : ∏ p ∈ P, factor p ≤ (2:ℝ)^144)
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
    have f : ∏ p ∈ P, factor p ≤ (2:ℝ)^144 := by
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
    have f : ∏ p ∈ B, factor p ≤ (2:ℝ)^144 := by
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

section Geometry

/-- All coordinates are nonnegative. Along the circle, increasing the
first strictly decreases the second. -/
private lemma drop_y {a b x y X : ℕ} (ea : a^2 + x^2 = X) (eb : b^2 + y^2 = X)
    (h : a < b) : y < x := by
  by_contra! g
  nlinarith [Nat.pow_le_pow_left g 2]

/-- Two parallel chords of the same displacement in the first
quadrant have the same initial point. -/
private lemma chord {a b x y u v X : ℕ}
    (ea : a^2 + x^2 = X) (eb : b^2 + y^2 = X)
    (fa : (a+u)^2 + (x-v)^2 = X) (fb : (b+u)^2 + (y-v)^2 = X)
    (ha : v ≤ x) (hb : v ≤ y) (hu : 0 < u) : a = b := by
  have e : a*u + y*v = b*u + x*v := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Nat.add_sub_cancel_left] at fa fb
    nlinarith
  rcases lt_trichotomy a b with h|h|h
  · have h₁ := Nat.mul_lt_mul_of_pos_right h hu
    have h₂ := Nat.mul_le_mul_right v (drop_y ea eb h).le
    omega
  · exact h
  · have h₁ := Nat.mul_lt_mul_of_pos_right h hu
    have h₂ := Nat.mul_le_mul_right v (drop_y eb ea h).le
    omega

/-- Partition the quadrant by intervals of length M in x - y.
The last point of each occupied interval costs one. Every other
point determines a distinct short chord, with both components < M. -/
theorem circle_count (X M : ℕ) (hm : 1 ≤ M) (hx : X ≤ (M+1)^6)
    (S : Finset ℕ) (y : ℕ → ℕ) (left : ∀ a ∈ S, a < M^3)
    (eq : ∀ a ∈ S, a^2 + (y a)^2 = X) : S.card ≤ 10*M^2 := by
  have bound (a : ℕ) (ha : a ∈ S) : y a ≤ 8*M^3 := by
    have h : X ≤ (8*M^3)^2 := by
      calc
        _ ≤ (2*M)^6 := hx.trans (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    by_contra! hn
    have hl := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
    have e := eq a ha
    omega
  let t := fun a => a + 8*M^3 - y a
  let bin := fun a => t a / M
  let more := fun a => ∃ b ∈ S, a < b ∧ bin a = bin b
  let A := S.filter more
  let B := S.filter fun a => ¬more a
  have last : B.card ≤ 9*M^2 := by
    rw [← card_range (9*M^2)]
    refine card_le_card_of_injOn bin ?_ ?_
    · intro a ha
      have h := left a (mem_filter.mp ha).1
      refine mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ?_)
      rw [show 9*M^2*M = 9*M^3 by ring]
      unfold t
      omega
    · intro a ha b hb h
      rcases lt_trichotomy a b with H|H|H
      · exact False.elim ((mem_filter.mp ha).2 ⟨b,(mem_filter.mp hb).1,H,h⟩)
      · exact H
      · exact False.elim ((mem_filter.mp hb).2 ⟨a,(mem_filter.mp ha).1,H,h.symm⟩)
  have next (a : ℕ) (ha : a ∈ A) :
      ∃ b ∈ S, a < b ∧ bin a = bin b := (mem_filter.mp ha).2
  choose! f hf hlt he using next
  let u := fun a => f a - a
  let v := fun a => y a - y (f a)
  have hdrop (a : ℕ) (ha : a ∈ A) : y (f a) < y a :=
    drop_y (eq a (mem_filter.mp ha).1) (eq _ (hf a ha)) (hlt a ha)
  have first : A.card ≤ M^2 := by
    rw [sq, ← card_range M, ← card_product]
    refine card_le_card_of_injOn (fun a => (u a,v a)) ?_ ?_
    · intro a ha
      have h₁ := bound a (mem_filter.mp ha).1
      have h₂ := bound _ (hf a ha)
      have h₃ := hlt a ha
      have h₄ := hdrop a ha
      have h₅ : t (f a) < t a + M := by
        have h := Nat.lt_mul_div_succ (t (f a)) hm
        rw [← show t a / M = t (f a) / M from he a ha, mul_add, mul_one] at h
        exact h.trans_le (Nat.add_le_add_right (Nat.mul_div_le _ _) _)
      simp only [mem_coe, mem_product, mem_range]
      unfold u v
      unfold t at h₅
      constructor <;> omega
    · have step (a : ℕ) (ha : a ∈ A) : (a + u a)^2 + (y a - v a)^2 = X := by
        unfold u v
        rw [Nat.add_sub_of_le (hlt a ha).le, Nat.sub_sub_self (hdrop a ha).le]
        exact eq _ (hf a ha)
      intro a ha b hb e
      obtain ⟨eu,ev⟩ := Prod.mk.inj e
      have s := step b hb
      rw [← eu, ← ev] at s
      exact chord (eq _ (mem_filter.mp ha).1) (eq _ (mem_filter.mp hb).1) (step a ha) s
        (Nat.sub_le _ _) (by rw [ev]; exact Nat.sub_le _ _) (Nat.sub_pos_of_lt (hlt a ha))
  have h : A.card + B.card = S.card := card_filter_add_card_filter_not more
  omega

end Geometry

section Supply

private lemma cap {X M n : ℕ} (h : X ≤ (M+1)^6) (u : M < scale (n+1)^360) :
    X ≤ scale n ^ 4320 := by
  have eq : scale (n+1) = scale n ^ 2 := by unfold scale; rw [pow_succ 2 n,pow_mul]
  refine h.trans ((Nat.pow_le_pow_left u 6).trans ?_)
  rw [eq, ← pow_mul, ← pow_mul]

private lemma list_bound (z : ℕ) (L : List ℕ) (h : ∀ p ∈ L,z ≤ p) :
    z^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q m => h _ (List.mem_cons_of_mem _ m)))

private lemma sample_properties {X M z k : ℕ} (lo : M^6 < X)
    (hk : k ∈ sample X M z) :
    k < M^3 ∧ 1 < X-k^2 ∧ ∀ p : ℕ, p.Prime → p ∣ X-k^2 → z < p := by
  obtain ⟨hm,ho⟩ := mem_filter.mp hk
  have hl := mem_range.mp hm
  have t := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  rw [← pow_mul] at t
  change k^2 < M^6 at t
  refine ⟨hl,by omega,?_⟩
  intro p hp hd
  by_contra! h
  apply ho p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,h⟩,hp⟩)
  exact ((Nat.modEq_iff_dvd' (t.le.trans lo.le)).mpr hd).symm

/-- Every member of the sample gives a positive almost prime.
Multiplicity is counted, including for repeated prime factors. -/
theorem few_factors {X M n k : ℕ} (lo : M^6 < X) (hi : X ≤ (M+1)^6)
    (u : M < scale (n+1)^360) (hk : k ∈ sample X M (scale n)) :
    1 < X-k^2 ∧ (X-k^2).primeFactorsList.length ≤ 4320 := by
  obtain ⟨_,h,ok⟩ := sample_properties lo hk
  refine ⟨h,(Nat.pow_le_pow_iff_right (pow_scale n)).mp ?_⟩
  have pos : X-k^2 ≠ 0 := by omega
  refine le_trans ?_ ((Nat.prod_primeFactorsList pos).le.trans
    ((Nat.sub_le _ _).trans (cap hi u)))
  apply list_bound
  intro p m
  have pr := Nat.prime_of_mem_primeFactorsList m
  exact (ok p pr ((Nat.mem_primeFactorsList_iff_dvd pos pr).mp m)).le

private lemma mass (h : H2) (X M n A : ℕ) (l : scale n ^ 360 ≤ M)
    (v : 1 ≤ (A : ℝ) * V X (primes (scale n))) :
    M^3 ≤ 2 * (sample X M (scale n)).card * A := by
  let z := scale n
  let P := primes z
  let S := sample X M z
  have big : z ^ height 0 ≤ M^3 := by
    have a := Nat.pow_le_pow_left l 3
    rw [← pow_mul] at a
    exact a
  have e : sift X P 0 1 (M^3) = (S.card : ℝ) := by
    unfold sift
    simp [S, sample, P]
  have a := (abs_le.mp (h X n 0 P (Subset.rfl) 0 1 (M^3) (by simp) big)).1
  rw [e] at a
  have low : ((M^3 : ℕ) : ℝ) * V X P ≤ 2 * S.card := by
    norm_num [den,prec] at a
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have e₁ := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) (M^3))
  have e₂ := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) A)
  have : ((M^3 : ℕ) : ℝ) ≤ 2 * (S.card : ℝ) * A := by linarith only [e₁,e₂]
  exact_mod_cast this

theorem log_supply (h₁ : H1) (h₂ : H2) (X M n : ℕ) (l : scale n ^ 360 ≤ M) :
    M^3 ≤ 2 * (sample X M (scale n)).card * (Nat.log 2 M)^144 := by
  apply mass h₂ X M n _ l
  have r := (W_one X _).trans (local_product h₁ X n)
  have log_le : 2^(n+1) ≤ Nat.log 2 M := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_succ 2 n, pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by have := pow_scale n; exact Nat.zero_lt_of_lt this)
      (by decide : 2 ≤ 360)) l
  rw [mul_comm 144, pow_mul] at r
  push_cast
  exact r.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast log_le) 144) (v_range X (fun p m => (mem_filter.mp m).2)).1.le)

/-- The quadratic sieve gives a power saving over the number of
possible proper powers. This lower bound also holds at square X. -/
theorem supply (h : H2) (X M n : ℕ) (l : scale n ^ 360 ≤ M) :
    scale n ^ 215 * M^2 ≤ (sample X M (scale n)).card := by
  let z := scale n
  let P := primes z
  let S := sample X M z
  have hz : 2 ≤ z := pow_scale n
  have main : M^3 ≤ 2 * S.card * z^144 := mass h X M n _ l (by
    push_cast; exact V_bound X n P (Subset.rfl))
  have hz0 : 0 < z := by omega
  refine Nat.le_of_mul_le_mul_right (c := z^145) ?_ (by positivity)
  calc
    _ = z^360 * M^2 := by rw [mul_right_comm, ← pow_add]
    _ ≤ M * M^2 := Nat.mul_le_mul_right _ l
    _ = M^3 := by ring
    _ ≤ 2 * S.card * z^144 := main
    _ ≤ z * S.card * z^144 := by gcongr
    _ = S.card * z^145 := by ring

end Supply

section Contamination

/-- The square contribution costs at most 10 M². For higher powers
with small base the exponent is at most 6M. For larger bases it is
at most 6 and the base is at most 4 M². This works on the full interval. -/
theorem contamination {X M : ℕ} (hi : X ≤ (M+1)^6)
    (hm : 1 ≤ M) (exc : X ∈ notSquareOrSquarePlusPrime) :
    (powers X M).card ≤ 40 * M^2 := by
  let T := powers X M
  let sqr := fun k : ℕ => ∃ y : ℕ, k^2 + y^2 = X
  let A := T.filter sqr
  let B := T.filter fun k => ¬sqr k
  have a : A.card ≤ 10*M^2 := by
    have r (k : ℕ) (hk : k ∈ A) : ∃ y : ℕ, k^2 + y^2 = X := (mem_filter.mp hk).2
    choose! y hy using r
    apply circle_count X M hm hi A y _ hy
    exact fun k hk => mem_range.mp (mem_filter.mp (mem_filter.mp hk).1).1
  let U := (Icc 1 M ×ˢ Icc 1 (6*M)) ∪ (Icc 1 (4*M^2) ×ˢ Icc 1 6)
  have large (k : ℕ) (hk : k ∈ B) :
      ∃ p r : ℕ, (p,r) ∈ U ∧ k^2 + p^r = X := by
    obtain ⟨ht,ns⟩ := mem_filter.mp hk
    obtain ⟨_,p,r,hp,hr,e⟩ := mem_filter.mp ht
    have h3 : 3 ≤ r := by
      by_contra! g
      interval_cases r
      · rw [pow_one] at e
        exact exc.2 k p hp e
      · exact ns ⟨p,e⟩
    have maxp : p ≤ 4*M^2 := by
      have b : p^3 ≤ (4*M^2)^3 := calc
        _ ≤ p^r := Nat.pow_le_pow_right hp.pos h3
        _ ≤ X := by omega
        _ ≤ (2*M)^6 := hi.trans (Nat.pow_le_pow_left (by omega) 6)
        _ = _ := by ring
      exact le_of_not_gt fun h => b.not_gt (Nat.pow_lt_pow_left h (by decide))
    have hpr : p^r ≤ (M+1)^6 := by omega
    refine ⟨p,r,mem_union.mpr ?_,e⟩
    by_cases h : p ≤ M
    · have hr' : r ≤ 6*M := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        calc
          _ ≤ p^r := Nat.pow_le_pow_left hp.two_le r
          _ ≤ (M+1)^6 := hpr
          _ ≤ (2^M)^6 := Nat.pow_le_pow_left Nat.lt_two_pow_self 6
          _ = _ := by rw [← pow_mul, mul_comm M]
      exact Or.inl (mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,h⟩,mem_Icc.mpr ⟨hr,hr'⟩⟩)
    · have hr' : r ≤ 6 := (Nat.pow_le_pow_iff_right hp.one_lt).mp
        (hpr.trans (Nat.pow_le_pow_left (by omega) _))
      exact Or.inr (mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,maxp⟩,mem_Icc.mpr ⟨hr,hr'⟩⟩)
  have b : B.card ≤ 30*M^2 := by
    choose! p r hp he using large
    have s : B.card ≤ U.card := by
      refine card_le_card_of_injOn (fun k => (p k, r k)) (fun k hk => hp k hk) ?_
      intro k hk l hl e
      obtain ⟨ep,er⟩ := Prod.mk.inj e
      have g := he k hk
      rw [ep,er] at g
      have v := he l hl
      nlinarith
    refine s.trans ((card_union_le _ _).trans ?_)
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by ring)
  have h : A.card + B.card = T.card := card_filter_add_card_filter_not sqr
  change T.card ≤ _
  omega

open ArithmeticFunction in
theorem mangoldt_bound {X M : ℕ} (lo : M^6 < X) :
    (∑ k ∈ range (M^3), vonMangoldt (X-k^2)) ≤ (powers X M).card * Real.log X := by
  have h (k : ℕ) (hk : k ∈ range (M^3)) : k^2 < X := by
    have t := Nat.pow_lt_pow_left (mem_range.mp hk) (by decide : 2 ≠ 0)
    rw [← pow_mul] at t
    exact t.trans lo
  calc
    _ = ∑ k ∈ powers X M, vonMangoldt (X-k^2) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro k hk he
      rw [vonMangoldt_eq_zero_iff, isPrimePow_nat_iff]
      rintro ⟨p,r,hp,hr,eq⟩
      exact he (mem_filter.mpr ⟨hk,p,r,hp,hr,by rw [eq,Nat.add_sub_of_le (h k hk).le]⟩)
    _ ≤ ∑ _k ∈ powers X M, Real.log X := by
      apply sum_le_sum
      intro k hk
      have pos := Nat.sub_pos_of_lt (h k (mem_filter.mp hk).1)
      exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.sub_le X (k^2)))
    _ = _ := by simp

end Contamination

private lemma bracket (f : ℕ → ℕ) (N : ℕ) (h : f 0 ≤ N)
    (unbounded : ∃ i, N < f i) : ∃ i, f i ≤ N ∧ N < f (i+1) := by
  have t := Nat.find_spec unbounded
  generalize he : Nat.find unbounded = j at t
  cases j with
  | zero => omega
  | succ j =>
    refine ⟨j,le_of_not_gt ?_,t⟩
    exact Nat.find_min unbounded (show j < Nat.find unbounded by omega)

private lemma windows {X : ℕ} (big : (scale 0 ^ 360)^6 < X) :
    ∃ M n : ℕ, M^6 < X ∧ X ≤ (M+1)^6 ∧ scale n^360 ≤ M ∧ M < scale (n+1)^360 := by
  have hX : 0 < X := lt_of_le_of_lt (Nat.zero_le _) big
  obtain ⟨M,l,u⟩ := bracket (fun i => i^6) (X-1) (by simp)
    ⟨X,lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) X)⟩
  change M ^ 6 ≤ X-1 at l
  change X-1 < (M+1)^6 at u
  have start : scale 0 ^ 360 ≤ M := by
    by_contra! h
    have e : (M+1)^6 ≤ (scale 0^360)^6 := Nat.pow_le_pow_left h 6
    omega
  have growth : M < scale M := (Nat.lt_two_pow_self).trans (Nat.lt_two_pow_self)
  obtain ⟨n,h₁,h₂⟩ := bracket (fun i => scale i ^ 360) M start
    ⟨M,growth.trans_le (Nat.le_self_pow (by decide) _)⟩
  exact ⟨M,n,by omega,by omega,h₁,h₂⟩

/-- Uniform almost-prime consequence with no unproved assumptions. -/
theorem many_almost_primes (X : ℕ) (big : (scale 0 ^ 360)^6 < X) :
    ∃ M : ℕ, M^6 < X ∧ X ≤ (M+1)^6 ∧
      M^3 ≤ 2 * ((range (M^3)).filter fun k =>
        1 < X-k^2 ∧ (X-k^2).primeFactorsList.length ≤ 4320).card * (Nat.log 2 M)^144 := by
  obtain ⟨M,n,l,u,a,b⟩ := windows big
  refine ⟨M,l,u,(log_supply H1_holds H2_holds X M n a).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card ?_)))⟩
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1, few_factors l u b hk⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a020495_c2.main := by
  rintro _ h ⟨B,hh⟩
  refine (Set.finite_Iio (max B ((scale 0 ^ 360)^6 + 1))).subset ?_
  intro X hx
  by_contra hn
  have ge : max B ((scale 0 ^ 360)^6 + 1) ≤ X := le_of_not_gt hn
  obtain ⟨M,n,l,u,a,b⟩ := windows (X := X) (by omega)
  have hz := pow_scale n
  have hm : 1 ≤ M := le_trans (one_le_pow₀ (by omega : 1 ≤ scale n)) a
  have hlog : 0 < Real.log X := Real.log_pos (by
    exact_mod_cast (show 1 < X from lt_of_le_of_lt (one_le_pow₀ hm) l))
  have low : (sample X M (scale n)).card ≤ scale n ^ 209 * (powers X M).card := by
    have h' := (hh X M n (by omega) hx.1 l u a b).trans
      (mul_le_mul_of_nonneg_left (mangoldt_bound l) (by positivity))
    rw [← mul_assoc] at h'
    exact_mod_cast (le_of_mul_le_mul_right h' hlog)
  have up := contamination u hm hx
  have large : 40 < scale n ^ 6 :=
    lt_of_lt_of_le (by decide : 40 < 2^6) (Nat.pow_le_pow_left hz 6)
  have strict : scale n ^ 209 * (powers X M).card < scale n ^ 215 * M^2 := by
    calc
      _ ≤ scale n ^ 209 * (40 * M^2) := Nat.mul_le_mul_left _ up
      _ < scale n ^ 209 * (scale n ^ 6 * M^2) := by gcongr
      _ = _ := by rw [← mul_assoc, ← pow_add]
  exact strict.not_ge ((supply h X M n a).trans low)

/-- Only the von Mangoldt estimate is left as a hypothesis. -/
theorem sufficient : H3 → type_of% @OMA.S_oeis_a020495_c2.main :=
  main H1_holds H2_holds

end OMA.R_oeis_a020495_c2_R1
