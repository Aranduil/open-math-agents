import OMAStatements.S_oeis_a257474
import Mathlib

/-!
# A five-form sieve for Sun's representations

Source: Zhi-Wei Sun, OEIS A257474
Credit: @kumagi

We take u=6k, v=N-u, with centres 9u and 9v+3(N mod 2), and
use the neighbour u+1. Modulo five the first and third exclusions coincide.
The progression sieve adapts my proof in #420794 (Lemoine representations
of powers of three, OEIS A152461) to five roots.

H1 and H2 are proved below. In almost_prime, all five values have at
most 1233 prime factors, counted with multiplicity, for at least
N^(91/102)/120 different u when N ≥ 30*2^612. For the full conjecture,
H3 asks for control of the loss up to a higher sieve level, while H4
asks for a first moment controlling the remaining primality failures.
Both remain open. The small range through 24 is checked separately.
-/

namespace OMA.R_oeis_a257474_R2
open Finset OMA.S_oeis_a257474 Filter
open scoped Classical
noncomputable section

def H1 : Prop :=
  let pair (X p k : ℕ) := 5 ≤ p ∧
    (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
      54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
  let bad (X p : ℕ) :=
    (range p).filter fun b => pair X p b
  ∀ X p : ℕ, p.Prime →
    (bad X p).card ≤ 5 ∧ 5*(bad X p).card ≤ 4*p

/-- Two-sided progression sieve, uniform in the target. -/
def H2 : Prop :=
  let pair (X p k : ℕ) := 5 ≤ p ∧
    (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
      54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
  let bad (X p : ℕ) :=
    (range p).filter fun b => pair X p b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ pair X p q
  let sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
    ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
  let scale (n : ℕ) := 2^(2^n)
  let loss (_X : ℕ) := 66
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  ∀ X n j : ℕ, ∀ P : Finset ℕ, P ⊆ primes (scale n) →
    ∀ b d N : ℕ, (∀ p ∈ P, Nat.Coprime p d) → scale n ^ height X j ≤ N →
      |sift X P b d N - N * V X P| ≤ N * V X P / den X j
theorem H1_holds : H1 := by
  let pair (X p k : ℕ) := 5 ≤ p ∧
    (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
      54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
  let bad (X p : ℕ) := (range p).filter fun b => pair X p b
  intro X p hp
  change (bad X p).card ≤ 5 ∧ 5*(bad X p).card ≤ 4*p
  by_cases h : 5 ≤ p
  · have co : p.Coprime 54 := by
      rw [hp.coprime_iff_not_dvd,show 54 = 2*3^3 by decide,hp.dvd_mul]
      rintro (d|d)
      · have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow d); omega
    let f (i : ℕ) := ((54*i:ℕ) : ZMod p)
    let t := ((9*X+3*(X%2):ℕ) : ZMod p)
    let A : Finset (ZMod p) := {1,-1,t-1,t+1}
    have card : A.card ≤ 4 := by
      unfold A
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have c : (bad X p).card ≤ (insert (-9) A).card := by
      apply card_le_card_of_injOn f
      · intro i m
        simp only [mem_coe,A,mem_insert,mem_singleton]
        have cast {a b : ℕ} (e : a ≡ b [MOD p]) : (a:ZMod p) = b :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
        unfold f t
        rcases (mem_filter.mp m).2.2 with e|e|e|e|e
        · right;left;simpa only [Nat.cast_one] using cast e
        · right;right;left
          have g := cast e
          rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at g
          exact eq_neg_of_add_eq_zero_left g
        · left
          have g := cast (e.mul_left 9)
          rw [show 9*(6*i+1) = 54*i+9 by ring,mul_zero,Nat.cast_add,Nat.cast_zero] at g
          simpa using eq_neg_of_add_eq_zero_left g
        · right;right;right;left
          exact eq_sub_iff_add_eq.mpr (by simpa only [Nat.cast_add,Nat.cast_one] using cast e)
        · right;right;right;right
          simpa only [Nat.cast_add,Nat.cast_one] using cast e
      · intro i mi j mj e
        exact (Nat.ModEq.cancel_left_of_coprime co
          ((ZMod.natCast_eq_natCast_iff _ _ _).mp e)).eq_of_lt_of_lt
            (mem_range.mp (mem_filter.mp mi).1) (mem_range.mp (mem_filter.mp mj).1)
    have d := card_insert_le (-9) A
    by_cases e : p = 5
    · subst p
      have m : (-9:ZMod 5) ∈ A := by
        rw [show (-9:ZMod 5) = 1 by decide]
        exact mem_insert_self _ _
      rw [insert_eq_of_mem m] at c
      omega
    · have : p ≠ 6 := fun eq => (by decide : ¬Nat.Prime 6) (eq ▸ hp)
      omega
  · have e : bad X p = ∅ := filter_false_of_mem (fun i _ m => h m.1)
    simp [e]

set_option maxHeartbeats 5000000 in
private theorem sieve (roots : H1) :
  let pair (X p k : ℕ) := 5 ≤ p ∧
    (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
      54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
  let bad (X p : ℕ) :=
    (range p).filter fun b => pair X p b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
  let scale (n : ℕ) := 2^(2^n)
  let loss (_X : ℕ) := 66
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n))) := by
  let pair (X p k : ℕ) := 5 ≤ p ∧
    (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
      54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
  let bad (X p : ℕ) :=
    (range p).filter fun b => pair X p b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ pair X p q
  let sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
    ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
  let scale (n : ℕ) := 2^(2^n)
  let loss (_X : ℕ) := 66
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  change H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n)))
  have congr_pair {p X a b : ℕ} (f : a ≡ b [MOD p]) :
      pair X p a ↔ pair X p b := by
    have t {x y w : ℕ} (e : x ≡ y [MOD p]) : (x ≡ w [MOD p] ↔ y ≡ w [MOD p]) :=
      ⟨e.symm.trans,e.trans⟩
    have e := f.mul_left 54
    have u := e.add_right 1
    exact and_congr_right fun _ => or_congr (t e) (or_congr (t u)
      (or_congr (t ((f.mul_left 6).add_right 1)) (or_congr (t u) (t e))))

  have loc {X p : ℕ} (hp : p.Prime) :
      0 ≤ rho X p ∧ rho X p < 1 := by
    have v : (0:ℝ) < p := by exact_mod_cast hp.pos
    have u : 5*(bad X p).card ≤ 4*p := (roots X p hp).2
    have t : (bad X p).card < p := by have := hp.pos; omega
    exact ⟨by unfold rho; positivity,(div_lt_one v).mpr (by exact_mod_cast t)⟩

  have v_range (X : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
      0 < V X P ∧ V X P ≤ 1 := by
    have h (p : ℕ) (m : p ∈ P) := loc (X := X) (hp p m)
    exact ⟨prod_pos fun p m => sub_pos.mpr (h p m).2,
      prod_le_one (fun p m => sub_nonneg.mpr (h p m).2.le)
        (fun p m => sub_le_self _ (h p m).1)⟩

  have w_pos (X : ℕ) (P : Finset ℕ) : 0 < W X P := by
    unfold W rho
    exact prod_pos (by intros; positivity)

  have classes (X b d : ℕ) {p : ℕ} (hp : p.Prime) (co : p.Coprime d) :
      ((range p).filter fun j => pair X p (b+d*j)).card = (bad X p).card := by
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
    exact filter_congr fun i _ => congr_pair (X := X) (Nat.mod_mod _ _).symm

  -- Group a full block of indices by residue modulo the new prime.
  have blocks (p Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℝ) :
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

  let kill (X p : ℕ) (P : Finset ℕ) (q : ℕ) : ℝ :=
    if pair X p q then (if allowed X P q then 1 else 0) else 0

  have split_sift (X p : ℕ) (P : Finset ℕ) (b d N : ℕ) :
      sift X (insert p P) b d N =
      sift X P b d N - ∑ i ∈ range N, kill X p P (b+d*i) := by
    unfold sift
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : allowed X (insert p P) (b+d*i) ↔ ¬ pair X p (b+d*i) ∧ allowed X P (b+d*i) := by
      simp only [allowed,forall_mem_insert]
    by_cases h : pair X p (b+d*i)
    · rw [if_neg (fun u => (e.mp u).1 h)]
      simp only [kill,if_pos h,sub_self]
    · have r := e.trans (and_iff_right h)
      simp only [kill,if_neg h,sub_zero,r]

  have killed_full (X : ℕ) {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (b d M : ℕ) :
      (∑ i ∈ range (M*p), kill X p P (b+d*i)) =
      ∑ j ∈ range p with pair X p (b+d*j), sift X P (b+d*j) (d*p) M := by
    rw [blocks M p hp.pos, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have e (i : ℕ) : b+d*(j+p*i) = b+d*j+d*p*i := by ring
    have f (i : ℕ) : pair X p (b+d*j+d*p*i) ↔ pair X p (b+d*j) := by
      apply congr_pair (X := X)
      exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_mul_left p d) i))).trans (by rw [add_zero])
    simp_rw [e]
    simp only [kill,f]
    split <;> simp_all only [sum_const_zero,sift]

  clear congr_pair blocks
  have remove_est {X z p b d N : ℕ} {P : Finset ℕ} {E : ℝ}
      (hp : p.Prime) (pz : p ≤ z) (co : p.Coprime d) (sub : ∀ q ∈ P, Nat.Prime q)
      (h : ∀ j : ℕ, |sift X P (b+d*j) (d*p) (N/p) - ((N/p : ℕ) : ℝ) * V X P| ≤ E) :
      |(∑ i ∈ range N, kill X p P (b+d*i)) - N * rho X p * V X P| ≤
        (bad X p).card * E + z := by
    let M := N/p
    let J := (range p).filter fun j => pair X p (b+d*j)
    have size : J.card = (bad X p).card := classes X b d hp co
    have a : |(∑ i ∈ range (M*p), kill X p P (b+d*i)) -
        (M:ℝ)*p*rho X p*V X P| ≤ (bad X p).card * E := by
      rw [killed_full X hp]
      have eq : (M:ℝ)*p*rho X p*V X P = ∑ _j ∈ J, (M:ℝ)*V X P := by
        have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
        rw [sum_const,size,nsmul_eq_mul]
        unfold rho
        field_simp
      rw [eq,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h j)).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by rw [show ((range p).filter fun j => pair X p (b+d*j)).card =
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

  clear classes killed_full
  have grow (z K r : ℕ) (hk : 1 ≤ K) :
      2*(z:ℝ)*K^(r+1)+(z:ℝ)*(2*z*K^r) + z ≤ 2*z*((K:ℝ)+((z:ℝ)+1))^(r+1) := by
    have k : (1:ℝ) ≤ K := by exact_mod_cast hk
    have a := one_le_pow₀ (n := r) k
    have b : (K:ℝ)^r ≤ ((K:ℝ)+((z:ℝ)+1))^r :=
      pow_le_pow_left₀ (by positivity) (by linarith) r
    rw [pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2*z*(K+((z:ℝ)+1)) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ z by positivity)]

  let error (X z : ℕ) (P : Finset ℕ) (N r : ℕ) (v e : ℝ) :=
    N * (W X P * v) * (1 / 2^r + e) + 2*(z:ℝ)*(1+((z:ℝ)+1)*P.card:ℝ)^r

  have advance (P : Finset ℕ) {p : ℕ} (hn : p ∉ P) (hp : p.Prime)
      (X z N r : ℕ) (pz : p ≤ z) {v e : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e) :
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
        (bad X p).card * ((N/p:ℝ) * (W X P * v) * (2*(1/2^(r+1)+e))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right u (mul_nonneg w.le hv)) f
          (add_nonneg (by positivity) he)
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) pos.le) (mul_nonneg w.le hv)))
        (Nat.cast_nonneg _)
    have bz : (bad X p).card ≤ z := by
      have : 5*(bad X p).card ≤ 4*p := (roots X p hp).2
      omega
    have b := mul_le_mul_of_nonneg_right
      (show ((bad X p).card:ℝ) ≤ z by exact_mod_cast bz)
      (show (0:ℝ) ≤ 2*z*(1+((z:ℝ)+1)*P.card:ℝ)^r by positivity)
    have c := grow z (1+(z+1)*P.card) r (by omega)
    push_cast at c
    have d : N * (W X (insert p P) * v) * (1/2^(r+1)+e) =
        N * (W X P * v) * (1/2^(r+1)+e) +
        (bad X p).card * ((N/p:ℝ)*(W X P * v)*(2*(1/2^(r+1)+e))) := by
      rw [eq]
      unfold rho
      ring
    unfold error
    rw [d,card_insert_of_notMem hn]
    push_cast
    rw [show 1+((z:ℝ)+1)*((P.card:ℝ)+1) = 1+((z:ℝ)+1)*P.card+((z:ℝ)+1) by ring]
    linarith only [a,b,c]

  clear w_pos grow
  have W_one (X : ℕ) (P : Finset ℕ) : 1 ≤ W X P := by
    unfold W rho
    exact one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)

  have mono_sift (X b d N : ℕ) {A P : Finset ℕ} (h : A ⊆ P) :
      sift X P b d N ≤ sift X A b d N := by
    unfold sift
    apply sum_le_sum
    intro i _
    by_cases u : allowed X P (b+d*i)
    · have t : allowed X A (b+d*i) := fun p m => u p (h m)
      simp only [u,t,if_true,le_refl]
    · rw [if_neg u]; split <;> norm_num

  -- Induct on the primes in this band. Each removed residue class
  -- costs one level of truncation, leaving a shorter progression.
  have transition (X z L : ℕ) (hz : 2 ≤ z) (A : Finset ℕ)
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
        refine le_trans ?_ (advance P hn pp X z N r pz v.1.le he)
        rw [abs_le] at a c ⊢
        constructor <;> linarith only [a,c]

  clear split_sift remove_est advance mono_sift
  let factor (_X p : ℕ) : ℝ := 1 + (if p ≤ 16 then 75 else 22 : ℝ)/p
  have one (X p : ℕ) : 1 ≤ factor X p := by
    unfold factor
    split <;> exact le_add_of_nonneg_right (by positivity)

  -- Every prime in (a,2a] divides the central binomial coefficient.
  have slice (X h k : ℕ) (hh : 4 ≤ h) (hk : h ≤ k)
      (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ 2^k < p ∧ p ≤ 2^(k+1)) :
      ∏ p ∈ P, factor X p ≤ Real.exp (44/h) := by
    let a : ℕ := 2^k
    let b := (2*a).choose a
    have lo : 16 ≤ a := Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans hk)
    have sub : P ⊆ b.primeFactors := by
      intro p m
      obtain ⟨pr,l,r⟩ := hp p m
      rw [pow_succ'] at r
      exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_choose l (by omega) r,
        (Nat.choose_pos (show a ≤ 2*a by omega)).ne'⟩
    have size : h*P.card ≤ 2*a := by
      have bound : (2:ℕ)^(h*P.card) ≤ 2^(2*a) := by
        calc
          _ = ∏ _p ∈ P, (2:ℕ)^h := by rw [prod_const,pow_mul]
          _ ≤ ∏ p ∈ P, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p m =>
            (Nat.pow_le_pow_right (by decide) hk).trans (hp p m).2.1.le)
          _ ≤ ∏ p ∈ b.primeFactors, p :=
            prod_le_prod_of_subset_of_one_le sub (by intros;omega)
              (fun p m _ => (Nat.mem_primeFactors.mp m).1.one_lt.le)
          _ ≤ b := Nat.le_of_dvd (Nat.choose_pos (show a ≤ 2*a by omega)) (Nat.prod_primeFactors_dvd b)
          _ ≤ _ := Nat.choose_le_two_pow _ _
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
    have pa : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have ph : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
    calc
      _ ≤ ∏ _p ∈ P, Real.exp (22/a) := by
        refine prod_le_prod (fun p _ => zero_le_one.trans (one X p)) ?_
        intro p m
        have l : a < p := (hp p m).2.1
        unfold factor
        rw [if_neg (by omega : ¬ p ≤ 16),add_comm]
        refine le_trans ?_ (Real.add_one_le_exp _)
        exact add_le_add_left (div_le_div_of_nonneg_left (by norm_num) pa
          (by exact_mod_cast l.le)) _
      _ = Real.exp ((P.card:ℝ)*(22/a)) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        have t : (h:ℝ)*P.card ≤ 2*a := by exact_mod_cast size
        field_simp
        linarith

  have band (X n : ℕ) (P : Finset ℕ)
      (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ scale (n+1) ∧ scale n < p) :
      ∏ p ∈ P, factor X p ≤ (2:ℝ)^(loss X) := by
    by_cases tiny : n < 2
    · have top : scale (n+1) ≤ 16 := by interval_cases n <;> decide
      have sub : P ⊆ (Icc 2 16).filter Nat.Prime := by
        intro p m
        have pr := (hp p m).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,(hp p m).2.1.trans top⟩,pr⟩
      have c : P.card ≤ 6 := (card_le_card sub).trans (by decide)
      calc
        _ ≤ ∏ _p ∈ P, (40:ℝ) := by
          refine prod_le_prod (fun p _ => zero_le_one.trans (one X p)) ?_
          intro p m
          have h : (2:ℝ) ≤ p := by exact_mod_cast (hp p m).1.two_le
          have l : 0 < (p:ℝ) := by linarith
          unfold factor
          split <;> field_simp <;> linarith
        _ ≤ (40:ℝ)^6 := by rw [prod_const];exact pow_le_pow_right₀ (by norm_num) c
        _ ≤ _ := by norm_num [loss]
    let h : ℕ := 2^n
    have hh : 4 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
    have part (j : ℕ) (Q : Finset ℕ)
        (hq : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^(h+j) ∧ 2^h < p) :
        ∏ p ∈ Q, factor X p ≤ Real.exp ((j:ℝ)*(44/h)) := by
      induction j generalizing Q with
      | zero =>
        have e : Q = ∅ := eq_empty_iff_forall_notMem.mpr
          (fun p m => (hq p m).2.2.not_ge (hq p m).2.1)
        simp [e]
      | succ j ih =>
        let A := Q.filter (fun p => p ≤ 2^(h+j))
        have sub : A ⊆ Q := filter_subset _ _
        have a := ih A (fun p m =>
          ⟨(hq p (sub m)).1,(mem_filter.mp m).2,(hq p (sub m)).2.2⟩)
        have b : ∏ p ∈ Q \ A, factor X p ≤ Real.exp (44/h) := by
          apply slice X h (h+j) hh (by omega)
          intro p m
          obtain ⟨t,u⟩ := mem_sdiff.mp m
          exact ⟨(hq p t).1,lt_of_not_ge (fun l => u (mem_filter.mpr ⟨t,l⟩)),
            by simpa only [Nat.add_assoc] using (hq p t).2.1⟩
        rw [← prod_sdiff sub,Nat.cast_succ,add_mul,one_mul,add_comm,Real.exp_add]
        exact mul_le_mul b a (prod_nonneg fun p _ => zero_le_one.trans (one X p))
          (Real.exp_pos _).le
    have t := part h P (by
      intro p m
      have eq : scale (n+1) = 2^(h+h) := by unfold scale h;rw [pow_succ 2 n,mul_two]
      exact ⟨(hp p m).1,eq ▸ (hp p m).2.1,(hp p m).2.2⟩)
    have ph : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
    rw [mul_div_cancel₀ _ ph.ne'] at t
    have base : Real.exp 2 ≤ (2:ℝ)^3 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
    refine t.trans ?_
    rw [show (44:ℝ) = ↑(22:ℕ)*2 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le base 22).trans (by rw [← pow_mul])

  clear slice
  have factor_prod (X n : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n)) :
      ∏ p ∈ P, factor X p ≤ (2:ℝ)^((loss X)*(n+1)) := by
    have f (p : ℕ) : 1 ≤ factor X p := one X p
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
      norm_num [factor,loss]
    | succ n ih =>
      let A := P ∩ primes (scale n)
      have sub : A ⊆ P := inter_subset_left
      have h (p : ℕ) (m : p ∈ P \ A) : p.Prime ∧ p ≤ scale (n+1) ∧ scale n < p := by
        obtain ⟨t,u⟩ := mem_sdiff.mp m
        obtain ⟨r,pr⟩ := mem_filter.mp (hp t)
        refine ⟨pr,(mem_Icc.mp r).2,lt_of_not_ge fun g => u ?_⟩
        exact mem_inter.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,g⟩,pr⟩⟩
      rw [← prod_sdiff sub,show (loss X)*(n+1+1) = (loss X)+(loss X)*(n+1) by ring,pow_add]
      exact mul_le_mul (band X n _ h)
        (ih A inter_subset_right) (prod_nonneg fun p _ => zero_le_one.trans (f p)) (by positivity)

  have ratio (h : H1) {X p : ℕ} (hp : p.Prime) :
      1 + 2 * rho X p ≤ factor X p * (1 - rho X p) := by
    have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
    obtain ⟨l,u⟩ := h X p hp
    have lo : ((bad X p).card:ℝ) ≤ 5 := by exact_mod_cast l
    have hi : 5*((bad X p).card:ℝ) ≤ 4*p := by exact_mod_cast u
    unfold rho factor
    split
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_right lo pos.le]
    · rename_i ne
      have t : (16:ℝ) ≤ p := by exact_mod_cast (show 16 ≤ p by omega)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right lo pos.le]

  have local_product (h : H1) (X n : ℕ) :
      W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n)) := by
    let P := primes (scale n)
    have hp (p : ℕ) (m : p ∈ P) := (mem_filter.mp m).2
    have cmp : W X P ≤ ∏ p ∈ P, factor X p * (1-rho X p) :=
      prod_le_prod (fun p m => by have := (loc (X := X) (hp p m)).1; positivity)
        fun p m => ratio h (hp p m)
    rw [prod_mul_distrib] at cmp
    exact cmp.trans (mul_le_mul_of_nonneg_right (factor_prod X n P (Subset.rfl)) (v_range X hp).1.le)

  have pow_scale (n : ℕ) : 2 ≤ scale n := by
    unfold scale
    exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero (by positivity)))

  have ratio_band (X : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
      (f : ∏ p ∈ P, factor X p ≤ (2:ℝ)^(loss X)) :
      W X P ≤ (2:ℝ)^(loss X) * V X P := by
    have cmp : W X P ≤ ∏ p ∈ P, factor X p * (1-rho X p) :=
      prod_le_prod (fun p m => by have := (loc (X := X) (hp p m)).1; positivity)
        fun p m => ratio roots (hp p m)
    rw [prod_mul_distrib] at cmp
    exact cmp.trans (mul_le_mul_of_nonneg_right f (v_range X hp).1.le)

  have real_error (w v m a b c : ℝ) (hw : w ≤ a*v)
      (hv : 0 ≤ v) (hm : 0 ≤ m) (hb : 0 < b) (hc : 0 < c) (u : a*2*2 ≤ b) :
      m*w*(2/(c*b)) ≤ m*v/(2*c) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ m*(a*v)*2*(2*c) := by gcongr
      _ = m*v*c*(a*2*2) := by ac_rfl
      _ ≤ m*v*c*b := by gcongr
      _ = _ := by ac_rfl

  have main_error (X j : ℕ) {w v m : ℝ} (hw : w ≤ 2^(loss X)*v)
      (hv : 0 ≤ v) (hm : 0 ≤ m) :
      m*w*(1/2^(prec X (j+1)) + 1/den X (j+1)) ≤ m*v / (2*den X j) := by
    have hd : 0 < den X j := by unfold den; positivity
    have a : den X (j+1) = den X j * 2^(step X) := by
      unfold den
      rw [← pow_add,show prec X (j+1) = prec X j + (step X) by unfold prec;ring]
    change m*w*(1/den X (j+1) + 1/den X (j+1)) ≤ _
    rw [a,← two_mul, mul_one_div]
    have u : (2:ℝ)^(loss X)*2*2 ≤ 2^(step X) := by
      rw [← pow_succ, ← pow_succ]
    exact real_error _ _ _ _ _ _ hw hv hm (pow_pos (by norm_num) _) hd u

  clear real_error
  have V_bound (X n : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n)) :
      1 ≤ (scale n : ℝ)^(loss X) * V X P := by
    have pr : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp (hp h)).2
    have cmp : W X P ≤ ∏ p ∈ P, factor X p * (1-rho X p) :=
      prod_le_prod (fun p m => by have := (loc (X := X) (pr p m)).1; positivity)
        fun p m => ratio roots (pr p m)
    rw [prod_mul_distrib] at cmp
    refine (W_one X P).trans (cmp.trans (mul_le_mul_of_nonneg_right ?_ (v_range X pr).1.le))
    refine (factor_prod X n P hp).trans ?_
    unfold scale
    push_cast
    rw [← pow_mul,mul_comm (2^n) (loss X)]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self))

  clear loc W_one ratio
  have overhead_nat (X z j M : ℕ) (hz : 2 ≤ z) (hc : M ≤ z) :
      2*z*(1+(z+1)*M)^prec X (j+1)*(2*2^prec X j)*z^(loss X) ≤ z^height X j := by
    have l : 1+(z+1)*M ≤ z^3 := by
      calc
        _ ≤ 1+(z+1)*z := by gcongr
        _ ≤ z^3 := by nlinarith [Nat.mul_le_mul_right (z^2) hz]
    calc
      _ ≤ z*z*(z^3)^prec X (j+1)*(z*z^prec X j)*z^(loss X) := by gcongr
      _ = z^(2+3*prec X (j+1)+(prec X j+1)+(loss X)) := by
        rw [← pow_two,← pow_mul,← pow_add,← pow_succ',← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold height prec step; nlinarith)

  have overhead (X n j N M : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n))
      (hc : M ≤ scale n) (hn : scale n ^ height X j ≤ N) :
      2 * (scale n:ℝ) * (1+((scale n:ℝ)+1)*M : ℝ)^prec X (j+1) ≤ N * V X P / (2*den X j) := by
    have b : 2 * (scale n:ℝ) * (1+((scale n:ℝ)+1)*M:ℝ)^prec X (j+1) * (2*den X j) *
        (scale n:ℝ)^(loss X) ≤ N := by
      unfold den
      exact_mod_cast (overhead_nat X _ j M (pow_scale n) hc).trans hn
    have hv := (v_range X (P := P) (fun p t => (mem_filter.mp (hp t)).2)).1
    apply (le_div_iff₀ (by unfold den; positivity)).mpr
    refine (le_mul_of_one_le_right (by unfold den; positivity) (V_bound X n P hp)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right b hv.le

  clear V_bound overhead_nat
  -- Half of the error budget pays for truncation and the inherited
  -- relative error. The other half covers incomplete residue blocks.
  have layer (X n j : ℕ) (A P : Finset ℕ) (L : ℕ)
      (sub : P ∪ A ⊆ primes (scale n)) (dis : Disjoint P A)
      (f : ∏ p ∈ P, factor X p ≤ (2:ℝ)^(loss X))
      (size : scale n^prec X (j+1) * L ≤ scale n^height X j)
      (prev : ∀ b d N : ℕ, (∀ p ∈ A, Nat.Coprime p d) → L ≤ N →
        |sift X A b d N - N * V X A| ≤ N * V X A / den X (j+1))
      (b d N : ℕ) (co : ∀ p ∈ P ∪ A, Nat.Coprime p d) (big : scale n^height X j ≤ N) :
      |sift X (P ∪ A) b d N - N * V X (P ∪ A)| ≤ N * V X (P ∪ A) / den X j := by
    have sp : P ⊆ primes (scale n) := Subset.trans subset_union_left sub
    have pa : ∀ p ∈ A, Nat.Prime p := fun p h => (mem_filter.mp (sub (mem_union_right _ h))).2
    have pp : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp (sp h)).2
    have app := transition X (scale n) L (pow_scale n) A pa (1/den X (j+1))
      (by unfold den; positivity) (by
        intro u v w h t
        rw [mul_one_div]
        exact prev u v w h t) P sp dis b d N (prec X (j+1)) co (size.trans big)
    refine app.trans ?_
    have hc : P.card ≤ scale n :=
      (card_le_card sp).trans ((card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc];omega))
    have ov := overhead X n j N P.card (P ∪ A) sub hc big
    have eq : V X (P ∪ A) = V X P * V X A := prod_union dis
    have lead := main_error X j (ratio_band X pp f) (v_range X pp).1.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (v_range X pa).1.le)
    unfold error
    rw [eq] at ov ⊢
    rw [show (N:ℝ) * (W X P * V X A) = N * V X A * W X P by ring]
    refine (add_le_add lead ov).trans ?_
    have pos : 0 < den X j := by unfold den; positivity
    field_simp
    linarith

  clear v_range transition ratio_band main_error overhead
  have heights (X n j : ℕ) :
      scale (n+1)^prec X (j+1) * scale n^height X (j+1) ≤ scale (n+1)^height X j := by
    have eq : scale (n+1) = scale n ^ 2 := by unfold scale; rw [pow_succ 2 n,pow_mul]
    rw [eq,← pow_mul (scale n) 2 (prec X (j+1)),← pow_add,← pow_mul (scale n) 2 (height X j)]
    exact Nat.pow_le_pow_right (by have := pow_scale n;omega) (by unfold height prec; nlinarith)

  -- The preceding band ends at the square root of the new cutoff.
  have H2_holds : H2 := by
    change ∀ X n j : ℕ, ∀ P : Finset ℕ, P ⊆ primes (scale n) →
      ∀ b d N : ℕ, (∀ p ∈ P, Nat.Coprime p d) → scale n ^ height X j ≤ N →
        |sift X P b d N - N * V X P| ≤ N * V X P / den X j

    intro X n
    induction n with
    | zero =>
      intro j P sub b d N co big
      have f : ∏ p ∈ P, factor X p ≤ (2:ℝ)^(loss X) := by
        simpa only [Nat.zero_add,mul_one] using factor_prod X 0 P sub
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
      have f : ∏ p ∈ B, factor X p ≤ (2:ℝ)^(loss X) := by
        apply band X n
        intro p h
        obtain ⟨m,u⟩ := mem_sdiff.mp h
        obtain ⟨r,pr⟩ := mem_filter.mp (sub m)
        refine ⟨pr,(mem_Icc.mp r).2,lt_of_not_ge fun g => u ?_⟩
        exact mem_inter.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,g⟩,pr⟩⟩
      have t := layer X (n+1) j A B (scale n ^ height X (j+1))
        (by rwa [eq]) sdiff_disjoint f (heights X n j) (ih (j+1) A inter_subset_right)
        b d N (by rwa [eq]) big
      rwa [eq] at t
  exact ⟨H2_holds,local_product roots⟩

theorem H2_holds : H2 := (sieve H1_holds).1

theorem rough_lower (h1 : H1) (h2 : H2) (X n : ℕ) :
    let N := X
    let L := N/30
    let z := 2^(2^n)
    let q (i : ℕ) := L+1+i
    let pair (X p k : ℕ) := 5 ≤ p ∧
      (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
        54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
    let S := (range L).filter fun i =>
      ∀ p ∈ (Icc 2 z).filter Nat.Prime, ¬ pair X p (q i)
    z^612 ≤ L → L ≤ 2*z^66*S.card := by
  intro N L z q _ S size
  let P := (Icc 2 z).filter Nat.Prime
  let pair (X p k : ℕ) := 5 ≤ p ∧
    (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
      54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
  let bad (X p : ℕ) := (range p).filter fun b => pair X p b
  let rho (p : ℕ) := ((bad X p).card:ℝ)/p
  let V := ∏ p ∈ P, (1-rho p)
  let W := ∏ p ∈ P, (1+2*rho p)
  have w : 1 ≤ W := by
    refine one_le_prod (fun p _ => ?_)
    exact le_add_of_nonneg_right (by unfold rho; positivity)
  have c : W ≤ (2:ℝ)^(66*(n+1))*V := (sieve h1).2 X n
  have pos : 0 < V := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith : 0 < W) c) (by positivity)
  have b : (2:ℝ)^(66*(n+1)) ≤ (z:ℝ)^66 := by
    unfold z
    push_cast
    rw [← pow_mul,mul_comm 66]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
  have a : 1 ≤ (z:ℝ)^66*V := w.trans (c.trans (mul_le_mul_of_nonneg_right b pos.le))
  have est := h2 X n 0 P (Subset.rfl) (L+1) 1 L (fun _ _ => Nat.coprime_one_right _) size
  let test (i : ℕ) := ∀ p ∈ P, ¬ pair X p (L+1+i)
  have cnt : (∑ i ∈ range L, if test i then (1:ℝ) else 0) = S.card := by
    rw [sum_boole]
    congr 2
    ext i
    simp only [S,test,P,mem_filter]
    exact Iff.rfl
  have t : |(S.card:ℝ) - L*V| ≤ L*V/(2:ℝ)^68 := by
    rw [← cnt]
    simp only [one_mul] at est
    exact est
  have lb : (L:ℝ)*V ≤ 2*S.card := by
    linarith only [(abs_le.mp t).1,show 0 ≤ (L:ℝ)*V by positivity]
  have f : (L:ℝ) ≤ 2*(z:ℝ)^66*S.card := by
    calc
      _ ≤ L*((z:ℝ)^66*V) := le_mul_of_one_le_right (by positivity) a
      _ = (z:ℝ)^66*(L*V) := by ring
      _ ≤ (z:ℝ)^66*(2*S.card) := mul_le_mul_of_nonneg_left lb (by positivity)
      _ = _ := by ring
  exact_mod_cast f

private lemma factor_floor {a : ℕ} (ha : 1 < a) :
    1 ≤ a.primeFactorsList.length ∧ (a.primeFactorsList.length = 1 → a.Prime) := by
  constructor
  · by_contra! h
    have e : a.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    have := (Nat.primeFactorsList_eq_nil _).mp e
    omega
  · intro e
    obtain ⟨p,h⟩ := List.length_eq_one_iff.mp e
    have t := Nat.prod_primeFactorsList (show a ≠ 0 by omega)
    have u := Nat.prime_of_mem_primeFactorsList (show p ∈ a.primeFactorsList by simp [h])
    rw [h,List.prod_singleton] at t
    exact t ▸ u

private lemma rough_count {a z d : ℕ} (ha : 1 < a) (hz : 1 ≤ z)
    (h : ∀ p ∈ (Icc 2 z).filter Nat.Prime, ¬ p ∣ a)
    (cap : a < (z+1)^d) : a.primeFactorsList.length < d := by
  have bound (L : List ℕ) (m : ∀ p ∈ L, z+1 ≤ p) : (z+1)^L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p t ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (m p (by simp)) (ih fun q b => m q (List.mem_cons_of_mem _ b))
  have nz : a ≠ 0 := by omega
  have l : (z+1)^a.primeFactorsList.length ≤ a := by
    refine (bound _ ?_).trans (Nat.prod_primeFactorsList nz).le
    intro p m
    have pr := Nat.prime_of_mem_primeFactorsList m
    by_contra! s
    exact h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,by omega⟩,pr⟩)
      ((Nat.mem_primeFactorsList_iff_dvd nz pr).mp m)
  exact lt_of_not_ge (fun e => (l.trans_lt cap).not_ge (Nat.pow_le_pow_right (by omega) e))


private lemma available (B : ℕ) :
    ∀ X : ℕ, 30*(2^(2^B))^612 ≤ X →
      let L := X/30
      ∃ n : ℕ, let z := 2^(2^n)
               B < z ∧ z^612 ≤ L ∧ L < (z^2)^612 := by
  intro X h L
  let Z (n : ℕ) := 2^(2^n)
  let ok (n : ℕ) := (Z n)^612 ≤ L
  have grow (n : ℕ) : n < Z n :=
    (Nat.lt_two_pow_self (n := n)).trans Nat.lt_two_pow_self
  have small : ok B := by
    unfold ok Z L
    omega
  have bounded {j : ℕ} (hj : ok j) : j < L :=
    (grow j).trans_le ((Nat.le_self_pow (by decide : 612 ≠ 0) (Z j)).trans hj)
  let n := Nat.findGreatest ok L
  have good : ok n := Nat.findGreatest_spec (bounded small).le small
  have nb : B ≤ n := Nat.le_findGreatest (bounded small).le small
  refine ⟨n,nb.trans_lt (grow n),good,?_⟩
  have bad : ¬ ok (n+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self n) (bounded good)
  have eq : Z (n+1) = (Z n)^2 := by unfold Z; rw [pow_succ (2:ℕ) n,pow_mul]
  unfold ok at bad
  rw [eq] at bad
  exact lt_of_not_ge bad

private lemma power_gain {N z A : ℕ} (hz : 1 ≤ z) (big : z^612 ≤ N/30)
    (mass : N/30 ≤ 2*z^66*A) :
    N^91 ≤ (120*A)^102 := by
  have lo : 1 ≤ z^612 := Nat.one_le_pow _ _ hz
  have pos : 0 < N := by omega
  have t : N ≤ z^66*(120*A) :=
    calc
      N ≤ 60*(N/30) := by omega
      _ ≤ 60*(2*z^66*A) := Nat.mul_le_mul_left _ mass
      _ = _ := by ring
  have u : (z^66)^102 ≤ N^11 := by
    rw [← pow_mul,show 66*102 = 612*11 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have h := Nat.pow_le_pow_left t 102
  rw [mul_pow] at h
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 11)
  rw [← pow_add]
  exact h.trans (Nat.mul_le_mul_right _ u)

set_option maxHeartbeats 2000000 in
private lemma transfer {N z : ℕ} (hz : 1 ≤ z) (hd : 12*N < (z+1)^1234) :
    let L := N/30
    let q (i : ℕ) := L+1+i
    let pair (X p k : ℕ) := 5 ≤ p ∧
      (54*k ≡ 1 [MOD p] ∨ 54*k+1 ≡ 0 [MOD p] ∨ 6*k+1 ≡ 0 [MOD p] ∨
        54*k+1 ≡ 9*X+3*(X%2) [MOD p] ∨ 54*k ≡ 9*X+3*(X%2)+1 [MOD p])
    let ok (i : ℕ) :=
      ∀ p ∈ (Icc 2 z).filter Nat.Prime, ¬ pair N p (q i)
    let R := (range L).filter ok
    let weak (a : ℕ) := 1 < a ∧ a.primeFactorsList.length ≤ 1233
    let A := (range (N+1)).filter fun u =>
      let v := N-u
      u < v ∧ Even u ∧ weak (9*u-1) ∧ weak (9*u+1) ∧ weak (u+1) ∧
        weak (9*v+3*(N%2)-1) ∧ weak (9*v+3*(N%2)+1)
    R.card ≤ A.card := by
  intro L q pair ok R weak A
  apply card_le_card_of_injOn (fun i => 6*q i)
  · intro i m
    change i ∈ R at m
    have split (Q : ℕ → Prop) [DecidablePred Q] (m : i ∈ (range L).filter Q) :
        i ∈ range L ∧ Q i := mem_filter.mp m
    obtain ⟨mi,r⟩ := @split ok (fun _ => Classical.propDecidable _) m
    have l := mem_range.mp mi
    let k := q i
    let v := N-6*k
    have b : 0 < k ∧ k ≤ 2*(N/30) := by unfold k q L at *; omega
    have good (a : ℕ) (e : 1 < a) (cap : a ≤ 12*N)
        (h : ∀ p : ℕ, p.Prime → p ∣ a → pair N p k) : weak a := by
      refine ⟨e,Nat.le_of_lt_succ (rough_count e hz ?_ (cap.trans_lt hd))⟩
      intro p mp d
      exact r p mp (h p (mem_filter.mp mp).2 d)
    change 6*k ∈ A
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,⟨3*k,by omega⟩,?_,?_,?_,?_,?_⟩
    · apply good _ (by omega) (by omega)
      intro p hp d
      have u : 5 ≤ p := by
        by_contra! t
        interval_cases p <;> (first | exact absurd hp (by decide) | omega)
      refine ⟨u,Or.inl (Nat.ModEq.symm ?_)⟩
      rw [Nat.modEq_iff_dvd' (by omega)]
      convert d using 1;omega
    · apply good _ (by omega) (by omega)
      intro p hp d
      have u : 5 ≤ p := by
        by_contra! t
        interval_cases p <;> (first | exact absurd hp (by decide) | omega)
      exact ⟨u,Or.inr (Or.inl (Nat.modEq_zero_iff_dvd.mpr (by convert d using 1;ring)))⟩
    · apply good _ (by omega) (by omega)
      intro p hp d
      have u : 5 ≤ p := by
        by_contra! t
        interval_cases p <;> (first | exact absurd hp (by decide) | omega)
      exact ⟨u,Or.inr (Or.inr (Or.inl (Nat.modEq_zero_iff_dvd.mpr d)))⟩
    · apply good _ (by omega) (by omega)
      intro p hp d
      have u : 5 ≤ p := by
        by_contra! t
        interval_cases p <;> (first | exact absurd hp (by decide) | omega)
      refine ⟨u,Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [Nat.modEq_iff_dvd' (by omega)]
      convert d using 1;omega
    · apply good _ (by omega) (by omega)
      intro p hp d
      have u : 5 ≤ p := by
        by_contra! t
        interval_cases p <;> (first | exact absurd hp (by decide) | omega)
      refine ⟨u,Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
      rw [Nat.modEq_iff_dvd' (by omega)]
      convert d using 1;omega
  · intro i _ j _ e
    change 6*q i = 6*q j at e
    unfold q at e
    omega

/-- A quantitative five-form almost-prime theorem with an explicit threshold. -/
theorem almost_prime_bound (h1 : H1) (h2 : H2) (N : ℕ) (size : 30*2^612 ≤ N) :
    let weak (a : ℕ) := 1 < a ∧ a.primeFactorsList.length ≤ 1233
    let A := (range (N+1)).filter fun u =>
      let v := N-u
      u < v ∧ Even u ∧ weak (9*u-1) ∧ weak (9*u+1) ∧ weak (u+1) ∧
        weak (9*v+3*(N%2)-1) ∧ weak (9*v+3*(N%2)+1)
    N^91 ≤ (120*A.card)^102 := by
  intro weak A
  obtain ⟨n,_,big,top⟩ := available 0 N (by rw [pow_zero,pow_one];exact size)
  let z := 2^(2^n)
  have hz : 2 ≤ z := Nat.le_self_pow (by positivity) _
  change N/30 < (z^2)^612 at top
  have hd : 12*N < (z+1)^1234 := by
    have t : 360 ≤ z^10 := le_trans (by decide : 360 ≤ 2^10) (Nat.pow_le_pow_left hz _)
    have l : 12*N < (z^2)^612*360 := by omega
    refine l.trans_le ?_
    rw [← pow_mul,show 1234 = 2*612+10 by decide,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (t.trans (Nat.pow_le_pow_left (by omega) _))
  have sub := transfer (z := z) (N := N) (by omega) hd
  exact power_gain (z := z) (by omega) big ((rough_lower h1 h2 N n big).trans
    (Nat.mul_le_mul_left _ sub))

theorem almost_prime (N : ℕ) (size : 30*2^612 ≤ N) :
    let weak (a : ℕ) := 1 < a ∧ a.primeFactorsList.length ≤ 1233
    let A := (range (N+1)).filter fun u =>
      let v := N-u
      u < v ∧ Even u ∧ weak (9*u-1) ∧ weak (9*u+1) ∧ weak (u+1) ∧
        weak (9*v+3*(N%2)-1) ∧ weak (9*v+3*(N%2)+1)
    N^91 ≤ (120*A.card)^102 := almost_prime_bound H1_holds H2_holds N size

/-- Loss in moving from bounded multiplicity to sifting up to the 9/19 power.
Allow all permitted centres at the new level, still counting each u only once.
Subtract the one possible reserved representation before comparing counts. -/
def H3 : Prop :=
  ∀ N : ℕ, 25 ≤ N →
    let weak (a : ℕ) := 1 < a ∧ a.primeFactorsList.length ≤ 1233
    let A := (range (N+1)).filter fun u =>
      let v := N-u
      u < v ∧ Even u ∧ weak (9*u-1) ∧ weak (9*u+1) ∧ weak (u+1) ∧
        weak (9*v+3*(N%2)-1) ∧ weak (9*v+3*(N%2)+1)
    let t : ℕ := if N ∈ ({1, 2, 4, 39, 44, 65, 76, 82, 86, 108, 110, 123, 154, 175, 178, 196,
      205, 221, 284, 308, 621, 735, 4655} : Finset ℕ) then 0 else 1
    let y := Nat.nthRoot 19 ((12*N)^9)
    let clean (a : ℕ) := 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p = a ∨ y < p
    let twin (u : ℕ) := ∃ x : ℕ, x / 3 = u ∧ clean (3*x-1) ∧ clean (3*x+1)
    let ok (u : ℕ) :=
      let v := N-u
      u < v ∧ twin u ∧ twin v ∧ (Even u ∨ Even v) ∧
        (clean (u+1) ∨ clean (u+2) ∨ clean (v+1) ∨ clean (v+2))
    let B := (range (N+1)).filter ok
    A.card - t ≤ (Nat.log 2 N + 1)^6 * (B.card - t)

/-- First moment of the number of failed prime conditions per survivor.
The estimate permits B to be empty. -/
def H4 : Prop :=
  ∀ N : ℕ, 25 ≤ N →
    let t : ℕ := if N ∈ ({1, 2, 4, 39, 44, 65, 76, 82, 86, 108, 110, 123, 154, 175, 178, 196,
      205, 221, 284, 308, 621, 735, 4655} : Finset ℕ) then 0 else 1
    let y := Nat.nthRoot 19 ((12*N)^9)
    let clean (a : ℕ) := 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p = a ∨ y < p
    let twin (u : ℕ) := ∃ x : ℕ, x / 3 = u ∧ clean (3*x-1) ∧ clean (3*x+1)
    let ok (u : ℕ) :=
      let v := N-u
      u < v ∧ twin u ∧ twin v ∧ (Even u ∨ Even v) ∧
        (clean (u+1) ∨ clean (u+2) ∨ clean (v+1) ∨ clean (v+2))
    let B := (range (N+1)).filter ok
    let D := B.filter fun u => ¬ S u
    let E := B.filter fun u => ¬ S (N-u)
    let F := B.filter fun u => ¬ ((u+1).Prime ∨ (u+2).Prime ∨
      (N-u+1).Prime ∨ (N-u+2).Prime)
    100*(D.card + E.card + F.card) ≤ 99*(B.card - t)

theorem two_weak (h1 : H1) (h2 : H2) (N : ℕ) (hn : 25 ≤ N) :
    let weak (a : ℕ) := 1 < a ∧ a.primeFactorsList.length ≤ 1233
    let A := (range (N+1)).filter fun u =>
      let v := N-u
      u < v ∧ Even u ∧ weak (9*u-1) ∧ weak (9*u+1) ∧ weak (u+1) ∧
        weak (9*v+3*(N%2)-1) ∧ weak (9*v+3*(N%2)+1)
    1 < A.card := by
  intro weak A
  by_cases big : 30*2^612 ≤ N
  · have h : N^91 ≤ (120*A.card)^102 := almost_prime_bound h1 h2 N big
    have z : 240 ≤ N := by
      have e : 2^3 ≤ (2:ℕ)^612 := Nat.pow_le_pow_right (by decide) (by decide)
      omega
    by_contra! l
    have u := (Nat.pow_le_pow_left z 91).trans (h.trans
      (Nat.pow_le_pow_left (show 120*A.card ≤ 120 by omega) 102))
    exact (by decide : ¬ (240:ℕ)^91 ≤ 120^102) u
  have cap : 12*N < (1+1:ℕ)^1234 := by
    have m : 12*N < 2^612*360 := by omega
    rw [show (1+1:ℕ)^1234 = 2^612*2^622 by rw [← pow_add]]
    exact m.trans_le (Nat.mul_le_mul_left _ (le_trans (by decide : 360 ≤ 2^10)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 10 ≤ 622))))
  have test (a : ℕ) (h : 1 < a) (c : a ≤ 12*N) : weak a := by
    refine ⟨h,Nat.le_of_lt_succ (rough_count (z := 1) h le_rfl ?_ (c.trans_lt cap))⟩
    intro p m
    have := mem_Icc.mp (mem_filter.mp m).1
    omega
  have mem (u : ℕ) (l : 6 ≤ u) (r : u ≤ 12) (e : Even u) : u ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,e,?_,?_,?_,?_,?_⟩
    all_goals apply test <;> omega
  exact one_lt_card.mpr ⟨6,mem 6 le_rfl (by decide) ⟨3,rfl⟩,
    12,mem 12 (by decide) le_rfl ⟨6,rfl⟩,by decide⟩

private lemma finite_P (N : ℕ) : {t : ℕ × ℕ | P N t.1 t.2}.Finite := by
  apply (Set.finite_Iic (N,N)).subset
  rintro ⟨u,v⟩ h
  have s : u+v = N := h.2.1
  exact show u ≤ N ∧ v ≤ N from ⟨by omega,by omega⟩

private lemma lower (N : ℕ) (T : Finset ℕ) (h : ∀ u ∈ T, P N u (N-u)) :
    T.card ≤ a N := by
  let f (u : ℕ) := (u,N-u)
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have sub : (↑(T.image f) : Set (ℕ × ℕ)) ⊆ {t | P N t.1 t.2} := by
    intro t m
    obtain ⟨u,mu,rfl⟩ := mem_image.mp m
    exact h u mu
  have b := Set.ncard_le_ncard sub (finite_P N)
  rwa [Set.ncard_coe_finset,card_image_of_injective _ inj] at b

set_option maxHeartbeats 2400000 in
private lemma small (N : ℕ) (hn : 0 < N) (sm : N < 25) :
    (0 < N → 0 < a N) ∧ (a N = 1 → N ∈ ({1, 2, 4, 39, 44, 65, 76, 82, 86, 108, 110, 123, 154, 175, 178, 196,
      205, 221, 284, 308, 621, 735, 4655} : Finset ℕ)) := by
  have p0 : S 0 := ⟨2,by decide⟩
  have p1 : S 1 := ⟨4,by decide⟩
  have p2 : S 2 := ⟨6,by decide⟩
  have p3 : S 3 := ⟨10,by decide⟩
  have p4 : S 4 := ⟨14,by decide⟩
  have p6 : S 6 := ⟨20,by decide⟩
  have p8 : S 8 := ⟨24,by decide⟩
  have p11 : S 11 := ⟨34,by decide⟩
  have p12 : S 12 := ⟨36,by decide⟩
  have p15 : S 15 := ⟨46,by decide⟩
  have p16 : S 16 := ⟨50,by decide⟩
  have p20 : S 20 := ⟨60,by norm_num⟩
  have p21 : S 21 := ⟨64,by norm_num⟩
  have p22 : S 22 := ⟨66,by norm_num⟩
  have one {n u : ℕ} (h : P n u (n-u)) : 0 < a n :=
    lt_of_lt_of_le (by simp) (lower n {u} (by simpa using h))
  have two {n u v : ℕ} (ne : u ≠ v) (h : P n u (n-u)) (k : P n v (n-v)) :
      (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 2, 4, 39, 44, 65, 76, 82, 86, 108, 110, 123, 154, 175, 178, 196,
      205, 221, 284, 308, 621, 735, 4655} : Finset ℕ)) := by
    have c := lower n {u,v} (by simp [h,k])
    rw [card_pair ne] at c
    exact ⟨fun _ => by omega,fun e => by omega⟩
  interval_cases N
  · exact ⟨fun _ => one (u := 0) ⟨by decide,by decide,p0,p1,by decide⟩,fun _ => by decide⟩
  · exact ⟨fun _ => one (u := 0) ⟨by decide,by decide,p0,p2,by decide⟩,fun _ => by decide⟩
  · exact two (u := 0) (v := 1) (by decide) ⟨by decide,by decide,p0,p3,by decide⟩ ⟨by decide,by decide,p1,p2,by decide⟩
  · exact ⟨fun _ => one (u := 0) ⟨by decide,by decide,p0,p4,by decide⟩,fun _ => by decide⟩
  · exact two (u := 1) (v := 2) (by decide) ⟨by decide,by decide,p1,p4,by decide⟩ ⟨by decide,by decide,p2,p3,by decide⟩
  · exact two (u := 0) (v := 2) (by decide) ⟨by decide,by decide,p0,p6,by decide⟩ ⟨by decide,by decide,p2,p4,by decide⟩
  · exact two (u := 1) (v := 3) (by decide) ⟨by decide,by decide,p1,p6,by decide⟩ ⟨by decide,by decide,p3,p4,by decide⟩
  · exact two (u := 0) (v := 2) (by decide) ⟨by decide,by decide,p0,p8,by decide⟩ ⟨by decide,by decide,p2,p6,by decide⟩
  · exact two (u := 1) (v := 3) (by decide) ⟨by decide,by decide,p1,p8,by decide⟩ ⟨by decide,by decide,p3,p6,by decide⟩
  · exact two (u := 2) (v := 4) (by decide) ⟨by decide,by decide,p2,p8,by decide⟩ ⟨by decide,by decide,p4,p6,by decide⟩
  · exact two (u := 0) (v := 3) (by decide) ⟨by decide,by decide,p0,p11,by decide⟩ ⟨by decide,by decide,p3,p8,by decide⟩
  · exact two (u := 0) (v := 4) (by decide) ⟨by decide,by decide,p0,p12,by decide⟩ ⟨by decide,by decide,p4,p8,by decide⟩
  · exact two (u := 1) (v := 2) (by decide) ⟨by decide,by decide,p1,p12,by decide⟩ ⟨by decide,by decide,p2,p11,by decide⟩
  · exact two (u := 2) (v := 6) (by decide) ⟨by decide,by decide,p2,p12,by decide⟩ ⟨by decide,by decide,p6,p8,by decide⟩
  · exact two (u := 0) (v := 3) (by decide) ⟨by decide,by decide,p0,p15,by decide⟩ ⟨by decide,by decide,p3,p12,by decide⟩
  · exact two (u := 0) (v := 4) (by decide) ⟨by decide,by decide,p0,p16,by decide⟩ ⟨by decide,by decide,p4,p12,by decide⟩
  · exact two (u := 1) (v := 2) (by decide) ⟨by decide,by decide,p1,p16,by decide⟩ ⟨by decide,by decide,p2,p15,by decide⟩
  · exact two (u := 2) (v := 6) (by decide) ⟨by decide,by decide,p2,p16,by decide⟩ ⟨by decide,by decide,p6,p12,by decide⟩
  · exact two (u := 3) (v := 4) (by decide) ⟨by decide,by decide,p3,p16,by decide⟩ ⟨by decide,by decide,p4,p15,by decide⟩
  · exact two (u := 0) (v := 4) (by decide) ⟨by decide,by decide,p0,p20,by decide⟩ ⟨by decide,by decide,p4,p16,by decide⟩
  · exact two (u := 0) (v := 1) (by decide) ⟨by decide,by decide,p0,p21,by decide⟩ ⟨by decide,by decide,p1,p20,by decide⟩
  · exact two (u := 0) (v := 2) (by decide) ⟨by decide,by decide,p0,p22,by decide⟩ ⟨by decide,by decide,p2,p20,by decide⟩
  · exact two (u := 1) (v := 2) (by decide) ⟨by decide,by decide,p1,p22,by decide⟩ ⟨by decide,by decide,p2,p21,by decide⟩
  · exact two (u := 2) (v := 4) (by decide) ⟨by decide,by decide,p2,p22,by decide⟩ ⟨by decide,by decide,p4,p20,by decide⟩

end

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a257474.main := by
  intro h1 h2 h3 h4 N hn
  by_cases sm : N < 25
  · exact small N hn sm
  have l : 25 ≤ N := by omega
  let weak (a : ℕ) := 1 < a ∧ a.primeFactorsList.length ≤ 1233
  let A := (range (N+1)).filter fun u =>
    let v := N-u
    u < v ∧ Even u ∧ weak (9*u-1) ∧ weak (9*u+1) ∧ weak (u+1) ∧
      weak (9*v+3*(N%2)-1) ∧ weak (9*v+3*(N%2)+1)
  let t : ℕ := if N ∈ ({1, 2, 4, 39, 44, 65, 76, 82, 86, 108, 110, 123, 154, 175, 178, 196,
    205, 221, 284, 308, 621, 735, 4655} : Finset ℕ) then 0 else 1
  let y := Nat.nthRoot 19 ((12*N)^9)
  let clean (a : ℕ) := 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p = a ∨ y < p
  let twin (u : ℕ) := ∃ x : ℕ, x / 3 = u ∧ clean (3*x-1) ∧ clean (3*x+1)
  let ok (u : ℕ) :=
    let v := N-u
    u < v ∧ twin u ∧ twin v ∧ (Even u ∨ Even v) ∧
      (clean (u+1) ∨ clean (u+2) ∨ clean (v+1) ∨ clean (v+2))
  let B := (range (N+1)).filter ok
  let D := B.filter fun u => ¬ S u
  let E := B.filter fun u => ¬ S (N-u)
  let F := B.filter fun u => ¬ ((u+1).Prime ∨ (u+2).Prime ∨
    (N-u+1).Prime ∨ (N-u+2).Prime)
  have a2 : 1 < A.card := two_weak h1 h2 N l
  have b : A.card - t ≤ (Nat.log 2 N + 1)^6 * (B.card - t) := h3 N l
  have h : 100*(D.card + E.card + F.card) ≤ 99*(B.card - t) := h4 N l
  have bt : t < B.card := by
    have : t ≤ 1 := by unfold t;split <;> omega
    by_contra! k
    rw [Nat.sub_eq_zero_of_le k,mul_zero] at b
    omega
  let T := B \ (D ∪ E ∪ F)
  have mass : B.card ≤ T.card + (D ∪ E ∪ F).card := card_le_card_sdiff_add_card
  have bound : T.card ≤ a N := by
    apply lower
    intro u mu
    obtain ⟨m,g⟩ := mem_sdiff.mp mu
    have mo : ok u := (mem_filter.mp m).2
    have uv : u < N-u := mo.1
    have nd : u ∉ D := fun d => g (mem_union_left _ (mem_union_left _ d))
    have ne : u ∉ E := fun d => g (mem_union_left _ (mem_union_right _ d))
    have nf : u ∉ F := fun d => g (mem_union_right _ d)
    refine ⟨uv,by omega,?_,?_,mo.2.2.2.1,?_⟩
    · exact of_not_not fun e => nd (mem_filter.mpr ⟨m,e⟩)
    · exact of_not_not fun e => ne (mem_filter.mpr ⟨m,e⟩)
    · exact of_not_not fun e => nf (mem_filter.mpr ⟨m,e⟩)
  have lt : t < a N := by
    have := card_union_le D E
    have := card_union_le (D ∪ E) F
    omega
  refine ⟨fun _ => by omega,fun e => ?_⟩
  by_contra notin
  have eq : t = 1 := if_neg notin
  omega

end OMA.R_oeis_a257474_R2
