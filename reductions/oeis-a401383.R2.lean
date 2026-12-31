import OMAStatements.S_oeis_a401383
import Mathlib

/-!
# A bounded-multiplicity analogue of Xausa's iteration problem

Source: OEIS A401383, conjecture of Paolo Xausa
Credit: @kumagi

The encoding by t(t+1) appears also in #252372. The terminal prime
construction uses the separation idea in @sknowledge1's desk note
2290966. The progression sieve builds on my #420920, now with the
number of forbidden residues growing with the length of the orbit.
-/

namespace OMA.R_oeis_a401383_R2
open OMA.S_oeis_a401383 Finset Filter Function
open scoped Classical
noncomputable section

def H1 : Prop :=
  let pair (X p t : ℕ) := 16 < p ∧ 2*2^(X+1) < p ∧
    ∃ j < X, p ∣ 3*(fun x : ℕ => x*(x+1))^[j+1] t + 1
  let bad (X p : ℕ) :=
    (range p).filter fun b => pair X p b
  ∀ X p : ℕ, p.Prime →
    (bad X p).card ≤ 2^(X+1) ∧ 2*(bad X p).card ≤ p

/-- Two-sided progression sieve, uniform in the chain length. -/
def H2 : Prop :=
  let pair (X p t : ℕ) := 16 < p ∧ 2*2^(X+1) < p ∧
    ∃ j < X, p ∣ 3*(fun x : ℕ => x*(x+1))^[j+1] t + 1
  let bad (X p : ℕ) :=
    (range p).filter fun b => pair X p b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ pair X p q
  let sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
    ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
  let scale (n : ℕ) := 2^(2^n)
  let loss (X : ℕ) := 3*(6*2^(X+1))
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  ∀ X n j : ℕ, ∀ P : Finset ℕ, P ⊆ primes (scale n) →
    ∀ b d N : ℕ, (∀ p ∈ P, Nat.Coprime p d) → scale n ^ height X j ≤ N →
      |sift X P b d N - N * V X P| ≤ N * V X P / den X j


theorem mod_steps {p a b : ℕ} (e : a ≡ b [MOD p]) (i : ℕ) :
    (fun x : ℕ => x*(x+1))^[i] a ≡ (fun x : ℕ => x*(x+1))^[i] b [MOD p] := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ih.mul (ih.add_right _)

/-- A fibre at depth j has at most 2^j points. -/
private lemma fibre {p : ℕ} [Fact p.Prime] (j : ℕ) (y : ZMod p) :
    let g (x : ZMod p) := x*(x+1)
    ∃ A : Finset (ZMod p), A.card ≤ 2^j ∧ ∀ x, g^[j] x = y → x ∈ A := by
  intro g
  induction j generalizing y with
  | zero => exact ⟨{y},by simp,fun x h => mem_singleton.mpr h⟩
  | succ j ih =>
    by_cases h : ∃ a, g a = y
    · obtain ⟨a,rfl⟩ := h
      obtain ⟨A,b,c⟩ := ih a
      obtain ⟨B,d,e⟩ := ih (-a-1)
      refine ⟨A ∪ B,(card_union_le _ _).trans ?_,?_⟩
      · rw [pow_succ];omega
      intro x hx
      rw [iterate_succ_apply'] at hx
      let z := g^[j] x
      have f : (z-a)*(z+a+1) = 0 := by
        calc
          _ = g z - g a := by unfold g;ring
          _ = 0 := sub_eq_zero.mpr hx
      rcases mul_eq_zero.mp f with u|u
      · exact mem_union_left _ (c x (sub_eq_zero.mp u))
      · exact mem_union_right _ (e x (show z = -a-1 by linear_combination u))
    · refine ⟨∅,by simp,fun x hx => ?_⟩
      rw [iterate_succ_apply'] at hx
      exact (h ⟨_,hx⟩).elim

theorem local_bounds : H1 := by
  let pair (X p t : ℕ) := 16 < p ∧ 2*2^(X+1) < p ∧
    ∃ j < X, p ∣ 3*(fun x : ℕ => x*(x+1))^[j+1] t + 1
  let bad (X p : ℕ) := (range p).filter fun b => pair X p b
  intro X p hp
  change (bad X p).card ≤ 2^(X+1) ∧ 2*(bad X p).card ≤ p
  by_cases h : 16 < p ∧ 2*2^(X+1) < p
  · let _ : Fact p.Prime := ⟨hp⟩
    have nz : (3:ZMod p) ≠ 0 := by
      have : ¬ p ∣ 3 := fun e => (Nat.le_of_dvd (by decide : 0 < 3) e).not_gt (by omega)
      simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp this
    let g (a : ℕ) := a*(a+1)
    let f (a : ZMod p) := a*(a+1)
    have cast (a j : ℕ) : (↑(g^[j] a) : ZMod p) = f^[j] (a:ZMod p) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [iterate_succ_apply',iterate_succ_apply']
        change (↑(g^[j] a * (g^[j] a + 1)) : ZMod p) = _
        rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,ih]
    have total (k : ℕ) : ∃ A : Finset (ZMod p), A.card ≤ 2^(k+1) ∧
        ∀ x, (∃ j < k, f^[j+1] x = -1/3) → x ∈ A := by
      induction k with
      | zero => exact ⟨∅,by simp,by simp⟩
      | succ k ih =>
        obtain ⟨A,b,c⟩ := ih
        obtain ⟨B,d,e⟩ := fibre (k+1) (-1/3 : ZMod p)
        refine ⟨A ∪ B,(card_union_le _ _).trans ?_,?_⟩
        · rw [pow_succ 2 (k+1)];omega
        rintro x ⟨j,r,t⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r) with u|rfl
        · exact mem_union_left _ (c x ⟨_,u,t⟩)
        · exact mem_union_right _ (e x t)
    obtain ⟨A,b,c⟩ := total X
    have d : (bad X p).card ≤ A.card := by
      apply card_le_card_of_injOn (fun i : ℕ => (i : ZMod p))
      · intro i m
        obtain ⟨j,r,s⟩ := (mem_filter.mp m).2.2.2
        have e := (ZMod.natCast_eq_zero_iff _ p).mpr s
        change (↑(3*g^[j+1] i + 1) : ZMod p) = 0 at e
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,cast] at e
        norm_num only [Nat.cast_ofNat] at e
        refine c _ ⟨j,r,(eq_div_iff nz).mpr ?_⟩
        rw [mul_comm]
        exact eq_neg_of_add_eq_zero_left e
      · intro i a j d e
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp e).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp a).1) (mem_range.mp (mem_filter.mp d).1)
    omega
  · have e : bad X p = ∅ :=
      filter_false_of_mem fun _ _ m => h ⟨m.1,m.2.1⟩
    simp [e]

set_option maxHeartbeats 5000000 in
private theorem sieve (roots : H1) :
  let pair (X p t : ℕ) := 16 < p ∧ 2*2^(X+1) < p ∧
    ∃ j < X, p ∣ 3*(fun x : ℕ => x*(x+1))^[j+1] t + 1
  let bad (X p : ℕ) :=
    (range p).filter fun b => pair X p b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
  let scale (n : ℕ) := 2^(2^n)
  let loss (X : ℕ) := 3*(6*2^(X+1))
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n))) := by
  let pair (X p t : ℕ) := 16 < p ∧ 2*2^(X+1) < p ∧
    ∃ j < X, p ∣ 3*(fun x : ℕ => x*(x+1))^[j+1] t + 1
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
  let loss (X : ℕ) := 3*(6*2^(X+1))
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  change H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n)))
  have congr_pair {p X a b : ℕ} (f : a ≡ b [MOD p]) :
      pair X p a ↔ pair X p b := by
    have d (i : ℕ) := ((mod_steps f i).mul_left 3).add_right 1
    exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i =>
      and_congr_right fun _ => (d (i+1)).dvd_iff (dvd_refl p)

  have loc {X p : ℕ} (hp : p.Prime) :
      0 ≤ rho X p ∧ rho X p < 1 := by
    have v : (0:ℝ) < p := by exact_mod_cast hp.pos
    have u : 2*(bad X p).card ≤ p := (roots X p hp).2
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
      have : 2*(bad X p).card ≤ p := (roots X p hp).2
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
  let C (X : ℕ) : ℕ := 6*2^(X+1)
  let factor (X p : ℕ) : ℝ := 1 + (if p ≤ 16 then 0 else (C X:ℝ))/p
  have one (X p : ℕ) : 1 ≤ factor X p := by
    unfold factor
    split <;> exact le_add_of_nonneg_right (by positivity)

  -- Every prime in (a,2a] divides the central binomial coefficient.
  have slice (X h k : ℕ) (hh : 4 ≤ h) (hk : h ≤ k)
      (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ 2^k < p ∧ p ≤ 2^(k+1)) :
      ∏ p ∈ P, factor X p ≤ Real.exp ((↑(C X)*2)/h) := by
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
      _ ≤ ∏ _p ∈ P, Real.exp (↑(C X)/a) := by
        refine prod_le_prod (fun p _ => zero_le_one.trans (one X p)) ?_
        intro p m
        have l : a < p := (hp p m).2.1
        unfold factor
        rw [if_neg (by omega : ¬ p ≤ 16),add_comm]
        refine le_trans ?_ (Real.add_one_le_exp _)
        exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) pa
          (by exact_mod_cast l.le)) _
      _ = Real.exp ((P.card:ℝ)*(↑(C X)/a)) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        have t : (h:ℝ)*P.card ≤ 2*a := by exact_mod_cast size
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) (C X))]

  have band (X n : ℕ) (P : Finset ℕ)
      (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ scale (n+1) ∧ scale n < p) :
      ∏ p ∈ P, factor X p ≤ (2:ℝ)^(loss X) := by
    by_cases tiny : n < 2
    · have top : scale (n+1) ≤ 16 := by interval_cases n <;> decide
      have u : ∏ p ∈ P, factor X p = 1 := by
        refine prod_eq_one fun p m => ?_
        simp [factor, (hp p m).2.1.trans top]
      rw [u]
      exact one_le_pow₀ (by norm_num)
    let h : ℕ := 2^n
    have hh : 4 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
    have part (j : ℕ) (Q : Finset ℕ)
        (hq : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^(h+j) ∧ 2^h < p) :
        ∏ p ∈ Q, factor X p ≤ Real.exp ((j:ℝ)*((↑(C X)*2)/h)) := by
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
        have b : ∏ p ∈ Q \ A, factor X p ≤ Real.exp ((↑(C X)*2)/h) := by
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
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le base (C X)).trans (by rw [← pow_mul])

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
      simp only [factor,show 2 ≤ (16:ℕ) by decide,if_true,zero_div,add_zero]
      exact one_le_pow₀ (by norm_num)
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
    have lo : 6*((bad X p).card:ℝ) ≤ C X := by
      exact_mod_cast Nat.mul_le_mul_left 6 l
    have hi : 2*((bad X p).card:ℝ) ≤ p := by exact_mod_cast u
    unfold rho factor
    split
    · rename_i le
      have zero : bad X p = ∅ := filter_false_of_mem fun i _ m => le.not_gt m.1
      simp [zero]
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_right lo pos.le,
        mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (C X))]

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



theorem progression_estimate : H2 := (sieve local_bounds).1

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

private lemma growth_term (t k : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  3*t+1 ≤ P k t ∧ P k t ≤ (3*t+1)^(2^k) := by
  intro g P
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have step : P (k+1) t = 3*(g^[k] t*(g^[k] t + 1))+1 := by
      unfold P
      rw [iterate_succ_apply']
    refine ⟨ih.1.trans ?_,?_⟩
    · rw [step];unfold P;nlinarith
    · rw [pow_succ,pow_mul]
      apply le_trans _ (Nat.pow_le_pow_left ih.2 2)
      rw [step];unfold P;nlinarith

/-- When a prime divides an earlier value, the later value is controlled
by an integer numerator depending only on the time difference. -/
private lemma after_zero (m : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  ∃ a b : ℕ, (0 < m → 0 < a) ∧ 0 < b ∧ ∀ i t q : ℕ, q ∣ P i t →
    b * P (i+m) t ≡ a [MOD q] := by
  intro g P
  induction m with
  | zero =>
    exact ⟨0,1,by omega,by decide,fun i t q d => by
      simpa using Nat.modEq_zero_iff_dvd.mpr d⟩
  | succ m ih =>
    obtain ⟨a,b,_,pb,h⟩ := ih
    refine ⟨a^2+b*a+b^2,3*b^2,fun _ => by positivity,by positivity,?_⟩
    intro i t q d
    have e := h i t q d
    have f := ((e.pow 2).add (e.mul_left b)).add_right (b^2)
    have step : 3*b^2*P (i+(m+1)) t = (b*P (i+m) t)^2 + b*(b*P (i+m) t) + b^2 := by
      unfold P
      rw [← Nat.add_assoc i m 1,iterate_succ_apply']
      change 3*b^2*(3*(g^[i+m] t * (g^[i+m] t+1))+1) = _
      ring
    rwa [step]

/-- A prime can first occur at any prescribed positive stage,
even when we also forbid all primes up to a given bound. -/
theorem separation (k B : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  ∃ s q : ℕ, 0 < s ∧ q.Prime ∧ B < q ∧ q ∣ P (k+1) s ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ∣ s) ∧ ∀ j ≤ k, ¬ q ∣ P j s := by
  intro g P
  choose a b ha hb hf using fun m => after_zero m
  let M := B + ∑ i ∈ range (k+2), a i
  let s := M.factorial
  have sp : 0 < s := Nat.factorial_pos _
  have large := (growth_term s (k+1)).1
  change 3*s+1 ≤ P (k+1) s at large
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show P (k+1) s ≠ 1 by omega)
  have big : M < q := by
    by_contra! e
    have u : s ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (hq.dvd_factorial.mpr e)
    have z (j : ℕ) : g^[j] 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply',ih]
    have t : P (k+1) s ≡ 3*g^[k+1] 0+1 [MOD q] :=
      ((mod_steps u (k+1)).mul_left 3).add_right 1
    rw [z,mul_zero,zero_add] at t
    exact hq.not_dvd_one ((t.dvd_iff (dvd_refl q)).mp d)
  have l : B ≤ M := Nat.le_add_right _ _
  refine ⟨s,q,sp,hq,by omega,d,fun p hp u => hp.dvd_factorial.mpr (u.trans l),?_⟩
  intro i hi e
  let m := k+1-i
  have t := hf m i s q e
  rw [show i+m = k+1 by unfold m;omega] at t
  have divides : q ∣ a m := (t.dvd_iff (dvd_refl q)).mp (dvd_mul_of_dvd_right d _)
  have small := Nat.le_of_dvd (ha m (by unfold m;omega)) divides
  have cap : a m ≤ ∑ i ∈ range (k+2), a i :=
    single_le_sum (f := a) (fun i _ => Nat.zero_le _) (mem_range.mpr (by unfold m;omega))
  unfold M at big
  omega


private lemma find_sifted (h1 : H1) (h2 : H2) (X n b d : ℕ) :
  let pair (X p t : ℕ) := 16 < p ∧ 2*2^(X+1) < p ∧
    ∃ j < X, p ∣ 3*(fun x : ℕ => x*(x+1))^[j+1] t + 1
  let z := 2^(2^n)
  let M := 9*(3*(6*2^(X+1))+2)
  ∃ i < z^M, ∀ p ∈ (Icc 2 z).filter Nat.Prime, ¬ p ∣ d → ¬ pair X p (b+d*i) := by
  intro pair z M
  let P := ((Icc 2 z).filter Nat.Prime).filter fun p => ¬ p ∣ d
  let bad (p : ℕ) := (range p).filter fun t => pair X p t
  let V := ∏ p ∈ P, (1 - ((bad p).card : ℝ)/p)
  let N := z^M
  let allowed (t : ℕ) := ∀ p ∈ P, ¬ pair X p t
  let S : ℝ := ∑ i ∈ range N, if allowed (b+d*i) then (1:ℝ) else 0
  have pr (p : ℕ) (m : p ∈ P) := (mem_filter.mp (mem_filter.mp m).1).2
  have co (p : ℕ) (m : p ∈ P) : p.Coprime d :=
    (pr p m).coprime_iff_not_dvd.mpr (mem_filter.mp m).2
  have v : 0 < V := by
    refine prod_pos fun p m => sub_pos.mpr ?_
    have u := (pr p m).pos
    have l : 2*(bad p).card ≤ p := (h1 X p (pr p m)).2
    apply (div_lt_one (by exact_mod_cast u : (0:ℝ) < p)).mpr
    exact_mod_cast (show (bad p).card < p by omega)
  let E := (2:ℝ)^(3*(6*2^(X+1))+2)
  have e : |S - (N:ℝ)*V| ≤ N*V/E := by
    simpa only [zero_add,one_mul,zero_mul] using
      h2 X n 0 P (filter_subset _ _) b d N co le_rfl
  have un : 0 < N := by unfold N z; positivity
  have sm : (N:ℝ)*V/E < N*V :=
    div_lt_self (by positivity) (one_lt_pow₀ (by norm_num) (by positivity))
  by_contra! h
  have no (i : ℕ) (m : i ∈ range N) : ¬ allowed (b+d*i) := by
    obtain ⟨p,hp,c,u⟩ := h i (mem_range.mp m)
    exact fun r => r p (mem_filter.mpr ⟨hp,c⟩) u
  have se : S = 0 := sum_eq_zero fun i m => if_neg (no i m)
  linarith [(abs_le.mp e).1]

private lemma sizes (b d i k j n z M : ℕ) (e : 3*(b+d)+1 ≤ z)
    (hi : i < z^M) (hj : j ≤ k) (nt : n = b+d*i) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  P j n < (z+1)^((M+1)*2^k) := by
  intro g P
  have zp : 0 < z := by omega
  have u : 3*n+1 ≤ z^(M+1) := by
    rw [pow_succ',nt]
    apply le_trans _ (Nat.mul_le_mul_right _ e)
    nlinarith [Nat.mul_le_mul_left (3*d) hi.le, Nat.mul_le_mul_left (3*b+1)
      (show 1 ≤ z^M from Nat.one_le_pow _ _ zp)]
  calc
    P j n ≤ (3*n+1)^(2^j) := (growth_term n j).2
    _ ≤ (z^(M+1))^(2^j) := Nat.pow_le_pow_left u _
    _ ≤ (z^(M+1))^(2^k) := Nat.pow_le_pow_right (by positivity)
      (Nat.pow_le_pow_right (by decide) hj)
    _ = z^((M+1)*2^k) := (pow_mul _ _ _).symm
    _ < _ := Nat.pow_lt_pow_left (by omega) (by positivity)

private lemma avoid_seed {p t : ℕ} (pr : p.Prime) (d : p ∣ t) (j : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  ¬ p ∣ P j t := by
  intro g P
  have z : g^[j] 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',ih]
  have m : P j t ≡ 3*g^[j] 0+1 [MOD p] :=
    ((mod_steps (Nat.modEq_zero_iff_dvd.mpr d) j).mul_left 3).add_right 1
  rw [z,mul_zero,zero_add] at m
  intro e
  exact pr.not_dvd_one ((m.dvd_iff (dvd_refl p)).mp e)

private lemma build_chain (h1 : H1) (h2 : H2) (k B : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  let M := 9*(3*(6*2^(k+1))+2)
  ∃ t > B, ¬ (P (k+1) t).Prime ∧
    ∀ j < k, (P (j+1) t).primeFactorsList.length ≤ (M+1)*2^k ∧
      ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
        B < p ∧ P (j+1) t < p^((M+1)*2^(j+1)) := by
  intro g P M
  let A := 16+2*2^(k+1)+B
  obtain ⟨s,q,sp,pr,big,dv,small,early⟩ := separation k A
  let d := s*q
  let b := s+d
  let n := 3*(b+d)+1
  let z := 2^(2^n)
  have large : n < z := Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have qd : q ≤ d := by unfold d; exact Nat.le_mul_of_pos_left _ sp
  have l : B ≤ A := Nat.le_add_left _ _
  have nz : B < z := by unfold n b at large; omega
  obtain ⟨i,hi,h⟩ := find_sifted h1 h2 k n b d
  let t := b+d*i
  have st : q < t := by unfold t b;omega
  have sd : s ∣ t := by
    have u : s ∣ d := dvd_mul_right _ _
    exact dvd_add (dvd_add (dvd_refl s) u) (dvd_mul_of_dvd_left u i)
  have eq : t ≡ s [MOD q] := by
    symm
    apply (Nat.modEq_iff_dvd' (by unfold t b;omega)).mpr
    rw [show t-s = d+d*i by unfold t b;omega]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have step (j : ℕ) : q ∣ P j t ↔ q ∣ P j s :=
    (((mod_steps eq j).mul_left 3).add_right 1).dvd_iff (dvd_refl q)
  refine ⟨t,by omega,?_,?_⟩
  · intro hp
    have w := (Nat.prime_dvd_prime_iff_eq pr hp).mp ((step _).mpr dv)
    have grow : 3*t+1 ≤ P (k+1) t := (growth_term t _).1
    omega
  intro j hj
  have avoid (p : ℕ) (m : p ∈ (Icc 2 z).filter Nat.Prime) : ¬ p ∣ P (j+1) t := by
    have pp := (mem_filter.mp m).2
    by_cases ds : p ∣ s
    · exact avoid_seed pp (ds.trans sd) _
    have ap : A < p := lt_of_not_ge fun u => ds (small p pp u)
    by_cases dd : p ∣ d
    · have pq := (Nat.prime_dvd_prime_iff_eq pp pr).mp ((pp.dvd_mul.mp dd).resolve_left ds)
      subst p
      exact fun r => early _ hj ((step _).mp r)
    intro div
    unfold A at ap
    exact h p m dd ⟨by omega,by omega,j,hj,div⟩
  constructor
  · have grow : 3*t+1 ≤ P (j+1) t := (growth_term t _).1
    exact (rough_count (by omega : 1 < P (j+1) t) (by omega : 1 ≤ z) avoid
      (sizes b d i k (j+1) t z M large.le hi hj rfl)).le
  · intro p pp pd
    have above : z < p := lt_of_not_ge fun u => avoid p
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,u⟩,pp⟩) pd
    exact ⟨nz.trans above,(sizes b d i (j+1) (j+1) t z M large.le hi le_rfl rfl).trans_le
      (Nat.pow_le_pow_left above _)⟩

/-- Unconditional. For fixed chain length the multiplicity bound is
independent of how far out we insist all prime divisors lie. -/
theorem almost_prime (k B : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  let M := 9*(3*(6*2^(k+1))+2)
  ∃ t > B, ¬ (P (k+1) t).Prime ∧
    ∀ j < k, (P (j+1) t).primeFactorsList.length ≤ (M+1)*2^k ∧
      ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
        B < p ∧ P (j+1) t < p^((M+1)*2^(j+1)) :=
  build_chain local_bounds progression_estimate k B

/-- Open lower estimate at the deeper cutoff, relative to the
unconditional rough set. The loss may depend on the length. -/
def H3 : Prop :=
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  let M (k : ℕ) := 9*(3*(6*2^(k+1))+2)
  let C (k B N : ℕ) := (Icc (B+1) N).filter fun t =>
    ¬ (P (k+1) t).Prime ∧ ∀ j < k, ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
      P (j+1) t < p^((M k+1)*2^(j+1))
  let Y (k B N : ℕ) := (Icc (B+1) N).filter fun t =>
    ¬ (P (k+1) t).Prime ∧ ∀ j < k, ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
      P (j+1) t ^ (3*k+1) < p ^ (6*k+3)
  ∀ k : ℕ, ∃ L : ℕ, ∀ B : ℕ, ∀ᶠ N : ℕ in atTop, (C k B N).card ≤ L * (Y k B N).card

/-- Open upper estimate on total multiplicities, with no individual
primality assumption on the prefix. -/
def H4 : Prop :=
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  let Y (k B N : ℕ) := (Icc (B+1) N).filter fun t =>
    ¬ (P (k+1) t).Prime ∧ ∀ j < k, ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
      P (j+1) t ^ (3*k+1) < p ^ (6*k+3)
  ∀ k B : ℕ, ∀ᶠ N : ℕ in atTop,
    2 * (∑ t ∈ Y k B N, ∑ j ∈ range k, (P (j+1) t).primeFactorsList.length)
      ≤ (2*k+1) * (Y k B N).card

theorem moment_bound (k : ℕ) (Y : Finset ℕ) (pos : ∀ t ∈ Y, 0 < t) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  let good := Y.filter fun t => ∀ j < k, (P (j+1) t).Prime
  2 * (∑ t ∈ Y, ∑ j ∈ range k, (P (j+1) t).primeFactorsList.length)
      ≤ (2*k+1) * Y.card → Y.card ≤ 2 * good.card := by
  intro g P good m
  let W (t : ℕ) := ∑ j ∈ range k, (P (j+1) t).primeFactorsList.length
  have bound (t : ℕ) (ht : t ∈ Y) :
      k+1 ≤ W t + if ∀ j < k, (P (j+1) t).Prime then 1 else 0 := by
    have tp := pos t ht
    have floor (j : ℕ) : 1 ≤ (P (j+1) t).primeFactorsList.length ∧
        ((P (j+1) t).primeFactorsList.length = 1 → (P (j+1) t).Prime) := by
      have u : 3*t+1 ≤ P (j+1) t := (growth_term t _).1
      exact factor_floor (by omega)
    have e : (∑ _j ∈ range k, (1:ℕ)) = k := by simp
    split
    · exact Nat.add_le_add_right (e ▸ sum_le_sum (s := range k) (fun j _ => (floor j).1)) _
    · rename_i h
      push Not at h
      obtain ⟨j,hj,u⟩ := h
      have s : (∑ _j ∈ range k, (1:ℕ)) < W t := by
        refine sum_lt_sum (fun i _ => (floor i).1) ⟨j,mem_range.mpr hj,?_⟩
        exact lt_of_le_of_ne (floor j).1 (fun y => u ((floor j).2 y.symm))
      omega
  have u := sum_le_sum bound
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_boole] at u
  change Y.card * (k+1) ≤ (∑ t ∈ Y, W t) + good.card at u
  change 2 * (∑ t ∈ Y, W t) ≤ _ at m
  nlinarith

private lemma advance_P (i t : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  advance (P i t) = if (P (i+1) t).Prime then some (P (i+1) t) else none := by
  intro g P
  have e : (P i t)^2 + P i t + 1 = 3 * P (i+1) t := by
    unfold P
    rw [iterate_succ_apply']
    change (3*g^[i] t+1)^2 + (3*g^[i] t+1) + 1 =
      3*(3*(g^[i] t * (g^[i] t + 1))+1)
    ring
  simp [advance,e]

private lemma realized (k t : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  (∀ j < k, (P (j+1) t).Prime) → orbitStep^[k] (some (3*t+1)) = some (P k t) := by
  intro g P
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro h
    rw [iterate_succ_apply',ih (fun j hj => h j (by omega))]
    change advance (P k t) = _
    exact (advance_P k t).trans (if_pos (h k (by omega)))

/-- The comparison also bounds the loss in passing to actual orbits. -/
theorem comparison (h3 : H3) (h4 : H4) (k : ℕ) :
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  let M (k : ℕ) := 9*(3*(6*2^(k+1))+2)
  let C (k B N : ℕ) := (Icc (B+1) N).filter fun t =>
    ¬ (P (k+1) t).Prime ∧ ∀ j < k, ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
      P (j+1) t < p^((M k+1)*2^(j+1))
  let T (B N : ℕ) := (Icc (B+1) N).filter fun t =>
    orbitStep^[k] (some (3*t+1)) = some (P k t) ∧ advance (P k t) = none
  ∃ L : ℕ, ∀ B : ℕ, ∀ᶠ N : ℕ in atTop, (C k B N).card ≤ L * (T B N).card := by
  intro g P M C T
  let Y (k B N : ℕ) := (Icc (B+1) N).filter fun t =>
    ¬ (P (k+1) t).Prime ∧ ∀ j < k, ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
      P (j+1) t ^ (3*k+1) < p ^ (6*k+3)
  obtain ⟨L,hL⟩ := h3 k
  refine ⟨L*2,fun B => ?_⟩
  filter_upwards [hL B, h4 k B] with N low high
  let good := (Y k B N).filter fun t => ∀ j < k, (P (j+1) t).Prime
  have pos (t : ℕ) (m : t ∈ Y k B N) : 0 < t := by
    have := (mem_Icc.mp (mem_filter.mp m).1).1
    omega
  have est : (Y k B N).card ≤ 2*good.card := moment_bound k _ pos high
  have sub : good ⊆ T B N := by
    intro t ht
    obtain ⟨m,h⟩ := mem_filter.mp ht
    obtain ⟨b,nxt,_⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨b,realized k t h,(advance_P k t).trans (if_neg nxt)⟩
  rw [mul_assoc]
  exact le_trans low (Nat.mul_le_mul_left L (est.trans (Nat.mul_le_mul_left 2
    (card_le_card sub))))

theorem large_starts (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (k B : ℕ) :
    ∃ n > B, ∃ m : ℕ, orbitStep^[k] (some n) = some m ∧ advance m = none := by
  let g (x : ℕ) := x*(x+1)
  let P (i t : ℕ) := 3*g^[i] t + 1
  let M (k : ℕ) := 9*(3*(6*2^(k+1))+2)
  let C (k B N : ℕ) := (Icc (B+1) N).filter fun t =>
    ¬ (P (k+1) t).Prime ∧ ∀ j < k, ∀ p : ℕ, p.Prime → p ∣ P (j+1) t →
      P (j+1) t < p^((M k+1)*2^(j+1))
  let T (N : ℕ) := (Icc (B+1) N).filter fun t =>
    orbitStep^[k] (some (3*t+1)) = some (P k t) ∧ advance (P k t) = none
  obtain ⟨s,sb,stop,rough⟩ := build_chain h1 h2 k B
  obtain ⟨L,r⟩ := comparison h3 h4 k
  obtain ⟨N,sN,bound⟩ := ((eventually_ge_atTop s).and (r B)).exists
  have w : s ∈ C k B N := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨sb,sN⟩,stop,fun j hj p pr d => ((rough j hj).2 p pr d).2⟩
  have large : 0 < L * (T N).card := (card_pos.mpr ⟨s,w⟩).trans_le bound
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_mul_pos_left large)
  obtain ⟨u,v⟩ := mem_filter.mp ht
  have := (mem_Icc.mp u).1
  exact ⟨3*t+1,by omega,P k t,v⟩

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a401383.main := by
  intro h1 h2 h3 h4 k
  obtain ⟨n,_,h⟩ := large_starts h1 h2 h3 h4 k 0
  exact ⟨n,h⟩

end OMA.R_oeis_a401383_R2
