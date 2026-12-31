import OMAStatements.S_oeis_a158861
import Mathlib

/-!
# Twin primes crossing a millennium

Source: OEIS A158861 (Ki Punches, corrected by R. Chandler and R. J. Mathar).
Credit: @kumagi

We sieve M(k+1) ± 1 simultaneously for every positive even M. The
progression sieve adapts my work on A168417 (#420407) and projective
degrees (#420654). Exact local densities give a convergent Brun series
even for unrestricted twin primes. At M = 1000 we separate the loss
up to the cube root from the mean factor count of the survivors.

For each band (2^h, 2^(2h)] we charge the primes in a dyadic slice
(a, 2a] to the central binomial coefficient. This bounds the total
inflation of the relative sieve error by 2^21. The truncation depths
increase by 23 at each stage, giving an initial length threshold z^207.
Theorem `almost_prime` is unconditional. H3 alone gives two factors
per number at most. H4 supplies the additional saving needed for primes.
-/

namespace OMA.R_oeis_a158861_R1
open Finset OMA.S_oeis_a158861
open scoped Classical
noncomputable section

/-- The forbidden classes for M = 2(X+1). -/
def H1 : Prop :=
  let left (X k : ℕ) := 2*(X+1)*k+(2*X+1)
  let pair (X k : ℕ) := left X k * (left X k+2)
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  ∀ X p : ℕ, p.Prime →
    (bad X p).card = (if p ∣ 2*(X+1) then 0 else 2) ∧ 3*(bad X p).card ≤ 2*p

/-- Two-sided progression sieve, uniform in the modulus. -/
def H2 : Prop :=
  let left (X k : ℕ) := 2*(X+1)*k+(2*X+1)
  let pair (X k : ℕ) := left X k * (left X k+2)
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ p ∣ pair X q
  let sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
    ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
  let scale (n : ℕ) := 2^(2^n)
  let loss (_X : ℕ) := 21
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  ∀ X n j : ℕ, ∀ P : Finset ℕ, P ⊆ primes (scale n) →
    ∀ b d N : ℕ, (∀ p ∈ P, Nat.Coprime p d) → scale n ^ height X j ≤ N →
      |sift X P b d N - N * V X P| ≤ N * V X P / den X j

/-- The loss between the initial cutoff z and the cube-root cutoff y
is bounded away from the entire local model along unbounded windows. -/
def H3 : Prop :=
  let q (k : ℕ) := 1000*k+999
  let pair (k : ℕ) := q k * (q k+2)
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  let V (z : ℕ) := ∏ p ∈ primes z, (1 - (if p ∣ 1000 then 0 else 2 : ℝ)/p)
  let rough (k z : ℕ) := ∀ p ∈ primes z, ¬ p ∣ pair k
  ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    let z := 2^(2^n)
    let L := z^207
    let y := Nat.nthRoot 3 (2001*L)
    let removed := (range L).filter fun i => rough (L+i) z ∧ ¬ rough (L+i) y
    (removed.card : ℝ) ≤ (1 - 2/(2:ℝ)^23)*L*V z

/-- At the cube-root cutoff, an upper bound on the mean total number
of prime factors (with multiplicity). The empty window is allowed. -/
def H4 : Prop :=
  let q (k : ℕ) := 1000*k+999
  let pair (k : ℕ) := q k * (q k+2)
  let Ω (a : ℕ) := a.primeFactorsList.length
  ∃ N : ℕ, ∀ n ≥ N,
    let z := 2^(2^n)
    let L := z^207
    let y := Nat.nthRoot 3 (2001*L)
    let P := (Icc 2 y).filter Nat.Prime
    let S := (range L).filter fun i => ∀ p ∈ P, ¬ p ∣ pair (L+i)
    100 * (∑ i ∈ S, (Ω (q (L+i)) + Ω (q (L+i)+2))) ≤ 299*S.card

theorem H1_holds : H1 := by
  let left (X k : ℕ) := 2*(X+1)*k+(2*X+1)
  let pair (X k : ℕ) := left X k * (left X k+2)
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  intro X p hp
  change (bad X p).card = _ ∧ 3*(bad X p).card ≤ 2*p
  let _ : Fact p.Prime := ⟨hp⟩
  let m : ZMod p := (↑(2*(X+1) : ℕ))
  let f (i : ℕ) := m*((i:ZMod p)+1)
  have mem (i : ℕ) : i ∈ bad X p ↔ i < p ∧ (f i = 1 ∨ f i = -1) := by
    have l : (left X i : ZMod p) = f i - 1 := by
      unfold left f m
      push_cast
      ring
    unfold bad
    rw [mem_filter,mem_range,← ZMod.natCast_eq_zero_iff]
    simp only [pair,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,l,mul_eq_zero]
    exact and_congr_right fun _ => or_congr sub_eq_zero
      ⟨fun t => by linear_combination t,fun t => by linear_combination t⟩
  split_ifs with h
  · have z : m = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr h
    have emp : bad X p = ∅ := by ext i; simp [mem,f,z]
    simp [emp]
  · have nz : m ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp h
    have hi : 3 ≤ p := by
      have := hp.two_le
      have u : p ≠ 2 := fun e => h (e.symm ▸ dvd_mul_right 2 (X+1))
      omega
    have diff : (1 : ZMod p) ≠ -1 := by
      intro e
      have t : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination e
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ p).mp t)
      omega
    have inj : Set.InjOn f ↑(bad X p) := by
      intro i a j b eq
      have e := add_right_cancel (mul_left_cancel₀ nz eq)
      simpa [ZMod.val_natCast_of_lt ((mem _).mp a).1,
        ZMod.val_natCast_of_lt ((mem _).mp b).1] using congrArg ZMod.val e
    have img : (bad X p).image f = {1,-1} := by
      ext y
      rw [mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨i,t,rfl⟩
        exact ((mem i).mp t).2
      · intro hy
        let r := m⁻¹*y-1
        have hr : f r.val = y := by
          unfold f
          rw [ZMod.natCast_zmod_val]
          unfold r
          rw [sub_add_cancel,mul_inv_cancel_left₀ nz]
        exact ⟨r.val,(mem _).mpr ⟨r.val_lt,hr.symm ▸ hy⟩,hr⟩
    have c : (bad X p).card = 2 := by
      rw [← card_image_of_injOn inj,img,card_pair diff]
    exact ⟨c,by omega⟩

set_option maxHeartbeats 5000000 in
private theorem sieve :
  let left (X k : ℕ) := 2*(X+1)*k+(2*X+1)
  let pair (X k : ℕ) := left X k * (left X k+2)
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
  let scale (n : ℕ) := 2^(2^n)
  let loss (_X : ℕ) := 21
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n))) := by
  let left (X k : ℕ) := 2*(X+1)*k+(2*X+1)
  let pair (X k : ℕ) := left X k * (left X k+2)
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ p ∣ pair X q
  let sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
    ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
  let scale (n : ℕ) := 2^(2^n)
  let loss (_X : ℕ) := 21
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  change H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n)))
  have congr_pair {p X a b : ℕ} (f : a ≡ b [MOD p]) :
      p ∣ pair X a ↔ p ∣ pair X b := by
    have t : left X a ≡ left X b [MOD p] := (f.mul_left _).add_right _
    exact (t.mul (t.add_right 2)).dvd_iff (dvd_refl p)

  have loc {X p : ℕ} (hp : p.Prime) :
      0 ≤ rho X p ∧ rho X p < 1 := by
    have v : (0:ℝ) < p := by exact_mod_cast hp.pos
    have u : 3*(bad X p).card ≤ 2*p := (H1_holds X p hp).2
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
    if p ∣ pair X q then (if allowed X P q then 1 else 0) else 0

  have split_sift (X p : ℕ) (P : Finset ℕ) (b d N : ℕ) :
      sift X (insert p P) b d N =
      sift X P b d N - ∑ i ∈ range N, kill X p P (b+d*i) := by
    unfold sift
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : allowed X (insert p P) (b+d*i) ↔ ¬ p ∣ pair X (b+d*i) ∧ allowed X P (b+d*i) := by
      simp only [allowed,forall_mem_insert]
    by_cases h : p ∣ pair X (b+d*i)
    · rw [if_neg (fun u => (e.mp u).1 h)]
      simp only [kill,if_pos h,sub_self]
    · have r := e.trans (and_iff_right h)
      simp only [kill,if_neg h,sub_zero,r]

  have killed_full (X : ℕ) {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (b d M : ℕ) :
      (∑ i ∈ range (M*p), kill X p P (b+d*i)) =
      ∑ j ∈ range p with p ∣ pair X (b+d*j), sift X P (b+d*j) (d*p) M := by
    rw [blocks M p hp.pos, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have e (i : ℕ) : b+d*(j+p*i) = b+d*j+d*p*i := by ring
    have f (i : ℕ) : p ∣ pair X (b+d*j+d*p*i) ↔ p ∣ pair X (b+d*j) := by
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
    let J := (range p).filter fun j => p ∣ pair X (b+d*j)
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
      have : 3*(bad X p).card ≤ 2*p := (H1_holds X p hp).2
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
  let factor (_X p : ℕ) : ℝ := 1 + (if p ≤ 16 then 18 else 7 : ℝ)/p
  have one (X p : ℕ) : 1 ≤ factor X p := by
    unfold factor
    split <;> exact le_add_of_nonneg_right (by positivity)

  -- Every prime in (a,2a] divides the central binomial coefficient.
  have slice (X h k : ℕ) (hh : 4 ≤ h) (hk : h ≤ k)
      (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ 2^k < p ∧ p ≤ 2^(k+1)) :
      ∏ p ∈ P, factor X p ≤ Real.exp (14/h) := by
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
      _ ≤ ∏ _p ∈ P, Real.exp (7/a) := by
        refine prod_le_prod (fun p _ => zero_le_one.trans (one X p)) ?_
        intro p m
        have l : a < p := (hp p m).2.1
        unfold factor
        rw [if_neg (by omega : ¬ p ≤ 16),add_comm]
        refine le_trans ?_ (Real.add_one_le_exp _)
        exact add_le_add_left (div_le_div_of_nonneg_left (by norm_num) pa
          (by exact_mod_cast l.le)) _
      _ = Real.exp ((P.card:ℝ)*(7/a)) := by rw [prod_const,Real.exp_nat_mul]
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
        _ ≤ ∏ _p ∈ P, (10:ℝ) := by
          refine prod_le_prod (fun p _ => zero_le_one.trans (one X p)) ?_
          intro p m
          have h : (2:ℝ) ≤ p := by exact_mod_cast (hp p m).1.two_le
          have l : 0 < (p:ℝ) := by linarith
          unfold factor
          split <;> field_simp <;> linarith
        _ ≤ (10:ℝ)^6 := by rw [prod_const];exact pow_le_pow_right₀ (by norm_num) c
        _ ≤ _ := by norm_num [loss]
    let h : ℕ := 2^n
    have hh : 4 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
    have part (j : ℕ) (Q : Finset ℕ)
        (hq : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^(h+j) ∧ 2^h < p) :
        ∏ p ∈ Q, factor X p ≤ Real.exp ((j:ℝ)*(14/h)) := by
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
        have b : ∏ p ∈ Q \ A, factor X p ≤ Real.exp (14/h) := by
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
    rw [show (14:ℝ) = ↑(7:ℕ)*2 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le base 7).trans (by rw [← pow_mul])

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
    have lo : ((bad X p).card:ℝ) ≤ 2 := by
      exact_mod_cast (show (bad X p).card ≤ 2 by rw [l];split <;> omega)
    have hi : 3*((bad X p).card:ℝ) ≤ 2*p := by exact_mod_cast u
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
        fun p m => ratio H1_holds (hp p m)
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
        fun p m => ratio H1_holds (pr p m)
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
  exact ⟨H2_holds,local_product H1_holds⟩

theorem H2_holds : H2 := sieve.1

/-- Elementary half of the Mertens product bounds. -/
private lemma harmonic_prod {z : ℕ} (hz : 2 ≤ z) :
    Real.log z * (∏ p ∈ (Icc 2 z).filter Nat.Prime, (1 - (p:ℝ)⁻¹)) ≤ 1 := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)⁻¹
    map_one' := by simp
    map_mul' := by simp [mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let s := Icc 2 z
  have eu := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) (fun hp => hf hp) s).2
  have sub (i : ℕ) (m : i ∈ Icc 1 z) : i ∈ Nat.factoredNumbers s := by
    obtain ⟨a,b⟩ := mem_Icc.mp m
    refine Nat.mem_factoredNumbers.mpr ⟨by omega,?_⟩
    intro p hp
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have d := (Nat.mem_primeFactorsList_iff_dvd (by omega : i ≠ 0) pr).mp hp
    exact mem_Icc.mpr ⟨pr.two_le,(Nat.le_of_dvd a d).trans b⟩
  have h : (harmonic z : ℝ) ≤ ∏ p ∈ s with p.Prime, (1 - (p:ℝ)⁻¹)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [← sum_subtype_of_mem (fun i : ℕ => (i:ℝ)⁻¹) sub]
    exact (eu.summable.sum_le_tsum _ (fun i _ => by change 0 ≤ ((i.val:ℝ)⁻¹);positivity)).trans
      eu.tsum_eq.le
  rw [prod_inv_distrib] at h
  have pos : 0 < ∏ p ∈ s with p.Prime, (1 - (p:ℝ)⁻¹) := by
    refine prod_pos fun p m => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (mem_filter.mp m).2.one_lt
  have q : Real.log z ≤ harmonic z := by
    refine le_trans ?_ (log_add_one_le_harmonic z)
    exact Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast Nat.le_succ z)
  rw [← one_div] at h
  exact (le_div_iff₀ pos).mp (q.trans h)

/-- In the ordinary twin-prime case the two forbidden classes at
each odd prime yield a square of the harmonic product. -/
private lemma product_bound {z : ℕ} (hz : 2 ≤ z) :
    let P := (Icc 2 z).filter Nat.Prime
    let V := ∏ p ∈ P, (1 - (if p ∣ 2 then 0 else 2 : ℝ)/p)
    Real.log z ^ 2 * V ≤ 4 := by
  let P := (Icc 2 z).filter Nat.Prime
  let F (p : ℕ) := 1 - (p:ℝ)⁻¹
  let T (p : ℕ) := 1 - (if p ∣ 2 then 0 else 2 : ℝ)/p
  have two : 2 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hz⟩,Nat.prime_two⟩
  have pos (p : ℕ) (m : p ∈ P) : 0 < F p :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (mem_filter.mp m).2.one_lt))
  have cmp : (∏ p ∈ P, T p) ≤ 4*(∏ p ∈ P, F p)^2 := by
    rw [← mul_prod_erase _ _ two,← mul_prod_erase P F two,mul_pow,← prod_pow,← mul_assoc]
    have e : T 2 = 4 * F 2 ^ 2 := by norm_num [T,F]
    rw [e]
    refine mul_le_mul_of_nonneg_left (prod_le_prod ?_ ?_) (by positivity)
    · intro p m
      have a := (mem_Icc.mp (mem_filter.mp (mem_erase.mp m).2).1).1
      unfold T
      split
      · simp
      · exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (show 0 < p by omega))).mpr
          (by exact_mod_cast a))
    · intro p m
      have a := (mem_Icc.mp (mem_filter.mp (mem_erase.mp m).2).1).1
      have nd : ¬ p ∣ 2 := fun h => (mem_erase.mp m).1 (le_antisymm
        (Nat.le_of_dvd (by decide : 0 < 2) h) a)
      unfold F T
      rw [if_neg nd,div_eq_mul_inv]
      nlinarith [sq_nonneg (p:ℝ)⁻¹]
  have h := harmonic_prod hz
  have nn : 0 ≤ Real.log z * (∏ p ∈ P, F p) :=
    mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))) (prod_pos pos).le
  change Real.log z ^ 2 * (∏ p ∈ P, T p) ≤ 4
  refine (mul_le_mul_of_nonneg_left cmp (sq_nonneg _)).trans ?_
  rw [← mul_left_comm,← mul_pow]
  nlinarith [pow_le_pow_left₀ nn h 2]

theorem count_window (h1 : H1) (h2 : H2) (X n b N : ℕ)
    (size : (2^(2^n))^207 ≤ N) :
  let z := 2^(2^n)
  let P := (Icc 2 z).filter Nat.Prime
  let V := ∏ p ∈ P, (1 - (if p ∣ 2*(X+1) then 0 else 2 : ℝ)/p)
  let left (k : ℕ) := 2*(X+1)*k+(2*X+1)
  let S := (range N).filter fun i => ∀ p ∈ P, ¬ p ∣ left (b+i)*(left (b+i)+2)
  0 < V ∧ (1-1/(2:ℝ)^23)*N*V ≤ S.card ∧ (S.card:ℝ) ≤ 2*N*V := by
  let z := 2^(2^n)
  let P := (Icc 2 z).filter Nat.Prime
  let V := ∏ p ∈ P, (1 - (if p ∣ 2*(X+1) then 0 else 2 : ℝ)/p)
  let left (k : ℕ) := 2*(X+1)*k+(2*X+1)
  let S := (range N).filter fun i => ∀ p ∈ P, ¬ p ∣ left (b+i)*(left (b+i)+2)
  let form (X k : ℕ) := 2*(X+1)*k+(2*X+1)
  let pair (X k : ℕ) := form X k * (form X k+2)
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let W := ∏ p ∈ P, (1 - ((bad X p).card:ℝ)/p)
  have eq : W = V := by
    refine prod_congr rfl ?_
    intro p m
    have t : (bad X p).card = if p ∣ 2*(X+1) then 0 else 2 :=
      (h1 X p (mem_filter.mp m).2).1
    rw [t]
    split <;> norm_num
  have pos : 0 < W := by
    refine prod_pos fun p m => sub_pos.mpr ?_
    have pr := (mem_filter.mp m).2
    apply (div_lt_one (by exact_mod_cast pr.pos : (0:ℝ) < p)).mpr
    have t : 3*(bad X p).card ≤ 2*p := (h1 X p pr).2
    exact_mod_cast (show (bad X p).card < p by have := pr.pos; omega)
  have est := h2 X n 0 P (Subset.rfl) b 1 N (fun _ _ => Nat.coprime_one_right _) size
  let test (i : ℕ) := ∀ p ∈ P, ¬ p ∣ pair X (b+i)
  have cnt : (∑ i ∈ range N, if test i then (1:ℝ) else 0) = S.card := sum_boole test _
  have a : |(S.card:ℝ) - N*W| ≤ N*W/(2:ℝ)^23 := by
    rw [← cnt]
    simp only [one_mul] at est
    exact est
  change 0 < V ∧ (1-1/(2:ℝ)^23)*N*V ≤ S.card ∧ (S.card:ℝ) ≤ 2*N*V
  rw [← eq]
  have nn : 0 ≤ (N:ℝ)*W := mul_nonneg (by positivity) pos.le
  have u : (N:ℝ)*W/(2:ℝ)^23 ≤ N*W := div_le_self nn (by norm_num)
  refine ⟨pos,?_,?_⟩
  · rw [sub_mul,sub_mul,one_mul,one_div,inv_mul_eq_div,div_mul_eq_mul_div]
    linarith only [(abs_le.mp a).1]
  · linarith only [(abs_le.mp a).2,u]

section Brun

private lemma block_size (m : ℕ) :
    let a : ℕ := 2^(m+1)
    let T := (Ico (a+1) (2*a+1)).filter (fun p : ℕ => p.Prime ∧ (p+2).Prime)
    (T.card:ℝ) * (((m:ℝ)+1)*Real.log 2)^2 ≤
      8*((a:ℝ)*2^207)*414^2 := by
  let a : ℕ := 2^(m+1)
  let N := a*2^207
  let n := Nat.log 2 (m/207 + 1)
  let z := 2^(2^n)
  let P := (Icc 2 z).filter Nat.Prime
  let V := ∏ p ∈ P, (1 - (if p ∣ 2 then 0 else 2 : ℝ)/p)
  let S := (range N).filter fun k => ∀ p ∈ P, ¬ p ∣ (2*k+1)*(2*k+1+2)
  let T := (Ico (a+1) (2*a+1)).filter (fun p : ℕ => p.Prime ∧ (p+2).Prime)
  have h : 2^n ≤ m/207+1 := Nat.pow_log_le_self _ (by omega)
  have low : 2 ≤ z := (show 2 ≤ (2:ℕ)^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (show 0 < 2^n by positivity))
  have za : z ≤ a := Nat.pow_le_pow_right (by decide) (by omega : 2^n ≤ m+1)
  have size : z^207 ≤ N := by
    unfold N a z
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have upper : (S.card:ℝ) ≤ 2*N*V := by
    have t := (count_window H1_holds H2_holds 0 n 0 N size).2.2
    simpa only [Nat.zero_add,Nat.mul_zero,Nat.mul_one,Nat.reduceAdd] using t
  have quo (p : ℕ) (m : p ∈ T) : p = 2*(p/2)+1 := by
    obtain ⟨b,pr,_⟩ := mem_filter.mp m
    obtain ⟨k,e⟩ := pr.odd_of_ne_two (by have := (mem_Ico.mp b).1;omega)
    omega
  have sub : T.image (fun p => p/2) ⊆ S := by
    intro k mk
    obtain ⟨p,t,rfl⟩ := mem_image.mp mk
    obtain ⟨b,pr,pr'⟩ := mem_filter.mp t
    obtain ⟨l,u⟩ := mem_Ico.mp b
    have big : 2*a < N := by
      rw [mul_comm]
      have t : 2^1 < (2:ℕ)^207 := Nat.pow_lt_pow_right (by decide) (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by simpa only [pow_one] using t) (by unfold a;positivity)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro r mr d
    rw [← quo p t] at d
    obtain ⟨ir,rr⟩ := mem_filter.mp mr
    have rz := (mem_Icc.mp ir).2
    rcases rr.dvd_mul.mp d with f|f
    · have := (pr.dvd_iff_eq rr.ne_one).mp f; omega
    · have := (pr'.dvd_iff_eq rr.ne_one).mp f; omega
  have inj : Set.InjOn (fun p : ℕ => p/2) ↑T := by
    intro x hx y hy eq
    change x/2 = y/2 at eq
    have h1 := quo x hx
    have h2 := quo y hy
    omega
  have card := card_le_card sub
  rw [card_image_of_injOn inj] at card
  have dens : Real.log z ^ 2 * V ≤ 4 := product_bound low
  have hlog : ((m:ℝ)+1) * Real.log 2 ≤ 414 * Real.log z := by
    have t : m/207+1 < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at t
    have w : m+1 ≤ 414*2^n := by omega
    unfold z
    push_cast
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w) (Real.log_nonneg (by norm_num))
  change (T.card:ℝ)*(((m:ℝ)+1)*Real.log 2)^2 ≤ 8*((a:ℝ)*2^207)*414^2
  have card' : (T.card:ℝ) ≤ 2*N*V := (Nat.cast_le.mpr card).trans upper
  calc
    _ ≤ (2*N*V)*(414 * Real.log z)^2 :=
      mul_le_mul card' (pow_le_pow_left₀
        (mul_nonneg (add_nonneg (Nat.cast_nonneg m) zero_le_one) (Real.log_nonneg (by norm_num))) hlog 2) (sq_nonneg _)
        ((Nat.cast_nonneg _).trans card')
    _ = 2*N*414^2*(Real.log z ^ 2 * V) := by ring
    _ ≤ 2*N*414^2*4 := mul_le_mul_of_nonneg_left dens (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
    _ = _ := by
      unfold N
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      generalize (2:ℝ)^207 = c
      ring

private lemma arrange {a x d l m : ℝ} (ha : 0 < a) (hl : 0 < l) (hm : 0 < m)
    (h : x*(m*l)^2 ≤ 8*(a*d)*414^2) :
    x*a⁻¹ ≤ (8*d*414^2/l^2)*(1/m^2) := by
  rw [← div_eq_mul_inv,div_mul_div_comm,div_le_div_iff₀ ha (by positivity)]
  rw [mul_pow] at h
  linarith only [h]

/-- Brun's convergence theorem, with the lower member of every twin
pair counted. This bound does not depend on any of the open steps. -/
theorem brun : Summable (fun p : ℕ =>
    if p.Prime ∧ (p+2).Prime then (p:ℝ)⁻¹ else 0) := by
  let w (p : ℕ) : ℝ := if p.Prime ∧ (p+2).Prime then (p:ℝ)⁻¹ else 0
  let K : ℝ := 8*2^207*414^2/(Real.log 2)^2
  let b (m : ℕ) := K*(1 / ((m:ℝ)+1)^2)
  have nn (p : ℕ) : 0 ≤ w p := by unfold w;split <;> positivity
  have hn (m : ℕ) : 0 ≤ b m := by
    unfold b K
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (sq_nonneg _)) (sq_nonneg _)) (by positivity)
  have hs : Summable b := by
    have s := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add,Nat.cast_one] using s.mul_left K
  have dy (m : ℕ) : ∑ p ∈ Ico (2^(m+1)+1) (2^(m+1+1)+1), w p ≤ b m := by
    let a : ℕ := 2^(m+1)
    let T := (Ico (a+1) (2*a+1)).filter (fun p : ℕ => p.Prime ∧ (p+2).Prime)
    rw [pow_succ' 2 (m+1)]
    unfold w
    rw [← sum_filter]
    change ∑ p ∈ T, (p:ℝ)⁻¹ ≤ b m
    have pos : 0 < (a:ℝ) := by unfold a; positivity
    calc
      _ ≤ ∑ _p ∈ T, (a:ℝ)⁻¹ := by
        refine sum_le_sum fun p h => inv_anti₀ pos ?_
        exact_mod_cast (show a ≤ p from (Nat.le_succ _).trans (mem_Ico.mp (mem_filter.mp h).1).1)
      _ = (T.card:ℝ)*(a:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := arrange pos (Real.log_pos (by norm_num)) (by positivity) (block_size m)
  have partial_sum (n : ℕ) :
      ∑ p ∈ range (2^(n+1)+1), w p ≤ (∑ p ∈ range 3, w p) + ∑ m ∈ range n, b m := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le : 2^(n+1)+1 ≤ (2:ℕ)^(n+1+1)+1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
      rw [← sum_range_add_sum_Ico w le,sum_range_succ b n,← add_assoc]
      exact add_le_add ih (dy n)
  apply summable_of_sum_range_le nn (c := (∑ p ∈ range 3, w p) + ∑' m, b m)
  intro n
  have le : n ≤ 2^(n+1)+1 := by have := Nat.lt_two_pow_self (n := n+1);omega
  exact (sum_le_sum_of_subset_of_nonneg (range_mono le) (fun p _ _ => nn p)).trans
    ((partial_sum n).trans (add_le_add_right (hs.sum_le_tsum _ (fun m _ => hn m)) _))

theorem brun_millennia : Summable (fun p : terms => (p.val:ℝ)⁻¹) := by
  have h := brun.subtype (fun p => p ∈ terms)
  refine h.congr ?_
  intro p
  exact if_pos (show p.val.Prime ∧ (p.val+2).Prime from ⟨p.property.1,p.property.2.1⟩)

end Brun

section Multiplicity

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

/-- Both numbers in the cube-root sieve have at most two factors. -/
theorem cube_survivors (L i : ℕ) (hi : i < L) :
    let q := 1000*(L+i)+999
    let y := Nat.nthRoot 3 (2001*L)
    (∀ p ∈ (Icc 2 y).filter Nat.Prime, ¬ p ∣ q*(q+2)) →
    q.primeFactorsList.length ≤ 2 ∧ (q+2).primeFactorsList.length ≤ 2 := by
  intro q y h
  have low : 1 ≤ y := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by simp; omega)
  have high : q+2 < (y+1)^3 := lt_of_le_of_lt (by unfold q;omega : q+2 ≤ 2001*L)
    (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) _)
  exact ⟨Nat.le_of_lt_succ (rough_count (by unfold q;omega : 1 < q) low
      (fun p m d => h p m (dvd_mul_of_dvd_left d _)) (lt_trans (by omega) high)),
    Nat.le_of_lt_succ (rough_count (by omega : 1 < q+2) low (fun p m d => h p m (dvd_mul_of_dvd_right d _)) high)⟩

private lemma scale_gt (n : ℕ) : n < 2^(2^n) :=
  (Nat.lt_two_pow_self (n := n)).trans (Nat.lt_two_pow_self (n := 2^n))

private lemma millennial_count (h1 : H1) (h2 : H2) (n : ℕ) :
    let z : ℕ := 2^(2^n)
    let L := z^207
    let P := (Icc 2 z).filter Nat.Prime
    let V := ∏ p ∈ P, (1 - (if p ∣ 1000 then 0 else 2 : ℝ)/p)
    let q (k : ℕ) := 1000*k+999
    let S := (range L).filter fun i => ∀ p ∈ P, ¬ p ∣ q (L+i)*(q (L+i)+2)
    0 < V ∧ (1-1/(2:ℝ)^23)*L*V ≤ S.card := by
  let L := (2^(2^n))^207
  have h := count_window h1 h2 499 n L L le_rfl
  exact ⟨h.1,h.2.1⟩

/-- Unconditional simultaneous almost primes across a multiple of 1000,
with all prime divisors large relative to the two numbers. -/
theorem almost_prime :
    {p : ℕ | p % 1000 = 999 ∧
      p.primeFactorsList.length ≤ 207 ∧ (p+2).primeFactorsList.length ≤ 207 ∧
      ∀ r : ℕ, r.Prime → r ∣ p*(p+2) → p+2 < r^208}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let n := B+2001
  let z : ℕ := 2^(2^n)
  let L := z^207
  let P := (Icc 2 z).filter Nat.Prime
  let V := ∏ p ∈ P, (1 - (if p ∣ 1000 then 0 else 2 : ℝ)/p)
  let q (k : ℕ) := 1000*k+999
  let S := (range L).filter fun i => ∀ p ∈ P, ¬ p ∣ q (L+i)*(q (L+i)+2)
  have t : n < z := scale_gt n
  have u : z ≤ L := Nat.le_self_pow (by decide : 207 ≠ 0) _
  have stats : 0 < V ∧ (1-1/(2:ℝ)^23)*L*V ≤ S.card :=
    millennial_count H1_holds H2_holds n
  have pos : 0 < (S.card:ℝ) := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (show 0 < L by omega))) stats.1) stats.2
  obtain ⟨i,m⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  obtain ⟨iL,h⟩ := mem_filter.mp m
  have il := mem_range.mp iL
  let p := q (L+i)
  have big : B < p := by unfold p q; omega
  have cap : p+2 < z^208 := by
    have a : p+2 ≤ 2001*L := by unfold p q;omega
    rw [show 208 = 207+1 by rfl,pow_succ']
    exact a.trans_lt (Nat.mul_lt_mul_of_pos_right (by unfold n at t;omega) (by omega))
  have c : p+2 < (z+1)^208 := cap.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have low : 1 < p := by unfold p q; omega
  refine ⟨p,⟨by unfold p q; omega,?_,?_,?_⟩,big⟩
  · apply Nat.le_of_lt_succ
    exact rough_count low (by omega : 1 ≤ z)
      (fun r m d => h r m (dvd_mul_of_dvd_left d _)) (lt_trans (by omega) c)
  · apply Nat.le_of_lt_succ
    exact rough_count (by omega : 1 < p+2) (by omega : 1 ≤ z)
      (fun r m d => h r m (dvd_mul_of_dvd_right d _)) c
  · intro r hr d
    have lt : z < r := by
      by_contra! e
      exact h r (mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,e⟩,hr⟩) d
    exact cap.trans_le (Nat.pow_le_pow_left lt.le _)

/-- A deficit of 0.01 from three factors on average forces at least
one percent genuine twin pairs in the window. -/
theorem one_percent (L : ℕ) (S : Finset ℕ) :
    let q (i : ℕ) := 1000*(L+i)+999
    let w (i : ℕ) := (q i).primeFactorsList.length + (q i+2).primeFactorsList.length
    100 * (∑ i ∈ S, w i) ≤ 299*S.card →
    S.card ≤ 100*(S.filter fun i => q i ∈ terms).card := by
  intro q w h
  have point (i : ℕ) : 3 ≤ w i + (if q i ∈ terms then 1 else 0) := by
    have a : 1 < q i := by unfold q; omega
    obtain ⟨l,r⟩ := factor_floor a
    obtain ⟨l',r'⟩ := factor_floor (show 1 < q i+2 by omega)
    unfold w
    split
    · omega
    · rename_i ne
      by_contra! small
      exact ne ⟨r (by omega),r' (by omega),by unfold q; omega⟩
  have t := sum_le_sum (s := S) (fun i _ => point i)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at t
  omega

private lemma survivors (h1 : H1) (h2 : H2) (h3 : H3) (B : ℕ) :
    ∃ n : ℕ, B < n ∧
    let z : ℕ := 2^(2^n)
    let L := z^207
    let y := Nat.nthRoot 3 (2001*L)
    let q (k : ℕ) := 1000*k+999
    let P := (Icc 2 y).filter Nat.Prime
    ((range L).filter fun i => ∀ p ∈ P, ¬ p ∣ q (L+i)*(q (L+i)+2)).Nonempty := by
  obtain ⟨n,hn,loss⟩ := h3 B
  refine ⟨n,hn,?_⟩
  let z : ℕ := 2^(2^n)
  let L := z^207
  let primes (w : ℕ) := (Icc 2 w).filter Nat.Prime
  let V := ∏ p ∈ primes z, (1 - (if p ∣ 1000 then 0 else 2 : ℝ)/p)
  let y := Nat.nthRoot 3 (2001*L)
  let q (k : ℕ) := 1000*k+999
  let T (w : ℕ) (i : ℕ) := ∀ p ∈ primes w, ¬ p ∣ q (L+i)*(q (L+i)+2)
  let S := (range L).filter (T z)
  let R := (range L).filter fun i => T z i ∧ ¬ T y i
  have l : (R.card:ℝ) ≤ (1 - 2/(2:ℝ)^23)*L*V := loss
  have s : 0 < V ∧ (1-1/(2:ℝ)^23)*L*V ≤ S.card := millennial_count h1 h2 n
  have x : (0:ℝ) < L := Nat.cast_pos.mpr (by unfold L z;positivity)
  have gap : (R.card:ℝ) < S.card := l.trans_lt (lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) x) s.1) s.2)
  change ((range L).filter (T y)).Nonempty
  by_contra empty
  have sub : S ⊆ R := by
    intro i hi
    obtain ⟨t,u⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨t,u,fun h => empty ⟨i,mem_filter.mpr ⟨t,h⟩⟩⟩
  exact gap.not_ge (Nat.cast_le.mpr (card_le_card sub))

theorem simultaneous_P2 (h3 : H3) :
    {p : ℕ | p % 1000 = 999 ∧ p.primeFactorsList.length ≤ 2 ∧
      (p+2).primeFactorsList.length ≤ 2}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hn,⟨i,hi⟩⟩ := survivors H1_holds H2_holds h3 B
  let z := 2^(2^n)
  let L := z^207
  have a : n < z := scale_gt n
  have b : z ≤ L := Nat.le_self_pow (by decide : 207 ≠ 0) _
  obtain ⟨u,t⟩ := mem_filter.mp hi
  exact ⟨1000*(L+i)+999,⟨by omega,cube_survivors L i (mem_range.mp u) t⟩,by omega⟩

end Multiplicity
end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a158861.main := by
  intro h1 h2 h3 h4
  obtain ⟨N,hN⟩ := h4
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hn,m⟩ := survivors h1 h2 h3 (B+N)
  let z := 2^(2^n)
  let L := z^207
  let y := Nat.nthRoot 3 (2001*L)
  let q (i : ℕ) := 1000*(L+i)+999
  let P := (Icc 2 y).filter Nat.Prime
  let S := (range L).filter fun i => ∀ p ∈ P, ¬ p ∣ q i*(q i+2)
  have a : n < z := scale_gt n
  have b : z ≤ L := Nat.le_self_pow (by decide : 207 ≠ 0) _
  have pos : 0 < S.card := card_pos.mpr m
  have le : S.card ≤ 100*(S.filter fun i => q i ∈ terms).card :=
    one_percent L S (hN n (by omega))
  have t : 0 < (S.filter fun i => q i ∈ terms).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp t
  exact ⟨q i,(mem_filter.mp hi).2,by unfold q; omega⟩

end OMA.R_oeis_a158861_R1
