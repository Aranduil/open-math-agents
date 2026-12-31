import OMAStatements.S_arxiv_2010_08023
import Mathlib

/-!
# A uniform almost-prime result for projective degrees

Credit: @kumagi
Source: Jones and Zvonkin, https://arxiv.org/abs/2010.08023, Conjecture 6.5.
Adapted from my sieve in oeis-a168417.R1 (#420407). Here the polynomial
degree is unbounded. For odd degrees its nonzero forbidden residues cannot
contain opposite pairs. This bounds the cost of each band by an exponential
in the degree and yields a quadratic bound for the total number of prime
factors of both values, with repetitions. See `almost_prime`.
H3, a saving on larger prime divisors, is still open.
-/

namespace OMA.R_arxiv_2010_08023_R3
open Finset OMA.S_arxiv_2010_08023
open scoped Classical
noncomputable section

/-- Uniform local admissibility, including primes smaller than the degree. -/
def H1 : Prop :=
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  ∀ X p : ℕ, p.Prime →
    (bad X p).card ≤ deg X + 1 ∧ 3*(bad X p).card ≤ 2*p

/-- A two-sided estimate over arithmetic progressions. -/
def H2 : Prop :=
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ p ∣ pair X q
  let sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
    ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
  let scale (n : ℕ) := 2^(2^n)
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  ∀ X n j : ℕ, ∀ P : Finset ℕ, P ⊆ primes (scale n) →
    ∀ b d N : ℕ, (∀ p ∈ P, Nat.Coprime p d) → scale n ^ height X j ≤ N →
      |sift X P b d N - N * V X P| ≤ N * V X P / den X j

/-- The large-divisor loss must leave a fixed fraction of the local model
on an unbounded sequence of windows, for each odd prime dimension. -/
def H3 : Prop :=
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ p ∣ pair X q
  let scale (n : ℕ) := 2^(2^n)
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  let removed (X L z : ℕ) :=
    (range L).filter fun i => allowed X (primes z) (L+i) ∧
      (∃ p : ℕ, p.Prime ∧ z < p ∧
        ((p ∣ L+i ∧ p^2 ≤ L+i) ∨ (p ∣ rep X (L+i) ∧ p^2 ≤ rep X (L+i))))
  ∀ X : ℕ, 1 ≤ X → (deg X).Prime → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    let z := scale n
    let L := z^height X 0
    ((removed X L z).card : ℝ) ≤ (1 - 2/den X 0) * L * V X (primes z)

open Polynomial in
theorem H1_holds : H1 := by
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  change ∀ X p : ℕ, p.Prime →
    (bad X p).card ≤ deg X + 1 ∧ 3*(bad X p).card ≤ 2*p
  intro x p hp
  by_cases h : p = 2
  · subst p
    have sub : bad x 2 ⊆ {0} := by
      intro i m
      obtain ⟨a,b⟩ := mem_filter.mp m
      have := mem_range.mp a
      interval_cases i
      · simp
      · simp [pair,rep,deg] at b
    have u := card_le_card sub
    rw [card_singleton] at u
    omega
  let : Fact p.Prime := ⟨hp⟩
  let F : Polynomial (ZMod p) := X^deg x - C 1
  have df : F.natDegree = deg x := by
    unfold F
    rw [natDegree_sub_C,natDegree_X_pow]
  have nz : F ≠ 0 := by intro e; simp [e,deg] at df
  let A := (bad x p).image (fun i : ℕ => (i : ZMod p))
  have inj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (↑(bad x p) : Set ℕ) := by
    intro i hi j hj h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] using congrArg ZMod.val h
  have eq : A.card = (bad x p).card := card_image_of_injOn inj
  rw [← eq]
  let B := A.erase 0
  have ca : A.card ≤ B.card+1 := by
    have sub : A ⊆ insert 0 B := fun y m => by
      by_cases e : y = 0
      · simp [e]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨e,m⟩)
    exact (card_le_card sub).trans (card_insert_le _ _)
  have root (y : ZMod p) (m : y ∈ B) : y^deg x = 1 := by
    obtain ⟨hy,m⟩ := mem_erase.mp m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have e := (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hi).2
    simp only [pair,rep,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,mul_eq_zero] at e
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,e.resolve_left hy,zero_mul]
  constructor
  · have sub : B ⊆ F.roots.toFinset := by
      intro y m
      rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
      simp [F,root y m]
    have u := (card_le_card sub).trans (F.roots.toFinset_card_le.trans (card_roots' F))
    omega
  · have high : 3 ≤ p := by have := hp.two_le; omega
    have ne : (-1:ZMod p) ≠ 1 := by
      intro e
      have t : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -e
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ p).mp t)
      omega
    have dis : Disjoint B (B.image Neg.neg) := by
      rw [disjoint_left]
      intro y m u
      obtain ⟨r,mr,rfl⟩ := mem_image.mp u
      have t := root _ m
      rw [(show Odd (deg x) from ⟨x,rfl⟩).neg_pow,root _ mr] at t
      exact ne t
    have sub : B ∪ B.image Neg.neg ⊆ univ.erase 0 := by
      intro y m
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rcases mem_union.mp m with a|a
      · exact (mem_erase.mp a).1
      · obtain ⟨r,mr,rfl⟩ := mem_image.mp a
        exact neg_ne_zero.mpr (mem_erase.mp mr).1
    have u := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injective _ neg_injective,
      card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at u
    omega

set_option maxHeartbeats 5000000 in
private theorem sieve :
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let W (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + 2 * rho X p)
  let scale (n : ℕ) := 2^(2^n)
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n))) := by
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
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
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  change H2 ∧ (∀ X n : ℕ,
    W X (primes (scale n)) ≤ (2:ℝ)^((loss X)*(n+1)) * V X (primes (scale n)))
  have congr_pair {p X a b : ℕ} (f : a ≡ b [MOD p]) :
      p ∣ pair X a ↔ p ∣ pair X b := by
    have t (n : ℕ) : (∑ i ∈ range n, a^i) ≡ (∑ i ∈ range n, b^i) [MOD p] := by
      induction n with
      | zero => simp; exact Nat.ModEq.rfl
      | succ i ih =>
        rw [sum_range_succ,sum_range_succ]
        exact ih.add (f.pow i)
    exact (f.mul (t (deg X))).dvd_iff (dvd_refl p)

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

  let factor (X p : ℕ) : ℝ := 1 + (slope X:ℝ)/(p:ℝ)

  clear split_sift remove_est advance mono_sift
  -- Charge each prime in the band to its contribution to N factorial.
  have fac_bound (X : ℕ) {N h p : ℕ} (hp : p.Prime) (le : p ≤ N)
      (high : 2^h ≤ p) :
      (factor X p ^ N)^h ≤ ((p:ℝ) ^ N.factorial.factorization p)^(4*slope X) := by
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
    have f : factor X p ≤ Real.exp ((slope X:ℝ)/(p:ℝ)) := by
      unfold factor
      rw [add_comm]
      exact Real.add_one_le_exp _
    have f0 : 0 ≤ factor X p := by unfold factor; positivity
    calc
      _ ≤ (Real.exp ((slope X:ℝ)/(p:ℝ)) ^ N)^h :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ f0 f N) h
      _ ≤ Real.exp (h:ℝ) ^ (2*slope X*(N/p)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ (slope X:ℝ)*h by positivity)]
      _ ≤ ((p:ℝ)^2) ^ (2*slope X*(N/p)) := pow_le_pow_left₀ (by positivity) top _
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul]
        exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by
          rw [show 2*(2*slope X*(N/p)) = 4*slope X*(N/p) by ring,mul_comm _ (4*slope X)]
          exact Nat.mul_le_mul_left _ low)

  /- A uniform bound over one interval (2^h, 2^(2h)]. -/
  have band (X N h : ℕ) (hn : 0 < N) (hh : 0 < h) (eq : N = 2^(2*h))
      (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ N ∧ 2^h ≤ p) :
      ∏ p ∈ P, factor X p ≤ (2:ℝ)^(loss X) := by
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
    have f (p : ℕ) : 0 ≤ factor X p := by unfold factor; positivity
    have nn : 0 ≤ ∏ p ∈ P, factor X p := prod_nonneg fun p _ => f p
    apply (pow_le_pow_iff_left₀ nn (by positivity) hn.ne').mp
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hh.ne').mp
    calc
      _ = ∏ p ∈ P, (factor X p ^ N)^h := by rw [prod_pow,prod_pow]
      _ ≤ ∏ p ∈ P, ((p:ℝ)^N.factorial.factorization p)^(4*slope X) :=
        prod_le_prod (fun p _ => pow_nonneg (pow_nonneg (f p) _) _) fun p m =>
          fac_bound X (hp p m).1 (hp p m).2.1 (hp p m).2.2
      _ ≤ ((N:ℝ)^N)^(4*slope X) := by
        rw [prod_pow]
        exact pow_le_pow_left₀ (prod_nonneg (by intros; positivity)) b _
      _ = _ := by
        rw [show (N:ℝ) = (2:ℝ)^(2*h) by exact_mod_cast eq]
        simp only [← pow_mul]
        congr 1
        unfold loss
        ring

  clear fac_bound
  have factor_prod (X n : ℕ) (P : Finset ℕ) (hp : P ⊆ primes (scale n)) :
      ∏ p ∈ P, factor X p ≤ (2:ℝ)^((loss X)*(n+1)) := by
    have f (p : ℕ) : 1 ≤ factor X p := by unfold factor; exact le_add_of_nonneg_right (by positivity)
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
      have ht : slope X+1 ≤ 2^(slope X) := Nat.lt_two_pow_self
      calc
        _ ≤ (slope X:ℝ)+1 := by unfold factor; linarith [Nat.cast_nonneg (α := ℝ) (slope X)]
        _ ≤ (2:ℝ)^slope X := by exact_mod_cast ht
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold loss; omega)
    | succ n ih =>
      let A := P ∩ primes (scale n)
      have sub : A ⊆ P := inter_subset_left
      have eq : scale (n+1) = 2^(2*2^n) := by unfold scale; rw [pow_succ 2 n,mul_comm]
      have h (p : ℕ) (m : p ∈ P \ A) : p.Prime ∧ p ≤ scale (n+1) ∧ 2^2^n ≤ p := by
        obtain ⟨t,u⟩ := mem_sdiff.mp m
        obtain ⟨r,pr⟩ := mem_filter.mp (hp t)
        refine ⟨pr,(mem_Icc.mp r).2,le_of_not_gt fun g => u ?_⟩
        exact mem_inter.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,g.le⟩,pr⟩⟩
      rw [← prod_sdiff sub,show (loss X)*(n+1+1) = (loss X)+(loss X)*(n+1) by ring,pow_add]
      exact mul_le_mul (band X _ _ (by unfold scale; positivity) (by positivity) eq _ h)
        (ih A inter_subset_right) (prod_nonneg fun p _ => zero_le_one.trans (f p)) (by positivity)

  have ratio (h : H1) {X p : ℕ} (hp : p.Prime) :
      1 + 2 * rho X p ≤ factor X p * (1 - rho X p) := by
    have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
    obtain ⟨l,u⟩ := h X p hp
    have lo : ((bad X p).card:ℝ) ≤ (deg X:ℝ)+1 := by exact_mod_cast l
    have hi : 3*((bad X p).card:ℝ) ≤ 2*p := by exact_mod_cast u
    unfold rho factor slope
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right lo pos.le,
      mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ (deg X:ℝ)+1 by positivity)]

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
        have eq' : scale (n+1) = 2^(2*2^n) := by unfold scale; rw [pow_succ 2 n,mul_comm]
        apply band X _ _ (by have := pow_scale (n+1);omega) (by positivity) eq'
        intro p h
        obtain ⟨m,u⟩ := mem_sdiff.mp h
        obtain ⟨r,pr⟩ := mem_filter.mp (sub m)
        refine ⟨pr,(mem_Icc.mp r).2,le_of_not_gt fun g => u ?_⟩
        exact mem_inter.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,g.le⟩,pr⟩⟩
      have t := layer X (n+1) j A B (scale n ^ height X (j+1))
        (by rwa [eq]) sdiff_disjoint f (heights X n j) (ih (j+1) A inter_subset_right)
        b d N (by rwa [eq]) big
      rwa [eq] at t
  exact ⟨H2_holds,local_product H1_holds⟩

theorem H2_holds : H2 := sieve.1

/-- For z = 2^(2^n) the denominator is twice (2 log₂ z)^loss.
Thus the survivors have at most a polylogarithmic density loss for
each fixed degree. No distribution hypothesis enters here. -/
theorem many (X n : ℕ) :
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ p ∣ pair X q
  let scale (n : ℕ) := 2^(2^n)
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let step (X : ℕ) := loss X + 2
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  let window (X n : ℕ) := scale n ^ height X 0

  let L := window X n
  let P := primes (scale n)
  L ≤ (2*2^(loss X*(n+1))) *
    ((range L).filter fun i => allowed X P (L+i)).card := by
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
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
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  let window (X n : ℕ) := scale n ^ height X 0

  have growth (X n : ℕ) : n < window X n := by
    have u : n < 2^n := Nat.lt_two_pow_self
    have v := Nat.lt_two_pow_self (n := 2^n)
    exact (u.trans v).trans_le (Nat.le_self_pow (by unfold height step; positivity) _)

  have lower (h : H2) (X n : ℕ) :
      let L := window X n
      let P := primes (scale n)
      (1 - 1/den X 0)*L*V X P ≤ sift X P L 1 L := by
    have a := (abs_le.mp (h X n 0 _ (Subset.rfl) (window X n) 1 (window X n)
      (by simp) le_rfl)).1
    dsimp only
    rw [sub_mul,sub_mul,one_mul,one_div,inv_mul_eq_div,div_mul_eq_mul_div]
    linarith only [a]
  let L := window X n
  let P := primes (scale n)
  let K : ℝ := 2^(loss X*(n+1))
  have pos : 0 < K := by unfold K; positivity
  have b : 1 ≤ K * V X P := (show 1 ≤ W X P by
    unfold W rho
    exact one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)).trans (sieve.2 X n)
  have dd : 2 ≤ den X 0 := by
    unfold den
    exact (show (2:ℝ) ≤ 2^1 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold prec step; simp))
  have half : 1 ≤ 2*(1 - 1/den X 0) := by
    have h : 1/den X 0 ≤ 1/2 := by gcongr
    linarith
  have a : (L:ℝ) ≤ (2*K) * sift X P L 1 L := by
    calc
      _ ≤ L*(2*(1-1/den X 0))*(K*V X P) :=
        (le_mul_of_one_le_right (by positivity) half).trans
          (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans half)) b)
      _ = (2*K)*((1-1/den X 0)*L*V X P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower H2_holds X n) (by positivity)
  let S := (range L).filter fun i => allowed X P (L+i)
  have eq : sift X P L 1 L = (S.card : ℝ) := by
    unfold sift S
    simp only [one_mul]
    exact sum_boole (fun i => allowed X P (L+i)) _
  rw [eq] at a
  unfold K at a
  exact_mod_cast a

/-- A quadratic bound on the *combined* number of factors, even with
multiplicity. Here the dimension need only be odd, not prime. -/
theorem almost_prime (d : ℕ) (hd : Odd d) (big : 3 ≤ d) :
    {q : ℕ | 1 < q ∧
      (q * ∑ i ∈ range d, q^i).primeFactorsList.length ≤
        (9*(8*(9*(d+1))+2)+1)*(d+1)}.Infinite := by
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ p ∣ pair X q
  let scale (n : ℕ) := 2^(2^n)
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let step (X : ℕ) := loss X + 2
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  let window (X n : ℕ) := scale n ^ height X 0

  have growth (X n : ℕ) : n < window X n := by
    have u : n < 2^n := Nat.lt_two_pow_self
    have v := Nat.lt_two_pow_self (n := 2^n)
    exact (u.trans v).trans_le (Nat.le_self_pow (by unfold height step; positivity) _)

  have rep_lower {X q : ℕ} (hx : 1 ≤ X) (hq : 1 < q) : 1 < rep X q := by
    have t : 1 ∈ range (deg X) := mem_range.mpr (by unfold deg; omega)
    have u := single_le_sum (f := fun i => q^i) (fun i _ => Nat.zero_le _) t
    rw [pow_one] at u
    exact hq.trans_le u

  have pow_scale (n : ℕ) : 2 ≤ scale n := by
    unfold scale
    exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero (by positivity)))

  have list_bound (z : ℕ) (L : List ℕ) (h : ∀ p ∈ L,z ≤ p) :
      z^L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p t ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h p (by simp)) (ih (fun q m => h _ (List.mem_cons_of_mem _ m)))

  have rep_upper {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
      (∑ i ∈ range d, q^i) + 1 ≤ q^d := by
    induction d with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (q^i) hq]

  have factor_count {X n q : ℕ} (hx : 1 ≤ X) (hq : 1 < q)
      (u : q < 2*window X n) (ok : allowed X (primes (scale n)) q) :
      (pair X q).primeFactorsList.length ≤ (height X 0+1)*(deg X+1) := by
    let z := scale n
    have hz : 2 ≤ z := pow_scale n
    have lb : z^(pair X q).primeFactorsList.length ≤ pair X q := by
      have pp : 0 < pair X q := Nat.mul_pos (by omega) (lt_trans Nat.zero_lt_one (rep_lower hx hq))
      apply le_trans _ (Nat.prod_primeFactorsList pp.ne').le
      apply list_bound
      intro p m
      have pr := Nat.prime_of_mem_primeFactorsList m
      by_contra! h
      exact ok p (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,h.le⟩,pr⟩)
        ((Nat.mem_primeFactorsList_iff_dvd pp.ne' pr).mp m)
    have cap : q ≤ z^(height X 0+1) := by
      rw [pow_succ']
      exact u.le.trans (Nat.mul_le_mul_right _ hz)
    apply (Nat.pow_le_pow_iff_right (show 1 < z from hz)).mp
    refine lb.trans ?_
    rw [pow_mul]
    calc
      _ ≤ q^(deg X+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (rep_upper hq (deg X)))
      _ ≤ _ := Nat.pow_le_pow_left cap _
  obtain ⟨X,rfl⟩ := hd
  have hx : 1 ≤ X := by omega
  apply Set.infinite_of_forall_exists_gt
  intro B
  let n := B+1
  let L := window X n
  let z := scale n
  let P := primes z
  have sz : B+1 < L := growth X n
  let S := (range L).filter fun i => allowed X P (L+i)
  have count : 0 < (2*2^(loss X*(n+1))) * S.card :=
    lt_of_lt_of_le (show 0 < L by omega) (many X n)
  obtain ⟨i,m⟩ := card_pos.mp (Nat.pos_of_mul_pos_left count)
  obtain ⟨m,ok⟩ := mem_filter.mp m
  have u : L+i < 2*L := by have := mem_range.mp m; omega
  exact ⟨L+i,⟨by omega,factor_count hx (by omega) u ok⟩,by omega⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2010_08023.main := by
  let deg (X : ℕ) := 2*X+1
  let rep (X q : ℕ) := ∑ i ∈ range (deg X), q^i
  let pair (X q : ℕ) := q * rep X q
  let bad (X p : ℕ) :=
    (range p).filter fun b => p ∣ pair X b
  let rho (X p : ℕ) : ℝ := ((bad X p).card : ℝ) / p
  let V (X : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 - rho X p)
  let allowed (X : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
    ∀ p ∈ P, ¬ p ∣ pair X q
  let sift (X : ℕ) (P : Finset ℕ) (b d N : ℕ) : ℝ :=
    ∑ i ∈ range N, if allowed X P (b+d*i) then (1:ℝ) else 0
  let scale (n : ℕ) := 2^(2^n)
  let slope (X : ℕ) := 9*(deg X+1)
  let loss (X : ℕ) := 8*slope X
  let step (X : ℕ) := loss X + 2
  let prec (X j : ℕ) := (j+1)*step X
  let den (X j : ℕ) := (2:ℝ)^prec X j
  let height (X j : ℕ) := (4*j+9)*step X
  let primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
  let removed (X L z : ℕ) :=
    (range L).filter fun i => allowed X (primes z) (L+i) ∧
      (∃ p : ℕ, p.Prime ∧ z < p ∧
        ((p ∣ L+i ∧ p^2 ≤ L+i) ∨ (p ∣ rep X (L+i) ∧ p^2 ≤ rep X (L+i))))
  let window (X n : ℕ) := scale n ^ height X 0

  have growth (X n : ℕ) : n < window X n := by
    have u : n < 2^n := Nat.lt_two_pow_self
    have v := Nat.lt_two_pow_self (n := 2^n)
    exact (u.trans v).trans_le (Nat.le_self_pow (by unfold height step; positivity) _)

  have lower (h : H2) (X n : ℕ) :
      let L := window X n
      let P := primes (scale n)
      (1 - 1/den X 0)*L*V X P ≤ sift X P L 1 L := by
    have a := (abs_le.mp (h X n 0 _ (Subset.rfl) (window X n) 1 (window X n)
      (by simp) le_rfl)).1
    dsimp only
    rw [sub_mul,sub_mul,one_mul,one_div,inv_mul_eq_div,div_mul_eq_mul_div]
    linarith only [a]

  have margin (h1 : H1) (X n : ℕ) :
      let L := window X n
      let P := primes (scale n)
      (1 - 2/den X 0)*L*V X P < (1 - 1/den X 0)*L*V X P := by
    let P := primes (scale n)
    have v : 0 < V X P := by
      apply prod_pos
      intro p m
      have hp := (mem_filter.mp m).2
      have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
      apply sub_pos.mpr
      apply (div_lt_one pos).mpr
      exact_mod_cast (show (bad X p).card < p by have : 3*(bad X p).card ≤ 2*p := (h1 X p hp).2; have := hp.pos; omega)
    have x : (0:ℝ) < window X n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (growth X n))
    have dd : 0 < den X 0 := by unfold den; positivity
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num : (1:ℝ)<2) dd) _) x) v

  have rep_lower {X q : ℕ} (hx : 1 ≤ X) (hq : 1 < q) : 1 < rep X q := by
    have t : 1 ∈ range (deg X) := mem_range.mpr (by unfold deg; omega)
    have u := single_le_sum (f := fun i => q^i) (fun i _ => Nat.zero_le _) t
    rw [pow_one] at u
    exact hq.trans_le u

  have picked (X L z : ℕ) (h : ((removed X L z).card : ℝ) <
      sift X (primes z) L 1 L) :
      ∃ i < L, allowed X (primes z) (L+i) ∧ i ∉ removed X L z := by
    let S := (range L).filter fun i => allowed X (primes z) (L+i)
    have eq : sift X (primes z) L 1 L = (S.card : ℝ) := by
      unfold sift S
      simp only [one_mul]
      exact sum_boole (fun i => allowed X (primes z) (L+i)) _
    rw [eq] at h
    by_contra! no
    apply h.not_ge
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro i hi
    obtain ⟨hi,ok⟩ := mem_filter.mp hi
    exact no i (mem_range.mp hi) ok

  have survivor {X L z i : ℕ} (hx : 1 ≤ X) (x : 1 < L) (hi : i < L)
      (ok : allowed X (primes z) (L+i)) (no : i ∉ removed X L z) :
      Nat.Prime (L+i) ∧ Nat.Prime (rep X (L+i)) := by
    have t : 1 < rep X (L+i) := rep_lower hx (by omega)
    have chk (p : ℕ) (hp : p.Prime) (hd : p ∣ pair X (L+i)) : z < p := by
      by_contra! h
      exact ok p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,h⟩,hp⟩) hd
    constructor
    · by_contra bad
      have pr := Nat.minFac_prime (show L+i ≠ 1 by omega)
      have d := Nat.minFac_dvd (L+i)
      exact no (mem_filter.mpr ⟨mem_range.mpr hi,ok,_,pr,
        chk _ pr (dvd_mul_of_dvd_left d _),Or.inl ⟨d,Nat.minFac_sq_le_self (by omega) bad⟩⟩)
    · by_contra bad
      have pr := Nat.minFac_prime t.ne'
      have d := Nat.minFac_dvd (rep X (L+i))
      exact no (mem_filter.mpr ⟨mem_range.mpr hi,ok,_,pr,
        chk _ pr (dvd_mul_of_dvd_right d _),Or.inr ⟨d,Nat.minFac_sq_le_self (by omega) bad⟩⟩)
  intro h1 h2 h3 d hd big
  obtain ⟨X,rfl⟩ := hd.odd_of_ne_two (by omega)
  have hx : 1 ≤ X := by omega
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hn,bound⟩ := h3 X hx hd (B+1)
  have sz := growth X n
  obtain ⟨i,hi,ok,no⟩ := picked X (window X n) (scale n)
    ((lt_of_le_of_lt bound (margin h1 X n)).trans_le (lower h2 X n))
  exact ⟨window X n+i,survivor hx (by omega) hi ok no,by omega⟩

end OMA.R_arxiv_2010_08023_R3
