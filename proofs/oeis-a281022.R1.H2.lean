import OMAReductions.R_oeis_a281022_R1

-- Step oeis-a281022.R1.H2
-- Credit: @charlesbreeze
-- Credit: @eltociear for the statement of A281022.
-- Source: https://oeis.org/A281022
-- Credit: @izislesar for the split, @Loungeless for the sieve comparison in note 3043557.
-- Source: https://lefttosolve.com/r/187316

-- Gemini Neon drafted the full-period orthogonality, cutoff error, dyadic
-- prime estimate, logarithmic truncation and Euler product lemmas. GPT-6
-- developed the argument, proved the local and counting lemmas, and
-- integrated, corrected and verified the proofs.

/-!
Test a candidate against squarefree products of primes p ≥ 5. The function
at p takes value -1 on the three forbidden residue classes and 3/(p-3)
elsewhere. Its mean is zero and its variance is 3/(p-3). Distinct products
are orthogonal on their common period.

For a triple of primes the sum of all tests up to D is the entire weight G.
A second moment bounds the count times G² by the interval length times G
plus D⁶. A logarithmic first moment shows that the cutoff keeps at least
half the Euler product, whose growth is at least cubic in the dyadic index.
-/

namespace TripleTest

open Finset
noncomputable section

def Good (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p
def spanN (s : Finset ℕ) := ∏ p ∈ s, p
def loss (p : ℕ) : ℝ := 3 / (p - 3 : ℝ)
def wt (s : Finset ℕ) : ℝ := ∏ p ∈ s, loss p
def marks (p : ℕ) : Finset ℕ := {0,p / 2 - 1,p / 2}
def atom (p n : ℕ) : ℝ := if n % p ∈ marks p then -1 else loss p
def test (s : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ s, atom p n

lemma Good.mono {s t : Finset ℕ} (h : Good s) (ht : t ⊆ s) : Good t :=
  fun p hp => h p (ht hp)

lemma Good.pos {s : Finset ℕ} (h : Good s) : 0 < spanN s :=
  prod_pos fun p hp => (h p hp).1.pos

lemma Good.factors {s : Finset ℕ} (h : Good s) : (spanN s).primeFactors = s :=
  Nat.primeFactors_prod fun p hp => (h p hp).1

lemma loss_pos {p : ℕ} (hp : 5 ≤ p) : 0 < loss p := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  unfold loss
  exact div_pos (by norm_num) (by linarith)

lemma Good.wpos {s : Finset ℕ} (h : Good s) : 0 < wt s :=
  prod_pos fun p hp => loss_pos (h p hp).2

lemma no_mark {p n : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hn : p < n)
    (h : (n.Prime ∧ (2*n+1).Prime) ∧ (2*n+3).Prime) :
    n % p ∉ marks p := by
  have odd : p % 2 = 1 := (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  have avoid : ∀ m : ℕ, Nat.Prime m → p < m → ¬ p ∣ m := by
    intro m hm hpm hd
    rcases (Nat.dvd_prime hm).mp hd with e|e <;> omega
  have de := Nat.mod_add_div n p
  simp only [marks, mem_insert, mem_singleton]
  rintro (e|e|e)
  · exact avoid _ h.1.1 hn (Nat.dvd_of_mod_eq_zero e)
  · apply avoid _ h.2 (by omega)
    exact ⟨2*(n/p)+1, by rw [mul_add, mul_one, mul_left_comm]; omega⟩
  · apply avoid _ h.1.2 (by omega)
    exact ⟨2*(n/p)+1, by rw [mul_add, mul_one, mul_left_comm]; omega⟩

lemma atom_law {p : ℕ} (hp : 5 ≤ p) (f : ℝ → ℝ) :
    (∑ n ∈ range p, f (atom p n)) = 3 * f (-1) + ((p:ℝ)-3) * f (loss p) := by
  have hm : marks p ⊆ range p := by
    intro n hn
    simp only [marks, mem_insert, mem_singleton] at hn
    rw [mem_range]
    omega
  have hc : (marks p).card = 3 := by
    rw [marks, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton] <;> omega
  have hf : (range p).filter (· ∈ marks p) = marks p :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr hm)
  have hg : (range p).filter (· ∉ marks p) = range p \ marks p := by
    ext n
    simp
  rw [← sum_filter_add_sum_filter_not _ (· ∈ marks p), hf, hg]
  have left : ∀ n ∈ marks p, f (atom p n) = f (-1) := by
    intro n hn
    rw [atom, Nat.mod_eq_of_lt (mem_range.mp (hm hn)), if_pos hn]
  have right : ∀ n ∈ range p \ marks p, f (atom p n) = f (loss p) := by
    intro n hn
    rw [atom, Nat.mod_eq_of_lt (mem_range.mp (mem_sdiff.mp hn).1), if_neg (mem_sdiff.mp hn).2]
  rw [sum_congr rfl left, sum_congr rfl right, sum_const, sum_const,
    card_sdiff_of_subset hm, card_range, hc, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega)]
  norm_num

lemma atom_sum {p : ℕ} (hp : 5 ≤ p) : (∑ n ∈ range p, atom p n) = 0 := by
  have h : 3 < (p:ℝ) := by exact_mod_cast (show 3 < p by omega)
  rw [atom_law hp (fun x => x)]
  unfold loss
  have hne := sub_ne_zero.mpr h.ne'
  field_simp [hne]
  ring

lemma atom_sq {p : ℕ} (hp : 5 ≤ p) :
    (∑ n ∈ range p, atom p n * atom p n) = (p:ℝ) * loss p := by
  have h : 3 < (p:ℝ) := by exact_mod_cast (show 3 < p by omega)
  rw [atom_law hp (fun x => x * x)]
  unfold loss
  have hne := sub_ne_zero.mpr h.ne'
  field_simp [hne]
  ring

def pool (x : ℕ) := (Nat.primesBelow (2^x)).filter (5 ≤ ·)
def blocks (U : Finset ℕ) (D : ℕ) := U.powerset.filter (fun s => spanN s ≤ D)
def mass (U : Finset ℕ) (D : ℕ) := ∑ s ∈ blocks U D, wt s
def total (U : Finset ℕ) := ∏ p ∈ U, (1 + loss p)

lemma good_pool (x : ℕ) : Good (pool x) := by
  intro p hp
  obtain ⟨hp, hx⟩ := mem_filter.mp hp
  exact ⟨(Nat.mem_primesBelow.mp hp).2,hx⟩

lemma Good.block {U : Finset ℕ} {D : ℕ} {s : Finset ℕ} (h : Good U)
    (hs : s ∈ blocks U D) : Good s := h.mono (mem_powerset.mp (mem_filter.mp hs).1)

lemma Good.count {U : Finset ℕ} (h : Good U) (D : ℕ) : (blocks U D).card ≤ D := by
  have H : (blocks U D).card ≤ (Icc 1 D).card := by
    apply card_le_card_of_injOn spanN
    · intro s hs
      exact mem_Icc.mpr ⟨(h.block hs).pos, (mem_filter.mp hs).2⟩
    · intro s hs t ht heq
      rw [← (h.block hs).factors, ← (h.block ht).factors, heq]
  simpa using H

lemma Good.one {U : Finset ℕ} (h : Good U) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ mass U D := by
  have me : ∅ ∈ blocks U D := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [spanN] using hD⟩
  have H := single_le_sum (f := wt) (fun s hs => (h.block hs).wpos.le) me
  simpa [wt, mass] using H

lemma repeat_test {s : Finset ℕ} (a b : ℕ) (hab : a ≡ b [MOD spanN s]) :
    test s a = test s b := by
  unfold test
  apply Finset.prod_congr rfl
  intro p hp
  have hdvd : p ∣ spanN s := Finset.dvd_prod_of_mem (fun x => x) hp
  have hmod : a % p = b % p := hab.of_dvd hdvd
  simp only [atom, hmod]

private lemma sum_prod_periodic {u : Finset ℕ} (hu : Good u) (g : ℕ → ℕ → ℝ)
    (hg : ∀ p ∈ u, ∀ a b : ℕ, a ≡ b [MOD p] → g p a = g p b) :
    (∑ n ∈ range (spanN u), ∏ p ∈ u, g p n) =
      ∏ p ∈ u, ∑ r ∈ range p, g p r := by
  induction u using Finset.induction_on with
  | empty =>
    simp [spanN]
  | @insert p u hp ih =>
    have hp_good : Nat.Prime p ∧ 5 ≤ p := hu p (mem_insert_self p u)
    have hu_good : Good u := hu.mono (subset_insert p u)
    have hp_pos : 0 < p := hp_good.1.pos
    have hd_pos : 0 < spanN u := hu_good.pos
    have hcop : p.Coprime (spanN u) := by
      refine hp_good.1.coprime_iff_not_dvd.mpr fun hdvd => hp ?_
      rw [← hu_good.factors]
      exact Nat.mem_primeFactors.mpr ⟨hp_good.1, hdvd, hd_pos.ne'⟩
    have hspan : spanN (insert p u) = p * spanN u := by
      simp [spanN, prod_insert hp]
    rw [hspan]
    have hbij :
        (∑ n ∈ range (p * spanN u), ∏ q ∈ insert p u, g q n) =
          ∑ x ∈ range p ×ˢ range (spanN u), g p x.1 * ∏ q ∈ u, g q x.2 := by
      refine Finset.sum_bij (fun n _ => (n % p, n % spanN u)) ?_ ?_ ?_ ?_
      · intro a _
        exact mem_product.mpr
          ⟨mem_range.mpr (Nat.mod_lt a hp_pos), mem_range.mpr (Nat.mod_lt a hd_pos)⟩
      · intro a₁ ha₁ a₂ ha₂ h
        have h1 : a₁ ≡ a₂ [MOD p] := congrArg Prod.fst h
        have h2 : a₁ ≡ a₂ [MOD spanN u] := congrArg Prod.snd h
        have h12 : a₁ ≡ a₂ [MOD p * spanN u] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        exact h12.eq_of_lt_of_lt (mem_range.mp ha₁) (mem_range.mp ha₂)
      · intro ⟨r, s⟩ hb
        obtain ⟨hr, hs⟩ := mem_product.mp hb
        have hr' : r < p := mem_range.mp hr
        have hs' : s < spanN u := mem_range.mp hs
        let k := Nat.chineseRemainder hcop r s
        refine ⟨k.1, mem_range.mpr (Nat.chineseRemainder_lt_mul hcop r s hp_pos.ne' hd_pos.ne'), ?_⟩
        exact Prod.ext
          (Eq.trans k.2.1 (Nat.mod_eq_of_lt hr'))
          (Eq.trans k.2.2 (Nat.mod_eq_of_lt hs'))
      · intro a _
        rw [prod_insert hp]
        congr 1
        · exact hg p (mem_insert_self p u) a (a % p) (Nat.mod_mod a p).symm
        · apply Finset.prod_congr rfl
          intro q hq
          have hqd : q ∣ spanN u := Finset.dvd_prod_of_mem (fun x => x) hq
          exact hg q (mem_insert_of_mem hq) a (a % spanN u) (Nat.mod_mod_of_dvd a hqd).symm
    rw [hbij, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih hu_good (fun q hq => hg q (mem_insert_of_mem hq)), prod_insert hp]

lemma orth {s t : Finset ℕ} (hs : Good s) (ht : Good t) :
    (∑ n ∈ range (spanN (s ∪ t)), test s n * test t n) =
      (spanN (s ∪ t) : ℝ) * (if s = t then wt s else 0) := by
  have hu : Good (s ∪ t) := fun p hp => (mem_union.mp hp).elim (hs p) (ht p)
  let g : ℕ → ℕ → ℝ := fun p n =>
    (if p ∈ s then atom p n else 1) * (if p ∈ t then atom p n else 1)
  have hprod : ∀ n : ℕ, test s n * test t n = ∏ p ∈ s ∪ t, g p n := by
    intro n
    have h1 : test s n = ∏ p ∈ s ∪ t, (if p ∈ s then atom p n else 1) := by
      unfold test
      rw [← Finset.prod_subset subset_union_left]
      · exact Finset.prod_congr rfl fun p hp => by simp [hp]
      · intro p _ hps
        simp [hps]
    have h2 : test t n = ∏ p ∈ s ∪ t, (if p ∈ t then atom p n else 1) := by
      unfold test
      rw [← Finset.prod_subset subset_union_right]
      · exact Finset.prod_congr rfl fun p hp => by simp [hp]
      · intro p _ hpt
        simp [hpt]
    rw [h1, h2, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hg : ∀ p ∈ s ∪ t, ∀ a b : ℕ, a ≡ b [MOD p] → g p a = g p b := by
    intro p _ a b hab
    have hmod : a % p = b % p := hab
    simp only [g, atom, hmod]
  rw [sum_prod_periodic hu g hg]
  by_cases hst : s = t
  · subst hst
    simp only [union_idempotent, ↓reduceIte]
    have hdiag : (∏ p ∈ s, ∑ r ∈ range p, g p r) = ∏ p ∈ s, ((p : ℝ) * loss p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hgp : ∀ r, g p r = atom p r * atom p r := fun r => by simp [g, hp]
      simp_rw [hgp]
      exact atom_sq (hs p hp).2
    rw [hdiag, Finset.prod_mul_distrib]
    simp [spanN, wt]
  · simp only [hst, ↓reduceIte, mul_zero]
    have hex : ∃ p ∈ s ∪ t, (p ∈ s ∧ p ∉ t) ∨ (p ∉ s ∧ p ∈ t) := by
      by_contra h
      push Not at h
      apply hst
      ext p
      constructor
      · intro hp
        exact (h p (mem_union_left t hp)).1 hp
      · intro hp
        by_contra hns
        exact (h p (mem_union_right s hp)).2 hns hp
    obtain ⟨p, hpu, hpst⟩ := hex
    refine Finset.prod_eq_zero hpu ?_
    rcases hpst with ⟨hps, hpt⟩ | ⟨hps, hpt⟩
    · simp [g, hps, hpt, atom_sum (hu p hpu).2]
    · simp [g, hps, hpt, atom_sum (hu p hpu).2]

private lemma Good.union {s t : Finset ℕ} (hs : Good s) (ht : Good t) : Good (s ∪ t) := by
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact hs p hp
  · exact ht p hp

private lemma abs_atom_le {p : ℕ} (hp : 5 ≤ p) (n : ℕ) : |atom p n| ≤ (p : ℝ) := by
  have hp' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  unfold atom
  split_ifs
  · rw [abs_neg, abs_one]
    linarith
  · rw [abs_of_pos (loss_pos hp)]
    unfold loss
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 3)]
    nlinarith

private lemma abs_test_le {s : Finset ℕ} (hs : Good s) (n : ℕ) : |test s n| ≤ (spanN s : ℝ) := by
  unfold test spanN
  rw [Finset.abs_prod, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => abs_atom_le (hs p hp).2 n)

private lemma spanN_union_le {s t : Finset ℕ} {D : ℕ} (hs : Good s)
    (hD : spanN s ≤ D) (he : spanN t ≤ D) : spanN (s ∪ t) ≤ D ^ 2 := by
  have hpos : 0 < spanN (s ∩ t) := (hs.mono inter_subset_left).pos
  have hprod : spanN (s ∪ t) * spanN (s ∩ t) = spanN s * spanN t :=
    Finset.prod_union_inter
  calc
    spanN (s ∪ t) ≤ spanN (s ∪ t) * spanN (s ∩ t) := Nat.le_mul_of_pos_right _ hpos
    _ = spanN s * spanN t := hprod
    _ ≤ D * D := Nat.mul_le_mul hD he
    _ = D ^ 2 := (sq D).symm

private lemma periodic_sum_le {f : ℕ → ℝ} {P : ℕ} {μ M : ℝ}
    (hP : 0 < P) (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (hper : ∀ n, f (P + n) = f n)
    (hsum : (∑ n ∈ range P, f n) = (P : ℝ) * μ)
    (hbd : ∀ n, f n ≤ M)
    (N : ℕ) :
    (∑ n ∈ range N, f n) ≤ (N : ℝ) * μ + (P : ℝ) * M := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hPN : P ≤ N
    · have hsplit : N = P + (N - P) := (Nat.add_sub_of_le hPN).symm
      have hlt : N - P < N := Nat.sub_lt (lt_of_lt_of_le hP hPN) hP
      have hih := ih (N - P) hlt
      have hshift : (∑ x ∈ range (N - P), f (P + x)) = ∑ x ∈ range (N - P), f x :=
        Finset.sum_congr rfl fun x _ => hper x
      have hcast : (N : ℝ) = (P : ℝ) + ((N - P : ℕ) : ℝ) := by
        exact_mod_cast hsplit
      conv_lhs => rw [hsplit]
      rw [Finset.sum_range_add, hsum, hshift, hcast, add_mul, add_assoc]
      exact add_le_add le_rfl hih
    · have hNP : N ≤ P := le_of_not_ge hPN
      have h1 : (∑ n ∈ range N, f n) ≤ (N : ℝ) * M := by
        have hle := Finset.sum_le_card_nsmul (range N) f M (fun x _ => hbd x)
        simpa [Finset.card_range, nsmul_eq_mul] using hle
      have h2 : (N : ℝ) * M ≤ (P : ℝ) * M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hNP) hM
      have h3 : 0 ≤ (N : ℝ) * μ := mul_nonneg (Nat.cast_nonneg N) hμ
      linarith

lemma corr {s t : Finset ℕ} {D : ℕ} (hs : Good s) (ht : Good t) (hD : spanN s ≤ D)
    (he : spanN t ≤ D) (N : ℕ) :
    (∑ n ∈ range N, test s n * test t n) ≤
      (N : ℝ) * (if s = t then wt s else 0) + (D : ℝ)^4 := by
  have hP : 0 < spanN (s ∪ t) := (hs.union ht).pos
  have hμ : 0 ≤ (if s = t then wt s else 0) := by
    split_ifs
    · exact le_of_lt hs.wpos
    · exact le_refl 0
  have hM : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg (D : ℝ)
  have hper : ∀ n, test s (spanN (s ∪ t) + n) * test t (spanN (s ∪ t) + n) =
      test s n * test t n := by
    intro n
    have hmod : spanN (s ∪ t) + n ≡ n [MOD spanN (s ∪ t)] := Nat.add_mod_left (spanN (s ∪ t)) n
    have hdvd_s : spanN s ∣ spanN (s ∪ t) :=
      Finset.prod_dvd_prod_of_subset s (s ∪ t) (fun p => p) subset_union_left
    have hdvd_t : spanN t ∣ spanN (s ∪ t) :=
      Finset.prod_dvd_prod_of_subset t (s ∪ t) (fun p => p) subset_union_right
    have hs_eq : test s (spanN (s ∪ t) + n) = test s n :=
      repeat_test _ _ (Nat.ModEq.of_dvd hdvd_s hmod)
    have ht_eq : test t (spanN (s ∪ t) + n) = test t n :=
      repeat_test _ _ (Nat.ModEq.of_dvd hdvd_t hmod)
    rw [hs_eq, ht_eq]
  have hbd : ∀ n, test s n * test t n ≤ (D : ℝ) ^ 2 := by
    intro n
    have hs_le : |test s n| ≤ (D : ℝ) :=
      le_trans (abs_test_le hs n) (by exact_mod_cast hD)
    have ht_le : |test t n| ≤ (D : ℝ) :=
      le_trans (abs_test_le ht n) (by exact_mod_cast he)
    calc
      test s n * test t n ≤ |test s n * test t n| := le_abs_self _
      _ = |test s n| * |test t n| := abs_mul _ _
      _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul hs_le ht_le (abs_nonneg _) (Nat.cast_nonneg D)
      _ = (D : ℝ) ^ 2 := (sq (D : ℝ)).symm
  have hmain := periodic_sum_le hP hμ hM hper (orth hs ht) hbd N
  have hP_le : (spanN (s ∪ t) : ℝ) ≤ (D : ℝ) ^ 2 := by
    exact_mod_cast spanN_union_le hs hD he
  have hmul : (spanN (s ∪ t) : ℝ) * (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 4 := by
    calc
      (spanN (s ∪ t) : ℝ) * (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * (D : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hP_le hM
      _ = (D : ℝ) ^ 4 := by ring
  linarith

private def invMonoidHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp [mul_comm]

private lemma log_le_euler_prod {N : ℕ} (hN : 0 < N) :
    Real.log (N : ℝ) ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hEP := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invMonoidHom) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) N
  have hsum : Summable (fun m : N.smoothNumbers ↦ ((m : ℕ) : ℝ)⁻¹) := hEP.2.summable
  have htsum : (∑' m : N.smoothNumbers, ((m : ℕ) : ℝ)⁻¹) =
      ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := hEP.2.tsum_eq
  let e : { i // i ∈ Icc 1 (N - 1) } ↪ N.smoothNumbers :=
    ⟨fun i => ⟨i.1, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.2).1
        (by have := (mem_Icc.mp i.2).2; omega)⟩,
     fun a b hab => Subtype.ext (congrArg (fun m : N.smoothNumbers => m.val) hab)⟩
  have hhar : ((harmonic (N - 1) : ℚ) : ℝ) =
      ∑ m ∈ (Icc 1 (N - 1)).attach.map e, ((m : ℕ) : ℝ)⁻¹ := by
    rw [Finset.sum_map, harmonic_eq_sum_Icc]
    push_cast
    exact (Finset.sum_attach (Icc 1 (N - 1)) (fun i => (i : ℝ)⁻¹)).symm
  have hle : ((harmonic (N - 1) : ℚ) : ℝ) ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [hhar, ← htsum]
    exact hsum.sum_le_tsum ((Icc 1 (N - 1)).attach.map e) (fun _ _ => by positivity)
  have hlog : Real.log (N : ℝ) ≤ ((harmonic (N - 1) : ℚ) : ℝ) := by
    have h := log_add_one_le_harmonic (N - 1)
    rwa [Nat.sub_add_cancel hN] at h
  exact hlog.trans hle

private lemma euler_term_cube_le {p : ℕ} (hp : 5 ≤ p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ 3 ≤ 1 + loss p := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp
  have h2 : 1 + loss p = (p : ℝ) / ((p : ℝ) - 3) := by
    unfold loss
    field_simp
    ring
  rw [h1, h2, div_pow, div_le_div_iff₀ (by positivity) hp3]
  have hid : (p : ℝ) * ((p : ℝ) - 1) ^ 3 - (p : ℝ) ^ 3 * ((p : ℝ) - 3) =
      (p : ℝ) * (3 * (p : ℝ) - 1) := by ring
  nlinarith

lemma cube {x : ℕ} (hx : 2 ≤ x) :
    ((x : ℝ) * Real.log 2 / 3) ^ 3 ≤ total (pool x) := by
  have h4 : 4 ≤ 2 ^ x := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hdecomp : (2 ^ x).primesBelow = insert 2 (insert 3 (pool x)) := by
    ext p
    simp only [Nat.mem_primesBelow, mem_insert, pool, mem_filter]
    constructor
    · rintro ⟨hlt, hpr⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h3 : p = 3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr ⟨⟨hlt, hpr⟩, hpr.five_le_of_ne_two_of_ne_three h2 h3⟩)
    · rintro (rfl | rfl | ⟨⟨hlt, hpr⟩, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, Nat.prime_three⟩
      · exact ⟨hlt, hpr⟩
  have h3not : 3 ∉ pool x := by simp [pool]
  have h2not : 2 ∉ insert 3 (pool x) := by simp [pool]
  have hprod : ∏ p ∈ Nat.primesBelow (2 ^ x), (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ =
      3 * ∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [hdecomp, prod_insert h2not, prod_insert h3not]
    norm_num
    ring
  have hlog : (x : ℝ) * Real.log 2 ≤ 3 * ∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have h := log_le_euler_prod (N := 2 ^ x) (by positivity)
    rw [hprod] at h
    have hlp : Real.log ((2 ^ x : ℕ) : ℝ) = (x : ℝ) * Real.log 2 := by
      push_cast
      exact Real.log_pow 2 x
    rwa [hlp] at h
  have hdiv : (x : ℝ) * Real.log 2 / 3 ≤ ∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹ := by linarith
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc ((x : ℝ) * Real.log 2 / 3) ^ 3
      ≤ (∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hdiv 3
    _ = ∏ p ∈ pool x, ((1 - (p : ℝ)⁻¹)⁻¹) ^ 3 := (Finset.prod_pow (pool x) 3 (fun p => (1 - (p:ℝ)⁻¹)⁻¹)).symm
    _ ≤ ∏ p ∈ pool x, (1 + loss p) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => euler_term_cube_le ((good_pool x) p hp).2)
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast ((good_pool x) p hp).2
        have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
          have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          linarith
        positivity
    _ = total (pool x) := rfl

lemma prime_bound (x : ℕ) :
    (∑ p ∈ (2^x : ℕ).primesLE, Real.log p / (p:ℝ)) ≤ 4 * x * Real.log 2 := by
  induction x with
  | zero =>
    simp [Nat.primesLE_one]
  | succ x ih =>
    have hsub : (2 ^ x : ℕ).primesLE ⊆ (2 ^ (x + 1) : ℕ).primesLE :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ x))
    have hsplit := Finset.sum_sdiff (f := fun p : ℕ => Real.log p / (p : ℝ)) hsub
    rw [← hsplit]
    have h2x_pos : (0 : ℝ) < ((2 ^ x : ℕ) : ℝ) := by positivity
    have hstep :
        (∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE, Real.log p / (p : ℝ)) ≤
          4 * Real.log 2 := by
      calc
        ∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE, Real.log p / (p : ℝ)
            ≤ ∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE,
                Real.log p / ((2 ^ x : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
              have hprime : Nat.Prime p := (Nat.mem_primesLE.mp hp1).2
              have hgt : 2 ^ x < p := by
                by_contra hle
                exact hp2 (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_lt hle, hprime⟩)
              have hlog : 0 ≤ Real.log p :=
                Real.log_nonneg (by exact_mod_cast hprime.one_le)
              exact div_le_div_of_nonneg_left hlog h2x_pos (by exact_mod_cast hgt.le)
        _ = (∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE, Real.log p) /
              ((2 ^ x : ℕ) : ℝ) := by
              rw [Finset.sum_div]
        _ ≤ (∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE, Real.log p) / ((2 ^ x : ℕ) : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ h2x_pos.le
              refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => ?_
              exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
        _ = Chebyshev.theta ((2 ^ (x + 1) : ℕ) : ℝ) / ((2 ^ x : ℕ) : ℝ) := by
              rw [Chebyshev.theta_eq_sum_primesLE_log]
        _ ≤ (Real.log 4 * ((2 ^ (x + 1) : ℕ) : ℝ)) / ((2 ^ x : ℕ) : ℝ) := by
              exact div_le_div_of_nonneg_right
                (Chebyshev.theta_le_log4_mul_x (by positivity)) h2x_pos.le
        _ = 4 * Real.log 2 := by
              have hlog4 : Real.log 4 = 2 * Real.log 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
                norm_num
              rw [hlog4]
              push_cast
              field_simp
              ring
    have hfinal :
        4 * Real.log 2 + 4 * (x : ℝ) * Real.log 2 = 4 * ((x + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      ring
    linarith

private lemma total_eq_sum (U : Finset ℕ) : total U = ∑ s ∈ U.powerset, wt s := by
  unfold total wt
  exact Finset.prod_one_add U

private lemma total_nonneg {U : Finset ℕ} (hU : Good U) : 0 ≤ total U := by
  rw [total_eq_sum]
  exact Finset.sum_nonneg fun s hs => le_of_lt (hU.mono (Finset.mem_powerset.mp hs)).wpos

private lemma sum_wt_log_le {U : Finset ℕ} (hU : Good U) :
    ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ) ≤
      total U * ∑ p ∈ U, loss p * Real.log (p : ℝ) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [spanN, wt, total]
  | @insert a U ha ih =>
    have hU' : Good U := hU.mono (Finset.subset_insert a U)
    have ha_good : Nat.Prime a ∧ 5 ≤ a := hU a (Finset.mem_insert_self a U)
    have hloss_pos : 0 < loss a := loss_pos ha_good.2
    have hlog_a : 0 ≤ Real.log (a : ℝ) := by
      apply Real.log_nonneg
      have : (5 : ℝ) ≤ a := by exact_mod_cast ha_good.2
      linarith
    have hterm :
        ∑ s ∈ U.powerset, wt (insert a s) * Real.log (spanN (insert a s) : ℝ) =
          loss a * (∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)) +
            (loss a * Real.log (a : ℝ)) * total U := by
      have hpoint :
          ∀ s ∈ U.powerset,
            wt (insert a s) * Real.log (spanN (insert a s) : ℝ) =
              loss a * (wt s * Real.log (spanN s : ℝ)) +
                (loss a * Real.log (a : ℝ)) * wt s := by
        intro s hs
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        have hs_good : Good s := hU'.mono (Finset.mem_powerset.mp hs)
        have hwt : wt (insert a s) = loss a * wt s := by
          unfold wt
          exact Finset.prod_insert has
        have hspan : (spanN (insert a s) : ℝ) = (a : ℝ) * (spanN s : ℝ) := by
          unfold spanN
          rw [Finset.prod_insert has, Nat.cast_mul]
        have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_good.1.ne_zero
        have hs_ne : (spanN s : ℝ) ≠ 0 := by exact_mod_cast hs_good.pos.ne'
        rw [hwt, hspan, Real.log_mul ha_ne hs_ne]
        ring
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← total_eq_sum]
    have htot_ins : total (insert a U) = (1 + loss a) * total U := by
      unfold total
      exact Finset.prod_insert ha
    have h1 :
        ∑ s ∈ (insert a U).powerset, wt s * Real.log (spanN s : ℝ) =
          (1 + loss a) * (∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)) +
            (loss a * Real.log (a : ℝ)) * total U := by
      rw [Finset.sum_powerset_insert ha, hterm]
      ring
    have h2 :
        (1 + loss a) * (∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)) ≤
          total (insert a U) * ∑ p ∈ U, loss p * Real.log (p : ℝ) := by
      rw [htot_ins, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hU') (by linarith)
    have h3 :
        (loss a * Real.log (a : ℝ)) * total U ≤
          total (insert a U) * (loss a * Real.log (a : ℝ)) := by
      rw [htot_ins, mul_comm (loss a * Real.log (a : ℝ))]
      have htot_nn : 0 ≤ total U := total_nonneg hU'
      have hle : total U ≤ (1 + loss a) * total U := by nlinarith
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg (le_of_lt hloss_pos) hlog_a)
    rw [h1, Finset.sum_insert ha, mul_add]
    linarith

private lemma loss_le_div {p : ℕ} (hp : 5 ≤ p) : loss p ≤ 8 / (p : ℝ) := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold loss
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma sum_pool_le (x : ℕ) :
    ∑ p ∈ pool x, loss p * Real.log (p : ℝ) ≤ 32 * (x : ℝ) * Real.log 2 := by
  have h1 :
      ∑ p ∈ pool x, loss p * Real.log (p : ℝ) ≤
        ∑ p ∈ pool x, 8 * (Real.log (p : ℝ) / (p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp5 : 5 ≤ p := (good_pool x p hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := by
      apply Real.log_nonneg
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    have hle : loss p * Real.log (p : ℝ) ≤ (8 / (p : ℝ)) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right (loss_le_div hp5) hlog_nn
    linarith [show (8 / (p : ℝ)) * Real.log (p : ℝ) = 8 * (Real.log (p : ℝ) / (p : ℝ)) by ring]
  have hsub : pool x ⊆ (2 ^ x : ℕ).primesLE := by
    intro p hp
    have hbp := (Finset.mem_filter.mp hp).1
    obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hbp
    exact Nat.mem_primesLE.mpr ⟨le_of_lt hlt, hprime⟩
  have h2 :
      ∑ p ∈ pool x, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (2 ^ x : ℕ).primesLE, Real.log (p : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hprime : Nat.Prime p := (Nat.mem_primesLE.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
    exact div_nonneg (Real.log_nonneg hp1) (by linarith)
  have h3 : ∑ p ∈ (2 ^ x : ℕ).primesLE, Real.log (p : ℝ) / (p : ℝ) ≤ 4 * (x : ℝ) * Real.log 2 :=
    prime_bound x
  rw [← Finset.mul_sum] at h1
  linarith

lemma tail {x : ℕ} (hx : 2 ≤ x) :
    total (pool x) ≤ 2 * mass (pool x) (2 ^ (64 * x)) := by
  set U := pool x
  set D := 2 ^ (64 * x)
  have hU : Good U := good_pool x
  set R := ∑ s ∈ U.powerset.filter (fun s => ¬ spanN s ≤ D), wt s
  have hsplit : total U = mass U D + R := by
    rw [total_eq_sum]
    exact (Finset.sum_filter_add_sum_filter_not U.powerset (fun s => spanN s ≤ D) wt).symm
  have hlogD : Real.log (D : ℝ) = 64 * (x : ℝ) * Real.log 2 := by
    have hDcast : (D : ℝ) = (2 : ℝ) ^ (64 * x) := by
      simp [D]
    rw [hDcast, Real.log_pow]
    push_cast
    ring
  have hR1 :
      R * (64 * (x : ℝ) * Real.log 2) ≤
        ∑ s ∈ U.powerset.filter (fun s => ¬ spanN s ≤ D), wt s * Real.log (spanN s : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨hsp, hnot⟩ := Finset.mem_filter.mp hs
    have hDlt : D < spanN s := lt_of_not_ge hnot
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      have : 0 < D := Nat.pow_pos (by norm_num)
      exact_mod_cast this
    have hDle : (D : ℝ) ≤ (spanN s : ℝ) := by exact_mod_cast le_of_lt hDlt
    have hlog_le : 64 * (x : ℝ) * Real.log 2 ≤ Real.log (spanN s : ℝ) := by
      rw [← hlogD]
      exact Real.log_le_log hDpos hDle
    have hwpos : 0 ≤ wt s := le_of_lt (hU.mono (Finset.mem_powerset.mp hsp)).wpos
    exact mul_le_mul_of_nonneg_left hlog_le hwpos
  have hR2 :
      ∑ s ∈ U.powerset.filter (fun s => ¬ spanN s ≤ D), wt s * Real.log (spanN s : ℝ) ≤
        ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro s hs _
    have hs_good : Good s := hU.mono (Finset.mem_powerset.mp hs)
    have hspan1 : (1 : ℝ) ≤ (spanN s : ℝ) := by exact_mod_cast hs_good.pos
    exact mul_nonneg (le_of_lt hs_good.wpos) (Real.log_nonneg hspan1)
  have hR3 :
      ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ) ≤
        total U * (32 * (x : ℝ) * Real.log 2) := by
    calc
      ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)
          ≤ total U * ∑ p ∈ U, loss p * Real.log (p : ℝ) := sum_wt_log_le hU
      _ ≤ total U * (32 * (x : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left (sum_pool_le x) (total_nonneg hU)
  have hpos_fac : 0 < 32 * (x : ℝ) * Real.log 2 := by
    have hx' : (0 : ℝ) < (x : ℝ) := by
      have : 0 < x := by omega
      exact_mod_cast this
    have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    positivity
  have h2R : 2 * R ≤ total U := by
    have hmul : (2 * R) * (32 * (x : ℝ) * Real.log 2) ≤
        total U * (32 * (x : ℝ) * Real.log 2) := by
      linarith
    exact le_of_mul_le_mul_right hmul hpos_fac
  linarith

lemma square_budget {U : Finset ℕ} (h : Good U) (D N : ℕ) :
    (∑ n ∈ range N, (∑ s ∈ blocks U D, test s n)^2) ≤
      (N : ℝ) * mass U D + (D : ℝ)^6 := by
  let B := blocks U D
  have hB : (B.card : ℝ) ≤ D := by exact_mod_cast h.count D
  calc
    _ = ∑ s ∈ B, ∑ t ∈ B, ∑ n ∈ range N, test s n * test t n := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ s ∈ B, ∑ t ∈ B, ((N : ℝ) * (if s = t then wt s else 0) + (D : ℝ)^4) := by
      refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
      exact corr (h.block hs) (h.block ht) (mem_filter.mp hs).2 (mem_filter.mp ht).2 N
    _ = (N : ℝ) * mass U D + (B.card : ℝ)^2 * (D : ℝ)^4 := by
      have row : ∀ s ∈ B, (∑ t ∈ B, ((N : ℝ) * (if s = t then wt s else 0) + (D : ℝ)^4)) =
          (N:ℝ) * wt s + B.card * (D:ℝ)^4 := by
        intro s hs
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos hs, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl row, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      simp only [mass, B]
      ring
    _ ≤ _ := by
      rw [show (D : ℝ)^6 = (D:ℝ)^2 * (D:ℝ)^4 by ring]
      gcongr

def triples (k : ℕ) := (Ico (2^k) (2^(k+1))).filter fun n : ℕ =>
    (n.Prime ∧ (2*n+1).Prime) ∧ (2*n+3).Prime

lemma at_triple {x k n D : ℕ} (hx : x ≤ k) (hn : n ∈ triples k) :
    (∑ s ∈ blocks (pool x) D, test s n) = mass (pool x) D := by
  obtain ⟨hb, ht⟩ := mem_filter.mp hn
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
  have hu := mem_powerset.mp (mem_filter.mp hs).1 hp
  have h := good_pool x p hu
  have h1 : p < 2 ^ x := (Nat.mem_primesBelow.mp (mem_filter.mp hu).1).1
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) hx
  have h3 := (mem_Ico.mp hb).1
  exact if_neg (no_mark h.1 h.2 (h1.trans_le (h2.trans h3)) ht)

lemma apply_budget {x k D : ℕ} (hx : x ≤ k) (hD : 1 ≤ D) (hr : D ^ 6 ≤ 2 ^ k) :
    ((triples k).card : ℝ) * mass (pool x) D ≤ 3 * 2^k := by
  let G := mass (pool x) D
  have hG : 1 ≤ G := (good_pool x).one hD
  have hs : triples k ⊆ range (2^(k+1)) :=
    fun _ hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
  have hrr : (D : ℝ)^6 ≤ 2^k := by exact_mod_cast hr
  apply le_of_mul_le_mul_right _ (show 0 < G from lt_of_lt_of_le zero_lt_one hG)
  calc
    _ = ∑ _ ∈ triples k, G^2 := by rw [sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ = ∑ n ∈ triples k, (∑ s ∈ blocks (pool x) D, test s n)^2 :=
      sum_congr rfl fun n hn => by rw [at_triple hx hn]
    _ ≤ ∑ n ∈ range (2^(k+1)), (∑ s ∈ blocks (pool x) D, test s n)^2 :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      refine (square_budget (good_pool x) D _).trans ?_
      push_cast
      rw [pow_succ]
      change 2^k * 2 * G + (D:ℝ)^6 ≤ _
      linarith [mul_le_mul_of_nonneg_left hG (show (0:ℝ) ≤ 2^k by positivity)]

lemma dyadic_bound {k : ℕ} (hk : 1024 ≤ k) :
    k ^ 3 * (triples k).card ≤ (6 * 6144^3) * 2 ^ k := by
  let x := k / 512
  have hx : 2 ≤ x := by unfold x; omega
  have hL : k ≤ 1024 * x := by unfold x; omega
  have hpow : (2^(64*x))^6 ≤ 2^k := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold x; omega)
  have hm := apply_budget (show x ≤ k by unfold x; omega) (show 1 ≤ 2^(64*x) from Nat.one_le_pow _ _ (by decide)) hpow
  have hb : (k : ℝ) ≤ 6144 * ((x:ℝ) * Real.log 2 / 3) := by
    have hL' : (k:ℝ) ≤ 1024 * x := by exact_mod_cast hL
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg x)]
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hb 3
  rw [mul_pow] at h1
  have h2 := (cube hx).trans (tail hx)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (k:ℝ)^3 * (triples k).card ≤ (6 * 6144^3 : ℝ) * 2^k := by
    refine (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (6144:ℝ)^3 by positivity)]
  exact_mod_cast h4

end
end TripleTest

theorem OMA.solution : OMA.R_oeis_a281022_R1.H2 := by
  exact ⟨6 * 6144^3, 1024, fun _ hk => TripleTest.dyadic_bound hk⟩
