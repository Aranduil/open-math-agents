import OMAReductions.R_oeis_a238577_R2

-- Reduction oeis-a238577.R2.H1.R1 of step oeis-a238577.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a238577_R2_H1_R1

open OMA.S_oeis_a238577 Finset

/-
For M = p(n) q(k) r(k) + 1, write d for the least prime factor.
For 2 ≤ k ≤ n, discard entries with d^3 ≤ M. The number remaining, rounded up to
an even number, is T. Use two cutoffs on either side of M^(2/5).

The lower cutoff is max(M^(5/14), (M^2/n^3)^(1/5)).
The upper cutoff is min(M^(12/25), (n^6 M^2)^(1/5)).
The powers 5/14 and 12/25 keep the cutoffs strictly between the
cube root and the square root even for small M. For each cutoff
a survivor has no divisor between 2 and that cutoff. Count a
survivor at both cutoffs twice. The proposed lower estimate asks
for more than T hits.

For the upper estimate sum over a prime d and a cofactor e in
the region d ≤ e, de ≤ M(n). The congruence de ≡ 1 mod p(n) and
membership of the quotient in the coefficient set specify the
products to count. For the lower cutoff count prime e. For the
upper one use the weaker condition that e has no divisor between
2 and e^(2/5). This also counts some triples of prime factors.
The proposed upper estimate allows at most T - 2 hits in total.

The two estimates are conjectural. Neither sieve alone needs
prime entries. For instance, in the general lemma take n = 4 and
A = 2. The product list 9, 25, 49 passes the lower test with six hits.
The list 115, 301, 1243 passes the upper test with zero hits. Each
list has three survivors of the first sieve and T = 4.

I tested the cutoffs numerically on every eligible n through 384.
Both inequalities are sharp in this sample. At n = 121 we have
T = 4, five hits above the cutoffs and two product hits, including
one with composite cofactor. I chose the parameters using finite
experiments, then tested 316 through 384 separately. The proof
uses no table. Its injection gives S ≤ 2 a(n) + B, where S is
the total survivor count and B is the product count. The bounds
B + 2 ≤ T < S force 2 a(n) ≥ 3.
-/

/-- Lower bound for the two truncated sieves. Both stop below the square root.
Equivalently, compare survivors of the upper cutoff with losses between
the cube root and the lower cutoff, allowing for the rounding in T. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≠ 5 → n ≠ 20 →
    let M (k : ℕ) := pt n * q k * r k + 1
    let R := (Icc 2 n).filter fun k => M k < (M k).minFac ^ 3
    let T := 2 * ((R.card + 1) / 2)
    let L (m d : ℕ) := m^5 < d^14 ∧ m^2 < n^3 * d^5
    let U (m d : ℕ) := m^12 < d^25 ∨ n^6 * m^2 < d^5
    T < (R.filter fun k => L (M k) (M k).minFac).card +
        (R.filter fun k => U (M k) (M k).minFac).card

/-- Upper bound for two sums over ordered factors. For each d, the congruence
restricts e to a single class modulo pt n. The second sum allows composite e. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≠ 5 → n ≠ 20 →
    let M (k : ℕ) := pt n * q k * r k + 1
    let R := (Icc 2 n).filter fun k => M k < (M k).minFac ^ 3
    let T := 2 * ((R.card + 1) / 2)
    let b := (Icc 2 n).image fun k => q k * r k
    let D := (Icc 2 (M n).sqrt).filter fun d => d.Prime ∧ d.Coprime (pt n)
    let E (d : ℕ) := (Icc d (M n / d)).filter fun e =>
      pt n ∣ d * e - 1 ∧ (d * e - 1) / pt n ∈ b
    (∑ d ∈ D, ((E d).filter fun e =>
      e.Prime ∧ (d * e)^5 < d^14 ∧ (d * e)^2 < n^3 * d^5).card) +
    (∑ d ∈ D, ((E d).filter fun e =>
      e^2 < e.minFac^5 ∧ ((d * e)^12 < d^25 ∨ n^6 * (d * e)^2 < d^5)).card) +
    2 ≤ T

lemma pt_pos' (n : ℕ) : 0 < pt n :=
  Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete n⟩

lemma q_pos' {k : ℕ} (hk : 2 ≤ k) : 0 < q k := by
  let u : Nat.Partition k := ⟨{k}, by simp; omega, by simp⟩
  apply Finset.card_pos.mpr
  exact ⟨u, by simp [Nat.Partition.distincts, u]⟩

lemma r_pos' {k : ℕ} (hk : 2 ≤ k) : 0 < r k := by
  let u : Nat.Partition k :=
    ⟨Multiset.replicate k 1, by simp [Multiset.mem_replicate], by simp⟩
  apply Nat.sub_pos_of_lt
  unfold q pt
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine ⟨subset_univ _, fun h => ?_⟩
  have hu := h (mem_univ u)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [Nat.Partition.distincts, u, Multiset.replicate_add,
    Multiset.replicate_succ] at hu

lemma candidate_gt_one (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    1 < pt n * q k * r k + 1 := by
  have := Nat.mul_pos (Nat.mul_pos (pt_pos' n) (q_pos' hk)) (r_pos' hk)
  omega

open Nat.Partition

/-- Use the odd-part description of q. Inserting a one preserves both
odd-part partitions and partitions with repetitions. A singleton three
and the partition 1 + 1 + (k - 1) witness the respective strict steps. -/
lemma grow (k : ℕ) :
    q k ≤ q (k + 1) ∧ r k ≤ r (k + 1) ∧
    (k = 2 → q k < q (k + 1)) ∧ (3 ≤ k → r k < r (k + 1)) := by
  let f : Nat.Partition k → Nat.Partition (k + 1) := fun p =>
    ⟨1 ::ₘ p.parts, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | h
      · exact Nat.one_pos
      · exact p.parts_pos h, by simp [p.parts_sum, Nat.add_comm]⟩
  have inj : Function.Injective f := by
    intro p t h
    have h' := congrArg Nat.Partition.parts h
    simp [f] at h'
    exact Nat.Partition.ext h'
  have qo (n : ℕ) : q n = (odds n).card := (card_odds_eq_card_distincts n).symm
  let rep (n : ℕ) := (univ : Finset (Nat.Partition n)) \ distincts n
  have rr (n : ℕ) : r n = (rep n).card := by
    simp only [rep, card_sdiff_of_subset (subset_univ _), q, pt, r, card_univ]
  have fq : (odds k).image f ⊆ odds (k + 1) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    simp [odds, restricted, f] at hp ⊢
    exact hp
  have fr : (rep k).image f ⊆ rep (k + 1) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    simp [rep, distincts, f] at hp ⊢
    exact fun _ => hp
  rw [qo, qo, rr, rr, ← card_image_of_injective (odds k) inj,
    ← card_image_of_injective (rep k) inj]
  refine ⟨card_le_card fq, card_le_card fr, ?_, ?_⟩
  · intro hk
    apply card_lt_card
    refine ⟨fq, fun h => ?_⟩
    let t : Nat.Partition (k + 1) := ⟨{3}, by simp, by simp; omega⟩
    have ht : t ∈ odds (k + 1) := by
      simp [t, odds, restricted]
      exact ⟨1, rfl⟩
    obtain ⟨p,_,hp⟩ := mem_image.mp (h ht)
    have hi : 1 ∈ (f p).parts := by simp [f]
    rw [hp] at hi
    simp [t] at hi
  · intro hk
    apply card_lt_card
    refine ⟨fr, fun h => ?_⟩
    let t : Nat.Partition (k + 1) :=
      ⟨1 ::ₘ 1 ::ₘ {k - 1}, by simp; omega, by simp; omega⟩
    have ht : t ∈ rep (k + 1) := by simp [rep,t,distincts]
    obtain ⟨p,hp,he⟩ := mem_image.mp (h ht)
    have he' := congrArg Nat.Partition.parts he
    simp [f, t] at he'
    simp [rep, distincts, he'] at hp
    omega

lemma candidate_increasing (n : ℕ) {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) :
    pt n * q i * r i + 1 < pt n * q j * r j + 1 := by
  have hs (k : ℕ) (hk : 2 ≤ k) : q k * r k < q (k + 1) * r (k + 1) := by
    obtain ⟨hq,hr,sq,sr⟩ := grow k
    by_cases h : k = 2
    · exact Nat.mul_lt_mul_of_lt_of_le (sq h) hr (r_pos' (by omega))
    · calc
        _ ≤ q (k + 1) * r k := Nat.mul_le_mul_right _ hq
        _ < _ := Nat.mul_lt_mul_of_pos_left (sr (by omega)) (q_pos' (by omega))
  rw [Nat.mul_assoc, Nat.mul_assoc (pt n) (q j)]
  apply Nat.add_lt_add_right
  apply Nat.mul_lt_mul_of_pos_left _ (pt_pos' n)
  change i+1 ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => exact hs i hi
  | succ j hj ih => exact ih.trans (hs j (by omega))

/-- Three prime factors above the cube root cannot fit. -/
lemma rough_bad_factor {m : ℕ} (hm : 1 < m) (h : m < m.minFac ^ 3)
    (hc : ¬m.Prime) :
    ∃ d e : ℕ, d.Prime ∧ e.Prime ∧ d ≤ e ∧ d * e = m ∧ e < d ^ 2 ∧ m.minFac = d := by
  let d := m.minFac
  let e := m / d
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have heq : d * e = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hde : d ≤ e := Nat.minFac_le_div (by omega) hc
  have hu : e < d ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    rw [heq, ← pow_succ']
    exact h
  refine ⟨d, e, hd, ?_, hde, heq, hu, rfl⟩
  have hep : 1 < e := hd.one_lt.trans_le hde
  by_contra hne
  have hf : e.minFac ∣ m := (Nat.minFac_dvd e).trans (heq ▸ Nat.dvd_mul_left e d)
  have hdf : d ≤ e.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : e ≠ 1)).two_le hf
  exact (not_le_of_gt hu) ((Nat.pow_le_pow_left hdf 2).trans
    (Nat.minFac_sq_le_self (by omega) hne))

/-- Inject composite survivors into ordered factor pairs. P specifies a
cutoff and Q is any condition satisfied by all prime cofactors. -/
lemma product_bound (n A : ℕ) (g h : ℕ → ℕ) (ha : 0 < A)
    (gt : ∀ k, 2 ≤ k → 1 < A * g k * h k + 1)
    (inc : ∀ {i j : ℕ}, 2 ≤ i → i < j → A * g i * h i + 1 < A * g j * h j + 1)
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ e : ℕ, e.Prime → Q e) :
    let M (k : ℕ) := A * g k * h k + 1
    let R := (Icc 2 n).filter fun k => M k < (M k).minFac ^ 3
    let b := (Icc 2 n).image fun k => g k * h k
    let D := (Icc 2 (M n).sqrt).filter fun d => d.Prime ∧ d.Coprime A
    let E (d : ℕ) := (Icc d (M n / d)).filter fun e =>
      A ∣ d * e - 1 ∧ (d * e - 1) / A ∈ b
    (R.filter fun k => P (M k) (M k).minFac).card ≤
      ((Icc 1 n).filter fun k => (M k).Prime).card +
        ∑ d ∈ D, ((E d).filter fun e => Q e ∧ P (d * e) d).card := by
  intro M R b D E
  let W := R.filter fun k => P (M k) (M k).minFac
  let C := W.filter fun k => ¬ (M k).Prime
  have rangeC {k : ℕ} (hk : k ∈ C) : 2 ≤ k ∧ k ≤ n :=
    mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
  have cardPr : (W.filter fun k => (M k).Prime).card ≤
      ((Icc 1 n).filter fun k => (M k).Prime).card := by
    apply card_le_card
    intro k hk
    obtain ⟨h, hpr⟩ := mem_filter.mp hk
    obtain ⟨h₂,hₙ⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hₙ⟩,hpr⟩
  refine (card_filter_add_card_filter_not (s := W) (fun k => (M k).Prime)).symm.le.trans
    (Nat.add_le_add cardPr ?_)
  rw [← card_sigma]
  let F (k : ℕ) : Σ _ : ℕ, ℕ := ⟨(M k).minFac, M k / (M k).minFac⟩
  have mulF (k : ℕ) : (F k).1 * (F k).2 = M k :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  apply card_le_card_of_injOn F
  · intro k hk
    change k ∈ C at hk
    obtain ⟨h₂,hₙ⟩ := rangeC hk
    obtain ⟨hw,hc⟩ := mem_filter.mp hk
    obtain ⟨hr,hp⟩ := mem_filter.mp hw
    have hm : 1 < M k := gt k h₂
    have hrough : M k < (M k).minFac ^ 3 := (mem_filter.mp hr).2
    obtain ⟨d,e,hd,he,hde,hprod,hu,hdm⟩ :=
      rough_bad_factor (m := M k) hm hrough hc
    have hf : F k = ⟨d,e⟩ := by
      unfold F
      rw [hdm, ← hprod, Nat.mul_div_cancel_left _ hd.pos]
    have hmax : d * e ≤ M n := by
      rw [hprod]
      rcases hₙ.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (inc h₂ h).le
    have hbase : d * e - 1 = A * (g k * h k) := by
      rw [hprod]
      simp only [M, Nat.add_sub_cancel, Nat.mul_assoc]
    have hcop : (M k).Coprime A :=
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).of_dvd_right
        (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)
    rw [hf]
    apply mem_sigma.mpr
    constructor
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.two_le, Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_left d hde).trans hmax)⟩, hd,
          hcop.of_dvd_left (by rw [← hprod]; exact Nat.dvd_mul_right _ _)⟩
    · apply mem_filter.mpr
      change e ∈ E d ∧ Q e ∧ P (d * e) d
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hde, ?_⟩, ?_, ?_⟩, hQ _ he, ?_⟩
      · exact (Nat.le_div_iff_mul_le hd.pos).mpr ((Nat.mul_comm e d).le.trans hmax)
      · rw [hbase]
        exact Nat.dvd_mul_right _ _
      · rw [hbase, Nat.mul_div_cancel_left _ ha]
        exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨h₂,hₙ⟩,rfl⟩
      · rw [hprod, ← hdm]
        exact hp
  · intro i hi j hj hij
    have he : M i = M j := by rw [← mulF i, ← mulF j, hij]
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((inc (rangeC hi).1 h).ne he)
    · exact h
    · exact False.elim ((inc (rangeC hj).1 h).ne he.symm)

theorem main : H1 → H2 → OMA.R_oeis_a238577_R2.H1 := by
  intro h₁ h₂ n hn n2 n3 n5 n20
  have h4 : 4 ≤ n := by omega
  have l := h₁ n h4 n5 n20
  have u := h₂ n h4 n5 n20
  have hl := product_bound n (pt n) q r (pt_pos' n)
    (fun k hk => candidate_gt_one n hk) (fun {i j} => candidate_increasing n (i := i) (j := j))
    (fun m d => m^5 < d^14 ∧ m^2 < n^3 * d^5) Nat.Prime (fun _ h => h)
  have hu := product_bound n (pt n) q r (pt_pos' n)
    (fun k hk => candidate_gt_one n hk) (fun {i j} => candidate_increasing n (i := i) (j := j))
    (fun m d => m^12 < d^25 ∨ n^6 * m^2 < d^5)
    (fun e => e^2 < e.minFac^5) (by
      intro e he
      rw [he.minFac_eq]
      exact Nat.pow_lt_pow_right he.one_lt (by decide))
  unfold a
  dsimp only at l u hl hu
  omega

end OMA.R_oeis_a238577_R2_H1_R1
