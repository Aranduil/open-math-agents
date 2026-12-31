import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1

-- Credit: @ywy0728qq-eng
/-
Choose one pair of sources for each repeated odd prime. Regard the sources
as vertices and the primes as distinct edge labels. Disjoint pairs, stars
with distinct neighbours, and parallel edges are three separate obstructions.
For parallel edges the product of the labels divides both a shifted prime
power and the gap between the powers. In particular we only need to bound
parallel families with an exponentially large gap.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let X := fun q : ℕ => q ^ n.factorization q
    ∀ T : Finset ℕ, ∀ a b : ℕ → ℕ,
      (∀ p ∈ T, p ∈ P.erase 2 ∧ a p ∈ P ∧ b p ∈ P ∧ a p ≠ b p ∧
        p ∣ 1 + X (a p) ∧ p ∣ 1 + X (b p)) →
      (∀ p ∈ T, ∀ t ∈ T, ∀ q, (q = a p ∨ q = b p) →
        (q = a t ∨ q = b t) → p = t) → T.card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let X := fun q : ℕ => q ^ n.factorization q
    ∀ q ∈ P, ∀ T : Finset ℕ, ∀ f : ℕ → ℕ,
      (∀ p ∈ T, p ∈ P.erase 2 ∧ f p ∈ P ∧ q ≠ f p ∧
        p ∣ 1 + X q ∧ p ∣ 1 + X (f p)) →
      Set.InjOn f ↑T → T.card ≤ B

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let X := fun q : ℕ => q ^ n.factorization q
    ∀ q ∈ P, ∀ r ∈ P, X q < X r → ∀ T : Finset ℕ,
      (∀ p ∈ T, p ∈ P.erase 2 ∧ p ∣ 1 + X q ∧ p ∣ X r - X q) →
      3^T.card ≤ min (1 + X q) (X r - X q) →
      2 * 3^T.card ≤ 1 + X r → T.card ≤ C

theorem fan {S : Finset ℕ} {E : ℕ → ℕ → Prop} {B C : ℕ}
    (hex : ∀ p ∈ S, ∃ r, E p r)
    (hb : ∀ T : Finset ℕ, T ⊆ S → ∀ f : ℕ → ℕ,
      (∀ p ∈ T, E p (f p)) → Set.InjOn f ↑T → T.card ≤ B)
    (hc : ∀ r : ℕ, ∀ T : Finset ℕ, T ⊆ S →
      (∀ p ∈ T, E p r) → T.card ≤ C) : S.card ≤ C*B := by
  classical
  choose! f hf using hex
  have hs : Set.SurjOn f (↑S) (↑(S.image f)) := by
    rw [coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨T, sub, inj, eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have bound : (S.image f).card ≤ B := by
    rw [← eq, card_image_of_injOn inj]
    exact hb T (fun _ h => sub h) f (fun p hp => hf p (sub hp)) inj
  refine (card_le_mul_card_image (f := f) S C ?_).trans (Nat.mul_le_mul_left C bound)
  intro r _
  apply hc r _ (filter_subset _ _)
  intro p hp
  obtain ⟨hp, h⟩ := mem_filter.mp hp
  rw [← h]
  exact hf p hp

theorem packing (S : Finset ℕ) (a b : ℕ → ℕ) (D : ℕ)
    (inc : ∀ q : ℕ, (S.filter (fun p => q = a p ∨ q = b p)).card ≤ D) :
    ∃ T ⊆ S, (∀ p ∈ T, ∀ t ∈ T, ∀ q, (q = a p ∨ q = b p) →
      (q = a t ∨ q = b t) → p = t) ∧ S.card ≤ T.card * (D+D) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨u, hu⟩ := h
      let star := fun q => S.filter (fun p => q = a p ∨ q = b p)
      let X := star (a u) ∪ star (b u)
      have ux : u ∈ X := mem_union_left _ (mem_filter.mpr ⟨hu, Or.inl rfl⟩)
      have xc : X.card ≤ D+D :=
        (card_union_le _ _).trans (Nat.add_le_add (inc _) (inc _))
      have sm : S \ X ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨u, hu, fun m => (mem_sdiff.mp m).2 ux⟩
      have cap (q : ℕ) : ((S \ X).filter (fun p => q = a p ∨ q = b p)).card ≤ D := by
        apply le_trans _ (inc q)
        exact card_le_card (filter_subset_filter _ sdiff_subset)
      obtain ⟨T, ts, pack, bound⟩ := ih _ sm cap
      have sub : T ⊆ S := Subset.trans ts sdiff_subset
      have ut : u ∉ T := fun m => (mem_sdiff.mp (ts m)).2 ux
      have away (p) (hp : p ∈ T) (q) (hq : q = a u ∨ q = b u)
          (hit : q = a p ∨ q = b p) : False := by
        apply (mem_sdiff.mp (ts hp)).2
        rcases hq with rfl|rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨sub hp, hit⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨sub hp, hit⟩)
      refine ⟨insert u T, insert_subset hu sub, ?_, ?_⟩
      · intro p hp t ht q x y
        rcases mem_insert.mp hp with ep|ip <;> rcases mem_insert.mp ht with et|it
        · exact ep.trans et.symm
        · subst p
          exact (away _ it q x y).elim
        · subst t
          exact (away _ ip q y x).elim
        · exact pack p ip t it q x y
      · rw [card_insert_of_notMem ut, Nat.add_mul, one_mul]
        exact card_le_card_sdiff_add_card.trans (Nat.add_le_add bound xc)
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      simp [not_nonempty_iff_eq_empty.mp h]

theorem odd_product {T : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (h : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∣ m) : 3^T.card ≤ m := by
  have sub : T ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(h p hp).1, (h p hp).2.2, hm.ne'⟩
  calc
    3^T.card = ∏ _p ∈ T, (3 : ℕ) := by simp
    _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' (by
      intro p hp
      obtain ⟨pr, ne, _⟩ := h p hp
      have := pr.two_le
      omega)
    _ ≤ m := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans
      (Nat.prod_primeFactors_dvd m))

theorem blocks_ne {n q r : ℕ} (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (ne : q ≠ r) : q ^ n.factorization q ≠ r ^ n.factorization r := by
  intro he
  have qp := Nat.prime_of_mem_primeFactors hq
  have rp := Nat.prime_of_mem_primeFactors hr
  have h : q ∣ r ^ n.factorization r := by
    rw [← he]
    exact dvd_pow_self q (qp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)).ne'
  exact ne ((Nat.prime_dvd_prime_iff_eq qp rp).mp (qp.dvd_of_dvd_pow h))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨A * (C*B + C*B), ?_⟩
  intro n hn four
  let P := n.primeFactors
  let X := fun q : ℕ => q ^ n.factorization q
  let S := (P.erase 2).filter (fun p =>
    ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ p ∣ 1 + X q ∧ p ∣ 1 + X r)
  have parallel (q : ℕ) (hq : q ∈ P) (r : ℕ) (hr : r ∈ P) (lt : X q < X r)
      (T : Finset ℕ) (div : ∀ p ∈ T, p ∈ P.erase 2 ∧ p ∣ 1 + X q ∧ p ∣ 1 + X r) :
      T.card ≤ C := by
    have gap (p) (hp : p ∈ T) : p ∣ X r - X q := by
      rw [show X r - X q = (1 + X r) - (1 + X q) by omega]
      exact Nat.dvd_sub (div p hp).2.2 (div p hp).2.1
    have prime (p) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := by
      obtain ⟨ne, mem⟩ := mem_erase.mp (div p hp).1
      exact ⟨Nat.prime_of_mem_primeFactors mem, ne⟩
    have l : 3^T.card ≤ 1 + X q := odd_product (by omega)
      (fun p hp => ⟨(prime p hp).1, (prime p hp).2, (div p hp).2.1⟩)
    have d : 3^T.card ≤ X r - X q := odd_product (by omega)
      (fun p hp => ⟨(prime p hp).1, (prime p hp).2, gap p hp⟩)
    exact hc n hn four q hq r hr lt T (fun p hp =>
      ⟨(div p hp).1, (div p hp).2.1, gap p hp⟩) (le_min l d) (by change 2 * 3^T.card ≤ 1 + X r; omega)
  have pairs (p) (hp : p ∈ S) : ∃ q r, q ∈ P ∧ r ∈ P ∧ q ≠ r ∧
      p ∣ 1 + X q ∧ p ∣ 1 + X r := by
    obtain ⟨q, hq, r, hr, h⟩ := (mem_filter.mp hp).2
    exact ⟨q, r, hq, hr, h⟩
  choose! a b pair using pairs
  have cap (q : ℕ) : (S.filter (fun p => q = a p ∨ q = b p)).card ≤ C*B := by
    let U := S.filter (fun p => q = a p ∨ q = b p)
    let E := fun p r => q ∈ P ∧ r ∈ P ∧ q ≠ r ∧ p ∣ 1 + X q ∧ p ∣ 1 + X r
    have lab (p) (hp : p ∈ U) : p ∈ P.erase 2 :=
      (mem_filter.mp (mem_filter.mp hp).1).1
    have ex (p) (hp : p ∈ U) : ∃ r, E p r := by
      obtain ⟨hs, eq⟩ := mem_filter.mp hp
      obtain ⟨x, y, ne, u, v⟩ := pair p hs
      rcases eq with e|e
      · exact ⟨b p, by unfold E; rw [e]; exact ⟨x, y, ne, u, v⟩⟩
      · exact ⟨a p, by unfold E; rw [e]; exact ⟨y, x, ne.symm, v, u⟩⟩
    apply fan ex
    · intro T sub f hf inj
      by_cases h : T.Nonempty
      · obtain ⟨p, hp⟩ := h
        exact hb n hn four q (hf p hp).1 T f
          (fun t ht => ⟨lab t (sub ht), (hf t ht).2⟩) inj
      · simp [not_nonempty_iff_eq_empty.mp h]
    · intro r T sub ht
      by_cases h : T.Nonempty
      · obtain ⟨p, hp⟩ := h
        obtain ⟨hq, hr, ne, _, _⟩ := ht p hp
        rcases lt_or_gt_of_ne (blocks_ne hq hr ne) with lt|gt
        · exact parallel q hq r hr lt T (fun t h =>
            ⟨lab t (sub h), (ht t h).2.2.2⟩)
        · exact parallel r hr q hq gt T (fun t h =>
            ⟨lab t (sub h), (ht t h).2.2.2.2, (ht t h).2.2.2.1⟩)
      · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨T, sub, free, size⟩ := packing S a b (C*B) cap
  have bound := ha n hn four T a b (fun p hp =>
    ⟨(mem_filter.mp (sub hp)).1, pair p (sub hp)⟩) free
  exact size.trans (Nat.mul_le_mul_right _ bound)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1
