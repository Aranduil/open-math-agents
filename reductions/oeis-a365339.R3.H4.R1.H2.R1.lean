import OMAReductions.R_oeis_a365339_R3_H4_R1

-- Reduction oeis-a365339.R3.H4.R1.H2.R1 of step oeis-a365339.R3.H4.R1.H2
-- Credit: @cubeysoft

namespace OMA.R_oeis_a365339_R3_H4_R1_H2_R1

/- Ordered prime-pair counting follows the sigma/image strategy used by
   @DanielZagaynov in reductions/oeis-a357741.R1.lean, lines 31–104.
   The width cutoff and the totient estimate here concern A365339. -/
open Finset OMA.R_oeis_a365339_R3_H4_R1

/-- A lower estimate for primes in a short interval. -/
def H1 : Prop := ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
  4*(p-1) < (N-p)^2 → (N-p+1)^3 < p^2 →
  6*(N-p) ≤ 5 * Nat.log 2 p * (Nat.primeCounting N - Nat.primeCounting p)

/-- An upper estimate for ordered prime pairs in a truncated hyperbolic strip.
Both bounds are sufficient estimates. No distribution result is assumed here
outside these two hypotheses. Natural subtraction counts an empty window as zero. -/
def H2 : Prop := ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
  4*(p-1) < (N-p)^2 → (N-p+1)^3 < p^2 →
  5 * Nat.log 2 p *
    (∑ a ∈ (Ioc (p/(N-p+1)) N.sqrt).filter Nat.Prime,
      (Nat.primeCounting (min (N-p+1) (N/a)) - Nat.primeCounting (max (a-1) (p/a)))) ≤
    6*(N-p)

lemma count_window (l u : ℕ) :
    ((Ioc l u).filter Nat.Prime).card = Nat.primeCounting u - Nat.primeCounting l := by
  rcases le_total l u with h|h
  · have sub : Nat.primesLE l ⊆ Nat.primesLE u := by
      intro q hq
      obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hq
      exact Nat.mem_primesLE.mpr ⟨hl.trans h, hp⟩
    have eq : (Ioc l u).filter Nat.Prime = Nat.primesLE u \ Nat.primesLE l := by
      ext q
      simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
      grind
    rw [eq, card_sdiff_of_subset sub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · rw [Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h), card_eq_zero]
    ext q
    simp only [mem_filter, mem_Ioc, notMem_empty, iff_false]
    omega

lemma budget (p N : ℕ) (C : Finset ℕ) (sub : C ⊆ Ioc p N)
    (factor : ∀ n ∈ C, ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b)
    (floor : ∀ n ∈ C, p ≤ n.totient + 1) :
    C.card ≤ ∑ a ∈ (Ioc (p/(N-p+1)) N.sqrt).filter Nat.Prime,
      (Nat.primeCounting (min (N-p+1) (N/a)) - Nat.primeCounting (max (a-1) (p/a))) := by
  let P := (Ioc (p/(N-p+1)) N.sqrt).filter Nat.Prime
  let B := fun a : ℕ => (Ioc (max (a-1) (p/a)) (min (N-p+1) (N/a))).filter Nat.Prime
  let value : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1*z.2
  have cover : C ⊆ (P.sigma B).image value := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (sub hn)
    have hf := floor n hn
    have ordered (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b)
        (he : n = a*b) : n ∈ (P.sigma B).image value := by
      subst n
      have hd := prime_factor_deficit ha b
      have hw : b ≤ N-p+1 := by omega
      have h₁ : p/(N-p+1) < a :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < N-p+1)).mpr
          (hlo.trans_le (Nat.mul_le_mul_left a hw))
      have h₂ : a ≤ N.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab).trans hhi)
      have h₃ : p/a < b := (Nat.div_lt_iff_lt_mul ha.pos).mpr (by rwa [mul_comm b a])
      have h₄ : b ≤ N/a := (Nat.le_div_iff_mul_le ha.pos).mpr (by rwa [mul_comm b a])
      have hpos := ha.pos
      refine mem_image.mpr ⟨⟨a,b⟩, mem_sigma.mpr ⟨?_,?_⟩, rfl⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,ha⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨max_lt (show a-1 < b by omega) h₃,le_min hw h₄⟩,hb⟩
    obtain ⟨a,b,ha,hb,he⟩ := factor n hn
    rcases le_total a b with hab|hab
    · exact ordered a b ha hb hab he
    · exact ordered b a hb ha hab (he.trans (mul_comm a b))
  calc
    C.card ≤ ((P.sigma B).image value).card := card_le_card cover
    _ ≤ (P.sigma B).card := card_image_le
    _ = ∑ a ∈ P, (B a).card := card_sigma P B
    _ = _ := sum_congr rfl fun a _ => count_window _ _

theorem sufficient (h : ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
    4*(p-1) < (N-p)^2 → (N-p+1)^3 < p^2 →
    (∑ a ∈ (Ioc (p/(N-p+1)) N.sqrt).filter Nat.Prime,
      (Nat.primeCounting (min (N-p+1) (N/a)) - Nat.primeCounting (max (a-1) (p/a)))) ≤
    Nat.primeCounting N - Nat.primeCounting p) : OMA.R_oeis_a365339_R3_H4_R1.H2 := by
  intro p N hp hlt hN hs hc C t sub _ pair floor _ _
  have factor : ∀ n ∈ C, ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b := by
    intro n hn
    obtain ⟨a,b,ha,hb,he,_⟩ := pair n hn
    exact ⟨a,b,ha,hb,he⟩
  have hf : ∀ n ∈ C, p ≤ n.totient + 1 := by
    intro n hn
    obtain ⟨a,b,ha,hb,he,ht⟩ := pair n hn
    have hscore : n.totient = t n := by rw [ht, he, pair_score ha hb]
    rw [hscore]
    exact floor n hn
  have bound := (budget p N C sub factor hf).trans (h p N hp hlt hN hs hc)
  have mono := Nat.monotone_primeCounting hlt.le
  omega

theorem main : H1 → H2 → OMA.R_oeis_a365339_R3_H4_R1.H2 := by
  intro primes pairs
  apply sufficient
  intro p N hp hlt hN hs hc
  have hk : 0 < 5 * Nat.log 2 p :=
    Nat.mul_pos (by decide) (Nat.log_pos (by decide) (by omega))
  exact Nat.le_of_mul_le_mul_left
    ((pairs p N hp hlt hN hs hc).trans (primes p N hp hlt hN hs hc)) hk

end OMA.R_oeis_a365339_R3_H4_R1_H2_R1
