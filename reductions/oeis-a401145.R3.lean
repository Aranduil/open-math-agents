import OMAStatements.S_oeis_a401145

-- Reduction oeis-a401145.R3
-- Credit: @TheBeems
-- The check at 2 follows R1 by @jarrettbranch.
namespace OMA.R_oeis_a401145_R3

private theorem coverPower {p e T : ℕ}
    (hp : p.Prime) (he : 2 ≤ e) (hb : p ^ e ≤ T ^ 2) :
    p ^ e ∈ (Finset.range (T + 1)).image (fun t : ℕ => t ^ 2) ∪
      (Finset.range (T + 1)).image (fun t : ℕ => t ^ 2 * t.minFac) := by
  let m := e / 2
  let t := p ^ m
  have hme : m * 2 ≤ e := by dsimp [m]; omega
  have hsq : t ^ 2 ≤ T ^ 2 := by
    change (p ^ m) ^ 2 ≤ T ^ 2
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos hme).trans hb
  have ht : t ≤ T := (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq
  have hmem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
  have hcases : e = m * 2 ∨ e = m * 2 + 1 := by dsimp [m]; omega
  rcases hcases with h | h
  · apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨t, hmem, ?_⟩
    change (p ^ m) ^ 2 = p ^ e
    rw [← pow_mul, ← h]
  · have hm0 : m ≠ 0 := by dsimp [m]; omega
    have ht1 : 1 < t := Nat.one_lt_pow hm0 hp.one_lt
    have hmf : t.minFac = p :=
      Nat.prime_eq_prime_of_dvd_pow
        (Nat.minFac_prime (ne_of_gt ht1)) hp
        (show t.minFac ∣ p ^ m from Nat.minFac_dvd t)
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨t, hmem, ?_⟩
    change t ^ 2 * t.minFac = p ^ e
    rw [hmf]
    change (p ^ m) ^ 2 * p = p ^ e
    rw [← pow_mul, ← pow_succ, ← h]

/-- A finite search for pairs below the counting regime. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 100000000 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧ Nat.Prime (n + a * b)

/-- Count distinct prime-power values without restricting exponents.
For instance try triples for odd n and triples augmented by 1 for even n.
The two images in the proof account for all proper powers up to T squared. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000 ≤ n →
    ∃ (T : ℕ) (S : Finset ℕ), 2 * (T + 1) < S.card ∧
      ∀ v ∈ S, v ≤ T ^ 2 ∧ (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ v = p ^ e) ∧
        ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ (∑ x ∈ s, x) = n ∧
          v = n + ∏ x ∈ s, x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401145.main := by
  intro small large n hn
  constructor
  · rintro ⟨s, hs, hsum, hp⟩ rfl
    have chk : ∀ t ∈ (Finset.Icc 1 2).powerset,
        ∑ x ∈ t, x = 2 → ¬ Nat.Prime (2 + ∏ x ∈ t, x) := by decide
    refine chk s ?_ hsum hp
    apply Finset.mem_powerset.mpr
    intro x hx
    exact Finset.mem_Icc.mpr ⟨hs x hx,
      hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le i) hx⟩
  · intro hne
    by_cases hone : n = 1
    · subst n
      exact ⟨{1}, by simp, by simp, by norm_num⟩
    by_cases h : n < 100000000
    · obtain ⟨a,b,ha,hab,hs,hp⟩ := small n (by omega) h
      refine ⟨{a,b}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        omega
      · simpa [hab.ne] using hs
      · simpa [hab.ne] using hp
    obtain ⟨T,S,hsize,hS⟩ := large n (by omega)
    let A := (Finset.range (T+1)).image (fun t : ℕ => t^2)
    let B := (Finset.range (T+1)).image (fun t : ℕ => t^2 * t.minFac)
    have hA : A.card ≤ T + 1 := Finset.card_image_le.trans (Finset.card_range _).le
    have hB : B.card ≤ T + 1 := Finset.card_image_le.trans (Finset.card_range _).le
    by_contra hnone
    have hsub : S ⊆ A ∪ B := by
      intro v hv
      obtain ⟨hle, ⟨p,e,hp,he,rfl⟩, s, hs, hsum, hv'⟩ := hS v hv
      by_cases he1 : e = 1
      · exfalso
        apply hnone
        refine ⟨s, hs, hsum, ?_⟩
        rw [← hv', he1, pow_one]
        exact hp
      exact coverPower hp (by omega : 2 ≤ e) hle
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    omega

end OMA.R_oeis_a401145_R3