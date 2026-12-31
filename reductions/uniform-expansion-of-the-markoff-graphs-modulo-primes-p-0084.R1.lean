import OMAStatements.S_uniform_expansion_of_the_markoff_graphs_modulo_primes_p_0084
import Mathlib

-- Reduction uniform-expansion-of-the-markoff-graphs-modulo-primes-p-0084.R1 of Uniform expansion of the Markoff graphs modulo primes
-- Credit: @para1lel
-- Proves unconditionally for all primes p >= 5: Vieta involution symmetry, no two-move fixed points
-- (min degree >= 2), triangle-freeness, small-set expansion (1 <= |S| <= 3 -> 1 <= |boundary p S|),
-- and the exact Markoff surface cardinality |V p| = p * (p + 3 * qchar (-1)).
-- Splits main into exact equivalence H1 (Chen 2024 connectivity) and H2 (BGS asymptotic expansion).
namespace OMA.R_uniform_expansion_of_the_markoff_graphs_modulo_primes_p_0084_R1

open OMA.S_uniform_expansion_of_the_markoff_graphs_modulo_primes_p_0084

/-! ## Part 1: Vieta involution algebra, minimum degree >= 2, and triangle-freeness -/

private def vieta1 {p : ℕ} (t : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (t.2.1 * t.2.2 - t.1, t.2.1, t.2.2)

private def vieta2 {p : ℕ} (t : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (t.1, t.1 * t.2.2 - t.2.1, t.2.2)

private def vieta3 {p : ℕ} (t : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (t.1, t.2.1, t.1 * t.2.1 - t.2.2)

private lemma vieta1_invol {p : ℕ} (t : ZMod p × ZMod p × ZMod p) : vieta1 (vieta1 t) = t := by
  rcases t with ⟨x, y, z⟩; exact Prod.ext (by dsimp [vieta1]; ring) rfl

private lemma vieta2_invol {p : ℕ} (t : ZMod p × ZMod p × ZMod p) : vieta2 (vieta2 t) = t := by
  rcases t with ⟨x, y, z⟩; exact Prod.ext rfl (Prod.ext (by dsimp [vieta2]; ring) rfl)

private lemma vieta3_invol {p : ℕ} (t : ZMod p × ZMod p × ZMod p) : vieta3 (vieta3 t) = t := by
  rcases t with ⟨x, y, z⟩; exact Prod.ext rfl (Prod.ext rfl (by dsimp [vieta3]; ring))

private lemma vieta1_zero {p : ℕ} : vieta1 (0 : ZMod p × ZMod p × ZMod p) = 0 := by
  simp [vieta1]

private lemma vieta2_zero {p : ℕ} : vieta2 (0 : ZMod p × ZMod p × ZMod p) = 0 := by
  simp [vieta2]

private lemma vieta3_zero {p : ℕ} : vieta3 (0 : ZMod p × ZMod p × ZMod p) = 0 := by
  simp [vieta3]

private lemma vieta1_mem_V {p : ℕ} {t : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p) :
    vieta1 t ∈ V p := by
  rcases t with ⟨x, y, z⟩
  rcases ht with ⟨hne, heq⟩
  refine ⟨?_, ?_⟩
  · intro h0
    apply hne
    have h1 := congr_arg vieta1 h0
    rw [vieta1_invol, vieta1_zero] at h1
    exact h1
  · dsimp [vieta1] at *
    linear_combination heq

private lemma vieta2_mem_V {p : ℕ} {t : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p) :
    vieta2 t ∈ V p := by
  rcases t with ⟨x, y, z⟩
  rcases ht with ⟨hne, heq⟩
  refine ⟨?_, ?_⟩
  · intro h0
    apply hne
    have h1 := congr_arg vieta2 h0
    rw [vieta2_invol, vieta2_zero] at h1
    exact h1
  · dsimp [vieta2] at *
    linear_combination heq

private lemma vieta3_mem_V {p : ℕ} {t : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p) :
    vieta3 t ∈ V p := by
  rcases t with ⟨x, y, z⟩
  rcases ht with ⟨hne, heq⟩
  refine ⟨?_, ?_⟩
  · intro h0
    apply hne
    have h1 := congr_arg vieta3 h0
    rw [vieta3_invol, vieta3_zero] at h1
    exact h1
  · dsimp [vieta3] at *
    linear_combination heq

private lemma isMove_symm {p : ℕ} {t u : ZMod p × ZMod p × ZMod p} (h : IsMove t u) :
    IsMove u t := by
  rcases h with rfl | rfl | rfl
  · left; exact (vieta1_invol t).symm
  · right; left; exact (vieta2_invol t).symm
  · right; right; exact (vieta3_invol t).symm

private lemma isMove_mem_V {p : ℕ} {t u : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p)
    (h : IsMove t u) : u ∈ V p := by
  rcases h with rfl | rfl | rfl
  · exact vieta1_mem_V ht
  · exact vieta2_mem_V ht
  · exact vieta3_mem_V ht

private lemma two_ne_zero_zmod {p : ℕ} (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma four_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod (p := p) hp5
  have : Fact p.Prime := ⟨hp⟩
  have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

private lemma no_fixed_12 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {t : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p) :
    ¬ (vieta1 t = t ∧ vieta2 t = t) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp hp5
  rcases t with ⟨x, y, z⟩
  rcases ht with ⟨hne, heq⟩
  rintro ⟨h1, h2f⟩
  have hx : 2 * x = y * z := by
    have := congr_arg Prod.fst h1; dsimp [vieta1] at this; linear_combination -this
  have hy : 2 * y = x * z := by
    have := congr_arg (fun a => a.2.1) h2f; dsimp [vieta2] at this; linear_combination -this
  have hdiff : 2 * (x - y) * (x + y) = 0 := by
    have hmul : 2 * x ^ 2 - 2 * y ^ 2 = 0 := by linear_combination x * hx - y * hy
    linear_combination hmul
  rcases mul_eq_zero.mp hdiff with h2xy | hxy
  · rcases mul_eq_zero.mp h2xy with h2z | hxy
    · exact h2 h2z
    · have hxeq : x = y := sub_eq_zero.mp hxy
      subst hxeq
      have hxz : x * (2 - z) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hxz with hx0 | hz2
      · subst hx0
        have hz0 : z = 0 := sq_eq_zero_iff.mp (by linear_combination heq)
        subst hz0
        exact hne rfl
      · have hz : z = 2 := by linear_combination -hz2
        subst hz
        have : (4 : ZMod p) = 0 := by linear_combination heq
        exact h4 this
  · have hxeq : x = -y := eq_neg_of_add_eq_zero_left hxy
    subst hxeq
    have hyz : y * (2 + z) = 0 := by linear_combination hy
    rcases mul_eq_zero.mp hyz with hy0 | hz2
    · subst hy0
      have hz0 : z = 0 := sq_eq_zero_iff.mp (by linear_combination heq)
      subst hz0
      exact hne (by simp)
    · have hz : z = -2 := eq_neg_of_add_eq_zero_right hz2
      subst hz
      have : (4 : ZMod p) = 0 := by linear_combination heq
      exact h4 this

private lemma no_fixed_13 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {t : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p) :
    ¬ (vieta1 t = t ∧ vieta3 t = t) := by
  rcases t with ⟨x, y, z⟩
  have ht' : (x, z, y) ∈ V p := by
    rcases ht with ⟨hne, heq⟩
    refine ⟨fun h => hne ?_, ?_⟩
    · have h1 : x = 0 := congr_arg Prod.fst h
      have h2 : z = 0 := congr_arg (fun a => a.2.1) h
      have h3 : y = 0 := congr_arg (fun a => a.2.2) h
      exact Prod.ext h1 (Prod.ext h3 h2)
    · dsimp at heq ⊢; linear_combination heq
  rintro ⟨h1, h3⟩
  apply no_fixed_12 hp hp5 ht'
  constructor
  · have h1x := congr_arg Prod.fst h1; dsimp [vieta1] at h1x
    exact Prod.ext (by dsimp [vieta1]; linear_combination h1x) rfl
  · have h3z := congr_arg (fun a => a.2.2) h3; dsimp [vieta3] at h3z
    exact Prod.ext rfl (Prod.ext (by dsimp [vieta2]; linear_combination h3z) rfl)

private lemma no_fixed_23 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {t : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p) :
    ¬ (vieta2 t = t ∧ vieta3 t = t) := by
  rcases t with ⟨x, y, z⟩
  have ht' : (y, z, x) ∈ V p := by
    rcases ht with ⟨hne, heq⟩
    refine ⟨fun h => hne ?_, ?_⟩
    · have h1 : y = 0 := congr_arg Prod.fst h
      have h2 : z = 0 := congr_arg (fun a => a.2.1) h
      have h3 : x = 0 := congr_arg (fun a => a.2.2) h
      exact Prod.ext h3 (Prod.ext h1 h2)
    · dsimp at heq ⊢; linear_combination heq
  rintro ⟨h2, h3⟩
  apply no_fixed_12 hp hp5 ht'
  constructor
  · have h2y := congr_arg (fun a => a.2.1) h2; dsimp [vieta2] at h2y
    exact Prod.ext (by dsimp [vieta1]; linear_combination h2y) rfl
  · have h3z := congr_arg (fun a => a.2.2) h3; dsimp [vieta3] at h3z
    exact Prod.ext rfl (Prod.ext (by dsimp [vieta2]; linear_combination h3z) rfl)

private lemma exists_two_neighbors {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {t : ZMod p × ZMod p × ZMod p} (ht : t ∈ V p) :
    ∃ u₁ u₂ : ZMod p × ZMod p × ZMod p,
      u₁ ∈ V p ∧ u₂ ∈ V p ∧ u₁ ≠ t ∧ u₂ ≠ t ∧ u₁ ≠ u₂ ∧ IsMove t u₁ ∧ IsMove t u₂ := by
  by_cases h1 : vieta1 t = t
  · have h2 : vieta2 t ≠ t := fun h => no_fixed_12 hp hp5 ht ⟨h1, h⟩
    have h3 : vieta3 t ≠ t := fun h => no_fixed_13 hp hp5 ht ⟨h1, h⟩
    refine ⟨vieta2 t, vieta3 t, vieta2_mem_V ht, vieta3_mem_V ht, h2, h3, ?_,
      Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    intro heq
    apply h2
    have h2nd : (vieta2 t).2.1 = t.2.1 := by rw [heq]; rfl
    rcases t with ⟨x, y, z⟩
    exact Prod.ext rfl (Prod.ext h2nd rfl)
  · by_cases h2 : vieta2 t = t
    · have h3 : vieta3 t ≠ t := fun h => no_fixed_23 hp hp5 ht ⟨h2, h⟩
      refine ⟨vieta1 t, vieta3 t, vieta1_mem_V ht, vieta3_mem_V ht, h1, h3, ?_,
        Or.inl rfl, Or.inr (Or.inr rfl)⟩
      intro heq
      apply h1
      have h1st : (vieta1 t).1 = t.1 := by rw [heq]; rfl
      rcases t with ⟨x, y, z⟩
      exact Prod.ext h1st rfl
    · refine ⟨vieta1 t, vieta2 t, vieta1_mem_V ht, vieta2_mem_V ht, h1, h2, ?_,
        Or.inl rfl, Or.inr (Or.inl rfl)⟩
      intro heq
      apply h1
      have h1st : (vieta1 t).1 = t.1 := by rw [heq]; rfl
      rcases t with ⟨x, y, z⟩
      exact Prod.ext h1st rfl

private lemma markoff_triangle_free {p : ℕ}
    {a b c : ZMod p × ZMod p × ZMod p}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (m1 : IsMove a b) (m2 : IsMove a c) (m3 : IsMove b c) : False := by
  rcases a with ⟨x, y, z⟩
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl
  · exact hbc rfl
  · have h1 : y * z - x ≠ x := fun h => hab (Prod.ext h.symm rfl)
    have h2 : x * z - y ≠ y := fun h => hac (Prod.ext rfl (Prod.ext h.symm rfl))
    rcases m3 with h3 | h3 | h3
    · exact h2 (congr_arg (fun t => t.2.1) h3)
    · exact h1 (congr_arg Prod.fst h3).symm
    · exact h1 (congr_arg Prod.fst h3).symm
  · have h1 : y * z - x ≠ x := fun h => hab (Prod.ext h.symm rfl)
    have h3c : x * y - z ≠ z := fun h => hac (Prod.ext rfl (Prod.ext rfl h.symm))
    rcases m3 with h3 | h3 | h3
    · exact h3c (congr_arg (fun t => t.2.2) h3)
    · exact h1 (congr_arg Prod.fst h3).symm
    · exact h1 (congr_arg Prod.fst h3).symm
  · have h2 : x * z - y ≠ y := fun h => hab (Prod.ext rfl (Prod.ext h.symm rfl))
    have h1 : y * z - x ≠ x := fun h => hac (Prod.ext h.symm rfl)
    rcases m3 with h3 | h3 | h3
    · exact h2 (congr_arg (fun t => t.2.1) h3).symm
    · exact h1 (congr_arg Prod.fst h3)
    · exact h1 (congr_arg Prod.fst h3)
  · exact hbc rfl
  · have h2 : x * z - y ≠ y := fun h => hab (Prod.ext rfl (Prod.ext h.symm rfl))
    have h3c : x * y - z ≠ z := fun h => hac (Prod.ext rfl (Prod.ext rfl h.symm))
    rcases m3 with h3 | h3 | h3
    · exact h2 (congr_arg (fun t => t.2.1) h3).symm
    · exact h3c (congr_arg (fun t => t.2.2) h3)
    · exact h2 (congr_arg (fun t => t.2.1) h3).symm
  · have h3b : x * y - z ≠ z := fun h => hab (Prod.ext rfl (Prod.ext rfl h.symm))
    have h1 : y * z - x ≠ x := fun h => hac (Prod.ext h.symm rfl)
    rcases m3 with h3 | h3 | h3
    · exact h3b (congr_arg (fun t => t.2.2) h3).symm
    · exact h1 (congr_arg Prod.fst h3)
    · exact h1 (congr_arg Prod.fst h3)
  · have h3b : x * y - z ≠ z := fun h => hab (Prod.ext rfl (Prod.ext rfl h.symm))
    have h2 : x * z - y ≠ y := fun h => hac (Prod.ext rfl (Prod.ext h.symm rfl))
    rcases m3 with h3 | h3 | h3
    · exact h3b (congr_arg (fun t => t.2.2) h3).symm
    · exact h3b (congr_arg (fun t => t.2.2) h3).symm
    · exact h2 (congr_arg (fun t => t.2.1) h3)
  · exact hbc rfl

private lemma boundary_nonempty_of_card_le_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {S : Set (ZMod p × ZMod p × ZMod p)} (hSV : S ⊆ V p) (h1 : 1 ≤ S.ncard) (h3 : S.ncard ≤ 3) :
    (boundary p S).Nonempty := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hSfin : S.Finite := Set.toFinite S
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hclosed : ∀ s ∈ S, ∀ u, IsMove s u → u ∈ S := by
    intro s hs u hsu
    by_contra huS
    have huB : u ∈ boundary p S := ⟨isMove_mem_V (hSV hs) hsu, huS, s, hs, hsu⟩
    rw [hemp] at huB
    exact huB
  have hSnonempty : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a, ha⟩ := hSnonempty
  obtain ⟨b, c, _, _, hba, hca, hbc, hab, hac⟩ := exists_two_neighbors hp hp5 (hSV ha)
  have hb : b ∈ S := hclosed a ha b hab
  have hc : c ∈ S := hclosed a ha c hac
  have hsub : ({a, b, c} : Set _) ⊆ S := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard3 : ({a, b, c} : Set (ZMod p × ZMod p × ZMod p)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hbc]
    · simp [hba.symm, hca.symm]
  have hSeq : S = {a, b, c} := by
    have hle : ({a, b, c} : Set _).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hSfin
    have heqcard : ({a, b, c} : Set _).ncard = S.ncard := by omega
    exact (Set.eq_of_subset_of_ncard_le hsub (le_of_eq heqcard.symm) hSfin).symm
  obtain ⟨u₁, u₂, _, _, hu1b, hu2b, hu12, hbu1, hbu2⟩ := exists_two_neighbors hp hp5 (hSV hb)
  have hu1S : u₁ ∈ S := hclosed b hb u₁ hbu1
  have hu2S : u₂ ∈ S := hclosed b hb u₂ hbu2
  rw [hSeq] at hu1S hu2S
  rcases hu1S with rfl | rfl | rfl
  · rcases hu2S with rfl | rfl | rfl
    · exact hu12 rfl
    · exact hu2b rfl
    · exact markoff_triangle_free hba.symm hca.symm hbc hab hac hbu2
  · exact hu1b rfl
  · exact markoff_triangle_free hba.symm hca.symm hbc hab hac hbu1

private lemma small_set_expansion {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {S : Set (ZMod p × ZMod p × ZMod p)} (hSV : S ⊆ V p) (h1 : 1 ≤ S.ncard) (h3 : S.ncard ≤ 3) :
    (1 : ℝ) / 3 * (S.ncard : ℝ) ≤ ((boundary p S).ncard : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hne := boundary_nonempty_of_card_le_three hp hp5 hSV h1 h3
  have hpos : 1 ≤ (boundary p S).ncard := by
    have := Set.ncard_pos (s := boundary p S) (Set.toFinite _) |>.mpr hne
    omega
  have h3r : (S.ncard : ℝ) ≤ 3 := by exact_mod_cast h3
  have hposr : (1 : ℝ) ≤ ((boundary p S).ncard : ℝ) := by exact_mod_cast hpos
  linarith

/-! ## Part 2: Exact Markoff surface cardinality |V p| = p (p + 3 χ_p(-1)) -/

private noncomputable def qchar {p : ℕ} (a : ZMod p) : ℤ := by
  classical
  exact if a = 0 then 0 else if IsSquare a then 1 else -1

private lemma qchar_zero {p : ℕ} : qchar (0 : ZMod p) = 0 := by
  classical simp [qchar]

private lemma qchar_neg_one_sq {p : ℕ} (hp : p.Prime) :
    qchar (-1 : ZMod p) = 1 ∨ qchar (-1 : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  by_cases hsq : IsSquare (-1 : ZMod p)
  · left; simp [qchar, hne, hsq]
  · right; simp [qchar, hne, hsq]

private lemma card_sq_eq_one_add_qchar {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (v : ZMod p) :
    ((Finset.univ.filter (fun u : ZMod p => u ^ 2 = v)).card : ℤ) = 1 + qchar v := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  by_cases hv : v = 0
  · subst hv
    have hset : Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0) = {0} := by
      ext u; simp
    rw [hset, Finset.card_singleton, qchar_zero]; norm_num
  · by_cases hsq : IsSquare v
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h => hv (by rw [hr, h, mul_zero])
      have hrne : r ≠ -r := by
        intro h; apply h2
        have : 2 * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_right hr0
      have hset : Finset.univ.filter (fun u : ZMod p => u ^ 2 = v) = {r, -r} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hr, sq]
        constructor
        · intro h
          have : (u - r) * (u + r) = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h1 | h1
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h1
        · rintro (rfl | rfl) <;> ring
      rw [hset, Finset.card_pair hrne]
      classical simp [qchar, hv, show IsSquare v from ⟨r, hr⟩]
    · have hset : Finset.univ.filter (fun u : ZMod p => u ^ 2 = v) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact hsq ⟨u, by rw [← sq, h]⟩
      rw [hset, Finset.card_empty]
      classical simp [qchar, hv, hsq]

private lemma isSquare_mul_of_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  classical
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let Sq : Finset (ZMod p) := U.filter IsSquare
  let NSq : Finset (ZMod p) := U.filter (fun x => ¬ IsSquare x)
  have hdisj : Disjoint Sq NSq := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : Sq ∪ NSq = U := Finset.filter_union_filter_not_eq _ U
  have hUcard : Sq.card + NSq.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hSq2 : 2 * Sq.card = U.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := U) (t := Sq) (f := fun u : ZMod p => u ^ 2)
      (by
        intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨pow_ne_zero 2 hu0, Finset.mem_univ _⟩,
          ⟨u, by ring⟩⟩)
    rw [hfib]
    have htwo : ∀ v ∈ Sq, (U.filter (fun u => u ^ 2 = v)).card = 2 := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
      have hvsq : IsSquare v := (Finset.mem_filter.mp hv).2
      have hfeq : U.filter (fun u => u ^ 2 = v) = Finset.univ.filter (fun u : ZMod p => u ^ 2 = v) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, U]
        exact ⟨fun h => h.2, fun h => ⟨fun hu0 => hv0 (by rw [← h, hu0]; simp), h⟩⟩
      have hcard_eq : (U.filter (fun u => u ^ 2 = v)).card =
          (Finset.univ.filter (fun u : ZMod p => u ^ 2 = v)).card :=
        congr_arg Finset.card hfeq
      rw [hcard_eq]
      have hc := card_sq_eq_one_add_qchar hp5 v
      simp only [qchar, hv0, ↓reduceIte, hvsq] at hc
      omega
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_eq : Sq.card = NSq.card := by omega
  have hmaps : Sq.image (a * ·) ⊆ NSq := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hx).2
    have hr0 : r ≠ 0 := fun h => hx0 (by rw [hr, h, mul_zero])
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨mul_ne_zero ha0 hx0, Finset.mem_univ _⟩, ?_⟩
    rintro ⟨s, hs⟩
    apply ha
    refine ⟨s * r⁻¹, ?_⟩
    have hmul : a * (r * r) = s * s := by rw [← hr, hs]
    field_simp [hr0]
    linear_combination hmul
  have hinj : Set.InjOn (a * ·) (Sq : Set (ZMod p)) := fun x₁ _ x₂ _ h =>
    mul_left_cancel₀ ha0 h
  have himg_card : (Sq.image (a * ·)).card = NSq.card := by
    rw [Finset.card_image_of_injOn hinj, hcard_eq]
  have himg_eq : Sq.image (a * ·) = NSq := Finset.eq_of_subset_of_card_le hmaps (le_of_eq himg_card.symm)
  have hbmem : b ∈ NSq := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩, hb⟩
  rw [← himg_eq] at hbmem
  rcases Finset.mem_image.mp hbmem with ⟨x, hx, hax⟩
  obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨a * r, ?_⟩
  rw [← hax, hr]
  ring

private lemma qchar_mul {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (a b : ZMod p) :
    qchar (a * b) = qchar a * qchar b := by
  classical
  by_cases ha0 : a = 0
  · subst ha0; simp [qchar]
  by_cases hb0 : b = 0
  · subst hb0; simp [qchar]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  by_cases ha : IsSquare a <;> by_cases hb : IsSquare b
  · have hab : IsSquare (a * b) := ha.mul hb
    simp [qchar, ha0, hb0, hab0, ha, hb, hab]
  · have hab : ¬ IsSquare (a * b) := by
      rintro ⟨s, hs⟩
      obtain ⟨r, hr⟩ := ha
      have hr0 : r ≠ 0 := fun h => ha0 (by rw [hr, h, mul_zero])
      apply hb
      refine ⟨s * r⁻¹, ?_⟩
      have hmul : (r * r) * b = s * s := by rw [← hr, hs]
      field_simp [hr0]
      linear_combination hmul
    simp [qchar, ha0, hb0, hab0, ha, hb, hab]
  · have hab : ¬ IsSquare (a * b) := by
      rintro ⟨s, hs⟩
      obtain ⟨r, hr⟩ := hb
      have hr0 : r ≠ 0 := fun h => hb0 (by rw [hr, h, mul_zero])
      apply ha
      refine ⟨s * r⁻¹, ?_⟩
      have hmul : a * (r * r) = s * s := by rw [← hr, hs]
      field_simp [hr0]
      linear_combination hmul
    simp [qchar, ha0, hb0, hab0, ha, hb, hab]
  · have hab : IsSquare (a * b) := isSquare_mul_of_not_isSquare hp5 ha0 hb0 ha hb
    simp [qchar, ha0, hb0, hab0, ha, hb, hab]

private lemma sum_qchar_sq_add {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) :
    ∑ z : ZMod p, qchar (z ^ 2 + a) = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  let S : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun uz => uz.1 ^ 2 = uz.2 ^ 2 + a)
  have hcard_S : S.card = p - 1 := by
    have hbij : S.card = (Finset.univ.erase (0 : ZMod p)).card := by
      refine Finset.card_bij (fun uz _ => uz.1 - uz.2) ?_ ?_ ?_
      · intro uz huz
        have heq := (Finset.mem_filter.mp huz).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        apply ha
        have : (uz.1 - uz.2) * (uz.1 + uz.2) = a := by linear_combination heq
        rw [h0, zero_mul] at this
        exact this.symm
      · intro uz₁ h₁ uz₂ h₂ hsub
        have heq₁ := (Finset.mem_filter.mp h₁).2
        have heq₂ := (Finset.mem_filter.mp h₂).2
        have ht0 : uz₁.1 - uz₁.2 ≠ 0 := by
          intro h0; apply ha
          have : (uz₁.1 - uz₁.2) * (uz₁.1 + uz₁.2) = a := by linear_combination heq₁
          rw [h0, zero_mul] at this; exact this.symm
        have hadd : uz₁.1 + uz₁.2 = uz₂.1 + uz₂.2 := by
          have hm1 : (uz₁.1 - uz₁.2) * (uz₁.1 + uz₁.2) = a := by linear_combination heq₁
          have hm2 : (uz₁.1 - uz₁.2) * (uz₂.1 + uz₂.2) = a := by rw [hsub]; linear_combination heq₂
          exact mul_left_cancel₀ ht0 (hm1.trans hm2.symm)
        have h1eq : 2 * uz₁.1 = 2 * uz₂.1 := by linear_combination hsub + hadd
        have h2eq : 2 * uz₁.2 = 2 * uz₂.2 := by linear_combination hadd - hsub
        exact Prod.ext (mul_left_cancel₀ h2 h1eq) (mul_left_cancel₀ h2 h2eq)
      · intro t ht
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        refine ⟨((a * t⁻¹ + t) * 2⁻¹, (a * t⁻¹ - t) * 2⁻¹), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          field_simp [h2, ht0]; ring
        · field_simp [h2, ht0]; ring
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  have hsum_fib : (S.card : ℤ) = ∑ z : ZMod p, (1 + qchar (z ^ 2 + a)) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (ZMod p)))
      (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
    rw [hfib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfz : (S.filter (fun uz => uz.2 = z)).card =
        (Finset.univ.filter (fun u : ZMod p => u ^ 2 = z ^ 2 + a)).card := by
      refine Finset.card_bij (fun uz _ => uz.1) ?_ ?_ ?_
      · intro uz huz
        have h1 := (Finset.mem_filter.mp huz).1
        have h2z := (Finset.mem_filter.mp huz).2
        have hsq := (Finset.mem_filter.mp h1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← h2z]⟩
      · intro uz₁ h₁ uz₂ h₂ hfst
        exact Prod.ext hfst ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      · intro u hu
        exact ⟨(u, z), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩
    rw [hfz]
    exact card_sq_eq_one_add_qchar hp5 (z ^ 2 + a)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul,
    mul_one, hcard_S] at hsum_fib
  have hp1 : (1 : ℕ) ≤ p := by omega
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp1
  rw [hcast] at hsum_fib
  linarith

private lemma card_conic_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {D c : ZMod p} (hD : D ≠ 0) (hc : c ≠ 0) :
    ((Finset.univ.filter (fun uz : ZMod p × ZMod p => uz.1 ^ 2 - D * uz.2 ^ 2 = c)).card : ℤ) =
      (p : ℤ) - qchar D := by
  let S := Finset.univ.filter (fun uz : ZMod p × ZMod p => uz.1 ^ 2 - D * uz.2 ^ 2 = c)
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (ZMod p)))
    (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
  have hsum : (S.card : ℤ) = ∑ z : ZMod p, (1 + qchar (D * (z ^ 2 + c * D⁻¹))) := by
    rw [hfib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfz : (S.filter (fun uz => uz.2 = z)).card =
        (Finset.univ.filter (fun u : ZMod p => u ^ 2 = D * (z ^ 2 + c * D⁻¹))).card := by
      refine Finset.card_bij (fun uz _ => uz.1) ?_ ?_ ?_
      · intro uz huz
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp huz).1).2
        have h2z := (Finset.mem_filter.mp huz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [h2z] at h1
        have hmul : D * (z ^ 2 + c * D⁻¹) = c + D * z ^ 2 := by field_simp [hD]; ring
        rw [hmul]; linear_combination h1
      · intro uz₁ h₁ uz₂ h₂ hfst
        exact Prod.ext hfst ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      · intro u hu
        have hsq := (Finset.mem_filter.mp hu).2
        have hmul : D * (z ^ 2 + c * D⁻¹) = c + D * z ^ 2 := by field_simp [hD]; ring
        rw [hmul] at hsq
        refine ⟨(u, z), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
        linear_combination hsq
    rw [hfz]
    exact card_sq_eq_one_add_qchar hp5 (D * (z ^ 2 + c * D⁻¹))
  change (S.card : ℤ) = (p : ℤ) - qchar D
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul,
    mul_one]
  have hmul_sum : ∑ z : ZMod p, qchar (D * (z ^ 2 + c * D⁻¹)) =
      qchar D * ∑ z : ZMod p, qchar (z ^ 2 + c * D⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => qchar_mul hp5 D _
  rw [hmul_sum, sum_qchar_sq_add hp5 (mul_ne_zero hc (inv_ne_zero hD))]
  ring

private lemma card_fiber_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((Finset.univ.filter (fun yz : ZMod p × ZMod p =>
      yz ≠ 0 ∧ yz.1 ^ 2 + yz.2 ^ 2 = 0)).card : ℤ) =
    (1 + qchar (-1 : ZMod p)) * ((p : ℤ) - 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have hneg0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  by_cases hsq : IsSquare (-1 : ZMod p)
  · obtain ⟨i, hi⟩ := hsq
    have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
    have hi0 : i ≠ 0 := fun h => hneg0 (by rw [← hi2, h]; simp)
    have hine : i ≠ -i := fun h => h2 ((mul_eq_zero.mp (by linear_combination h)).resolve_right hi0)
    have hcard : (Finset.univ.filter (fun yz : ZMod p × ZMod p =>
        yz ≠ 0 ∧ yz.1 ^ 2 + yz.2 ^ 2 = 0)).card = 2 * (p - 1) := by
      let T : Finset (Bool × ZMod p) := (Finset.univ : Finset Bool) ×ˢ (Finset.univ.erase 0)
      have hTcard : T.card = 2 * (p - 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
      rw [← hTcard]
      refine Finset.card_bij (fun yz _ => (decide (yz.1 = i * yz.2), yz.2)) ?_ ?_ ?_
      · intro yz hyz
        rcases Finset.mem_filter.mp hyz with ⟨_, hne, heq⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        intro hz0
        apply hne
        have hy0 : yz.1 = 0 := sq_eq_zero_iff.mp (by rw [hz0] at heq; linear_combination heq)
        exact Prod.ext hy0 hz0
      · intro yz₁ h₁ yz₂ h₂ heq
        rcases Finset.mem_filter.mp h₁ with ⟨_, _, heq₁⟩
        rcases Finset.mem_filter.mp h₂ with ⟨_, _, heq₂⟩
        have hz : yz₁.2 = yz₂.2 := congr_arg (fun a : Bool × ZMod p => a.2) heq
        have hb : decide (yz₁.1 = i * yz₁.2) = decide (yz₂.1 = i * yz₂.2) :=
          congr_arg (fun a : Bool × ZMod p => a.1) heq
        have hfac₁ : yz₁.1 = i * yz₁.2 ∨ yz₁.1 = -(i * yz₁.2) := by
          have : (yz₁.1 - i * yz₁.2) * (yz₁.1 + i * yz₁.2) = 0 := by
            linear_combination heq₁ - yz₁.2 ^ 2 * hi2
          rcases mul_eq_zero.mp this with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact eq_neg_of_add_eq_zero_left h
        have hfac₂ : yz₂.1 = i * yz₂.2 ∨ yz₂.1 = -(i * yz₂.2) := by
          have : (yz₂.1 - i * yz₂.2) * (yz₂.1 + i * yz₂.2) = 0 := by
            linear_combination heq₂ - yz₂.2 ^ 2 * hi2
          rcases mul_eq_zero.mp this with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact eq_neg_of_add_eq_zero_left h
        by_cases hc₁ : yz₁.1 = i * yz₁.2
        · have hc₂ : yz₂.1 = i * yz₂.2 := by
            rw [decide_eq_true hc₁] at hb; exact of_decide_eq_true hb.symm
          exact Prod.ext (by rw [hc₁, hc₂, hz]) hz
        · have hc₂ : yz₂.1 ≠ i * yz₂.2 := by
            rw [decide_eq_false hc₁] at hb; exact of_decide_eq_false hb.symm
          have h1n := hfac₁.resolve_left hc₁
          have h2n := hfac₂.resolve_left hc₂
          exact Prod.ext (by rw [h1n, h2n, hz]) hz
      · rintro ⟨b, z⟩ hbz
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hbz).2).1
        cases b
        · refine ⟨(-(i * z), z), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hz0 (congr_arg Prod.snd h), ?_⟩
            linear_combination z ^ 2 * hi2
          · refine Prod.ext ?_ rfl
            rw [decide_eq_false_iff_not]
            intro h
            apply hine
            exact mul_right_cancel₀ hz0 (by linear_combination -h)
        · refine ⟨(i * z, z), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hz0 (congr_arg Prod.snd h), ?_⟩
            linear_combination z ^ 2 * hi2
          · simp
    rw [hcard]
    have hq : qchar (-1 : ZMod p) = 1 := by classical simp [qchar, hneg0, show IsSquare (-1 : ZMod p) from ⟨i, hi⟩]
    rw [hq]
    have hp1 : (1 : ℕ) ≤ p := by omega
    push_cast [Nat.cast_sub hp1]
    ring
  · have hemp : Finset.univ.filter (fun yz : ZMod p × ZMod p =>
        yz ≠ 0 ∧ yz.1 ^ 2 + yz.2 ^ 2 = 0) = ∅ := by
      ext yz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hne, heq⟩
      by_cases hz0 : yz.2 = 0
      · have hy0 : yz.1 = 0 := sq_eq_zero_iff.mp (by rw [hz0] at heq; linear_combination heq)
        exact hne (Prod.ext hy0 hz0)
      · apply hsq
        refine ⟨yz.1 * yz.2⁻¹, ?_⟩
        field_simp [hz0]
        linear_combination -heq
    rw [hemp, Finset.card_empty]
    have hq : qchar (-1 : ZMod p) = -1 := by classical simp [qchar, hneg0, hsq]
    rw [hq]; ring

private lemma card_fiber_pm_two {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (s : ZMod p) (hs : s ^ 2 = 4) :
    ((Finset.univ.filter (fun yz : ZMod p × ZMod p =>
      s ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 = s * yz.1 * yz.2)).card : ℤ) =
    (1 + qchar (-1 : ZMod p)) * (p : ℤ) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have hs_cases : s = 2 ∨ s = -2 := by
    have : (s - 2) * (s + 2) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  have hbij : (Finset.univ.filter (fun yz : ZMod p × ZMod p =>
      s ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 = s * yz.1 * yz.2)).card =
      (Finset.univ.filter (fun u : ZMod p => u ^ 2 = -4)).card * p := by
    have hprod : ((Finset.univ.filter (fun u : ZMod p => u ^ 2 = -4)) ×ˢ
        (Finset.univ : Finset (ZMod p))).card =
        (Finset.univ.filter (fun u : ZMod p => u ^ 2 = -4)).card * p := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card p]
    rw [← hprod]
    rcases hs_cases with rfl | rfl
    · refine Finset.card_bij (fun yz _ => (yz.1 - yz.2, yz.2)) ?_ ?_ ?_
      · intro yz hyz
        have heq := (Finset.mem_filter.mp hyz).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        linear_combination heq
      · intro yz₁ _ yz₂ _ heq
        rcases Prod.mk.inj heq with ⟨hd, hz⟩
        exact Prod.ext (by linear_combination hd + hz) hz
      · rintro ⟨u, z⟩ huz
        have hu := (Finset.mem_filter.mp (Finset.mem_product.mp huz).1).2
        refine ⟨(u + z, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        linear_combination hu
    · refine Finset.card_bij (fun yz _ => (yz.1 + yz.2, yz.2)) ?_ ?_ ?_
      · intro yz hyz
        have heq := (Finset.mem_filter.mp hyz).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        linear_combination heq
      · intro yz₁ _ yz₂ _ heq
        rcases Prod.mk.inj heq with ⟨hd, hz⟩
        exact Prod.ext (by linear_combination hd - hz) hz
      · rintro ⟨u, z⟩ huz
        have hu := (Finset.mem_filter.mp (Finset.mem_product.mp huz).1).2
        refine ⟨(u - z, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        linear_combination hu
  rw [hbij, Nat.cast_mul, card_sq_eq_one_add_qchar hp5 (-4)]
  have hq4 : qchar (-4 : ZMod p) = qchar (-1 : ZMod p) := by
    have h4eq : (-4 : ZMod p) = (2 * 2) * (-1) := by ring
    rw [h4eq, qchar_mul hp5 (2 * 2) (-1)]
    have hq22 : qchar ((2 : ZMod p) * 2) = 1 := by
      classical simp [qchar, mul_ne_zero h2 h2, show IsSquare ((2 : ZMod p) * 2) from ⟨2, rfl⟩]
    rw [hq22, one_mul]
  rw [hq4]

private lemma card_fiber_generic {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {x : ZMod p} (hx0 : x ≠ 0) (hx2 : x ≠ 2) (hxm2 : x ≠ -2) :
    ((Finset.univ.filter (fun yz : ZMod p × ZMod p =>
      x ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 = x * yz.1 * yz.2)).card : ℤ) =
    (p : ℤ) - qchar (x ^ 2 - 4) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp hp5
  have hD : x ^ 2 - 4 ≠ 0 := by
    intro h
    have : (x - 2) * (x + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hx2 (sub_eq_zero.mp h1)
    · exact hxm2 (eq_neg_of_add_eq_zero_left h1)
  have hc : -(4 * x ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h4 (pow_ne_zero 2 hx0))
  have hbij : (Finset.univ.filter (fun yz : ZMod p × ZMod p =>
      x ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 = x * yz.1 * yz.2)).card =
      (Finset.univ.filter (fun uz : ZMod p × ZMod p =>
        uz.1 ^ 2 - (x ^ 2 - 4) * uz.2 ^ 2 = -(4 * x ^ 2))).card := by
    refine Finset.card_bij (fun yz _ => (2 * yz.1 - x * yz.2, yz.2)) ?_ ?_ ?_
    · intro yz hyz
      have heq := (Finset.mem_filter.mp hyz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linear_combination 4 * heq
    · intro yz₁ _ yz₂ _ heq
      rcases Prod.mk.inj heq with ⟨hu, hz⟩
      have hy : 2 * yz₁.1 = 2 * yz₂.1 := by linear_combination hu + x * hz
      exact Prod.ext (mul_left_cancel₀ h2 hy) hz
    · rintro ⟨u, z⟩ huz
      have heq := (Finset.mem_filter.mp huz).2
      refine ⟨((u + x * z) * 2⁻¹, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hmul4 : 4 * (x ^ 2 + ((u + x * z) * 2⁻¹) ^ 2 + z ^ 2 - x * ((u + x * z) * 2⁻¹) * z) = 0 := by
          have h2inv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
          calc 4 * (x ^ 2 + ((u + x * z) * 2⁻¹) ^ 2 + z ^ 2 - x * ((u + x * z) * 2⁻¹) * z)
              = 4 * x ^ 2 + (2 * 2⁻¹) ^ 2 * (u + x * z) ^ 2 + 4 * z ^ 2 - 2 * (2 * 2⁻¹) * x * (u + x * z) * z := by ring
            _ = 4 * x ^ 2 + (u + x * z) ^ 2 + 4 * z ^ 2 - 2 * x * (u + x * z) * z := by rw [h2inv]; ring
            _ = u ^ 2 - (x ^ 2 - 4) * z ^ 2 + 4 * x ^ 2 := by ring
            _ = 0 := by linear_combination heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul4).resolve_left h4)
      · refine Prod.ext ?_ rfl
        field_simp [h2]; ring
  rw [hbij]
  exact card_conic_eq hp5 hD hc

private lemma card_V_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((V p).ncard : ℤ) = (p : ℤ) * ((p : ℤ) + 3 * qchar (-1 : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp hp5
  have h2ne : (2 : ZMod p) ≠ -2 := fun h => h4 (by linear_combination h)
  let VF : Finset (ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter (fun t => t ≠ 0 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = t.1 * t.2.1 * t.2.2)
  have hVnc : (V p).ncard = VF.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext t; simp [V, VF]
  rw [hVnc]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := VF) (t := (Finset.univ : Finset (ZMod p)))
    (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
  rw [hfib, Nat.cast_sum]
  have hterm : ∀ x : ZMod p, ((VF.filter (fun t => t.1 = x)).card : ℤ) =
      if x = 0 then (1 + qchar (-1 : ZMod p)) * ((p : ℤ) - 1)
      else if x = 2 ∨ x = -2 then (1 + qchar (-1 : ZMod p)) * (p : ℤ)
      else (p : ℤ) - qchar (x ^ 2 - 4) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; rw [if_pos rfl]
      have hcard : (VF.filter (fun t => t.1 = 0)).card =
          (Finset.univ.filter (fun yz : ZMod p × ZMod p => yz ≠ 0 ∧ yz.1 ^ 2 + yz.2 ^ 2 = 0)).card := by
        refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
        · intro t ht
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          have hfx := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hyz => h1.1 (Prod.ext hfx hyz), ?_⟩
          rw [hfx] at h1; linear_combination h1.2
        · intro t₁ h₁ t₂ h₂ h2eq
          exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h2eq
        · intro yz hyz
          rcases Finset.mem_filter.mp hyz with ⟨_, hne, heq⟩
          refine ⟨(0, yz), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hne (congr_arg Prod.snd h), ?_⟩, rfl⟩, rfl⟩
          dsimp; linear_combination heq
      rw [hcard]; exact card_fiber_zero hp5
    · rw [if_neg hx0]
      have hcard_x : (VF.filter (fun t => t.1 = x)).card =
          (Finset.univ.filter (fun yz : ZMod p × ZMod p =>
            x ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 = x * yz.1 * yz.2)).card := by
        refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
        · intro t ht
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          have hfx := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hfx] at h1; exact h1.2
        · intro t₁ h₁ t₂ h₂ h2eq
          exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h2eq
        · intro yz hyz
          have heq := (Finset.mem_filter.mp hyz).2
          exact ⟨(x, yz), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hx0 (congr_arg Prod.fst h), heq⟩, rfl⟩, rfl⟩
      rw [hcard_x]
      by_cases hpm : x = 2 ∨ x = -2
      · rw [if_pos hpm]
        have hs4 : x ^ 2 = 4 := by rcases hpm with rfl | rfl <;> norm_num
        exact card_fiber_pm_two hp5 x hs4
      · rw [if_neg hpm]
        push Not at hpm
        exact card_fiber_generic hp5 hx0 hpm.1 hpm.2
  simp_rw [hterm]
  have hsum_split :
      (∑ x : ZMod p, if x = 0 then (1 + qchar (-1 : ZMod p)) * ((p : ℤ) - 1)
        else if x = 2 ∨ x = -2 then (1 + qchar (-1 : ZMod p)) * (p : ℤ)
        else (p : ℤ) - qchar (x ^ 2 - 4)) =
      (∑ x : ZMod p, ((p : ℤ) - qchar (x ^ 2 - 4))) +
      (((1 + qchar (-1 : ZMod p)) * ((p : ℤ) - 1) - ((p : ℤ) - qchar ((0 : ZMod p) ^ 2 - 4))) +
       ((1 + qchar (-1 : ZMod p)) * (p : ℤ) - ((p : ℤ) - qchar ((2 : ZMod p) ^ 2 - 4))) +
       ((1 + qchar (-1 : ZMod p)) * (p : ℤ) - ((p : ℤ) - qchar ((-2 : ZMod p) ^ 2 - 4)))) := by
    let g : ZMod p → ℤ := fun x =>
      if x = 0 then (1 + qchar (-1 : ZMod p)) * ((p : ℤ) - 1)
      else if x = 2 ∨ x = -2 then (1 + qchar (-1 : ZMod p)) * (p : ℤ)
      else (p : ℤ) - qchar (x ^ 2 - 4)
    let h : ZMod p → ℤ := fun x => (p : ℤ) - qchar (x ^ 2 - 4)
    have hdiff : ∑ x : ZMod p, (g x - h x) =
        (g 0 - h 0) + (g 2 - h 2) + (g (-2) - h (-2)) := by
      let S3 : Finset (ZMod p) := {0, 2, -2}
      have hsum_sub : ∑ x : ZMod p, (g x - h x) = ∑ x ∈ S3, (g x - h x) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S3) ?_
        intro x _ hx
        simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [g, h, hx.1, hx.2.1, hx.2.2]
      rw [hsum_sub]
      have h02 : (0 : ZMod p) ∉ ({2, -2} : Finset (ZMod p)) := by
        simp [h2.symm, (neg_ne_zero.mpr h2).symm]
      have h2m2 : (2 : ZMod p) ∉ ({-2} : Finset (ZMod p)) := by simp [h2ne]
      rw [Finset.sum_insert h02, Finset.sum_insert h2m2, Finset.sum_singleton]
      ring
    have hgd : g 0 = (1 + qchar (-1 : ZMod p)) * ((p : ℤ) - 1) := by simp [g]
    have hg2 : g 2 = (1 + qchar (-1 : ZMod p)) * (p : ℤ) := by simp [g, h2]
    have hgm2 : g (-2) = (1 + qchar (-1 : ZMod p)) * (p : ℤ) := by simp [g, neg_ne_zero.mpr h2]
    have hsum_eq : ∑ x : ZMod p, g x = (∑ x : ZMod p, h x) + ∑ x : ZMod p, (g x - h x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    change ∑ x : ZMod p, g x = (∑ x : ZMod p, h x) +
      (((1 + qchar (-1 : ZMod p)) * ((p : ℤ) - 1) - h 0) +
       ((1 + qchar (-1 : ZMod p)) * (p : ℤ) - h 2) +
       ((1 + qchar (-1 : ZMod p)) * (p : ℤ) - h (-2)))
    rw [hsum_eq, hdiff, hgd, hg2, hgm2]
  rw [hsum_split]
  have hsum_h : ∑ x : ZMod p, ((p : ℤ) - qchar (x ^ 2 - 4)) = (p : ℤ) * (p : ℤ) + 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
    have hqsum : ∑ x : ZMod p, qchar (x ^ 2 - 4) = -1 := by
      have heq : (fun x : ZMod p => qchar (x ^ 2 - 4)) = (fun x : ZMod p => qchar (x ^ 2 + (-4))) := by
        funext x; rw [sub_eq_add_neg]
      rw [heq]
      exact sum_qchar_sq_add hp5 (neg_ne_zero.mpr h4)
    rw [hqsum]; ring
  have hq0 : qchar ((0 : ZMod p) ^ 2 - 4) = qchar (-1 : ZMod p) := by
    have h4eq : ((0 : ZMod p) ^ 2 - 4) = (2 * 2) * (-1) := by ring
    rw [h4eq, qchar_mul hp5 (2 * 2) (-1)]
    have hq22 : qchar ((2 : ZMod p) * 2) = 1 := by
      classical simp [qchar, mul_ne_zero h2 h2, show IsSquare ((2 : ZMod p) * 2) from ⟨2, rfl⟩]
    rw [hq22, one_mul]
  have hq2 : qchar ((2 : ZMod p) ^ 2 - 4) = 0 := by
    have : (2 : ZMod p) ^ 2 - 4 = 0 := by norm_num
    rw [this, qchar_zero]
  have hqm2 : qchar ((-2 : ZMod p) ^ 2 - 4) = 0 := by
    have : (-2 : ZMod p) ^ 2 - 4 = 0 := by norm_num
    rw [this, qchar_zero]
  rw [hsum_h, hq0, hq2, hqm2]
  ring

private lemma card_V_bounds {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p * (p - 3) ≤ (V p).ncard ∧ (V p).ncard ≤ p * (p + 3) := by
  have heq := card_V_eq hp hp5
  have hle : p * (p - 3) ≤ p * (p + 3) := Nat.mul_le_mul_left p (by omega)
  rcases qchar_neg_one_sq hp with hq | hq
  · rw [hq] at heq
    have hcast : ((p * (p + 3) : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) + 3 * 1) := by push_cast; ring
    have hnat : (V p).ncard = p * (p + 3) := by exact_mod_cast (heq.trans hcast.symm)
    omega
  · rw [hq] at heq
    have hp3 : 3 ≤ p := by omega
    have hcast : ((p * (p - 3) : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) + 3 * -1) := by
      push_cast [Nat.cast_sub hp3]; ring
    have hnat : (V p).ncard = p * (p - 3) := by exact_mod_cast (heq.trans hcast.symm)
    omega

/-! ## Part 3: Connectivity implies positive boundary -/

private lemma boundary_nonempty_of_connected {p : ℕ} (hp : p.Prime)
    (hconn : ∀ t u : ZMod p × ZMod p × ZMod p, t ∈ V p → u ∈ V p → Relation.ReflTransGen IsMove t u)
    {S : Set (ZMod p × ZMod p × ZMod p)} (hSV : S ⊆ V p)
    (h1 : 1 ≤ S.ncard) (hlt : S.ncard < (V p).ncard) :
    (boundary p S).Nonempty := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hSfin : S.Finite := Set.toFinite S
  have hSne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hCne : (V p \ S).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have hle := Set.ncard_le_ncard h hSfin
    omega
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨u₀, hu₀V, hu₀nS⟩ := hCne
  have hpath := hconn s₀ u₀ (hSV hs₀) hu₀V
  suffices ∀ {a b : ZMod p × ZMod p × ZMod p}, Relation.ReflTransGen IsMove a b →
      a ∈ S → b ∉ S → (boundary p S).Nonempty from this hpath hs₀ hu₀nS
  intro a b hrt
  induction hrt with
  | refl => intro ha hna; exact absurd ha hna
  | tail hab hbc ih =>
    rename_i x y
    intro ha hny
    by_cases hxS : x ∈ S
    · exact ⟨y, isMove_mem_V (hSV hxS) hbc, hny, x, hxS, hbc⟩
    · exact ih ha hxS

/-! ## Part 4: Hypotheses and Main Reduction Theorem -/

/-- Settled Bourgain–Gamburd–Sarnak / Chen (2024) strong approximation: the Markoff graph
`V p` is connected under the three Vieta moves for every prime `p ≥ 5`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ t u : ZMod p × ZMod p × ZMod p, t ∈ V p → u ∈ V p →
      Relation.ReflTransGen IsMove t u

/-- Open Bourgain–Gamburd–Sarnak asymptotic uniform expansion: there exist `h > 0` and a
threshold `P₀` such that every subset `S ⊆ V p` with `4 ≤ |S| ≤ |V p| / 2` expands by `h`
for all primes `p ≥ P₀`. -/
def H2 : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∃ P₀ : ℕ,
    ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ S : Set (ZMod p × ZMod p × ZMod p),
        S ⊆ V p → 4 ≤ S.ncard → 2 * S.ncard ≤ (V p).ncard →
          h * S.ncard ≤ (boundary p S).ncard

theorem main : H1 → H2 → type_of% @OMA.S_uniform_expansion_of_the_markoff_graphs_modulo_primes_p_0084.main := by
  intro hH1 hH2
  obtain ⟨h₂, hh₂_pos, P₀, hlarge⟩ := hH2
  let M : ℝ := ((P₀ + 1) * (P₀ + 4) : ℕ)
  have hM_pos : 0 < M := by positivity
  let h : ℝ := min h₂ (min ((1 : ℝ) / 3) (1 / M))
  refine ⟨h, ?_, ?_⟩
  · refine lt_min hh₂_pos (lt_min (by norm_num) (one_div_pos.mpr hM_pos))
  · intro p hp hp5 S hSV hS1 hS2
    have : NeZero p := ⟨hp.ne_zero⟩
    have hS_nonneg : (0 : ℝ) ≤ (S.ncard : ℝ) := Nat.cast_nonneg _
    by_cases hsmall : S.ncard ≤ 3
    · have hh_le : h ≤ 1 / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
      calc h * (S.ncard : ℝ) ≤ (1 / 3) * (S.ncard : ℝ) :=
            mul_le_mul_of_nonneg_right hh_le hS_nonneg
        _ ≤ ((boundary p S).ncard : ℝ) := small_set_expansion hp hp5 hSV hS1 hsmall
    · have hS4 : 4 ≤ S.ncard := by omega
      by_cases hpP : P₀ ≤ p
      · have hh_le : h ≤ h₂ := min_le_left _ _
        calc h * (S.ncard : ℝ) ≤ h₂ * (S.ncard : ℝ) :=
              mul_le_mul_of_nonneg_right hh_le hS_nonneg
          _ ≤ ((boundary p S).ncard : ℝ) := hlarge p hp hpP S hSV hS4 hS2
      · have hp_lt : p < P₀ := by omega
        have hSlt : S.ncard < (V p).ncard := by omega
        have hne := boundary_nonempty_of_connected hp (hH1 p hp hp5) hSV hS1 hSlt
        have hb1 : 1 ≤ (boundary p S).ncard := by
          have := (Set.ncard_pos (s := boundary p S) (Set.toFinite _)).mpr hne
          omega
        have hVub : (V p).ncard ≤ p * (p + 3) := (card_V_bounds hp hp5).2
        have hSM : (S.ncard : ℝ) ≤ M := by
          have hnat : S.ncard ≤ (P₀ + 1) * (P₀ + 4) := by
            have h1 : S.ncard ≤ (V p).ncard := by omega
            have h2 : p * (p + 3) ≤ (P₀ + 1) * (P₀ + 4) :=
              Nat.mul_le_mul (by omega) (by omega)
            omega
          dsimp only [M]
          exact_mod_cast hnat
        have hh_le : h ≤ 1 / M := le_trans (min_le_right _ _) (min_le_right _ _)
        have hbr : (1 : ℝ) ≤ ((boundary p S).ncard : ℝ) := by exact_mod_cast hb1
        calc h * (S.ncard : ℝ) ≤ (1 / M) * (S.ncard : ℝ) :=
              mul_le_mul_of_nonneg_right hh_le hS_nonneg
          _ ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hSM (by positivity)
          _ = 1 := one_div_mul_cancel hM_pos.ne'
          _ ≤ ((boundary p S).ncard : ℝ) := hbr

end OMA.R_uniform_expansion_of_the_markoff_graphs_modulo_primes_p_0084_R1
