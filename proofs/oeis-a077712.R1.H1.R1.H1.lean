import OMAReductions.R_oeis_a077712_R1_H1_R1
/-! Canonical clean decimal extensions. -/
namespace DigitGame

open OMA.S_oeis_a077712 (ContainsDigits)

/-- The decimal repunit of length `k`, with the empty repunit equal to zero. -/
private def repunit (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

private theorem repunit_succ (k : ℕ) : repunit (k + 1) = 1 + 10 * repunit k := by
  rw [repunit, List.replicate_succ, Nat.ofDigits_cons, repunit]

private theorem repunit_mono : Monotone repunit := by
  apply monotone_nat_of_le_succ
  intro k
  rw [repunit_succ]
  omega

/-- A leading one followed by the remaining ones in the least significant places.
`e` is the added digit, either zero or one. -/
private def cleanExtension (x e : ℕ) : ℕ :=
  10 ^ (Nat.digits 10 x).length + repunit ((Nat.digits 10 x).count 1 + e - 1)

private theorem binary_counts {l : List ℕ} (h : ∀ a ∈ l, a ≤ 1) :
    l.count 0 + l.count 1 = l.length ∧ l.countP (· != 0) = l.count 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hlen, hcount⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · simp [hcount]
      omega
    · simp [hcount]
      omega

private theorem one_count_pos {x : ℕ} (hx : 0 < x)
    (h : ∀ a ∈ Nat.digits 10 x, a ≤ 1) : 0 < (Nat.digits 10 x).count 1 := by
  have hn := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr (Nat.ne_of_gt hx)
  have hm := List.getLast_mem hn
  have hne := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hx)
  have hle := h _ hm
  have he : (Nat.digits 10 x).getLast hn = 1 := by omega
  exact List.count_pos_iff.mpr (he ▸ hm)

/-- The canonical extension has the original decimal inventory together with one copy of `e`. -/
theorem cleanExtension_digits {x e : ℕ} (hx : 0 < x)
    (h : ∀ a ∈ Nat.digits 10 x, a ≤ 1) (he : e ≤ 1) :
    (Nat.digits 10 (cleanExtension x e) : Multiset ℕ) =
      (Nat.digits 10 x : Multiset ℕ) + {e} := by
  let l := Nat.digits 10 x
  let j := l.count 1 + e - 1
  let t := List.replicate j 1 ++ List.replicate (l.length - j) 0
  have hk : 0 < l.count 1 := one_count_pos hx h
  have hj : j ≤ l.length := by
    have := List.count_le_length (l := l) (a := 1)
    dsimp [j]
    omega
  have ht : t.length = l.length := by
    simp [t]
    omega
  have hv : Nat.ofDigits 10 (t ++ [1]) = cleanExtension x e := by
    rw [Nat.ofDigits_append, ht, Nat.ofDigits_singleton, mul_one]
    simp [t, cleanExtension, repunit, j, l, Nat.add_comm]
  rw [← hv, Nat.digits_ofDigits 10 (by decide)]
  · change ((t ++ [1] : List ℕ) : Multiset ℕ) = (l : Multiset ℕ) + ({e} : Multiset ℕ)
    rw [← Multiset.coe_singleton, Multiset.coe_add]
    apply Multiset.coe_eq_coe.mpr
    apply List.perm_iff_count.mpr
    intro a
    have hl := (binary_counts h).1
    have hcases : e = 0 ∨ e = 1 := by omega
    by_cases ha0 : a = 0
    · subst a
      rcases hcases with rfl | rfl <;>
        simp [t, j, List.count_append, List.count_replicate] <;>
        change l.count 0 + l.count 1 = l.length at hl <;> omega
    by_cases ha1 : a = 1
    · subst a
      rcases hcases with rfl | rfl
      · simp [t, j, List.count_append, List.count_replicate]
        omega
      · simp [t, j, List.count_append, List.count_replicate]
    have ha : a ∉ l := fun hm => by have := h a hm; omega
    rcases hcases with rfl | rfl <;>
      simp [t, List.count_append, List.count_replicate, Ne.symm ha0,
        Ne.symm ha1, List.count_eq_zero.mpr ha]
  · intro a ha
    simp only [t, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
    omega
  · intro hn
    rw [List.getLast_append_singleton]
    decide

theorem cleanExtension_clean {x e : ℕ} (hx : 0 < x)
    (h : ∀ a ∈ Nat.digits 10 x, a ≤ 1) (he : e ≤ 1) :
    ∀ a ∈ Nat.digits 10 (cleanExtension x e), a ≤ 1 := by
  intro a ha
  change a ∈ (Nat.digits 10 (cleanExtension x e) : Multiset ℕ) at ha
  rw [cleanExtension_digits hx h he, Multiset.mem_add, Multiset.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact h a ha
  · exact he

private theorem repunit_le_ofDigits (l : List ℕ) :
    repunit (l.countP (· != 0)) ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    by_cases ha : a = 0
    · simp [ha, Nat.ofDigits_cons]
      omega
    · simp [ha, Nat.ofDigits_cons, repunit_succ]
      omega

private theorem repunit_lt_ofDigits {l : List ℕ} {d : ℕ} (hd : 2 ≤ d) (hm : d ∈ l) :
    repunit (l.countP (· != 0)) < Nat.ofDigits 10 l := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · have hne : d ≠ 0 := by omega
      have hl := repunit_le_ofDigits l
      simp [hne, Nat.ofDigits_cons, repunit_succ]
      omega
    · specialize ih hm
      by_cases ha : a = 0
      · simp [ha, Nat.ofDigits_cons]
        omega
      · simp [ha, Nat.ofDigits_cons, repunit_succ]
        omega

/-- Either canonical clean extension of `x` lies strictly between `x` and an extension
whose added digit is at least two. -/
theorem cleanExtension_bounds {x m d e : ℕ}
    (h : ∀ a ∈ Nat.digits 10 x, a ≤ 1) (hd : 2 ≤ d)
    (hm : (Nat.digits 10 m : Multiset ℕ) = (Nat.digits 10 x : Multiset ℕ) + {d})
    (he : e ≤ 1) : x < cleanExtension x e ∧ cleanExtension x e < m := by
  let n := (Nat.digits 10 x).length
  let k := (Nat.digits 10 x).count 1
  have hperm : (Nat.digits 10 m).Perm (Nat.digits 10 x ++ [d]) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add, Multiset.coe_singleton, hm]
  have hlen : (Nat.digits 10 m).length = n + 1 := by simpa [n] using hperm.length_eq
  have hmne : m ≠ 0 := by
    rintro rfl
    simp at hlen
  have hmn := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hmne
  let l := (Nat.digits 10 m).dropLast
  let a := (Nat.digits 10 m).getLast hmn
  have hs : l ++ [a] = Nat.digits 10 m := List.dropLast_append_getLast hmn
  have hl : l.length = n := by
    rw [← hs] at hlen
    simpa using hlen
  have ha : a ≠ 0 := Nat.getLast_digit_ne_zero 10 hmne
  have hv : m = Nat.ofDigits 10 l + 10 ^ n * a := by
    rw [← Nat.ofDigits_digits 10 m, ← hs, Nat.ofDigits_append, hl, Nat.ofDigits_singleton]
  have hrep : repunit (k + e - 1) ≤ repunit k := repunit_mono (by omega)
  change x < 10 ^ n + repunit (k + e - 1) ∧ 10 ^ n + repunit (k + e - 1) < m
  constructor
  · have hnx : x < 10 ^ n := Nat.lt_base_pow_length_digits (by decide)
    omega
  suffices hbound : 10 ^ n + repunit k < m by omega
  by_cases ha1 : a = 1
  · have hmem : d ∈ l := by
      have hm' := hperm.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self :
        d ∈ Nat.digits 10 x ++ [d])
      rw [← hs, List.mem_append, List.mem_singleton] at hm'
      exact hm'.resolve_right (by omega)
    have hc := hperm.countP_eq (· != 0)
    rw [← hs, List.countP_append, List.countP_append, ha1, (binary_counts h).2] at hc
    have hdne : d ≠ 0 := by omega
    have hck : l.countP (· != 0) = k := by simpa [k, List.countP_cons, hdne] using hc
    have hlt := repunit_lt_ofDigits hd hmem
    rw [hck] at hlt
    rw [ha1, mul_one] at hv
    omega
  · have hkn : k ≤ n := List.count_le_length
    have hr : repunit k < 10 ^ k := by
      simpa [repunit] using
        (Nat.ofDigits_lt_base_pow_length (l := List.replicate k 1) (by decide : 1 < 10)
          (by intro b hb; simp only [List.mem_replicate] at hb; omega))
    have hp : 10 ^ k ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hkn
    have hbig : 10 ^ n * 2 ≤ 10 ^ n * a := Nat.mul_le_mul_left _ (by omega)
    omega

/-- In the absence of an intervening candidate, both canonical clean extensions fail
squarefreeness. -/
theorem cleanExtensions_not_squarefree {x m d : ℕ} (hx : 0 < x)
    (h : ∀ a ∈ Nat.digits 10 x, a ≤ 1) (hd : 2 ≤ d)
    (hm : (Nat.digits 10 m : Multiset ℕ) = (Nat.digits 10 x : Multiset ℕ) + {d})
    (hno : ¬ ∃ z : ℕ, x < z ∧ z < m ∧ Squarefree z ∧ ContainsDigits x z) :
    ¬ Squarefree (cleanExtension x 0) ∧ ¬ Squarefree (cleanExtension x 1) := by
  have not_sf (e : ℕ) (he : e ≤ 1) (hsf : Squarefree (cleanExtension x e)) : False := by
    obtain ⟨hlo, hhi⟩ := cleanExtension_bounds h hd hm he
    apply hno
    refine ⟨cleanExtension x e, hlo, hhi, hsf, ?_⟩
    unfold ContainsDigits
    rw [cleanExtension_digits hx h he]
    exact Multiset.le_add_right _ _
  exact ⟨not_sf 0 (by decide), not_sf 1 (by decide)⟩

end DigitGame
namespace DigitGame

private theorem rep_next (k : ℕ) : repunit (k+1) = repunit k + 10^k := by
  simp [repunit, List.replicate_succ', Nat.ofDigits_append]

theorem neighboring_coprime (l k : ℕ) (hl : 0 < l) :
    (10^l + repunit k).Coprime (10^l + repunit (k+1)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have he : repunit (k+1) = 1+10*repunit k := by simp [repunit,List.replicate_succ,Nat.ofDigits_cons]
  have hc : (10^(l+1) + repunit (k+1)).Coprime 10 := by
    rw [he,pow_succ]; apply Nat.Coprime.symm
    change Nat.gcd 10 _ = 1
    rw [Nat.gcd_rec]; simp [Nat.add_mod]
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  have hh := h₂
  rw [rep_next, ← Nat.add_assoc] at hh
  have hd := (Nat.dvd_add_iff_right h₁).mpr hh
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left h₂ (hc.pow_right k))) hd

end DigitGame

open DigitGame OMA.S_oeis_a077712 in
theorem OMA.solution : OMA.R_oeis_a077712_R1_H1_R1.H1 := by
  intro x m d hx hb hd he c
  have hk := DigitGame.one_count_pos hx hb
  let k := (Nat.digits 10 x).count 1 - 1
  have hn : (Nat.digits 10 x).count 1 = k+1 := by dsimp [k]; omega
  constructor
  · have hl := List.length_pos_iff.mpr ((Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hx.ne')
    simpa [c,hn,DigitGame.repunit] using DigitGame.neighboring_coprime _ k hl
  · intro e hel
    obtain ⟨h₁,h₂⟩ := DigitGame.cleanExtension_bounds hb hd he hel
    refine ⟨h₁,h₂,?_⟩
    change (Nat.digits 10 x : Multiset ℕ) ≤ Nat.digits 10 (DigitGame.cleanExtension x e)
    rw [DigitGame.cleanExtension_digits hx hb hel]
    exact Multiset.le_add_right _ _
